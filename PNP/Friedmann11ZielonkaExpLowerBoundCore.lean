/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParityGameUPCoUPAndWitnessing

/-!
# Exponential Lower Bound for Zielonka's Recursive Parity-Game Algorithm (Friedmann 2011)

This module formalizes Oliver Friedmann's (*RAIRO-ITA* 45(4):449–457, 2011,
`doi:10.1051/ita/2011124`) parity-game family `G_n` establishing an unconditional exponential
lower bound on Zielonka's recursive algorithm (`zielonkaAux` and `zielonkaSolve` from
`PNP.ParityGameUPCoUPAndWitnessing`):

1. **Section 1 — Recursive Call-Tree Instrumentation for `zielonkaAux`:**
   - Defines `ZielonkaStats`, `zielonkaWithStats`, and `zielonkaStatsAux`, implementing
     `zielonkaAux`'s exact recursion with call-tree counters while proving subset
     preservation and budget independence above `vsetCard U`.
2. **Section 2 — Friedmann's `5n`-Vertex, `(3n + 2)`-Priority Game Family (`friedmann11Game n`):**
   - Constructs `friedmann11Game (n : Nat) : ParityGame (5 * n) (3 * n + 2)` with five
     vertices `(a_i, b_i, c_i, d_i, e_i)` per level `i < n`, alternating level players
     `p_i = ((3 * (i + 1) + 2) % 2 == 1)` and `q_i = !p_i`, eight internal edges per level,
     and three cross-level edges per adjacent boundary.
   - Proves exact size bounds: `5 * n` vertices (`vsetCard = 5 * n`), `11 * n - 3` edges
     (`n ≥ 1`), and maximum priority `3 * n + 2` (`n ≥ 1`).
3. **Section 3 — Exact Attractor Decompositions & Subarena Lifting:**
   - Proves general symbolic upper and lower attractor characterizations
     (`attractor_sub_of_closed`, `mem_attractor_of_attrIter`) and subarena lifting across
     `m ≤ n`.
   - Computes the exact attractors `A₁ = {d_{n-1}, e_{n-1}}`, `A₂ = {a_{n-1}, b_{n-1}, c_{n-1}}`,
     `B_H = G_{n-1}`, `M_n = {a_{n-1}, b_{n-1}, c_{n-1}}`, `B_G`, and the second-branch
     subarena `K_n = {c_{n-2}} ∪ G_{n-2}` (`n ≥ 3`; empty for `n = 2`), and constructs an
     explicit positional winning strategy showing player `q_{n-1}` wins all of `G_n`.
4. **Section 4 — Exact Fibonacci Call Counts & Unconditional Exponential Lower Bound:**
   - Proves for every `n ≥ 1` that Zielonka's solver executes **exactly**
     `T(n) = 5 * fib (n + 2) - 6` total recursive calls (`4, 9, 19, 34, 59, ...`) and
     `N(n) = 3 * fib (n + 2) - 4` non-empty subgame recursive calls (`2, 5, 11, 20, 35, ...`).
   - Derives the pure-`Nat` exponential lower bound `8 ^ n ≤ 5 ^ n * fib (n + 2)`
     (`Ω((8/5)^n)`) together with explicit exponential lower bounds on `zielonkaTotalCalls`
     and `zielonkaNonemptyCalls`.

## References

- O. Friedmann, *A recursive algorithm for parity games requires exponential time*,
  RAIRO - Theoretical Informatics and Applications 45(4), 449–457 (2011),
  `doi:10.1051/ita/2011124`.
- W. Zielonka, *Infinite games on finitely coloured graphs with applications to automata on
  infinite trees*, Theoretical Computer Science 200(1–2), 135–183 (1998).
-/

set_option autoImplicit false

namespace PNP.Friedmann11ZielonkaExpLowerBoundCore

open PNP.ParityGameUPCoUPAndWitnessing

private theorem f_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem f_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem finRange_map_val : ∀ k : Nat, (List.finRange k).map Fin.val = List.range k := by
  intro k
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

/-- Exact parity-flip identity on `a` and `a + 1` mod `2`. -/
theorem parity_eq_not_succ (a : Nat) : (a % 2 == 1) = !((a + 1) % 2 == 1) := by
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (a + 1) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (a + 1) % 2 = 0 := by omega
    simp [h1, h']

/-- Exact parity-flip identity on `a` and `a + 3` mod `2`. -/
theorem parity_add_three (a : Nat) : ((a + 3) % 2 == 1) = !((a % 2 == 1)) := by
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (a + 3) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (a + 3) % 2 = 0 := by omega
    simp [h1, h']

/-! ## Section 1: Zielonka Recursive Call-Tree Instrumentation & General Helpers -/

/-- Exact call-tree counters for one invocation of `zielonkaAux`. -/
structure ZielonkaStats where
  -- Total recursive invocations (including base empty-subgame calls).
  totalCalls : Nat
  -- Recursive invocations on non-empty subgames (`find? U = some _`).
  nonemptyCalls : Nat
  -- Leaf invocations on empty subgames (`find? U = none` or zero budget).
  emptyCalls : Nat
  deriving DecidableEq, Repr

/-- Leaf call-tree counters for an empty or zero-budget call. -/
def ZielonkaStats.leafEmpty : ZielonkaStats :=
  ⟨1, 0, 1⟩

/-- Call-tree counters for a non-empty recursive call with one child call. -/
def ZielonkaStats.node1 (s₁ : ZielonkaStats) : ZielonkaStats :=
  ⟨1 + s₁.totalCalls, 1 + s₁.nonemptyCalls, s₁.emptyCalls⟩

/-- Call-tree counters for a non-empty recursive call with two child calls. -/
def ZielonkaStats.node2 (s₁ s₂ : ZielonkaStats) : ZielonkaStats :=
  ⟨1 + s₁.totalCalls + s₂.totalCalls,
   1 + s₁.nonemptyCalls + s₂.nonemptyCalls,
   s₁.emptyCalls + s₂.emptyCalls⟩

/-- Maximum vertex priority inside a decidable vertex subset `U : VSet V`. -/
def maxPrioInVSet {V P : Nat} (G : ParityGame V P) (U : VSet V) : Nat :=
  ((List.finRange V).filter U).foldl (fun acc v => max acc (G.prio v).val) 0

/-- Default outgoing successor in `U` used to build fallback moves inside top-priority sets. -/
def defaultSuccInVSet {V P : Nat} (G : ParityGame V P) (U : VSet V) (v : Fin V) : Fin V :=
  match (List.finRange V).find? (fun u => U u && G.adj v u) with
  | some u => u
  | none => v

/-- Patch a subgame strategy with top-priority fallback moves and attractor moves. -/
def zPatchStrat {V : Nat} (Z A : VSet V) (sZ sA sDef : Fin V → Fin V) (v : Fin V) : Fin V :=
  if Z v then sZ v else if A v then sA v else sDef v

/-- Joint execution of Zielonka's algorithm and exact recursive call-tree statistics. -/
def zielonkaWithStats {V P : Nat} (G : ParityGame V P) :
    (n : Nat) → VSet V → ArenaPartition V × ZielonkaStats
  | 0, _ => (⟨fun _ => false, fun _ => false, id, id⟩, ZielonkaStats.leafEmpty)
  | n + 1, U =>
      match (List.finRange V).find? U with
      | none => (⟨fun _ => false, fun _ => false, id, id⟩, ZielonkaStats.leafEmpty)
      | some _ =>
          let p := maxPrioInVSet G U
          let pl : Bool := p % 2 == 1
          let Z : VSet V := fun v => U v && decide ((G.prio v).val = p)
          let A₁ := attractor G U pl Z
          let U₁ := vsetDiff U A₁
          let R₁ := zielonkaWithStats G n U₁
          let P₁ := R₁.1
          let S₁ := R₁.2
          let W_opp1 := P₁.winFor (!pl)
          let σ_pl1 := P₁.stratFor pl
          let σ_opp1 := P₁.stratFor (!pl)
          match (List.finRange V).find? W_opp1 with
          | none =>
              let σ_pl := zPatchStrat Z A₁ (defaultSuccInVSet G U) (attrStrat G U pl Z) σ_pl1
              (ArenaPartition.ofPlayer pl U (fun _ => false) σ_pl id,
               ZielonkaStats.node1 S₁)
          | some _ =>
              let B := attractor G U (!pl) W_opp1
              let U₂ := vsetDiff U B
              let R₂ := zielonkaWithStats G n U₂
              let P₂ := R₂.1
              let S₂ := R₂.2
              let W_pl2 := P₂.winFor pl
              let W_opp2 := P₂.winFor (!pl)
              let σ_pl2 := P₂.stratFor pl
              let σ_opp2 := P₂.stratFor (!pl)
              let W_opp := vsetUnion W_opp2 B
              let σ_opp := zPatchStrat W_opp1 B σ_opp1 (attrStrat G U (!pl) W_opp1) σ_opp2
              (ArenaPartition.ofPlayer pl W_pl2 W_opp σ_pl2 σ_opp,
               ZielonkaStats.node2 S₁ S₂)

/-- Call-tree statistics for bounded `zielonkaAux G n U`. -/
def zielonkaStatsAux {V P : Nat} (G : ParityGame V P) (n : Nat) (U : VSet V) : ZielonkaStats :=
  (zielonkaWithStats G n U).2

/-- Total recursive calls performed by `zielonkaSolve G`. -/
def zielonkaTotalCalls {V P : Nat} (G : ParityGame V P) : Nat :=
  (zielonkaStatsAux G V (fun _ => true)).totalCalls

/-- Non-empty subarena recursive calls performed by `zielonkaSolve G`. -/
def zielonkaNonemptyCalls {V P : Nat} (G : ParityGame V P) : Nat :=
  (zielonkaStatsAux G V (fun _ => true)).nonemptyCalls

/-- Empty-subarena base calls performed by `zielonkaSolve G`. -/
def zielonkaEmptyCalls {V P : Nat} (G : ParityGame V P) : Nat :=
  (zielonkaStatsAux G V (fun _ => true)).emptyCalls

/-- If `(List.finRange V).find? p = some x`, then `p x = true`. -/
theorem find?_fin_some {V : Nat} {p : Fin V → Bool} {x : Fin V}
    (h : (List.finRange V).find? p = some x) : p x = true := by
  have aux : ∀ l : List (Fin V), l.find? p = some x → p x = true := by
    intro l
    induction l with
    | nil => intro he; cases he
    | cons a ls ih =>
        intro he
        dsimp only [List.find?] at he
        cases ha : p a with
        | true =>
            rw [ha] at he
            injection he with heq
            subst heq
            exact ha
        | false =>
            rw [ha] at he
            exact ih he
  exact aux (List.finRange V) h

/-- Characterization of `List.find?` returning `none`: every member fails `p`. -/
theorem find?_fin_none {V : Nat} {p : Fin V → Bool}
    (h : (List.finRange V).find? p = none) (x : Fin V) : p x = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h x (List.mem_finRange x))

/-- Initial accumulator lower bound for `List.foldl max`. -/
theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc
  | [], acc => Nat.le_refl acc
  | x :: xs, acc =>
      Nat.le_trans (Nat.le_max_left acc (f x)) (foldl_max_ge_init f xs (max acc (f x)))

/-- Upper bound for `List.foldl max` when every element and `acc` satisfy `≤ B`. -/
theorem foldl_max_le_of {α : Type} (f : α → Nat) {B : Nat} :
    ∀ (l : List α) (acc : Nat), acc ≤ B → (∀ x ∈ l, f x ≤ B) →
      l.foldl (fun a x => max a (f x)) acc ≤ B
  | [], _, hacc, _ => hacc
  | x :: xs, acc, hacc, hall =>
      foldl_max_le_of f xs (max acc (f x))
        (Nat.max_le.mpr ⟨hacc, hall x List.mem_cons_self⟩)
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- Lower bound for `maxPrioInVSet` on every vertex in `U`. -/
theorem le_maxPrioInVSet {V P : Nat} (G : ParityGame V P) {U : VSet V} {v : Fin V}
    (hv : U v = true) : (G.prio v).val ≤ maxPrioInVSet G U := by
  dsimp only [maxPrioInVSet]
  have hm : v ∈ (List.finRange V).filter U :=
    List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
  have aux : ∀ (l : List (Fin V)) (acc : Nat), v ∈ l →
      (G.prio v).val ≤ l.foldl (fun a x => max a (G.prio x).val) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a ls ih =>
        intro acc h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_trans (Nat.le_max_right acc (G.prio v).val)
            (foldl_max_ge_init (fun y => (G.prio y).val) ls _)
        · exact ih _ hrest
  exact aux _ 0 hm

/-- Witness attainment for `maxPrioInVSet`: any non-empty `U` attains its maximum priority. -/
theorem maxPrioInVSet_attained {V P : Nat} (G : ParityGame V P) {U : VSet V} {v₀ : Fin V}
    (hv₀ : U v₀ = true) :
    ∃ z : Fin V, U z = true ∧ (G.prio z).val = maxPrioInVSet G U := by
  dsimp only [maxPrioInVSet]
  have hne : (List.finRange V).filter U ≠ [] := by
    intro hnil
    have hm : v₀ ∈ (List.finRange V).filter U :=
      List.mem_filter.mpr ⟨List.mem_finRange v₀, hv₀⟩
    rw [hnil] at hm
    cases hm
  suffices ∀ (l : List (Fin V)) (acc : Nat),
      (∃ u ∈ (List.finRange V).filter U, (G.prio u).val = acc) ∨
        (acc = 0 ∧ l ≠ []) →
      (∀ x ∈ l, x ∈ (List.finRange V).filter U) →
      ∃ z ∈ (List.finRange V).filter U,
        (G.prio z).val = l.foldl (fun a x => max a (G.prio x).val) acc by
    obtain ⟨z, hzMem, hzEq⟩ := this ((List.finRange V).filter U) 0 (Or.inr ⟨rfl, hne⟩) (fun _ h => h)
    exact ⟨z, (List.mem_filter.mp hzMem).2, hzEq⟩
  intro l
  induction l with
  | nil =>
      intro acc hor _
      rcases hor with ⟨u, hu, he⟩ | ⟨_, hne'⟩
      · exact ⟨u, hu, he⟩
      · exact False.elim (hne' rfl)
  | cons x xs ih =>
      intro acc hor hsub
      dsimp only [List.foldl_cons]
      have hxF := hsub x List.mem_cons_self
      have hsub' := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      rcases hor with ⟨u, hu, rfl⟩ | ⟨rfl, _⟩
      · by_cases hle : (G.prio u).val ≤ (G.prio x).val
        · exact ih _ (Or.inl ⟨x, hxF, (Nat.max_eq_right hle).symm⟩) hsub'
        · exact ih _ (Or.inl ⟨u, hu, (Nat.max_eq_left (by omega)).symm⟩) hsub'
      · exact ih _ (Or.inl ⟨x, hxF, (Nat.zero_max _).symm⟩) hsub'

/-- Exact criterion for `maxPrioInVSet G U = m` when `z ∈ U` attains `m` and all in `U` are `≤ m`. -/
theorem maxPrioInVSet_eq_of {V P : Nat} {G : ParityGame V P} {U : VSet V} {m : Nat}
    {z : Fin V} (hz : U z = true) (hzP : (G.prio z).val = m)
    (hle : ∀ v : Fin V, U v = true → (G.prio v).val ≤ m) :
    maxPrioInVSet G U = m := by
  have hge := hzP ▸ le_maxPrioInVSet G hz
  have hup : maxPrioInVSet G U ≤ m := by
    dsimp only [maxPrioInVSet]
    exact foldl_max_le_of (fun y => (G.prio y).val) _ 0 (Nat.zero_le m)
      (fun x hx => hle x (List.mem_filter.mp hx).2)
  omega

/-- Player-projected winning region of `ArenaPartition.ofPlayer` for `pl`. -/
theorem ofPlayer_winFor_self {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).winFor pl = W_pl := by
  cases pl <;> rfl

/-- Player-projected winning region of `ArenaPartition.ofPlayer` for `!pl`. -/
theorem ofPlayer_winFor_opp {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).winFor (!pl) = W_opp := by
  cases pl <;> rfl

/-- Helper selecting `winFor pl` equality from `winEven` and `winOdd` equality. -/
theorem winFor_eq_of_even_odd {V : Nat} {R₁ R₂ : ArenaPartition V}
    (he : R₁.winEven = R₂.winEven) (ho : R₁.winOdd = R₂.winOdd) (pl : Bool) :
    R₁.winFor pl = R₂.winFor pl := by
  cases pl with
  | false => exact he
  | true => exact ho

/-- Splitting equality of two `ArenaPartition`s via `winFor pl` and `winFor (!pl)`. -/
theorem eq_winEven_winOdd_of_winFor {V : Nat} {P₁ P₂ : ArenaPartition V} (pl : Bool)
    (hpl : P₁.winFor pl = P₂.winFor pl) (hopp : P₁.winFor (!pl) = P₂.winFor (!pl)) :
    P₁.winEven = P₂.winEven ∧ P₁.winOdd = P₂.winOdd := by
  cases h : pl with
  | false => rw [h] at hpl hopp; exact ⟨hpl, hopp⟩
  | true => rw [h] at hpl hopp; exact ⟨hopp, hpl⟩

/-- One-step characterization of `zielonkaWithStats` on an empty subarena (`find? U = none`). -/
theorem zielonkaWithStats_find_none {V P : Nat} (G : ParityGame V P) (b : Nat) (U : VSet V)
    (hU : (List.finRange V).find? U = none) :
    (zielonkaWithStats G (b + 1) U).1.winEven = (fun _ => false) ∧
    (zielonkaWithStats G (b + 1) U).1.winOdd = (fun _ => false) ∧
    (zielonkaWithStats G (b + 1) U).2 = ZielonkaStats.leafEmpty := by
  dsimp only [zielonkaWithStats]; rw [hU]; exact ⟨rfl, rfl, rfl⟩

/-- One-step characterization of `zielonkaWithStats` on a non-empty subarena when the first
recursive call returns an empty opponent winning set (`none`). -/
theorem zielonkaWithStats_step_none {V P : Nat} (G : ParityGame V P) (b : Nat) (U : VSet V)
    {v₀ : Fin V} (hfU : (List.finRange V).find? U = some v₀)
    (hfOpp : (List.finRange V).find?
      ((zielonkaWithStats G b (vsetDiff U
        (attractor G U (maxPrioInVSet G U % 2 == 1)
          (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
        (!(maxPrioInVSet G U % 2 == 1))) = none) :
    (zielonkaWithStats G (b + 1) U).1.winFor (maxPrioInVSet G U % 2 == 1) = U ∧
    (zielonkaWithStats G (b + 1) U).1.winFor (!(maxPrioInVSet G U % 2 == 1)) =
      (fun _ => false) ∧
    (zielonkaWithStats G (b + 1) U).2 = ZielonkaStats.node1
      ((zielonkaWithStats G b (vsetDiff U
        (attractor G U (maxPrioInVSet G U % 2 == 1)
          (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).2) := by
  dsimp only [zielonkaWithStats]
  rw [hfU]; dsimp only []; rw [hfOpp]
  exact ⟨ofPlayer_winFor_self _ _ _ _ _, ofPlayer_winFor_opp _ _ _ _ _, rfl⟩

/-- One-step characterization of `zielonkaWithStats` on a non-empty subarena when the first
recursive call returns a non-empty opponent winning set (`some w₀`). -/
theorem zielonkaWithStats_step_some {V P : Nat} (G : ParityGame V P) (b : Nat) (U : VSet V)
    {v₀ w₀ : Fin V} (hfU : (List.finRange V).find? U = some v₀)
    (hfOpp : (List.finRange V).find?
      ((zielonkaWithStats G b (vsetDiff U
        (attractor G U (maxPrioInVSet G U % 2 == 1)
          (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
        (!(maxPrioInVSet G U % 2 == 1))) = some w₀) :
    (zielonkaWithStats G (b + 1) U).1.winFor (maxPrioInVSet G U % 2 == 1) =
      (zielonkaWithStats G b (vsetDiff U
        (attractor G U (!(maxPrioInVSet G U % 2 == 1))
          ((zielonkaWithStats G b (vsetDiff U
            (attractor G U (maxPrioInVSet G U % 2 == 1)
              (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
            (!(maxPrioInVSet G U % 2 == 1)))))).1.winFor (maxPrioInVSet G U % 2 == 1) ∧
    (zielonkaWithStats G (b + 1) U).1.winFor (!(maxPrioInVSet G U % 2 == 1)) =
      vsetUnion
        ((zielonkaWithStats G b (vsetDiff U
          (attractor G U (!(maxPrioInVSet G U % 2 == 1))
            ((zielonkaWithStats G b (vsetDiff U
              (attractor G U (maxPrioInVSet G U % 2 == 1)
                (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
              (!(maxPrioInVSet G U % 2 == 1)))))).1.winFor (!(maxPrioInVSet G U % 2 == 1)))
        (attractor G U (!(maxPrioInVSet G U % 2 == 1))
          ((zielonkaWithStats G b (vsetDiff U
            (attractor G U (maxPrioInVSet G U % 2 == 1)
              (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
            (!(maxPrioInVSet G U % 2 == 1)))) ∧
    (zielonkaWithStats G (b + 1) U).2 = ZielonkaStats.node2
      ((zielonkaWithStats G b (vsetDiff U
        (attractor G U (maxPrioInVSet G U % 2 == 1)
          (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).2)
      ((zielonkaWithStats G b (vsetDiff U
        (attractor G U (!(maxPrioInVSet G U % 2 == 1))
          ((zielonkaWithStats G b (vsetDiff U
            (attractor G U (maxPrioInVSet G U % 2 == 1)
              (fun v => U v && decide ((G.prio v).val = maxPrioInVSet G U))))).1.winFor
            (!(maxPrioInVSet G U % 2 == 1)))))).2) := by
  dsimp only [zielonkaWithStats]
  rw [hfU]; dsimp only []; rw [hfOpp]
  exact ⟨ofPlayer_winFor_self _ _ _ _ _, ofPlayer_winFor_opp _ _ _ _ _, rfl⟩

/-- Monotonicity of `vsetCard` under subset inclusion. -/
theorem vsetCard_le_of_sub {V : Nat} {U₁ U₂ : VSet V} (hsub : vsetSub U₁ U₂) :
    vsetCard U₁ ≤ vsetCard U₂ := by
  dsimp only [vsetCard]
  have aux : ∀ l : List (Fin V), (l.filter U₁).length ≤ (l.filter U₂).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a ls ih =>
        cases h1 : U₁ a with
        | false =>
            rw [List.filter_cons, f_ite_neg (by rw [h1]; exact Bool.false_ne_true)]
            cases h2 : U₂ a with
            | false =>
                rw [List.filter_cons, f_ite_neg (by rw [h2]; exact Bool.false_ne_true)]; exact ih
            | true =>
                rw [List.filter_cons, f_ite_pos h2, List.length_cons]; omega
        | true =>
            have h2 := hsub a h1
            rw [List.filter_cons, f_ite_pos h1, List.filter_cons, f_ite_pos h2,
              List.length_cons, List.length_cons]
            omega
  exact aux (List.finRange V)

/-- Strict cardinality drop when `U₁ ⊆ U₂` and some `w` belongs to `U₂ \ U₁`. -/
theorem vsetCard_lt_of_sub_witness {V : Nat} {U₁ U₂ : VSet V} (hsub : vsetSub U₁ U₂)
    {w : Fin V} (hw1 : U₁ w = false) (hw2 : U₂ w = true) :
    vsetCard U₁ < vsetCard U₂ := by
  dsimp only [vsetCard]
  have aux : ∀ l : List (Fin V), w ∈ l → (l.filter U₁).length < (l.filter U₂).length := by
    intro l hm
    induction l with
    | nil => cases hm
    | cons a ls ih =>
        refine if haw : a = w then ?_ else ?_
        · subst haw
          have hle : (ls.filter U₁).length ≤ (ls.filter U₂).length := by
            clear ih hm
            induction ls with
            | nil => exact Nat.le_refl 0
            | cons b bs ihb =>
                cases h1 : U₁ b with
                | false =>
                    rw [List.filter_cons, f_ite_neg (by rw [h1]; exact Bool.false_ne_true)]
                    cases h2 : U₂ b with
                    | false =>
                        rw [List.filter_cons, f_ite_neg (by rw [h2]; exact Bool.false_ne_true)]; exact ihb
                    | true =>
                        rw [List.filter_cons, f_ite_pos h2, List.length_cons]; omega
                | true =>
                    have h2 := hsub b h1
                    rw [List.filter_cons, f_ite_pos h1, List.filter_cons, f_ite_pos h2,
                      List.length_cons, List.length_cons]
                    omega
          rw [List.filter_cons, f_ite_neg (by rw [hw1]; exact Bool.false_ne_true),
            List.filter_cons, f_ite_pos hw2, List.length_cons]
          omega
        · have hm' : w ∈ ls := (List.mem_cons.mp hm).resolve_left (Ne.symm haw)
          have hlt := ih hm'
          cases h1 : U₁ a with
          | false =>
              rw [List.filter_cons, f_ite_neg (by rw [h1]; exact Bool.false_ne_true)]
              cases h2 : U₂ a with
              | false =>
                  rw [List.filter_cons, f_ite_neg (by rw [h2]; exact Bool.false_ne_true)]; exact hlt
              | true =>
                  rw [List.filter_cons, f_ite_pos h2, List.length_cons]; omega
          | true =>
              have h2 := hsub a h1
              rw [List.filter_cons, f_ite_pos h1, List.filter_cons, f_ite_pos h2,
                List.length_cons, List.length_cons]
              omega
  exact aux (List.finRange V) (List.mem_finRange w)

/-- Every `attrIter` stage is contained in the active set `U`. -/
theorem attrIter_sub_U {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool) (Z : VSet V) :
    ∀ k : Nat, vsetSub (attrIter G U pl Z k) U
  | 0, _, hv => (Bool.and_eq_true _ _).mp hv |>.1
  | _ + 1, _, hv => (Bool.and_eq_true _ _).mp hv |>.1

/-- Attractor stages are monotone in the stage index `k`. -/
theorem attrIter_mono {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool) (Z : VSet V) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → vsetSub (attrIter G U pl Z k₁) (attrIter G U pl Z k₂) := by
  have step_sub : ∀ k, vsetSub (attrIter G U pl Z k) (attrIter G U pl Z (k + 1)) := by
    intro k v hv
    dsimp only [attrIter, attrStep]
    rw [attrIter_sub_U G U pl Z k v hv, Bool.true_and, hv, Bool.true_or]
  intro k₁ k₂ hle
  induction hle with
  | refl => exact fun _ h => h
  | step _ ih => exact fun v hv => step_sub _ v (ih v hv)

/-- Membership in `attrIter G U pl Z k` implies membership in `attractor G U pl Z` if `k ≤ V + 1`. -/
theorem mem_attractor_of_attrIter {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool)
    (Z : VSet V) {k : Nat} (hk : k ≤ V + 1) {v : Fin V} (hv : attrIter G U pl Z k v = true) :
    attractor G U pl Z v = true :=
  attrIter_mono G U pl Z hk v hv

/-- Symbolic upper bound for `attractor`: any `attrStep`-closed superset of `U ∩ Z` contains `attractor`. -/
theorem attractor_sub_of_closed {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool)
    (Z S : VSet V)
    (hbase : ∀ v : Fin V, U v = true → Z v = true → S v = true)
    (hstep : ∀ (A : VSet V), vsetSub A S → vsetSub (attrStep G U pl A) S) :
    vsetSub (attractor G U pl Z) S := by
  have hiter : ∀ k : Nat, vsetSub (attrIter G U pl Z k) S := by
    intro k
    induction k with
    | zero =>
        intro v hv
        dsimp only [attrIter] at hv
        obtain ⟨hU, hZ⟩ := (Bool.and_eq_true _ _).mp hv
        exact hbase v hU hZ
    | succ k ih =>
        exact hstep (attrIter G U pl Z k) ih
  exact hiter (V + 1)

/-- Concrete criterion for `S` to be closed under `attrStep` via explicit escape checks. -/
theorem attrStep_closed_of_escape {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool)
    (S : VSet V)
    (hpl : ∀ v : Fin V, U v = true → S v = false → G.owner v = pl →
      ∀ u : Fin V, U u = true → G.adj v u = true → S u = false)
    (hopp : ∀ v : Fin V, U v = true → S v = false → G.owner v = (!pl) →
      ∃ u : Fin V, U u = true ∧ G.adj v u = true ∧ S u = false) :
    ∀ (A : VSet V), vsetSub A S → vsetSub (attrStep G U pl A) S := by
  intro A hAS v hv
  cases hvS : S v with
  | true => rfl
  | false =>
      dsimp only [attrStep] at hv
      obtain ⟨hvU, hdisj⟩ := (Bool.and_eq_true _ _).mp hv
      rcases (Bool.or_eq_true _ _).mp hdisj with hvA | hbr
      · have := hAS v hvA; rw [hvS] at this; cases this
      · cases hown : G.owner v with
        | false =>
            cases hplB : pl with
            | false =>
                have hc : (G.owner v == pl) = true := by rw [hown, hplB]; rfl
                rw [f_ite_pos hc] at hbr
                obtain ⟨u, _, huCond⟩ := List.any_eq_true.mp hbr
                obtain ⟨⟨huU, huA⟩, hadj⟩ := (Bool.and_eq_true _ _).mp huCond |>.imp_left
                  (Bool.and_eq_true _ _).mp
                have := hpl v hvU hvS (hown.trans hplB.symm) u huU hadj
                rw [hAS u huA] at this; cases this
            | true =>
                have hc : ¬ ((G.owner v == pl) = true) := by rw [hown, hplB]; decide
                rw [f_ite_neg hc] at hbr
                obtain ⟨u, huU, hadj, huS⟩ := hopp v hvU hvS (by rw [hown, hplB]; rfl)
                have huAll := List.all_eq_true.mp hbr u (List.mem_finRange u)
                rw [huU, hadj] at huAll
                simp only [Bool.and_self, Bool.not_true, Bool.false_or] at huAll
                have := hAS u huAll; rw [huS] at this; cases this
        | true =>
            cases hplB : pl with
            | true =>
                have hc : (G.owner v == pl) = true := by rw [hown, hplB]; rfl
                rw [f_ite_pos hc] at hbr
                obtain ⟨u, _, huCond⟩ := List.any_eq_true.mp hbr
                obtain ⟨⟨huU, huA⟩, hadj⟩ := (Bool.and_eq_true _ _).mp huCond |>.imp_left
                  (Bool.and_eq_true _ _).mp
                have := hpl v hvU hvS (hown.trans hplB.symm) u huU hadj
                rw [hAS u huA] at this; cases this
            | false =>
                have hc : ¬ ((G.owner v == pl) = true) := by rw [hown, hplB]; decide
                rw [f_ite_neg hc] at hbr
                obtain ⟨u, huU, hadj, huS⟩ := hopp v hvU hvS (by rw [hown, hplB]; rfl)
                have huAll := List.all_eq_true.mp hbr u (List.mem_finRange u)
                rw [huU, hadj] at huAll
                simp only [Bool.and_self, Bool.not_true, Bool.false_or] at huAll
                have := hAS u huAll; rw [huS] at this; cases this

/-- Helper: every returned winning vertex in `zielonkaWithStats` lies in `U`. -/
theorem zielonkaWithStats_win_sub_U {V P : Nat} (G : ParityGame V P) :
    ∀ (n : Nat) (U : VSet V),
      vsetSub (zielonkaWithStats G n U).1.winEven U ∧
      vsetSub (zielonkaWithStats G n U).1.winOdd U
  | 0, _ => ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
  | n + 1, U => by
      dsimp only [zielonkaWithStats]
      cases hfU : (List.finRange V).find? U with
      | none => exact ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
      | some _ =>
          dsimp only []
          let p := maxPrioInVSet G U
          let pl : Bool := p % 2 == 1
          let Z : VSet V := fun v => U v && decide ((G.prio v).val = p)
          let A₁ := attractor G U pl Z
          let U₁ := vsetDiff U A₁
          have ih1 := zielonkaWithStats_win_sub_U G n U₁
          have hsub1 : ∀ pl', vsetSub ((zielonkaWithStats G n U₁).1.winFor pl') U₁ := by
            intro pl'; cases pl' with
            | false => exact ih1.1
            | true => exact ih1.2
          have hU1_sub_U : vsetSub U₁ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
          cases hfOpp : (List.finRange V).find? ((zielonkaWithStats G n U₁).1.winFor (!pl)) with
          | none =>
              dsimp only [ArenaPartition.ofPlayer]
              by_cases hpl : pl = true
              · rw [f_ite_pos hpl]
                exact ⟨fun _ h => Bool.noConfusion h, fun _ h => h⟩
              · rw [f_ite_neg hpl]
                exact ⟨fun _ h => h, fun _ h => Bool.noConfusion h⟩
          | some _ =>
              dsimp only []
              let B := attractor G U (!pl) ((zielonkaWithStats G n U₁).1.winFor (!pl))
              let U₂ := vsetDiff U B
              have ih2s := zielonkaWithStats_win_sub_U G n U₂
              have hsub2 : ∀ pl', vsetSub ((zielonkaWithStats G n U₂).1.winFor pl') U₂ := by
                intro pl'; cases pl' with
                | false => exact ih2s.1
                | true => exact ih2s.2
              have hU2_sub_U : vsetSub U₂ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
              have hB_sub_U : vsetSub B U := attrIter_sub_U G U (!pl) _ (V + 1)
              have hPl_sub : vsetSub ((zielonkaWithStats G n U₂).1.winFor pl) U := fun v hv =>
                hU2_sub_U v (hsub2 pl v hv)
              have hOpp_sub :
                  vsetSub (vsetUnion ((zielonkaWithStats G n U₂).1.winFor (!pl)) B) U := by
                intro v hv
                rcases (Bool.or_eq_true _ _).mp hv with h1 | h2
                · exact hU2_sub_U v (hsub2 (!pl) v h1)
                · exact hB_sub_U v h2
              dsimp only [ArenaPartition.ofPlayer]
              by_cases hpl : pl = true
              · rw [f_ite_pos hpl]; exact ⟨hOpp_sub, hPl_sub⟩
              · rw [f_ite_neg hpl]; exact ⟨hPl_sub, hOpp_sub⟩

/-- Empty-subarena evaluation lemma for `zielonkaWithStats`. -/
theorem zielonkaWithStats_empty {V P : Nat} (G : ParityGame V P) (b : Nat) :
    (zielonkaWithStats G b (fun _ => false)).1.winEven = (fun _ => false) ∧
    (zielonkaWithStats G b (fun _ => false)).1.winOdd = (fun _ => false) ∧
    (zielonkaWithStats G b (fun _ => false)).2 = ⟨1, 0, 1⟩ := by
  cases b with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ _ =>
      dsimp only [zielonkaWithStats]
      have hf : (List.finRange V).find? (fun _ : Fin V => false) = none :=
        List.find?_eq_none.mpr (fun _ _ => Bool.false_ne_true)
      rw [hf]; exact ⟨rfl, rfl, rfl⟩

/-- Budget invariance for `zielonkaWithStats`: any two budgets `≥ vsetCard U` give identical
winning regions and identical call-tree statistics. -/
theorem zielonkaWithStats_budget_indep {V P : Nat} (G : ParityGame V P) :
    ∀ (k b₁ b₂ : Nat) (U : VSet V),
      vsetCard U ≤ k → k ≤ b₁ → k ≤ b₂ →
      (zielonkaWithStats G b₁ U).1.winEven = (zielonkaWithStats G b₂ U).1.winEven ∧
      (zielonkaWithStats G b₁ U).1.winOdd = (zielonkaWithStats G b₂ U).1.winOdd ∧
      (zielonkaWithStats G b₁ U).2 = (zielonkaWithStats G b₂ U).2
  | 0, b₁, b₂, U, hk, _, _ => by
      have hU0 : ∀ v : Fin V, U v = false := by
        intro v
        cases hv : U v with
        | false => rfl
        | true =>
            have hc0 : vsetCard (fun _ : Fin V => false) = 0 := by
              dsimp only [vsetCard]
              rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true), List.length_nil]
            have hlt := vsetCard_lt_of_sub_witness (U₁ := fun _ : Fin V => false)
              (fun _ h => Bool.noConfusion h) rfl hv
            omega
      have hfNone : (List.finRange V).find? U = none :=
        List.find?_eq_none.mpr (fun v _ => by rw [hU0 v]; exact Bool.false_ne_true)
      cases b₁ with
      | zero =>
          cases b₂ with
          | zero => exact ⟨rfl, rfl, rfl⟩
          | succ _ => dsimp only [zielonkaWithStats]; rw [hfNone]; exact ⟨rfl, rfl, rfl⟩
      | succ _ =>
          cases b₂ with
          | zero => dsimp only [zielonkaWithStats]; rw [hfNone]; exact ⟨rfl, rfl, rfl⟩
          | succ _ => dsimp only [zielonkaWithStats]; rw [hfNone]; exact ⟨rfl, rfl, rfl⟩
  | k + 1, b₁, b₂, U, hk, hb1, hb2 => by
      obtain ⟨b₁', rfl⟩ : ∃ b₁', b₁ = b₁' + 1 := ⟨b₁ - 1, by omega⟩
      obtain ⟨b₂', rfl⟩ : ∃ b₂', b₂ = b₂' + 1 := ⟨b₂ - 1, by omega⟩
      cases hfU : (List.finRange V).find? U with
      | none =>
          have h1 := zielonkaWithStats_find_none G b₁' U hfU
          have h2 := zielonkaWithStats_find_none G b₂' U hfU
          rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
          exact ⟨rfl, rfl, rfl⟩
      | some v₀ =>
          have hv₀ : U v₀ = true := find?_fin_some hfU
          let p := maxPrioInVSet G U
          let pl : Bool := p % 2 == 1
          let Z : VSet V := fun v => U v && decide ((G.prio v).val = p)
          let A₁ := attractor G U pl Z
          let U₁ := vsetDiff U A₁
          obtain ⟨z₀, hz₀U, hz₀Eq⟩ := maxPrioInVSet_attained G hv₀
          have hz₀Z : Z z₀ = true := by dsimp only [Z]; rw [hz₀U, decide_eq_true hz₀Eq]; rfl
          have hz₀A : A₁ z₀ = true :=
            mem_attractor_of_attrIter G U pl Z (Nat.zero_le _) (by
              dsimp only [attrIter]; rw [hz₀U, hz₀Z]; rfl)
          have hsubU1 : vsetSub U₁ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
          have hz₀U1 : U₁ z₀ = false := by dsimp only [U₁, vsetDiff]; rw [hz₀A]; simp
          have hcardU1 : vsetCard U₁ ≤ k := by
            have := vsetCard_lt_of_sub_witness hsubU1 hz₀U1 hz₀U
            omega
          obtain ⟨ih1e, ih1o, ih1s⟩ :=
            zielonkaWithStats_budget_indep G k b₁' b₂' U₁ hcardU1 (by omega) (by omega)
          have hWopp1 :
              (zielonkaWithStats G b₁' U₁).1.winFor (!pl) =
                (zielonkaWithStats G b₂' U₁).1.winFor (!pl) :=
            winFor_eq_of_even_odd ih1e ih1o (!pl)
          cases hfOpp1 :
              (List.finRange V).find? ((zielonkaWithStats G b₁' U₁).1.winFor (!pl)) with
          | none =>
              have hfOpp2 :
                  (List.finRange V).find? ((zielonkaWithStats G b₂' U₁).1.winFor (!pl)) = none := by
                rw [← hWopp1]; exact hfOpp1
              have h1 := zielonkaWithStats_step_none G b₁' U hfU hfOpp1
              have h2 := zielonkaWithStats_step_none G b₂' U hfU hfOpp2
              obtain ⟨he, ho⟩ := eq_winEven_winOdd_of_winFor pl
                (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
              refine ⟨he, ho, ?_⟩
              rw [h1.2.2, h2.2.2]; exact congrArg ZielonkaStats.node1 ih1s
          | some w₀ =>
              have hfOpp2 :
                  (List.finRange V).find? ((zielonkaWithStats G b₂' U₁).1.winFor (!pl)) = some w₀ := by
                rw [← hWopp1]; exact hfOpp1
              have hw₀W1 : (zielonkaWithStats G b₁' U₁).1.winFor (!pl) w₀ = true :=
                find?_fin_some hfOpp1
              have hW1_sub_U1 : vsetSub ((zielonkaWithStats G b₁' U₁).1.winFor (!pl)) U₁ := by
                have hs := zielonkaWithStats_win_sub_U G b₁' U₁
                cases !pl with | false => exact hs.1 | true => exact hs.2
              have hw₀U1 := hW1_sub_U1 w₀ hw₀W1
              have hw₀U := hsubU1 w₀ hw₀U1
              let W₁ := (zielonkaWithStats G b₁' U₁).1.winFor (!pl)
              let B := attractor G U (!pl) W₁
              let U₂ := vsetDiff U B
              have hw₀B : B w₀ = true :=
                mem_attractor_of_attrIter G U (!pl) W₁ (Nat.zero_le _) (by
                  dsimp only [attrIter]; rw [hw₀U, Bool.true_and]; exact hw₀W1)
              have hsubU2 : vsetSub U₂ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
              have hw₀U2 : U₂ w₀ = false := by dsimp only [U₂, vsetDiff]; rw [hw₀B]; simp
              have hcardU2 : vsetCard U₂ ≤ k := by
                have := vsetCard_lt_of_sub_witness hsubU2 hw₀U2 hw₀U
                omega
              obtain ⟨ih2e, ih2o, ih2s⟩ :=
                zielonkaWithStats_budget_indep G k b₁' b₂' U₂ hcardU2 (by omega) (by omega)
              have hWpl2 :
                  (zielonkaWithStats G b₁' U₂).1.winFor pl =
                    (zielonkaWithStats G b₂' U₂).1.winFor pl :=
                winFor_eq_of_even_odd ih2e ih2o pl
              have hWopp2 :
                  (zielonkaWithStats G b₁' U₂).1.winFor (!pl) =
                    (zielonkaWithStats G b₂' U₂).1.winFor (!pl) :=
                winFor_eq_of_even_odd ih2e ih2o (!pl)
              have h1 := zielonkaWithStats_step_some G b₁' U hfU hfOpp1
              have h2 := zielonkaWithStats_step_some G b₂' U hfU hfOpp2
              have hBeq : attractor G U (!pl) ((zielonkaWithStats G b₂' U₁).1.winFor (!pl)) = B := by
                dsimp only [B, W₁]; rw [hWopp1]
              have hplEq : (zielonkaWithStats G (b₁' + 1) U).1.winFor pl =
                  (zielonkaWithStats G (b₂' + 1) U).1.winFor pl := by
                rw [h1.1, h2.1, show attractor G U (!pl) ((zielonkaWithStats G b₂' U₁).1.winFor (!pl)) = B
                  from hBeq]
                exact hWpl2
              have hoppEq : (zielonkaWithStats G (b₁' + 1) U).1.winFor (!pl) =
                  (zielonkaWithStats G (b₂' + 1) U).1.winFor (!pl) := by
                rw [h1.2.1, h2.2.1, hBeq]
                exact congrArg (vsetUnion · B) hWopp2
              obtain ⟨he, ho⟩ := eq_winEven_winOdd_of_winFor pl hplEq hoppEq
              refine ⟨he, ho, ?_⟩
              rw [h1.2.2, h2.2.2, hBeq, ih1s, ih2s]

/-- Stabilized `attrIter` above `M ≥ vsetCard U`. -/
theorem attrIter_stabilizes_of_card_le {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool)
    (Z : VSet V) {M : Nat} (hM : vsetCard U ≤ M) :
    ∀ k : Nat, M ≤ k → attrIter G U pl Z k = attrIter G U pl Z M := by
  have hstep_fix : ∃ k₀ ≤ M, attrIter G U pl Z (k₀ + 1) = attrIter G U pl Z k₀ := by
    suffices ∀ m : Nat, m ≤ M + 1 →
        (∃ k < m, attrIter G U pl Z (k + 1) = attrIter G U pl Z k) ∨
        m ≤ vsetCard (attrIter G U pl Z m) by
      rcases this (M + 1) (Nat.le_refl _) with ⟨k, hk, hfix⟩ | hge
      · exact ⟨k, Nat.le_of_lt_succ hk, hfix⟩
      · have hleU := vsetCard_le_of_sub (attrIter_sub_U G U pl Z (M + 1))
        omega
    intro m hm
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ihm =>
        rcases ihm (Nat.le_of_succ_le hm) with ⟨k, hk, hfix⟩ | hge
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hfix⟩
        · have hsub := attrIter_mono G U pl Z (by omega : m ≤ m + 1)
          by_cases heq : attrIter G U pl Z (m + 1) = attrIter G U pl Z m
          · exact Or.inl ⟨m, Nat.lt_succ_self m, heq⟩
          · have hex : ∃ w : Fin V, attrIter G U pl Z m w = false ∧
                attrIter G U pl Z (m + 1) w = true := by
              apply Classical.byContradiction
              intro hnone
              apply heq
              funext w
              cases hw1 : attrIter G U pl Z m w with
              | true => exact hsub w hw1
              | false =>
                  cases hw2 : attrIter G U pl Z (m + 1) w with
                  | false => rfl
                  | true => exact False.elim (hnone ⟨w, hw1, hw2⟩)
            obtain ⟨w, hw1, hw2⟩ := hex
            have hlt := vsetCard_lt_of_sub_witness hsub hw1 hw2
            exact Or.inr (by omega)
  obtain ⟨k₀, hk₀, hfix⟩ := hstep_fix
  have hconst : ∀ d : Nat, attrIter G U pl Z (k₀ + d) = attrIter G U pl Z k₀ := by
    intro d
    induction d with
    | zero => rfl
    | succ d ihd => rw [← Nat.add_assoc, attrIter, ihd]; exact hfix
  intro k hk
  have h1 : k = k₀ + (k - k₀) := by omega
  have h2 : M = k₀ + (M - k₀) := by omega
  rw [h1, hconst (k - k₀), h2, hconst (M - k₀)]

/-! ## Section 2: Friedmann (2011) `5n`-Vertex, `(3n + 2)`-Priority Game Family -/

/-- Level player `p_i` (`true` = Odd when `i + 1` is odd, `false` = Even when `i + 1` is even). -/
def f11LevelPlayer (i : Nat) : Bool :=
  (3 * (i + 1) + 2) % 2 == 1

/-- Opponent level player `q_i = !p_i` at level `i`. -/
def f11LevelOpp (i : Nat) : Bool :=
  !f11LevelPlayer i

/-- Adjacent level players always alternate: `f11LevelPlayer (i + 1) = f11LevelOpp i`. -/
theorem f11LevelPlayer_succ (i : Nat) :
    f11LevelPlayer (i + 1) = f11LevelOpp i := by
  dsimp only [f11LevelPlayer, f11LevelOpp]
  rw [show 3 * (i + 1 + 1) + 2 = (3 * (i + 1) + 2) + 3 by omega, parity_add_three]

/-- Complementarity: `f11LevelOpp (i + 1) = f11LevelPlayer i`. -/
theorem f11LevelOpp_succ (i : Nat) :
    f11LevelOpp (i + 1) = f11LevelPlayer i := by
  dsimp only [f11LevelOpp]
  rw [f11LevelPlayer_succ]
  dsimp only [f11LevelOpp]
  exact Bool.not_not _

/-- Vertex ownership for `friedmann11Game n` on `5 * n` vertices (`0=a, 1=b, 2=c, 3=d, 4=e`). -/
def f11Owner (n : Nat) (v : Fin (5 * n)) : Bool :=
  let i := v.val / 5
  let off := v.val % 5
  if off == 0 || off == 2 then f11LevelOpp i else f11LevelPlayer i

/-- Raw priority (`Nat`) for `friedmann11Game n` on vertex `v : Fin (5 * n)`. -/
def f11PrioVal {n : Nat} (v : Fin (5 * n)) : Nat :=
  let k := v.val / 5 + 1
  let off := v.val % 5
  if off == 2 then 3 * k + 1
  else if off == 3 then 3 * k + 2
  else 3 * k

/-- Every priority in `f11PrioVal` satisfies `≤ 3 * n + 2`. -/
theorem f11PrioVal_le {n : Nat} (v : Fin (5 * n)) : f11PrioVal v ≤ 3 * n + 2 := by
  dsimp only [f11PrioVal]
  have hdiv : v.val / 5 < n := by have hv := v.isLt; omega
  split
  · omega
  · split <;> omega

/-- Bounded priority function `Fin (3 * n + 3)` for `friedmann11Game n`. -/
def f11Prio (n : Nat) (v : Fin (5 * n)) : Fin (3 * n + 3) :=
  ⟨f11PrioVal v, Nat.lt_succ_of_le (f11PrioVal_le v)⟩

/-- Directed adjacency relation of Friedmann's (2011) `5n`-vertex parity game `G_n`. -/
def f11Adj (n : Nat) (u v : Fin (5 * n)) : Bool :=
  let lu := u.val / 5
  let ou := u.val % 5
  let lv := v.val / 5
  let ov := v.val % 5
  if lu == lv then
    (ou == 0 && (ov == 1 || ov == 3)) ||
    (ou == 1 && (ov == 2)) ||
    (ou == 2 && (ov == 1)) ||
    (ou == 3 && (ov == 1 || ov == 2)) ||
    (ou == 4 && (ov == 1 || ov == 3))
  else if lv == lu + 1 then
    ou == 1 && (ov == 3 || ov == 4)
  else if lu == lv + 1 then
    ou == 2 && ov == 3
  else
    false

/-- Construct vertex `5 * i + off` inside `Fin (5 * n)` when `i < n` and `off < 5`. -/
def f11V (n i off : Nat) (hi : i < n) (ho : off < 5) : Fin (5 * n) :=
  ⟨5 * i + off, by omega⟩

/-- Level index of `f11V n i off hi ho`. -/
theorem f11V_div {n i off : Nat} (hi : i < n) (ho : off < 5) :
    (f11V n i off hi ho).val / 5 = i := by
  dsimp only [f11V]; omega

/-- Offset index of `f11V n i off hi ho`. -/
theorem f11V_mod {n i off : Nat} (hi : i < n) (ho : off < 5) :
    (f11V n i off hi ho).val % 5 = off := by
  dsimp only [f11V]; omega

/-- Every vertex in `friedmann11Game n` has at least one outgoing edge inside its own level. -/
theorem f11Adj_has_succ (n : Nat) (u : Fin (5 * n)) :
    ∃ v : Fin (5 * n), f11Adj n u v = true := by
  have hu := u.isLt
  have hdiv : u.val / 5 < n := by omega
  by_cases h1 : u.val % 5 = 1
  · refine ⟨f11V n (u.val / 5) 2 hdiv (by omega), ?_⟩
    dsimp only [f11Adj]
    rw [f11V_div hdiv (by omega), f11V_mod hdiv (by omega)]
    simp [h1]
  · refine ⟨f11V n (u.val / 5) 1 hdiv (by omega), ?_⟩
    dsimp only [f11Adj]
    rw [f11V_div hdiv (by omega), f11V_mod hdiv (by omega)]
    have hmod : u.val % 5 < 5 := Nat.mod_lt _ (by omega)
    rcases (by omega : u.val % 5 = 0 ∨ u.val % 5 = 2 ∨ u.val % 5 = 3 ∨ u.val % 5 = 4) with
      h | h | h | h <;> simp [h]

/-- Friedmann's (2011, `doi:10.1051/ita/2011124`) `n`-level parity game `G_n` with `5 * n`
vertices and priorities in `{0 .. 3 * n + 2}`. -/
def friedmann11Game (n : Nat) : ParityGame (5 * n) (3 * n + 2) where
  owner := f11Owner n
  prio := f11Prio n
  adj := f11Adj n
  has_succ := f11Adj_has_succ n

/-- Full vertex count of `friedmann11Game n` is `5 * n`. -/
theorem friedmann11Game_vertexCount (n : Nat) :
    vsetCard (fun _ : Fin (5 * n) => true) = 5 * n := by
  dsimp only [vsetCard]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]

/-- Maximum priority of `friedmann11Game n` is `3 * n + 2` for every `n ≥ 1`. -/
theorem friedmann11Game_maxPrio {n : Nat} (hn : 1 ≤ n) :
    maxPrioInVSet (friedmann11Game n) (fun _ => true) = 3 * n + 2 := by
  refine maxPrioInVSet_eq_of (z := f11V n (n - 1) 3 (by omega) (by omega)) rfl ?_ ?_
  · dsimp only [friedmann11Game, f11Prio, f11PrioVal]
    rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
    simp; omega
  · intro v _; exact f11PrioVal_le v

/-- Total directed edge count of `friedmann11Game n`. -/
def f11EdgeCount (n : Nat) : Nat :=
  ((List.finRange (5 * n)).map fun u =>
    ((List.finRange (5 * n)).filter fun v => f11Adj n u v).length).foldl (· + ·) 0

/-- Helper relating `List.foldl (· + ·) acc` to `acc + List.foldl (· + ·) 0`. -/
theorem foldl_add_init (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons a ls ih =>
      dsimp only [List.foldl_cons]
      rw [ih (acc + a), ih (0 + a)]
      omega

/-- Exact out-degree formula per vertex in `friedmann11Game n`. -/
theorem f11_vertex_outdeg (n : Nat) (u : Fin (5 * n)) :
    ((List.finRange (5 * n)).filter fun v => f11Adj n u v).length =
      let lu := u.val / 5
      let ou := u.val % 5
      if ou == 0 then 2
      else if ou == 1 then (if lu + 1 < n then 3 else 1)
      else if ou == 2 then (if 0 < lu then 2 else 1)
      else 2 := by
  have hu : u.val < 5 * n := u.isLt
  have hlu : u.val / 5 < n := by omega
  let lu := u.val / 5
  let ou := u.val % 5
  have hsum_levels : ∀ (m : Nat) (hm : m ≤ n),
      ((List.finRange (5 * n)).filter (fun v => decide (v.val < 5 * m) && f11Adj n u v)).length =
        (if lu < m then (if ou == 0 then 2 else if ou == 1 then 1 else if ou == 2 then 1
          else 2) else 0) +
        (if lu + 1 < m then (if ou == 1 then 2 else 0) else 0) +
        (if 0 < lu ∧ lu - 1 < m then (if ou == 2 then 1 else 0) else 0) := by
    intro m hm
    induction m with
    | zero =>
        have hnil : (List.finRange (5 * n)).filter
            (fun v => decide (v.val < 5 * 0) && f11Adj n u v) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro v _; simp
        rw [hnil, List.length_nil]; simp [Nat.not_lt_zero]
    | succ m ih =>
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        have ih' := ih hm'
        let pOld : Fin (5 * n) → Bool := fun v => decide (v.val < 5 * m) && f11Adj n u v
        have hstep : ∀ (j : Nat), j ≤ 5 →
            ((List.finRange (5 * n)).filter
              (fun v => decide (v.val < 5 * m + j) && f11Adj n u v)).length =
              ((List.finRange (5 * n)).filter pOld).length +
              ((List.range j).filter (fun o =>
                if ho : o < 5 then f11Adj n u (f11V n m o (by omega) ho) else false)).length := by
          intro j hj
          clear ih ih' hm'
          induction j with
          | zero => simp [pOld]
          | succ j ihj =>
              have hj' : j ≤ 5 := Nat.le_of_succ_le hj
              have ihj' := ihj hj'
              let w : Fin (5 * n) := f11V n m j (by omega) (by omega)
              have hwVal : w.val = 5 * m + j := rfl
              have hsplit : ∀ l : List (Fin (5 * n)), l.Nodup → w ∈ l →
                  (l.filter (fun v => decide (v.val < 5 * m + (j + 1)) && f11Adj n u v)).length =
                    (l.filter (fun v => decide (v.val < 5 * m + j) && f11Adj n u v)).length +
                    (if f11Adj n u w then 1 else 0) := by
                intro l hnd hwm
                induction l with
                | nil => cases hwm
                | cons a ls ihl =>
                    obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
                    by_cases haw : a = w
                    · subst haw
                      have heq : ls.filter
                          (fun v => decide (v.val < 5 * m + (j + 1)) && f11Adj n u v) =
                          ls.filter
                          (fun v => decide (v.val < 5 * m + j) && f11Adj n u v) := by
                        apply List.filter_congr; intro x hx
                        have hxne : x ≠ w := fun he => ha (he ▸ hx)
                        have hxv : x.val ≠ 5 * m + j := fun he => hxne (Fin.ext (by omega))
                        by_cases hxlt : x.val < 5 * m + j
                        · have hd1 : decide (x.val < 5 * m + j) = true := decide_eq_true hxlt
                          have hd2 : decide (x.val < 5 * m + (j + 1)) = true :=
                            decide_eq_true (by omega)
                          rw [hd1, hd2]
                        · have hd1 : decide (x.val < 5 * m + j) = false := decide_eq_false hxlt
                          have hd2 : decide (x.val < 5 * m + (j + 1)) = false :=
                            decide_eq_false (by omega)
                          rw [hd1, hd2]
                      have ht1 : (decide (w.val < 5 * m + (j + 1)) && f11Adj n u w) =
                          f11Adj n u w := by
                        rw [decide_eq_true (by rw [hwVal]; omega), Bool.true_and]
                      have hf0 : (decide (w.val < 5 * m + j) && f11Adj n u w) = false := by
                        rw [decide_eq_false (by rw [hwVal]; omega), Bool.false_and]
                      rw [List.filter_cons, List.filter_cons, ht1, hf0,
                        f_ite_neg Bool.false_ne_true, heq]
                      cases hfw : f11Adj n u w
                      · rw [f_ite_neg Bool.false_ne_true]; simp
                      · rw [f_ite_pos rfl, List.length_cons]; simp
                    · have hm'' : w ∈ ls := (List.mem_cons.mp hwm).resolve_left (Ne.symm haw)
                      have ihs := ihl hls hm''
                      have hne : a.val ≠ 5 * m + j := fun he => haw (Fin.ext (by omega))
                      have hdeceq : decide (a.val < 5 * m + (j + 1)) =
                          decide (a.val < 5 * m + j) := by
                        by_cases halt : a.val < 5 * m + j
                        · rw [decide_eq_true halt, decide_eq_true (by omega)]
                        · rw [decide_eq_false halt, decide_eq_false (by omega)]
                      cases hfa : (decide (a.val < 5 * m + j) && f11Adj n u a) with
                      | false =>
                          have hfa' :
                              (decide (a.val < 5 * m + (j + 1)) && f11Adj n u a) = false := by
                            rwa [hdeceq]
                          rw [List.filter_cons, List.filter_cons, hfa, hfa',
                            f_ite_neg Bool.false_ne_true, f_ite_neg Bool.false_ne_true]
                          exact ihs
                      | true =>
                          have hfa' :
                              (decide (a.val < 5 * m + (j + 1)) && f11Adj n u a) = true := by
                            rwa [hdeceq]
                          rw [List.filter_cons, List.filter_cons, hfa, hfa',
                            f_ite_pos rfl, f_ite_pos rfl, List.length_cons, List.length_cons]
                          omega
              have hfin := hsplit (List.finRange (5 * n)) (List.nodup_finRange (5 * n))
                (List.mem_finRange w)
              rw [hfin, ihj']
              have hrf : ((List.range (j + 1)).filter (fun o =>
                  if ho : o < 5 then f11Adj n u (f11V n m o (by omega) ho) else false)).length =
                  ((List.range j).filter (fun o =>
                  if ho : o < 5 then f11Adj n u (f11V n m o (by omega) ho) else false)).length +
                  (if f11Adj n u w then 1 else 0) := by
                rw [List.range_succ, List.filter_append, List.length_append]
                apply congrArg (_ + ·)
                have hif : (if ho : j < 5 then f11Adj n u (f11V n m j (by omega) ho) else false) =
                    f11Adj n u w := by
                  split
                  · rfl
                  · omega
                rw [List.filter_cons, List.filter_nil, hif]
                cases f11Adj n u w <;> simp
              omega
        have hs5 := hstep 5 (Nat.le_refl 5)
        rw [(by omega : 5 * m + 5 = 5 * (m + 1))] at hs5
        rw [hs5, ih']
        have hsum5 : ((List.range 5).filter (fun o =>
            if ho : o < 5 then f11Adj n u (f11V n m o (by omega) ho) else false)).length =
            (if lu = m then (if ou == 0 then 2 else if ou == 1 then 1 else if ou == 2 then 1
              else 2) else 0) +
            (if m = lu + 1 then (if ou == 1 then 2 else 0) else 0) +
            (if lu = m + 1 then (if ou == 2 then 1 else 0) else 0) := by
          have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
          rw [hr5]
          have hadj_simp : ∀ o (ho : o < 5),
              (if ho' : o < 5 then f11Adj n u (f11V n m o (by omega) ho') else false) =
                (if lu == m then
                  (ou == 0 && (o == 1 || o == 3)) ||
                  (ou == 1 && (o == 2)) ||
                  (ou == 2 && (o == 1)) ||
                  (ou == 3 && (o == 1 || o == 2)) ||
                  (ou == 4 && (o == 1 || o == 3))
                else if m == lu + 1 then
                  ou == 1 && (o == 3 || o == 4)
                else if lu == m + 1 then
                  ou == 2 && o == 3
                else false) := by
            intro o ho
            split
            · dsimp only [f11Adj]
              rw [f11V_div (by omega) ho, f11V_mod (by omega) ho]
            · contradiction
          rw [List.filter_cons, hadj_simp 0 (by omega),
            List.filter_cons, hadj_simp 1 (by omega),
            List.filter_cons, hadj_simp 2 (by omega),
            List.filter_cons, hadj_simp 3 (by omega),
            List.filter_cons, hadj_simp 4 (by omega), List.filter_nil]
          have hom : u.val % 5 = 0 ∨ u.val % 5 = 1 ∨ u.val % 5 = 2 ∨ u.val % 5 = 3 ∨
              u.val % 5 = 4 := by omega
          by_cases hlm : lu = m
          · have hbeq0 : (lu == m) = true := beq_iff_eq.mpr hlm
            have hbeq1 : (m == lu + 1) = false := beq_false_of_ne (by omega)
            have hbeq2 : (lu == m + 1) = false := beq_false_of_ne (by omega)
            rw [f_ite_pos hlm, f_ite_neg (by omega : ¬ m = lu + 1),
              f_ite_neg (by omega : ¬ lu = m + 1)]
            dsimp only [ou]
            rcases hom with h | h | h | h | h <;> simp [h, hbeq0]
          · by_cases hml : m = lu + 1
            · have hbeq0 : (lu == m) = false := beq_false_of_ne hlm
              have hbeq1 : (m == lu + 1) = true := beq_iff_eq.mpr hml
              have hbeq2 : (lu == m + 1) = false := beq_false_of_ne (by omega)
              rw [f_ite_neg hlm, f_ite_pos hml, f_ite_neg (by omega : ¬ lu = m + 1)]
              dsimp only [ou]
              rcases hom with h | h | h | h | h <;> simp [h, hbeq0, hbeq1]
            · by_cases hlm1 : lu = m + 1
              · have hbeq0 : (lu == m) = false := beq_false_of_ne hlm
                have hbeq1 : (m == lu + 1) = false := beq_false_of_ne hml
                have hbeq2 : (lu == m + 1) = true := beq_iff_eq.mpr hlm1
                rw [f_ite_neg hlm, f_ite_neg hml, f_ite_pos hlm1]
                rcases hom with h | h | h | h | h <;>
                  (dsimp only [ou]; simp [h, hbeq0, hbeq1, hbeq2])
              · have hbeq0 : (lu == m) = false := beq_false_of_ne hlm
                have hbeq1 : (m == lu + 1) = false := beq_false_of_ne hml
                have hbeq2 : (lu == m + 1) = false := beq_false_of_ne hlm1
                simp [hlm, hml, hlm1, hbeq0, hbeq1, hbeq2]
        rw [hsum5]
        dsimp only [ou]
        have h0_eq :
            (if (0 < lu ∧ lu - 1 < m) then (if (u.val % 5 == 2) = true then 1 else 0) else 0) +
              (if lu = m + 1 then (if (u.val % 5 == 2) = true then 1 else 0) else 0) =
            if (0 < lu ∧ lu - 1 < m + 1) then
              (if (u.val % 5 == 2) = true then 1 else 0) else 0 := by
          by_cases h0 : 0 < lu ∧ lu - 1 < m
          · have ha : 0 < lu ∧ lu - 1 < m + 1 := ⟨h0.1, by omega⟩
            have hb : ¬ lu = m + 1 := by omega
            rw [f_ite_pos h0, f_ite_neg hb, f_ite_pos ha]; omega
          · by_cases h1 : lu = m + 1
            · have ha : 0 < lu ∧ lu - 1 < m + 1 := ⟨by omega, by omega⟩
              rw [f_ite_neg h0, f_ite_pos h1, f_ite_pos ha]; omega
            · have ha : ¬ (0 < lu ∧ lu - 1 < m + 1) := fun hp => h0 ⟨hp.1, by omega⟩
              rw [f_ite_neg h0, f_ite_neg h1, f_ite_neg ha]
        have hStep034 : ∀ c : Nat,
            (if lu < m then c else 0) + (if lu = m then c else 0) =
              if lu < m + 1 then c else 0 := by
          intro c
          by_cases hlt : lu < m
          · rw [f_ite_pos hlt, f_ite_neg (by omega : ¬ lu = m), f_ite_pos (by omega : lu < m + 1)]
            exact Nat.add_zero c
          · by_cases heq : lu = m
            · rw [f_ite_neg hlt, f_ite_pos heq, f_ite_pos (by omega : lu < m + 1)]; omega
            · rw [f_ite_neg hlt, f_ite_neg heq, f_ite_neg (by omega : ¬ lu < m + 1)]
        rcases (by omega : u.val % 5 = 0 ∨ u.val % 5 = 1 ∨ u.val % 5 = 2 ∨ u.val % 5 = 3 ∨
            u.val % 5 = 4) with hou | hou | hou | hou | hou
        · simp [hou, ← hStep034 2]
        · have h1_eq := hStep034 1
          have h2_eq : (if lu + 1 < m then 2 else 0) + (if m = lu + 1 then 2 else 0) =
              if lu < m then 2 else 0 := by
            by_cases hlt : lu + 1 < m
            · rw [f_ite_pos hlt, f_ite_neg (by omega : ¬ m = lu + 1),
                f_ite_pos (by omega : lu < m)]
            · by_cases heq : m = lu + 1
              · rw [f_ite_neg hlt, f_ite_pos heq, f_ite_pos (by omega : lu < m)]
              · rw [f_ite_neg hlt, f_ite_neg heq, f_ite_neg (by omega : ¬ lu < m)]
          simp only [hou]; simp
          rw [← h1_eq, ← h2_eq]; omega
        · have hmod2 : (u.val % 5 == 2) = true := by simp [hou]
          have h2_in : (if (0 < lu ∧ lu - 1 < m) then 1 else 0) +
              (if lu = m + 1 then 1 else 0) =
              if (0 < lu ∧ lu - 1 < m + 1) then 1 else 0 := by
            simpa [hmod2] using h0_eq
          have h1_in := hStep034 1
          simp only [hou]; simp
          rw [← h1_in, ← h2_in]; omega
        · simp [hou, ← hStep034 2]
        · simp [hou, ← hStep034 2]
  have hall := hsum_levels n (Nat.le_refl n)
  have hcongr : (List.finRange (5 * n)).filter (fun v => decide (v.val < 5 * n) && f11Adj n u v) =
      (List.finRange (5 * n)).filter (fun v => f11Adj n u v) := by
    apply List.filter_congr; intro v _; rw [decide_eq_true v.isLt, Bool.true_and]
  rw [hcongr] at hall
  rw [hall]
  dsimp only [lu, ou]
  rw [f_ite_pos hlu]
  have h0eq : (if (0 < u.val / 5 ∧ u.val / 5 - 1 < n) then
      (if (u.val % 5 == 2) = true then 1 else 0) else 0) =
      (if 0 < u.val / 5 then (if (u.val % 5 == 2) = true then 1 else 0) else 0) := by
    by_cases h0 : 0 < u.val / 5
    · rw [f_ite_pos ⟨h0, by omega⟩, f_ite_pos h0]
    · rw [f_ite_neg (fun hp => h0 hp.1), f_ite_neg h0]
  rw [h0eq]
  rcases (by omega : u.val % 5 = 0 ∨ u.val % 5 = 1 ∨ u.val % 5 = 2 ∨ u.val % 5 = 3 ∨
      u.val % 5 = 4) with hou | hou | hou | hou | hou
  · simp [hou]
  · simp [hou]; by_cases h1 : u.val / 5 + 1 < n <;> simp [h1]
  · simp only [hou]; simp
    by_cases h5 : 5 ≤ u.val
    · simp [h5]
    · simp [h5]
  · simp [hou]
  · simp [hou]

/-- Exact directed edge count of `friedmann11Game n` for `n ≥ 1`: `|E(G_n)| = 11 * n - 3`. -/
theorem friedmann11Game_edgeCount {n : Nat} (hn : 1 ≤ n) :
    f11EdgeCount n = 11 * n - 3 := by
  dsimp only [f11EdgeCount]
  let deg : Nat → Nat := fun u =>
    if u % 5 == 0 then 2
    else if u % 5 == 1 then (if u / 5 + 1 < n then 3 else 1)
    else if u % 5 == 2 then (if 0 < u / 5 then 2 else 1)
    else 2
  have hmap : (List.finRange (5 * n)).map (fun u =>
      ((List.finRange (5 * n)).filter fun v => f11Adj n u v).length) =
      (List.range (5 * n)).map deg := by
    rw [← finRange_map_val (5 * n), List.map_map]
    apply List.map_congr_left
    intro u _
    exact f11_vertex_outdeg n u
  rw [hmap]
  have hsum_m : ∀ m : Nat, m ≤ n →
      ((List.range (5 * m)).map deg).foldl (· + ·) 0 =
        if m = 0 then 0 else if m < n then 11 * m - 1 else 11 * n - 3 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have ih' := ih (Nat.le_of_succ_le hm)
        have hrange : List.range (5 * (m + 1)) =
            List.range (5 * m) ++ [5 * m, 5 * m + 1, 5 * m + 2, 5 * m + 3, 5 * m + 4] := by
          rw [(by omega : 5 * (m + 1) = 5 * m + 5)]
          simp only [List.range_succ, List.append_assoc, List.singleton_append]; rfl
        rw [hrange, List.map_append, List.foldl_append, ih']
        have hblock : (List.map deg [5 * m, 5 * m + 1, 5 * m + 2, 5 * m + 3, 5 * m + 4]).foldl
            (· + ·) 0 = 8 + (if m + 1 < n then 2 else 0) + (if 0 < m then 1 else 0) := by
          simp only [List.map, List.foldl]
          have hd0 : (5 * m) / 5 = m := by omega
          have hm0 : (5 * m) % 5 = 0 := by omega
          have hd1 : (5 * m + 1) / 5 = m := by omega
          have hm1 : (5 * m + 1) % 5 = 1 := by omega
          have hd2 : (5 * m + 2) / 5 = m := by omega
          have hm2 : (5 * m + 2) % 5 = 2 := by omega
          have hm3 : (5 * m + 3) % 5 = 3 := by omega
          have hm4 : (5 * m + 4) % 5 = 4 := by omega
          simp only [deg, hd0, hm0, hd1, hm1, hd2, hm2, hm3, hm4]
          by_cases hmn : m + 1 < n <;> by_cases h0m : 0 < m <;>
            simp [hmn, h0m] <;> omega
        have hfa := foldl_add_init
          (List.map deg [5 * m, 5 * m + 1, 5 * m + 2, 5 * m + 3, 5 * m + 4])
          (if m = 0 then 0 else if m < n then 11 * m - 1 else 11 * n - 3)
        rw [hfa, hblock]
        have hm1ne : m + 1 ≠ 0 := by omega
        rw [f_ite_neg hm1ne]
        by_cases hm0 : m = 0 <;> by_cases hmn : m + 1 < n
        · rw [f_ite_pos hm0, f_ite_pos hmn, f_ite_pos (by omega : m + 1 < n),
            f_ite_neg (by omega : ¬ 0 < m)]; subst hm0; omega
        · rw [f_ite_pos hm0, f_ite_neg hmn, f_ite_neg hmn, f_ite_neg (by omega : ¬ 0 < m)]
          subst hm0; omega
        · rw [f_ite_neg hm0, f_ite_pos (by omega : m < n), f_ite_pos hmn,
            f_ite_pos hmn, f_ite_pos (by omega : 0 < m)]; omega
        · rw [f_ite_neg hm0, f_ite_pos (by omega : m < n), f_ite_neg hmn,
            f_ite_neg hmn, f_ite_pos (by omega : 0 < m)]; omega
  have hall := hsum_m n (Nat.le_refl n)
  rw [f_ite_neg (by omega : n ≠ 0), f_ite_neg (Nat.lt_irrefl n)] at hall
  exact hall

/-! ## Section 3: Exact Attractor Decompositions & Subarena Lifting -/

private theorem attrIter_succ {V P : Nat} (G : ParityGame V P) (U : VSet V) (pl : Bool)
    (Z : VSet V) (k : Nat) :
    attrIter G U pl Z (k + 1) = attrStep G U pl (attrIter G U pl Z k) := rfl

private theorem f11_prio_val_at {n i off : Nat} (hi : i < n) (ho : off < 5) :
    ((friedmann11Game n).prio (f11V n i off hi ho)).val =
      if off == 2 then 3 * (i + 1) + 1
      else if off == 3 then 3 * (i + 1) + 2
      else 3 * (i + 1) := by
  dsimp only [friedmann11Game, f11Prio, f11PrioVal]
  rw [f11V_div hi ho, f11V_mod hi ho]

/-- Lift a vertex `Fin (5 * m)` into `Fin (5 * n)` for `m ≤ n`. -/
def f11LiftFin {n m : Nat} (hm : m ≤ n) (v : Fin (5 * m)) : Fin (5 * n) :=
  ⟨v.val, by omega⟩

/-- Lift a `VSet (5 * m)` to a subset of `Fin (5 * n)` supported below `5 * m`. -/
def f11LiftVSet {n m : Nat} (_hm : m ≤ n) (U : VSet (5 * m)) : VSet (5 * n) :=
  fun v => if hv : v.val < 5 * m then U ⟨v.val, hv⟩ else false

/-- Lower `f11LiftVSet` evaluates identically to `U`. -/
theorem f11LiftVSet_lift {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) (v : Fin (5 * m)) :
    f11LiftVSet hm U (f11LiftFin hm v) = U v := by
  dsimp only [f11LiftVSet, f11LiftFin]; simp [v.isLt]

/-- Outside `[0, 5 * m)`, `f11LiftVSet hm U` is `false`. -/
theorem f11LiftVSet_ge {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) {v : Fin (5 * n)}
    (hv : ¬ (v.val < 5 * m)) : f11LiftVSet hm U v = false := by
  dsimp only [f11LiftVSet]; simp [hv]

/-- `vsetDiff` commutes with `f11LiftVSet`. -/
theorem f11LiftVSet_vsetDiff {n m : Nat} (hm : m ≤ n) (U A : VSet (5 * m)) :
    vsetDiff (f11LiftVSet hm U) (f11LiftVSet hm A) = f11LiftVSet hm (vsetDiff U A) := by
  funext v; dsimp only [vsetDiff, f11LiftVSet]
  by_cases hv : v.val < 5 * m <;> simp [hv]

/-- `vsetUnion` commutes with `f11LiftVSet`. -/
theorem f11LiftVSet_vsetUnion {n m : Nat} (hm : m ≤ n) (A B : VSet (5 * m)) :
    vsetUnion (f11LiftVSet hm A) (f11LiftVSet hm B) = f11LiftVSet hm (vsetUnion A B) := by
  funext v; dsimp only [vsetUnion, f11LiftVSet]
  by_cases hv : v.val < 5 * m <;> simp [hv]

/-- Ownership is preserved by `f11LiftFin`. -/
theorem f11Owner_lift {n m : Nat} (hm : m ≤ n) (v : Fin (5 * m)) :
    f11Owner n (f11LiftFin hm v) = f11Owner m v := rfl

/-- Priority value is preserved by `f11LiftFin`. -/
theorem f11PrioVal_lift {n m : Nat} (hm : m ≤ n) (v : Fin (5 * m)) :
    f11PrioVal (f11LiftFin hm v) = f11PrioVal v := rfl

/-- Adjacency is preserved on lifted vertices. -/
theorem f11Adj_lift {n m : Nat} (hm : m ≤ n) (u v : Fin (5 * m)) :
    f11Adj n (f11LiftFin hm u) (f11LiftFin hm v) = f11Adj m u v := rfl

/-- Helper equating `(List.finRange (5 * n)).any p` and `(List.finRange (5 * m)).any q`. -/
theorem finRange_any_lift {n m : Nat} (hm : m ≤ n) (p : Fin (5 * n) → Bool)
    (q : Fin (5 * m) → Bool)
    (hvan : ∀ u : Fin (5 * n), ¬ (u.val < 5 * m) → p u = false)
    (heq : ∀ u : Fin (5 * m), p (f11LiftFin hm u) = q u) :
    (List.finRange (5 * n)).any p = (List.finRange (5 * m)).any q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hp
    obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hp
    have hlt : u.val < 5 * m := by
      apply Classical.byContradiction; intro hge; rw [hvan u hge] at hu; cases hu
    exact List.any_eq_true.mpr ⟨⟨u.val, hlt⟩, List.mem_finRange _, by rw [← heq]; exact hu⟩
  · intro hq
    obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
    exact List.any_eq_true.mpr ⟨f11LiftFin hm u, List.mem_finRange _, by rw [heq]; exact hu⟩

/-- Helper equating `(List.finRange (5 * n)).all p` and `(List.finRange (5 * m)).all q`. -/
theorem finRange_all_lift {n m : Nat} (hm : m ≤ n) (p : Fin (5 * n) → Bool)
    (q : Fin (5 * m) → Bool)
    (htr : ∀ u : Fin (5 * n), ¬ (u.val < 5 * m) → p u = true)
    (heq : ∀ u : Fin (5 * m), p (f11LiftFin hm u) = q u) :
    (List.finRange (5 * n)).all p = (List.finRange (5 * m)).all q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hp
    rw [List.all_eq_true] at hp ⊢
    intro u _; rw [← heq]; exact hp (f11LiftFin hm u) (List.mem_finRange _)
  · intro hq
    rw [List.all_eq_true] at hq ⊢
    intro u _
    by_cases hlt : u.val < 5 * m
    · have h1 := hq ⟨u.val, hlt⟩ (List.mem_finRange _); rwa [← heq] at h1
    · exact htr u hlt

/-- `find?` emptiness is preserved under `f11LiftVSet`. -/
theorem finRange_find?_lift_iff {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) :
    (List.finRange (5 * n)).find? (f11LiftVSet hm U) = none ↔
      (List.finRange (5 * m)).find? U = none := by
  constructor
  · intro h
    refine List.find?_eq_none.mpr (fun u _ => ?_)
    have := find?_fin_none h (f11LiftFin hm u)
    rw [f11LiftVSet_lift] at this; rw [this]; exact Bool.false_ne_true
  · intro h
    refine List.find?_eq_none.mpr (fun u _ => ?_)
    by_cases hlt : u.val < 5 * m
    · have h1 := find?_fin_none h ⟨u.val, hlt⟩
      have hu : f11LiftVSet hm U u = U ⟨u.val, hlt⟩ := by dsimp only [f11LiftVSet]; simp [hlt]
      rw [hu, h1]; exact Bool.false_ne_true
    · rw [f11LiftVSet_ge hm U hlt]; exact Bool.false_ne_true

/-- `vsetCard` of `f11LiftVSet hm U` is at most `5 * m`. -/
theorem vsetCard_f11LiftVSet_le {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) :
    vsetCard (f11LiftVSet hm U) ≤ 5 * m := by
  have hsub : vsetSub (f11LiftVSet hm U) (fun v : Fin (5 * n) => decide (v.val < 5 * m)) := by
    intro v hv
    by_cases hlt : v.val < 5 * m
    · simp [hlt]
    · rw [f11LiftVSet_ge hm U hlt] at hv; cases hv
  have hcard : vsetCard (fun v : Fin (5 * n) => decide (v.val < 5 * m)) = 5 * m := by
    dsimp only [vsetCard]
    have hlen : ∀ (N M : Nat), M ≤ N →
        ((List.finRange N).filter (fun v : Fin N => decide (v.val < M))).length = M := by
      intro N M hMN
      induction M with
      | zero => simp
      | succ M ih =>
          have ih' := ih (Nat.le_of_succ_le hMN)
          let w : Fin N := ⟨M, hMN⟩
          have hsplit : ∀ l : List (Fin N), l.Nodup → w ∈ l →
              (l.filter (fun v : Fin N => decide (v.val < M + 1))).length =
                (l.filter (fun v : Fin N => decide (v.val < M))).length + 1 := by
            intro l hnd hwm
            induction l with
            | nil => cases hwm
            | cons a ls ihl =>
                obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
                by_cases haw : a = w
                · subst haw
                  have heq : ls.filter (fun v : Fin N => decide (v.val < M + 1)) =
                      ls.filter (fun v : Fin N => decide (v.val < M)) := by
                    apply List.filter_congr; intro x hx
                    have hxne : x ≠ w := fun he => ha (he ▸ hx)
                    have hne : x.val ≠ M := fun he => hxne (Fin.ext he)
                    by_cases hxlt : x.val < M
                    · rw [decide_eq_true hxlt, decide_eq_true (by omega)]
                    · rw [decide_eq_false hxlt, decide_eq_false (by omega)]
                  have hw1 : decide (w.val < M + 1) = true := decide_eq_true (by simp [w])
                  have hw0 : decide (w.val < M) = false := decide_eq_false (by simp [w])
                  rw [List.filter_cons, List.filter_cons, hw1, hw0,
                    f_ite_pos rfl, f_ite_neg Bool.false_ne_true, heq, List.length_cons]
                · have hm'' : w ∈ ls := (List.mem_cons.mp hwm).resolve_left (Ne.symm haw)
                  have ihs := ihl hls hm''
                  have hne : a.val ≠ M := fun he => haw (Fin.ext (by omega))
                  by_cases halt : a.val < M
                  · have ha0 : decide (a.val < M) = true := decide_eq_true halt
                    have ha1 : decide (a.val < M + 1) = true := decide_eq_true (by omega)
                    rw [List.filter_cons, List.filter_cons, ha1, ha0,
                      f_ite_pos rfl, f_ite_pos rfl, List.length_cons, List.length_cons]; omega
                  · have ha0 : decide (a.val < M) = false := decide_eq_false halt
                    have ha1 : decide (a.val < M + 1) = false := decide_eq_false (by omega)
                    rw [List.filter_cons, List.filter_cons, ha1, ha0,
                      f_ite_neg Bool.false_ne_true, f_ite_neg Bool.false_ne_true]; exact ihs
          rw [hsplit (List.finRange N) (List.nodup_finRange N) (List.mem_finRange w), ih']
    exact hlen (5 * n) (5 * m) (by omega)
  exact Nat.le_trans (vsetCard_le_of_sub hsub) (Nat.le_of_eq hcard)

/-- `maxPrioInVSet` is preserved under `f11LiftVSet` on non-empty subsets `U`. -/
theorem maxPrioInVSet_f11LiftVSet {n m : Nat} (hm : m ≤ n) {U : VSet (5 * m)} {v₀ : Fin (5 * m)}
    (hv₀ : U v₀ = true) :
    maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) =
      maxPrioInVSet (friedmann11Game m) U := by
  obtain ⟨z, hzU, hzEq⟩ := maxPrioInVSet_attained (friedmann11Game m) hv₀
  refine maxPrioInVSet_eq_of (z := f11LiftFin hm z) ?_ ?_ ?_
  · rw [f11LiftVSet_lift]; exact hzU
  · simpa [friedmann11Game, f11Prio, f11PrioVal_lift] using hzEq
  · intro v hv
    by_cases hlt : v.val < 5 * m
    · have hv' : U ⟨v.val, hlt⟩ = true := by dsimp only [f11LiftVSet] at hv; simp [hlt] at hv; exact hv
      have hle := le_maxPrioInVSet (friedmann11Game m) hv'
      simpa [friedmann11Game, f11Prio, f11PrioVal] using hle
    · rw [f11LiftVSet_ge hm U hlt] at hv; cases hv

/-- `attrStep` commutes with `f11LiftVSet`. -/
theorem attrStep_f11LiftVSet {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) (pl : Bool)
    (A : VSet (5 * m)) :
    attrStep (friedmann11Game n) (f11LiftVSet hm U) pl (f11LiftVSet hm A) =
      f11LiftVSet hm (attrStep (friedmann11Game m) U pl A) := by
  funext v
  by_cases hlt : v.val < 5 * m
  · let v' : Fin (5 * m) := ⟨v.val, hlt⟩
    have hvLift : v = f11LiftFin hm v' := Fin.ext rfl
    rw [hvLift]
    dsimp only [attrStep]
    simp only [f11LiftVSet_lift]
    dsimp only [attrStep]
    cases hown : ((friedmann11Game m).owner v' == pl) with
    | true =>
        have hownN : ((friedmann11Game n).owner (f11LiftFin hm v') == pl) = true := hown
        rw [f_ite_pos hownN, f_ite_pos rfl]
        exact congrArg (U v' && ·) (congrArg (A v' || ·) (finRange_any_lift hm
          (fun u => f11LiftVSet hm U u && f11LiftVSet hm A u &&
            (friedmann11Game n).adj (f11LiftFin hm v') u)
          (fun u' => U u' && A u' && (friedmann11Game m).adj v' u')
          (fun u hge => by rw [f11LiftVSet_ge hm U hge]; rfl)
          (fun u' => by rw [f11LiftVSet_lift, f11LiftVSet_lift]; rfl)))
    | false =>
        have hownN : ((friedmann11Game n).owner (f11LiftFin hm v') == pl) = false := hown
        rw [f_ite_neg (by rw [hownN]; decide), f_ite_neg (by decide)]
        exact congrArg (U v' && ·) (congrArg (A v' || ·) (finRange_all_lift hm
          (fun u => !(f11LiftVSet hm U u && (friedmann11Game n).adj (f11LiftFin hm v') u) ||
            f11LiftVSet hm A u)
          (fun u' => !(U u' && (friedmann11Game m).adj v' u') || A u')
          (fun u hge => by rw [f11LiftVSet_ge hm U hge]; rfl)
          (fun u' => by rw [f11LiftVSet_lift, f11LiftVSet_lift]; rfl)))
  · rw [f11LiftVSet_ge hm (attrStep (friedmann11Game m) U pl A) hlt]
    dsimp only [attrStep]
    rw [f11LiftVSet_ge hm U hlt]; rfl

/-- `attrIter` commutes with `f11LiftVSet` for every stage `k`. -/
theorem attrIter_f11LiftVSet {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) (pl : Bool)
    (Z : VSet (5 * m)) (k : Nat) :
    attrIter (friedmann11Game n) (f11LiftVSet hm U) pl (f11LiftVSet hm Z) k =
      f11LiftVSet hm (attrIter (friedmann11Game m) U pl Z k) := by
  induction k with
  | zero =>
      funext v; dsimp only [attrIter, f11LiftVSet]
      by_cases hv : v.val < 5 * m <;> simp [hv]
  | succ k ih => dsimp only [attrIter]; rw [ih, attrStep_f11LiftVSet]

/-- Full stabilized `attractor` commutes with `f11LiftVSet`. -/
theorem attractor_f11LiftVSet {n m : Nat} (hm : m ≤ n) (U : VSet (5 * m)) (pl : Bool)
    (Z : VSet (5 * m)) :
    attractor (friedmann11Game n) (f11LiftVSet hm U) pl (f11LiftVSet hm Z) =
      f11LiftVSet hm (attractor (friedmann11Game m) U pl Z) := by
  dsimp only [attractor]
  have hst := attrIter_stabilizes_of_card_le (friedmann11Game n) (f11LiftVSet hm U) pl
    (f11LiftVSet hm Z) (Nat.le_trans (vsetCard_f11LiftVSet_le hm U) (Nat.le_succ _))
    (5 * n + 1) (by omega)
  rw [hst, attrIter_f11LiftVSet]

/-- Subarena lifting theorem for `zielonkaWithStats`. -/
theorem zielonkaWithStats_f11LiftVSet {n m : Nat} (hm : m ≤ n) :
    ∀ (b : Nat) (U : VSet (5 * m)),
      (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U)).1.winEven =
        f11LiftVSet hm (zielonkaWithStats (friedmann11Game m) b U).1.winEven ∧
      (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U)).1.winOdd =
        f11LiftVSet hm (zielonkaWithStats (friedmann11Game m) b U).1.winOdd ∧
      (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U)).2 =
        (zielonkaWithStats (friedmann11Game m) b U).2
  | 0, _ => by
      dsimp only [zielonkaWithStats]
      refine ⟨?_, ?_, rfl⟩ <;> (funext v; dsimp only [f11LiftVSet]; split <;> rfl)
  | b + 1, U => by
      have eqLift : ∀ (P₁ : ArenaPartition (5 * n)) (P₂ : ArenaPartition (5 * m)) (pl : Bool),
          P₁.winFor pl = f11LiftVSet hm (P₂.winFor pl) →
          P₁.winFor (!pl) = f11LiftVSet hm (P₂.winFor (!pl)) →
          P₁.winEven = f11LiftVSet hm P₂.winEven ∧ P₁.winOdd = f11LiftVSet hm P₂.winOdd := by
        intro P₁ P₂ pl h1 h2
        cases h : pl with
        | false => rw [h] at h1 h2; exact ⟨h1, h2⟩
        | true => rw [h] at h1 h2; exact ⟨h2, h1⟩
      cases hfU : (List.finRange (5 * m)).find? U with
      | none =>
          have hfN := (finRange_find?_lift_iff hm U).mpr hfU
          have h1 := zielonkaWithStats_find_none (friedmann11Game n) b (f11LiftVSet hm U) hfN
          have h2 := zielonkaWithStats_find_none (friedmann11Game m) b U hfU
          rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
          refine ⟨?_, ?_, rfl⟩ <;> (funext v; dsimp only [f11LiftVSet]; split <;> rfl)
      | some v₀ =>
          have hv₀ : U v₀ = true := find?_fin_some hfU
          have hfN : ∃ w₀, (List.finRange (5 * n)).find? (f11LiftVSet hm U) = some w₀ := by
            cases hc : (List.finRange (5 * n)).find? (f11LiftVSet hm U) with
            | some w => exact ⟨w, rfl⟩
            | none => have := (finRange_find?_lift_iff hm U).mp hc; rw [hfU] at this; cases this
          have hmax : maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) =
              maxPrioInVSet (friedmann11Game m) U := maxPrioInVSet_f11LiftVSet hm hv₀
          have hZEq :
              (fun v => f11LiftVSet hm U v &&
                decide (((friedmann11Game n).prio v).val =
                  maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U))) =
              f11LiftVSet hm (fun v => U v &&
                decide (((friedmann11Game m).prio v).val =
                  maxPrioInVSet (friedmann11Game m) U)) := by
            funext v; dsimp only [f11LiftVSet]
            by_cases hlt : v.val < 5 * m
            · have hp : ((friedmann11Game n).prio v).val =
                  ((friedmann11Game m).prio ⟨v.val, hlt⟩).val := rfl
              simp [hlt, hp, hmax]
            · simp [hlt]
          let p := maxPrioInVSet (friedmann11Game m) U
          let pl : Bool := p % 2 == 1
          let Z : VSet (5 * m) := fun v => U v && decide (((friedmann11Game m).prio v).val = p)
          let A₁ := attractor (friedmann11Game m) U pl Z
          let U₁ := vsetDiff U A₁
          have hplEq : (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1) = pl := by
            rw [hmax]
          have hA1 :
              attractor (friedmann11Game n) (f11LiftVSet hm U)
                (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                (fun v => f11LiftVSet hm U v &&
                  decide (((friedmann11Game n).prio v).val =
                    maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U))) =
              f11LiftVSet hm A₁ := by
            rw [hZEq, hplEq]; exact attractor_f11LiftVSet hm U pl Z
          have ih1 := zielonkaWithStats_f11LiftVSet hm b U₁
          have hWopp1 :
              (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U₁)).1.winFor (!pl) =
                f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) b U₁).1.winFor (!pl)) := by
            cases !pl with | false => exact ih1.1 | true => exact ih1.2.1
          have hU1N :
              vsetDiff (f11LiftVSet hm U)
                (attractor (friedmann11Game n) (f11LiftVSet hm U)
                  (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                  (fun v => f11LiftVSet hm U v &&
                    decide (((friedmann11Game n).prio v).val =
                      maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U)))) =
                f11LiftVSet hm U₁ := by
            rw [hA1, f11LiftVSet_vsetDiff]
          cases hfOpp :
              (List.finRange (5 * m)).find? ((zielonkaWithStats (friedmann11Game m) b U₁).1.winFor (!pl)) with
          | none =>
              have hfOppN :
                  (List.finRange (5 * n)).find?
                    ((zielonkaWithStats (friedmann11Game n) b
                      (vsetDiff (f11LiftVSet hm U)
                        (attractor (friedmann11Game n) (f11LiftVSet hm U)
                          (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                          (fun v => f11LiftVSet hm U v &&
                            decide (((friedmann11Game n).prio v).val =
                              maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U)))))).1.winFor
                      (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1))) = none := by
                rw [hU1N, hplEq, hWopp1]
                exact (finRange_find?_lift_iff hm _).mpr hfOpp
              have hN := zielonkaWithStats_step_none (friedmann11Game n) b (f11LiftVSet hm U)
                hfN.choose_spec hfOppN
              have hM := zielonkaWithStats_step_none (friedmann11Game m) b U hfU hfOpp
              rw [hmax] at hN
              obtain ⟨he, ho⟩ := eqLift _ _ pl
                (hN.1.trans (congrArg (f11LiftVSet hm) hM.1.symm))
                (by rw [hN.2.1, hM.2.1]; funext v; dsimp [f11LiftVSet]; split <;> rfl)
              refine ⟨he, ho, ?_⟩
              rw [hN.2.2, hM.2.2]
              have hU1N' : vsetDiff (f11LiftVSet hm U)
                  (attractor (friedmann11Game n) (f11LiftVSet hm U) pl fun v =>
                    f11LiftVSet hm U v && decide (((friedmann11Game n).prio v).val = p)) =
                  f11LiftVSet hm U₁ := by
                have := hU1N; rw [hmax] at this; exact this
              rw [hU1N', ih1.2.2]
          | some _ =>
              have hfOppN :
                  ∃ y, (List.finRange (5 * n)).find?
                    ((zielonkaWithStats (friedmann11Game n) b
                      (vsetDiff (f11LiftVSet hm U)
                        (attractor (friedmann11Game n) (f11LiftVSet hm U)
                          (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                          (fun v => f11LiftVSet hm U v &&
                            decide (((friedmann11Game n).prio v).val =
                              maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U)))))).1.winFor
                      (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1))) = some y := by
                rw [hU1N, hplEq, hWopp1]
                cases hc : (List.finRange (5 * n)).find?
                    (f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) b U₁).1.winFor (!pl))) with
                | some y => exact ⟨y, rfl⟩
                | none => have := (finRange_find?_lift_iff hm _).mp hc; rw [hfOpp] at this; cases this
              let W_opp1 := (zielonkaWithStats (friedmann11Game m) b U₁).1.winFor (!pl)
              let B := attractor (friedmann11Game m) U (!pl) W_opp1
              let U₂ := vsetDiff U B
              have hBN :
                  attractor (friedmann11Game n) (f11LiftVSet hm U)
                    (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1))
                    ((zielonkaWithStats (friedmann11Game n) b
                      (vsetDiff (f11LiftVSet hm U)
                        (attractor (friedmann11Game n) (f11LiftVSet hm U)
                          (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                          (fun v => f11LiftVSet hm U v &&
                            decide (((friedmann11Game n).prio v).val =
                              maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U)))))).1.winFor
                      (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1))) =
                    f11LiftVSet hm B := by
                rw [hU1N, hplEq, hWopp1]; exact attractor_f11LiftVSet hm U (!pl) W_opp1
              have hU2N :
                  vsetDiff (f11LiftVSet hm U)
                    (attractor (friedmann11Game n) (f11LiftVSet hm U)
                      (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1))
                      ((zielonkaWithStats (friedmann11Game n) b
                        (vsetDiff (f11LiftVSet hm U)
                          (attractor (friedmann11Game n) (f11LiftVSet hm U)
                            (maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)
                            (fun v => f11LiftVSet hm U v &&
                              decide (((friedmann11Game n).prio v).val =
                                maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U)))))).1.winFor
                        (!(maxPrioInVSet (friedmann11Game n) (f11LiftVSet hm U) % 2 == 1)))) =
                    f11LiftVSet hm U₂ := by
                rw [hBN, f11LiftVSet_vsetDiff]
              have ih2 := zielonkaWithStats_f11LiftVSet hm b U₂
              have hWpl2 :
                  (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U₂)).1.winFor pl =
                    f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) b U₂).1.winFor pl) := by
                cases pl with | false => exact ih2.1 | true => exact ih2.2.1
              have hWopp2 :
                  (zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U₂)).1.winFor (!pl) =
                    f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) b U₂).1.winFor (!pl)) := by
                cases !pl with | false => exact ih2.1 | true => exact ih2.2.1
              have hN := zielonkaWithStats_step_some (friedmann11Game n) b (f11LiftVSet hm U)
                hfN.choose_spec hfOppN.choose_spec
              have hM := zielonkaWithStats_step_some (friedmann11Game m) b U hfU hfOpp
              rw [hmax] at hN
              have hU1N' : vsetDiff (f11LiftVSet hm U)
                  (attractor (friedmann11Game n) (f11LiftVSet hm U) pl fun v =>
                    f11LiftVSet hm U v && decide (((friedmann11Game n).prio v).val = p)) =
                  f11LiftVSet hm U₁ := by
                have := hU1N; rw [hmax] at this; exact this
              have hBN' : attractor (friedmann11Game n) (f11LiftVSet hm U) (!pl)
                  ((zielonkaWithStats (friedmann11Game n) b (f11LiftVSet hm U₁)).1.winFor (!pl)) =
                  f11LiftVSet hm B := by
                rw [hWopp1]; exact attractor_f11LiftVSet hm U (!pl) W_opp1
              have hU2N' : vsetDiff (f11LiftVSet hm U) (f11LiftVSet hm B) = f11LiftVSet hm U₂ :=
                f11LiftVSet_vsetDiff hm U B
              rw [hU1N', hBN', hU2N'] at hN
              have h1eq : (zielonkaWithStats (friedmann11Game n) (b + 1) (f11LiftVSet hm U)).1.winFor pl =
                  f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) (b + 1) U).1.winFor pl) := by
                rw [hN.1, hM.1, hWpl2]
              have h2eq : (zielonkaWithStats (friedmann11Game n) (b + 1) (f11LiftVSet hm U)).1.winFor (!pl) =
                  f11LiftVSet hm ((zielonkaWithStats (friedmann11Game m) (b + 1) U).1.winFor (!pl)) := by
                rw [hN.2.1, hM.2.1, hWopp2, ← f11LiftVSet_vsetUnion]
              obtain ⟨he, ho⟩ := eqLift _ _ pl h1eq h2eq
              refine ⟨he, ho, ?_⟩
              rw [hN.2.2, hM.2.2, ih1.2.2, ih2.2.2]

/-- Subgame mask `G_m` inside `G_n` (`v.val < 5 * m`). -/
def f11SubG (n m : Nat) : VSet (5 * n) :=
  fun v => decide (v.val < 5 * m)

/-- Note `f11SubG n m` equals `f11LiftVSet hm (fun _ => true)`. -/
theorem f11SubG_eq_lift {n m : Nat} (hm : m ≤ n) :
    f11SubG n m = f11LiftVSet hm (fun _ : Fin (5 * m) => true) := by
  funext v; dsimp only [f11SubG, f11LiftVSet]
  by_cases hv : v.val < 5 * m <;> simp [hv]

/-- Subarena `H_n = G_n \ {d_{n-1}, e_{n-1}}` = `G_{n-1} ∪ {a_{n-1}, b_{n-1}, c_{n-1}}`. -/
def f11H (n : Nat) : VSet (5 * n) :=
  fun v => decide (v.val < 5 * (n - 1) ∨ (v.val / 5 = n - 1 ∧ v.val % 5 < 3))

/-- Top triple `M_n = {a_{n-1}, b_{n-1}, c_{n-1}}` at level `n - 1`. -/
def f11M (n : Nat) : VSet (5 * n) :=
  fun v => decide (v.val / 5 = n - 1 ∧ v.val % 5 < 3)

/-- Second-branch subarena `K_n = G_{n-2} ∪ {c_{n-2}}` for `n ≥ 3`. -/
def f11K (n : Nat) : VSet (5 * n) :=
  fun v => decide (v.val < 5 * (n - 2) ∨ v.val = 5 * (n - 2) + 2)

/-- Shared intra-level escape witness inside `G_m` (`v.val < 5 * m`) for `m ≤ n`. -/
theorem f11_low_stays_low {n m : Nat} (_hm : m ≤ n) {v : Fin (5 * n)} (hv : v.val < 5 * m) :
    ∃ u : Fin (5 * n), u.val < 5 * m ∧ f11Adj n v u = true := by
  have hvDiv : v.val / 5 < m := by omega
  by_cases hm1 : v.val % 5 = 1
  · refine ⟨f11V n (v.val / 5) 2 (by omega) (by omega), by dsimp [f11V]; omega, ?_⟩
    dsimp only [f11Adj]
    rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
    simp [hm1]
  · refine ⟨f11V n (v.val / 5) 1 (by omega) (by omega), by dsimp [f11V]; omega, ?_⟩
    dsimp only [f11Adj]
    rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
    have hmod := Nat.mod_lt v.val (by omega : 0 < 5)
    rcases (by omega : v.val % 5 = 0 ∨ v.val % 5 = 2 ∨ v.val % 5 = 3 ∨ v.val % 5 = 4) with
      h0 | h2 | h3 | h4 <;> simp [*]

/-- Top attractor `A₁ = Attr_{p_{n-1}}(G_n, {d_{n-1}}) = {d_{n-1}, e_{n-1}}`, leaving `f11H n`. -/
theorem f11_diff_A1 {n : Nat} (hn : 1 ≤ n) :
    let G := friedmann11Game n
    let U : VSet (5 * n) := fun _ => true
    let p := maxPrioInVSet G U
    let pl := p % 2 == 1
    let Z : VSet (5 * n) := fun v => U v && decide ((G.prio v).val = p)
    vsetDiff U (attractor G U pl Z) = f11H n := by
  intro G U p pl Z
  have hp : p = 3 * n + 2 := friedmann11Game_maxPrio hn
  have hpl : pl = f11LevelPlayer (n - 1) := by
    dsimp only [pl]; rw [hp]; dsimp only [f11LevelPlayer]
    rw [show 3 * (n - 1 + 1) + 2 = 3 * n + 2 by omega]
  have hS_sub : vsetSub (attractor G U pl Z) (fun v => !f11H n v) := by
    refine attractor_sub_of_closed G U pl Z (fun v => !f11H n v) ?_ ?_
    · intro v _ hvZ
      dsimp only [Z] at hvZ
      have hvP : (G.prio v).val = 3 * n + 2 :=
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp hvZ).2).trans hp
      dsimp only [G, friedmann11Game, f11Prio, f11PrioVal] at hvP
      have hvLt := v.isLt
      have hdiv : v.val / 5 ≤ n - 1 := by omega
      have hdivEq : v.val / 5 = n - 1 := by
        split at hvP
        · omega
        · split at hvP <;> omega
      have hmod3 : v.val % 5 = 3 := by
        by_cases hm2 : v.val % 5 = 2
        · simp [hm2] at hvP; omega
        · by_cases hm3 : v.val % 5 = 3
          · exact hm3
          · simp [hm2, hm3] at hvP; omega
      dsimp only [f11H]
      rw [decide_eq_false (by omega)]; rfl
    · refine attrStep_closed_of_escape G U pl (fun v => !f11H n v) ?_ ?_
      · intro v _ hvNot hown u _ hadj
        dsimp only [f11H] at hvNot ⊢
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hvNot
        have hownEq : (G.owner v) = f11LevelPlayer (n - 1) := by rw [← hpl]; exact hown
        dsimp only [G, friedmann11Game, f11Owner] at hownEq
        rcases hvNot with hvLow | ⟨hvd, hvm⟩
        · by_cases hvm1 : v.val % 5 = 1
          · have h1 : (v.val % 5 == 0 || v.val % 5 == 2) = false := by simp [hvm1]
            rw [h1, f_ite_neg Bool.false_ne_true] at hownEq
            dsimp only [G, friedmann11Game, f11Adj] at hadj
            have hnot1 : u.val / 5 ≤ v.val / 5 + 1 := by
              by_cases hc1 : v.val / 5 = u.val / 5
              · omega
              · by_cases hc2 : u.val / 5 = v.val / 5 + 1
                · omega
                · simp [hc1, hc2] at hadj; omega
            by_cases huTop : u.val / 5 = n - 1
            · have hprevEq : v.val / 5 = n - 2 := by omega
              rw [hprevEq, show n - 1 = (n - 2) + 1 by omega, f11LevelPlayer_succ] at hownEq
              dsimp only [f11LevelOpp] at hownEq
              cases hlp : f11LevelPlayer (n - 2) <;> simp [hlp] at hownEq
            · simp [(by omega : u.val < 5 * (n - 1))]
          · dsimp only [G, friedmann11Game, f11Adj] at hadj
            have hle : u.val / 5 ≤ v.val / 5 := by
              by_cases h1 : v.val / 5 = u.val / 5
              · omega
              · by_cases h2 : u.val / 5 = v.val / 5 + 1
                · simp [h2, hvm1] at hadj
                · simp [h1, h2] at hadj; omega
            simp [(by omega : u.val < 5 * (n - 1))]
        · have hv1 : v.val % 5 = 1 := by
            by_cases hm0 : v.val % 5 = 0
            · have hq : (v.val % 5 == 0 || v.val % 5 == 2) = true := by simp [hm0]
              rw [hq, f_ite_pos rfl, hvd] at hownEq
              dsimp only [f11LevelOpp] at hownEq
              cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hownEq
            · by_cases hm2 : v.val % 5 = 2
              · have hq : (v.val % 5 == 0 || v.val % 5 == 2) = true := by simp [hm2]
                rw [hq, f_ite_pos rfl, hvd] at hownEq
                dsimp only [f11LevelOpp] at hownEq
                cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hownEq
              · omega
          dsimp only [G, friedmann11Game, f11Adj] at hadj
          have huLt := u.isLt
          have hnot : ¬ u.val / 5 = v.val / 5 + 1 := by omega
          by_cases hsame : v.val / 5 = u.val / 5
          · simp [hsame, hv1] at hadj
            have hmod : u.val % 5 = 2 := hadj
            simp [hsame ▸ hvd, hmod]
          · simp [hsame, hnot, hv1] at hadj
      · intro v _ hvNot hown
        dsimp only [f11H] at hvNot
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hvNot
        rcases hvNot with hvLow | ⟨hvd, hvm⟩
        · obtain ⟨u, huLow, hadj⟩ := f11_low_stays_low (by omega : n - 1 ≤ n) hvLow
          exact ⟨u, rfl, hadj, by dsimp [f11H]; simp [huLow]⟩
        · have hm02 : v.val % 5 = 0 ∨ v.val % 5 = 2 := by
            have hownEq : G.owner v = !pl := hown
            rw [hpl] at hownEq
            dsimp only [G, friedmann11Game, f11Owner] at hownEq
            by_cases h1 : v.val % 5 = 1
            · have hf : (v.val % 5 == 0 || v.val % 5 == 2) = false := by simp [h1]
              rw [hf, f_ite_neg Bool.false_ne_true, hvd] at hownEq
              cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hownEq
            · omega
          refine ⟨f11V n (n - 1) 1 (by omega) (by omega), rfl, ?_, ?_⟩
          · dsimp only [G, friedmann11Game, f11Adj]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
            rcases hm02 with h0 | h2
            · simp [h0, hvd]
            · simp [h2, hvd]
          · dsimp only [f11H]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
            simp
  have hS_sup : ∀ v : Fin (5 * n), f11H n v = false → attractor G U pl Z v = true := by
    intro v hvF
    dsimp only [f11H] at hvF
    have hne := of_decide_eq_false hvF
    have hvLt := v.isLt
    have hvDiv : v.val / 5 = n - 1 := by omega
    have hvMod : v.val % 5 = 3 ∨ v.val % 5 = 4 := by omega
    have hdIn : attrIter G U pl Z 0 (f11V n (n - 1) 3 (by omega) (by omega)) = true := by
      dsimp only [attrIter, Z, U]
      rw [decide_eq_true (by dsimp only [G]; rw [f11_prio_val_at (by omega) (by omega), hp]; simp; omega)]
      rfl
    rcases hvMod with h3 | h4
    · rw [show v = f11V n (n - 1) 3 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
      exact mem_attractor_of_attrIter G U pl Z (Nat.zero_le _) hdIn
    · rw [show v = f11V n (n - 1) 4 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
      refine mem_attractor_of_attrIter G U pl Z (by omega : 1 ≤ 5 * n + 1) ?_
      rw [attrIter_succ]; dsimp only [attrStep]
      have h4Own : (G.owner (f11V n (n - 1) 4 (by omega) (by omega)) == pl) = true := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [hpl]
      rw [show U (f11V n (n - 1) 4 (by omega) (by omega)) = true from rfl,
        Bool.true_and, f_ite_pos h4Own, Bool.or_eq_true]
      right
      refine List.any_eq_true.mpr ⟨f11V n (n - 1) 3 (by omega) (by omega),
        List.mem_finRange _, ?_⟩
      have hadj43 : G.adj (f11V n (n - 1) 4 (by omega) (by omega))
          (f11V n (n - 1) 3 (by omega) (by omega)) = true := by
        dsimp only [G, friedmann11Game, f11Adj]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
          f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp
      rw [hdIn, hadj43]; rfl
  funext v
  dsimp only [vsetDiff, U]
  cases hvH : f11H n v with
  | true =>
      have hA : attractor G U pl Z v = false := by
        cases hAv : attractor G U pl Z v with
        | false => rfl
        | true => have := hS_sub v hAv; dsimp only at this; rw [hvH] at this; cases this
      rw [hA]; rfl
  | false => rw [hS_sup v hvH]; rfl

/-- Solving `f11M n = {a_{n-1}, b_{n-1}, c_{n-1}}` (`n ≥ 1`) gives `W_{q_{n-1}} = M_n`,
`W_{p_{n-1}} = ∅`, and exact stats `⟨2, 1, 1⟩`. -/
theorem f11_solve_M {n b : Nat} (hn : 1 ≤ n) (hb : 4 ≤ b) :
    let G := friedmann11Game n
    let R := zielonkaWithStats G b (f11M n)
    R.1.winFor (f11LevelOpp (n - 1)) = f11M n ∧
    R.1.winFor (f11LevelPlayer (n - 1)) = (fun _ => false) ∧
    R.2 = ⟨2, 1, 1⟩ := by
  intro G
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  dsimp only [zielonkaWithStats]
  have hcIn : f11M n (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
    dsimp only [f11M]
    rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
  have hfM : ∃ v₀, (List.finRange (5 * n)).find? (f11M n) = some v₀ := by
    cases hc : (List.finRange (5 * n)).find? (f11M n) with
    | some w => exact ⟨w, rfl⟩
    | none => have := find?_fin_none hc (f11V n (n - 1) 2 (by omega) (by omega)); rw [hcIn] at this; cases this
  rw [hfM.choose_spec]
  dsimp only []
  have hp : maxPrioInVSet G (f11M n) = 3 * n + 1 := by
    refine maxPrioInVSet_eq_of (z := f11V n (n - 1) 2 (by omega) (by omega)) hcIn ?_ ?_
    · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
      rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp; omega
    · intro v hv
      dsimp only [f11M] at hv; obtain ⟨hvd, hvm⟩ := of_decide_eq_true hv
      dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]; rw [hvd]
      by_cases hm2 : v.val % 5 = 2
      · simp [hm2]; omega
      · have hne3 : v.val % 5 ≠ 3 := by omega
        simp [hm2, hne3]; omega
  have hpl : (maxPrioInVSet G (f11M n) % 2 == 1) = f11LevelOpp (n - 1) := by
    rw [hp]; dsimp only [f11LevelOpp, f11LevelPlayer]
    rw [show 3 * (n - 1 + 1) + 2 = (3 * n + 1) + 1 by omega, ← parity_eq_not_succ]
  let pl := maxPrioInVSet G (f11M n) % 2 == 1
  let Z : VSet (5 * n) := fun v => f11M n v && decide ((G.prio v).val = maxPrioInVSet G (f11M n))
  have hAtt : attractor G (f11M n) pl Z = f11M n := by
    funext v
    cases hvM : f11M n v with
    | false =>
        cases hAv : attractor G (f11M n) pl Z v with
        | false => rfl
        | true => have := attrIter_sub_U G (f11M n) pl Z (5 * n + 1) v hAv; rw [hvM] at this; cases this
    | true =>
        dsimp only [f11M] at hvM; obtain ⟨hvd, hvm⟩ := of_decide_eq_true hvM
        have hc0 : attrIter G (f11M n) pl Z 0 (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
          dsimp only [attrIter, Z]
          rw [hcIn, Bool.true_and, Bool.true_and,
            decide_eq_true (by dsimp only [G]; rw [f11_prio_val_at (by omega) (by omega), hp]; simp; omega)]
        have hbM : f11M n (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
          dsimp only [f11M]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
        have hb1 : attrIter G (f11M n) pl Z 1 (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
          rw [attrIter_succ]; dsimp only [attrStep]
          have hnotOwn : ¬ ((G.owner (f11V n (n - 1) 1 (by omega) (by omega)) == pl) = true) := by
            dsimp only [G, friedmann11Game, f11Owner]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
            have hpl' : pl = f11LevelOpp (n - 1) := hpl
            rw [hpl']
            dsimp only [f11LevelOpp]; cases f11LevelPlayer (n - 1) <;> simp
          rw [hbM, Bool.true_and, Bool.or_eq_true]; right
          rw [f_ite_neg hnotOwn, List.all_eq_true]
          intro u _
          cases huM : f11M n u with
          | false => simp
          | true =>
              cases hadj : G.adj (f11V n (n - 1) 1 (by omega) (by omega)) u with
              | false => simp
              | true =>
                  dsimp only [f11M] at huM; obtain ⟨hud, hum⟩ := of_decide_eq_true huM
                  dsimp only [G, friedmann11Game, f11Adj] at hadj
                  rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
                  simp [hud] at hadj
                  have hu2 : u = f11V n (n - 1) 2 (by omega) (by omega) :=
                    Fin.ext (by have : u.val % 5 = 2 := hadj; dsimp [f11V]; omega)
                  rw [hu2, hc0]; simp
        rcases (by omega : v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 2) with hm0 | hm1 | hm2
        · rw [show v = f11V n (n - 1) 0 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
          refine mem_attractor_of_attrIter G (f11M n) pl Z (by omega : 2 ≤ 5 * n + 1) ?_
          rw [attrIter_succ]; dsimp only [attrStep]
          have haM : f11M n (f11V n (n - 1) 0 (by omega) (by omega)) = true := by
            dsimp only [f11M]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
          have haOwn : (G.owner (f11V n (n - 1) 0 (by omega) (by omega)) == pl) = true := by
            dsimp only [G, friedmann11Game, f11Owner]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
            have hpl' : pl = f11LevelOpp (n - 1) := hpl
            simp [hpl']
          rw [haM, Bool.true_and, Bool.or_eq_true]; right; rw [f_ite_pos haOwn]
          refine List.any_eq_true.mpr ⟨f11V n (n - 1) 1 (by omega) (by omega), List.mem_finRange _, ?_⟩
          have hadj01 : G.adj (f11V n (n - 1) 0 (by omega) (by omega))
              (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
            dsimp only [G, friedmann11Game, f11Adj]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
              f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
          rw [hbM, hb1, hadj01]; rfl
        · rw [show v = f11V n (n - 1) 1 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
          exact mem_attractor_of_attrIter G (f11M n) pl Z (by omega : 1 ≤ 5 * n + 1) hb1
        · rw [show v = f11V n (n - 1) 2 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
          exact mem_attractor_of_attrIter G (f11M n) pl Z (Nat.zero_le _) hc0
  have hDiff : vsetDiff (f11M n) (attractor G (f11M n) pl Z) = (fun _ => false) := by
    rw [hAtt]; funext v; simp [vsetDiff]
  have hEm := zielonkaWithStats_empty G b'
  have hR1 :
      (zielonkaWithStats G b' (vsetDiff (f11M n) (attractor G (f11M n) pl Z))).1.winFor (!pl) =
        (fun _ => false) ∧
      (zielonkaWithStats G b' (vsetDiff (f11M n) (attractor G (f11M n) pl Z))).2 = ⟨1, 0, 1⟩ := by
    rw [hDiff]
    refine ⟨?_, hEm.2.2⟩
    cases !pl with | false => exact hEm.1 | true => exact hEm.2.1
  have hfNone :
      (List.finRange (5 * n)).find?
        ((zielonkaWithStats G b' (vsetDiff (f11M n) (attractor G (f11M n) pl Z))).1.winFor (!pl)) =
        none := by
    rw [hR1.1]; exact List.find?_eq_none.mpr (fun _ _ => Bool.false_ne_true)
  rw [hfNone]; dsimp only []; rw [hR1.2]
  have hst : ZielonkaStats.node1 ⟨1, 0, 1⟩ = ⟨2, 1, 1⟩ := rfl
  rw [hst, hpl, show f11LevelPlayer (n - 1) = !(f11LevelOpp (n - 1)) from by
    dsimp [f11LevelOpp]; exact (Bool.not_not _).symm]
  exact ⟨ofPlayer_winFor_self _ _ _ _ _, ofPlayer_winFor_opp _ _ _ _ _, rfl⟩

/-- Top attractor `A₂` in `H_n = G_{n-1} ∪ M_n` (`n ≥ 2`) equals `M_n = {a_{n-1}, b_{n-1}, c_{n-1}}`. -/
theorem f11_H_A2 {n : Nat} (hn : 2 ≤ n) :
    let G := friedmann11Game n
    let U := f11H n
    let p := maxPrioInVSet G U
    let pl := p % 2 == 1
    let Z : VSet (5 * n) := fun v => U v && decide ((G.prio v).val = p)
    attractor G U pl Z = f11M n ∧ vsetDiff U (attractor G U pl Z) = f11SubG n (n - 1) := by
  intro G U p pl Z
  have hcIn : U (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
    dsimp only [U, f11H]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
  have hp : p = 3 * n + 1 := by
    refine maxPrioInVSet_eq_of (z := f11V n (n - 1) 2 (by omega) (by omega)) hcIn ?_ ?_
    · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
      rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp; omega
    · intro v hv
      dsimp only [U, f11H] at hv
      rcases of_decide_eq_true hv with hlow | ⟨hvd, hvm⟩
      · have hdiv : v.val / 5 + 1 ≤ n - 1 := by omega
        dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
        split
        · omega
        · split <;> omega
      · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]; rw [hvd]
        by_cases hm2 : v.val % 5 = 2
        · simp [hm2]; omega
        · have hne3 : v.val % 5 ≠ 3 := by omega
          simp [hm2, hne3]; omega
  have hpl : pl = f11LevelOpp (n - 1) := by
    dsimp only [pl]; rw [hp]; dsimp only [f11LevelOpp, f11LevelPlayer]
    rw [show 3 * (n - 1 + 1) + 2 = (3 * n + 1) + 1 by omega, ← parity_eq_not_succ]
  have hAtt : attractor G U pl Z = f11M n := by
    have hSub : vsetSub (attractor G U pl Z) (f11M n) := by
      refine attractor_sub_of_closed G U pl Z (f11M n) ?_ ?_
      · intro v _ hvZ
        dsimp only [Z] at hvZ
        have hvP : (G.prio v).val = 3 * n + 1 :=
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hvZ).2).trans hp
        have hvU : U v = true := ((Bool.and_eq_true _ _).mp hvZ).1
        dsimp only [U, f11H] at hvU
        rcases of_decide_eq_true hvU with hlow | ⟨hvd, hvm⟩
        · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal] at hvP
          have hdiv : v.val / 5 + 1 ≤ n - 1 := by omega
          split at hvP
          · omega
          · split at hvP <;> omega
        · dsimp only [f11M]; simp [hvd, hvm]
      · refine attrStep_closed_of_escape G U pl (f11M n) ?_ ?_
        · intro v hvU hvM _ u huU hadj
          dsimp only [U, f11H] at hvU huU
          dsimp only [f11M] at hvM ⊢
          have hvU' := of_decide_eq_true hvU
          have hvM' := of_decide_eq_false hvM
          have hvLow : v.val < 5 * (n - 1) := by omega
          by_cases huM : u.val / 5 = n - 1 ∧ u.val % 5 < 3
          · dsimp only [G, friedmann11Game, f11Adj] at hadj
            have hne : ¬ (v.val / 5 = u.val / 5) := by omega
            by_cases hstep : u.val / 5 = v.val / 5 + 1
            · simp [hstep] at hadj
              have hu34 : u.val % 5 = 3 ∨ u.val % 5 = 4 := hadj.2
              omega
            · simp [hne, hstep] at hadj
              omega
          · simp [huM]
        · intro v hvU hvM _
          dsimp only [U, f11H] at hvU; dsimp only [f11M] at hvM
          have hvU' := of_decide_eq_true hvU
          have hvM' := of_decide_eq_false hvM
          have hvLow : v.val < 5 * (n - 1) := by omega
          obtain ⟨u, huLow, hadj⟩ := f11_low_stays_low (by omega : n - 1 ≤ n) hvLow
          exact ⟨u, by dsimp [U, f11H]; simp [huLow], hadj,
            by dsimp [f11M]; rw [decide_eq_false (by omega)]⟩
    have hSup : vsetSub (f11M n) (attractor G U pl Z) := by
      intro v hvM
      dsimp only [f11M] at hvM; obtain ⟨hvd, hvm⟩ := of_decide_eq_true hvM
      have hc0 : attrIter G U pl Z 0 (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
        dsimp only [attrIter, Z]
        rw [hcIn, Bool.true_and, Bool.true_and,
          decide_eq_true (by dsimp only [G]; rw [f11_prio_val_at (by omega) (by omega), hp]; simp; omega)]
      have hbU : U (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
        dsimp only [U, f11H]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
      have hb1 : attrIter G U pl Z 1 (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
        rw [attrIter_succ]; dsimp only [attrStep]
        have hnotOwn : ¬ ((G.owner (f11V n (n - 1) 1 (by omega) (by omega)) == pl) = true) := by
          dsimp only [G, friedmann11Game, f11Owner]
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega), hpl]
          dsimp only [f11LevelOpp]; cases f11LevelPlayer (n - 1) <;> simp
        rw [hbU, Bool.true_and, Bool.or_eq_true]; right
        rw [f_ite_neg hnotOwn, List.all_eq_true]
        intro u _
        cases huU : U u with
        | false => simp
        | true =>
            cases hadj : G.adj (f11V n (n - 1) 1 (by omega) (by omega)) u with
            | false => simp
            | true =>
                dsimp only [U, f11H] at huU
                have huU' := of_decide_eq_true huU
                dsimp only [G, friedmann11Game, f11Adj] at hadj
                rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
                have huDiv : u.val / 5 ≤ n - 1 := by omega
                by_cases hsame : n - 1 = u.val / 5
                · simp [hsame] at hadj
                  have hu2 : u = f11V n (n - 1) 2 (by omega) (by omega) :=
                    Fin.ext (by have : u.val % 5 = 2 := hadj; dsimp [f11V]; omega)
                  rw [hu2, hc0]; simp
                · by_cases hd : n - 1 = u.val / 5 + 1
                  · simp [hd] at hadj; omega
                  · have hne2 : (u.val / 5 == n - 1 + 1) = false := beq_false_of_ne (by omega)
                    simp [hsame, hne2, hd] at hadj
      rcases (by omega : v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 2) with hm0 | hm1 | hm2
      · rw [show v = f11V n (n - 1) 0 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
        refine mem_attractor_of_attrIter G U pl Z (by omega : 2 ≤ 5 * n + 1) ?_
        rw [attrIter_succ]; dsimp only [attrStep]
        have haU : U (f11V n (n - 1) 0 (by omega) (by omega)) = true := by
          dsimp only [U, f11H]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
        have haOwn : (G.owner (f11V n (n - 1) 0 (by omega) (by omega)) == pl) = true := by
          dsimp only [G, friedmann11Game, f11Owner]
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp [hpl]
        rw [haU, Bool.true_and, Bool.or_eq_true]; right; rw [f_ite_pos haOwn]
        refine List.any_eq_true.mpr ⟨f11V n (n - 1) 1 (by omega) (by omega), List.mem_finRange _, ?_⟩
        have hadj01 : G.adj (f11V n (n - 1) 0 (by omega) (by omega))
            (f11V n (n - 1) 1 (by omega) (by omega)) = true := by
          dsimp only [G, friedmann11Game, f11Adj]
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
            f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
        rw [hbU, hb1, hadj01]; rfl
      · rw [show v = f11V n (n - 1) 1 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
        exact mem_attractor_of_attrIter G U pl Z (by omega : 1 ≤ 5 * n + 1) hb1
      · rw [show v = f11V n (n - 1) 2 (by omega) (by omega) from Fin.ext (by dsimp [f11V]; omega)]
        exact mem_attractor_of_attrIter G U pl Z (Nat.zero_le _) hc0
    funext v
    cases hvA : attractor G U pl Z v with
    | false =>
        cases hvM : f11M n v with
        | false => rfl
        | true => rw [hSup v hvM] at hvA; cases hvA
    | true => exact (hSub v hvA).symm
  refine ⟨hAtt, ?_⟩
  rw [hAtt]; funext v; dsimp only [vsetDiff, U, f11H, f11M, f11SubG]
  by_cases hlow : v.val < 5 * (n - 1)
  · simp [hlow]; omega
  · simp [hlow]

/-- Second attractor in `H_n` (`n ≥ 2`): `Attr_{p_{n-1}}(H_n, G_{n-1}) = G_{n-1}`, leaving `M_n`. -/
theorem f11_H_B {n : Nat} (hn : 2 ≤ n) :
    let G := friedmann11Game n
    let U := f11H n
    let pl := f11LevelPlayer (n - 1)
    attractor G U pl (f11SubG n (n - 1)) = f11SubG n (n - 1) ∧
    vsetDiff U (attractor G U pl (f11SubG n (n - 1))) = f11M n := by
  intro G U pl
  have hAtt : attractor G U pl (f11SubG n (n - 1)) = f11SubG n (n - 1) := by
    have hSub : vsetSub (attractor G U pl (f11SubG n (n - 1))) (f11SubG n (n - 1)) := by
      refine attractor_sub_of_closed G U pl (f11SubG n (n - 1)) (f11SubG n (n - 1))
        (fun _ _ h => h) ?_
      refine attrStep_closed_of_escape G U pl (f11SubG n (n - 1)) ?_ ?_
      · intro v hvU hvG hown u huU hadj
        dsimp only [U, f11H] at hvU; dsimp only [f11SubG] at hvG ⊢
        have hvU' := of_decide_eq_true hvU
        have hvG' := of_decide_eq_false hvG
        have hvTop : v.val / 5 = n - 1 ∧ v.val % 5 < 3 := by omega
        have hv1 : v.val % 5 = 1 := by
          dsimp only [G, friedmann11Game, f11Owner] at hown
          by_cases hm0 : v.val % 5 = 0
          · have hq : (v.val % 5 == 0 || v.val % 5 == 2) = true := by simp [hm0]
            rw [hq, f_ite_pos rfl, hvTop.1] at hown
            dsimp only [pl, f11LevelOpp] at hown
            cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hown
          · by_cases hm2 : v.val % 5 = 2
            · have hq : (v.val % 5 == 0 || v.val % 5 == 2) = true := by simp [hm2]
              rw [hq, f_ite_pos rfl, hvTop.1] at hown
              dsimp only [pl, f11LevelOpp] at hown
              cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hown
            · omega
        dsimp only [G, friedmann11Game, f11Adj] at hadj
        have huLt := u.isLt
        by_cases hsame : v.val / 5 = u.val / 5
        · simp [show ¬ u.val < 5 * (n - 1) by omega]
        · simp [hsame, hv1] at hadj
          omega
      · intro v hvU hvG hown
        dsimp only [U, f11H] at hvU; dsimp only [f11SubG] at hvG
        have hvU' := of_decide_eq_true hvU
        have hvG' := of_decide_eq_false hvG
        have hvTop : v.val / 5 = n - 1 ∧ v.val % 5 < 3 := by omega
        have hm02 : v.val % 5 = 0 ∨ v.val % 5 = 2 := by
          dsimp only [G, friedmann11Game, f11Owner] at hown
          by_cases hm1 : v.val % 5 = 1
          · have hf : (v.val % 5 == 0 || v.val % 5 == 2) = false := by simp [hm1]
            rw [hf, f_ite_neg Bool.false_ne_true, hvTop.1] at hown
            dsimp only [pl] at hown
            cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hown
          · omega
        refine ⟨f11V n (n - 1) 1 (by omega) (by omega), ?_, ?_, ?_⟩
        · dsimp only [U, f11H]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
        · dsimp only [G, friedmann11Game, f11Adj]
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
          rcases hm02 with h0 | h2 <;> simp [hvTop.1, *]
        · dsimp only [f11SubG, f11V]; simp [show ¬ 5 * (n - 1) + 1 < 5 * (n - 1) by omega]
    funext v
    cases hvG : f11SubG n (n - 1) v with
    | false =>
        cases hAv : attractor G U pl (f11SubG n (n - 1)) v with
        | false => rfl
        | true => rw [hSub v hAv] at hvG; cases hvG
    | true =>
        refine mem_attractor_of_attrIter G U pl (f11SubG n (n - 1)) (Nat.zero_le _) ?_
        dsimp only [attrIter]
        have hvU : U v = true := by
          dsimp only [f11SubG] at hvG; dsimp only [U, f11H]; simp [of_decide_eq_true hvG]
        rw [hvU, hvG]; rfl
  refine ⟨hAtt, ?_⟩
  rw [hAtt]; funext v; dsimp only [vsetDiff, U, f11H, f11SubG, f11M]
  by_cases hlow : v.val < 5 * (n - 1)
  · simp [hlow]; omega
  · simp [hlow]

/-- For `n = 1`, `Attr_{q_0}(G_1, M_1)` covers all of `G_1`, leaving `∅`. -/
theorem f11_G1_B :
    let G := friedmann11Game 1
    let U : VSet 5 := fun _ => true
    let pl := f11LevelOpp 0
    attractor G U pl (f11M 1) = U ∧ vsetDiff U (attractor G U pl (f11M 1)) = (fun _ => false) := by
  intro G U pl
  have hAtt : attractor G U pl (f11M 1) = U := by
    have hdec : ∀ v : Fin 5, attrIter G U pl (f11M 1) 2 v = true := by decide
    funext v
    exact mem_attractor_of_attrIter G U pl (f11M 1) (by omega) (hdec v)
  refine ⟨hAtt, ?_⟩
  rw [hAtt]; funext v; simp [vsetDiff, U]

/-- For `n = 2`, `Attr_{q_1}(G_2, M_2)` covers all of `G_2`, leaving `∅`. -/
theorem f11_G2_B :
    let G := friedmann11Game 2
    let U : VSet 10 := fun _ => true
    let pl := f11LevelOpp 1
    attractor G U pl (f11M 2) = U ∧ vsetDiff U (attractor G U pl (f11M 2)) = (fun _ => false) := by
  intro G U pl
  have hAtt : attractor G U pl (f11M 2) = U := by
    have hdec : ∀ v : Fin 10, attrIter G U pl (f11M 2) 4 v = true := by decide
    funext v
    exact mem_attractor_of_attrIter G U pl (f11M 2) (by omega) (hdec v)
  refine ⟨hAtt, ?_⟩
  rw [hAtt]; funext v; simp [vsetDiff, U]

/-- For `n ≥ 3`, `Attr_{q_{n-1}}(G_n, M_n)` is the exact complement of `f11K n = {c_{n-2}} ∪ G_{n-2}`. -/
theorem f11_G_B_ge3 {n : Nat} (hn : 3 ≤ n) :
    let G := friedmann11Game n
    let U : VSet (5 * n) := fun _ => true
    let pl := f11LevelOpp (n - 1)
    vsetDiff U (attractor G U pl (f11M n)) = f11K n := by
  intro G U pl
  have hSub : vsetSub (attractor G U pl (f11M n)) (fun v => !f11K n v) := by
    refine attractor_sub_of_closed G U pl (f11M n) (fun v => !f11K n v) ?_ ?_
    · intro v _ hvM
      dsimp only [f11M] at hvM; have hvM' := of_decide_eq_true hvM
      dsimp only [f11K]; rw [decide_eq_false (by omega)]; rfl
    · refine attrStep_closed_of_escape G U pl (fun v => !f11K n v) ?_ ?_
      · intro v _ hvK hown u _ hadj
        dsimp only [f11K] at hvK ⊢
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hvK
        rcases hvK with hvLow | hvc
        · by_cases htop : v.val / 5 = n - 3 ∧ v.val % 5 = 1
          · dsimp only [G, friedmann11Game, f11Owner] at hown
            have hf : (v.val % 5 == 0 || v.val % 5 == 2) = false := by simp [htop.2]
            rw [hf, f_ite_neg Bool.false_ne_true, htop.1] at hown
            have hcon : f11LevelPlayer (n - 3) = f11LevelPlayer (n - 1) := by
              rw [show n - 1 = (n - 3) + 2 by omega, f11LevelPlayer_succ, f11LevelOpp_succ]
            rw [hcon] at hown; dsimp only [pl, f11LevelOpp] at hown
            cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hown
          · dsimp only [G, friedmann11Game, f11Adj] at hadj
            have huLow : u.val < 5 * (n - 2) := by
              by_cases hsame : v.val / 5 = u.val / 5
              · omega
              · by_cases hup : u.val / 5 = v.val / 5 + 1
                · have hv1 : v.val % 5 = 1 := by
                    simp [hup] at hadj; exact hadj.1
                  omega
                · simp [hsame, hup] at hadj; have := hadj.1; omega
            simp [huLow]
        · dsimp only [G, friedmann11Game, f11Owner] at hown
          have hd : v.val / 5 = n - 2 := by omega
          have hm : v.val % 5 = 2 := by omega
          have hq : (v.val % 5 == 0 || v.val % 5 == 2) = true := by simp [hm]
          rw [hq, f_ite_pos rfl, hd] at hown
          have hne : f11LevelOpp (n - 2) = f11LevelPlayer (n - 1) := by
            rw [show n - 1 = (n - 2) + 1 by omega, f11LevelPlayer_succ]
          rw [hne] at hown; dsimp only [pl, f11LevelOpp] at hown
          cases hlp : f11LevelPlayer (n - 1) <;> simp [hlp] at hown
      · intro v _ hvK _
        dsimp only [f11K] at hvK
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hvK
        rcases hvK with hvLow | hvc
        · obtain ⟨u, huLow, hadj⟩ := f11_low_stays_low (by omega : n - 2 ≤ n) hvLow
          exact ⟨u, rfl, hadj, by dsimp [f11K]; simp [huLow]⟩
        · refine ⟨f11V n (n - 3) 3 (by omega) (by omega), rfl, ?_, ?_⟩
          · dsimp only [G, friedmann11Game, f11Adj]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
              show v.val / 5 = n - 2 by omega, show v.val % 5 = 2 by omega]
            have hne1 : (n - 2 == n - 3) = false := beq_false_of_ne (by omega)
            have hne2 : (n - 3 == n - 2 + 1) = false := beq_false_of_ne (by omega)
            have heq3 : (n - 2 == n - 3 + 1) = true := beq_iff_eq.mpr (by omega)
            simp [hne1, hne2, heq3]
          · dsimp only [f11K, f11V]; simp [show 5 * (n - 3) + 3 < 5 * (n - 2) by omega]
  have hSup : ∀ v : Fin (5 * n), f11K n v = false → attractor G U pl (f11M n) v = true := by
    have hM0 : ∀ off : Nat, ∀ _ho : off < 3,
        attrIter G U pl (f11M n) 0 (f11V n (n - 1) off (by omega) (by omega)) = true := by
      intro off ho; dsimp only [attrIter, U, f11M]
      rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp [ho]
    have hd1 : attrIter G U pl (f11M n) 1 (f11V n (n - 1) 3 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hnot : ¬ ((G.owner (f11V n (n - 1) 3 (by omega) (by omega)) == pl) = true) := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        dsimp only [pl, f11LevelOpp]; cases f11LevelPlayer (n - 1) <;> simp
      rw [f_ite_neg hnot, List.all_eq_true]; intro u _
      cases hadj : G.adj (f11V n (n - 1) 3 (by omega) (by omega)) u with
      | false => simp
      | true =>
          dsimp only [G, friedmann11Game, f11Adj] at hadj
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
          have huLt := u.isLt
          have hnotUp : ¬ u.val / 5 = (n - 1) + 1 := by omega
          by_cases hsame : n - 1 = u.val / 5
          · simp [hsame] at hadj
            rcases hadj with hm1 | hm2
            · rw [show u = f11V n (n - 1) 1 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega), hM0 1 (by omega)]; simp
            · rw [show u = f11V n (n - 1) 2 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega), hM0 2 (by omega)]; simp
          · simp [hsame, hnotUp] at hadj
    have he2 : attrIter G U pl (f11M n) 2 (f11V n (n - 1) 4 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hnot : ¬ ((G.owner (f11V n (n - 1) 4 (by omega) (by omega)) == pl) = true) := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        dsimp only [pl, f11LevelOpp]; cases f11LevelPlayer (n - 1) <;> simp
      rw [f_ite_neg hnot, List.all_eq_true]; intro u _
      cases hadj : G.adj (f11V n (n - 1) 4 (by omega) (by omega)) u with
      | false => simp
      | true =>
          dsimp only [G, friedmann11Game, f11Adj] at hadj
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
          have huLt := u.isLt
          have hnotUp : ¬ u.val / 5 = (n - 1) + 1 := by omega
          by_cases hsame : n - 1 = u.val / 5
          · simp [hsame] at hadj
            rcases hadj with hm1 | hm3
            · rw [show u = f11V n (n - 1) 1 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega),
                attrIter_mono G U pl (f11M n) (Nat.le_succ 0) _ (hM0 1 (by omega))]; simp
            · rw [show u = f11V n (n - 1) 3 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega), hd1]; simp
          · simp [hsame, hnotUp] at hadj
    have hbPrev2 : attrIter G U pl (f11M n) 2 (f11V n (n - 2) 1 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hown : (G.owner (f11V n (n - 2) 1 (by omega) (by omega)) == pl) = true := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [pl, show n - 1 = (n - 2) + 1 by omega, f11LevelOpp_succ]
      rw [f_ite_pos hown]
      refine List.any_eq_true.mpr ⟨f11V n (n - 1) 3 (by omega) (by omega), List.mem_finRange _, ?_⟩
      have hadj : G.adj (f11V n (n - 2) 1 (by omega) (by omega))
          (f11V n (n - 1) 3 (by omega) (by omega)) = true := by
        dsimp only [G, friedmann11Game, f11Adj]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
          f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [show n - 1 = (n - 2) + 1 by omega]
      rw [hd1, hadj]; rfl
    have hdPrev3 : attrIter G U pl (f11M n) 3 (f11V n (n - 2) 3 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hown : (G.owner (f11V n (n - 2) 3 (by omega) (by omega)) == pl) = true := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [pl, show n - 1 = (n - 2) + 1 by omega, f11LevelOpp_succ]
      rw [f_ite_pos hown]
      refine List.any_eq_true.mpr ⟨f11V n (n - 2) 1 (by omega) (by omega), List.mem_finRange _, ?_⟩
      have hadj : G.adj (f11V n (n - 2) 3 (by omega) (by omega))
          (f11V n (n - 2) 1 (by omega) (by omega)) = true := by
        dsimp only [G, friedmann11Game, f11Adj]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
          f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
      rw [hbPrev2, hadj]; rfl
    have hePrev3 : attrIter G U pl (f11M n) 3 (f11V n (n - 2) 4 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hown : (G.owner (f11V n (n - 2) 4 (by omega) (by omega)) == pl) = true := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [pl, show n - 1 = (n - 2) + 1 by omega, f11LevelOpp_succ]
      rw [f_ite_pos hown]
      refine List.any_eq_true.mpr ⟨f11V n (n - 2) 1 (by omega) (by omega), List.mem_finRange _, ?_⟩
      have hadj : G.adj (f11V n (n - 2) 4 (by omega) (by omega))
          (f11V n (n - 2) 1 (by omega) (by omega)) = true := by
        dsimp only [G, friedmann11Game, f11Adj]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega),
          f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
      rw [hbPrev2, hadj]; rfl
    have haPrev4 : attrIter G U pl (f11M n) 4 (f11V n (n - 2) 0 (by omega) (by omega)) = true := by
      rw [attrIter_succ]; dsimp only [attrStep, U]
      rw [Bool.true_and, Bool.or_eq_true]; right
      have hnot : ¬ ((G.owner (f11V n (n - 2) 0 (by omega) (by omega)) == pl) = true) := by
        dsimp only [G, friedmann11Game, f11Owner]
        rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
        simp [pl, show n - 1 = (n - 2) + 1 by omega, f11LevelOpp_succ]
        dsimp only [f11LevelOpp]; cases f11LevelPlayer (n - 2) <;> simp
      rw [f_ite_neg hnot, List.all_eq_true]; intro u _
      cases hadj : G.adj (f11V n (n - 2) 0 (by omega) (by omega)) u with
      | false => simp
      | true =>
          dsimp only [G, friedmann11Game, f11Adj] at hadj
          rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
          by_cases hsame : n - 2 = u.val / 5
          · simp [hsame] at hadj
            rcases hadj with hm1 | hm3
            · rw [show u = f11V n (n - 2) 1 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega),
                attrIter_mono G U pl (f11M n) (Nat.le_succ 2) _ hbPrev2]; simp
            · rw [show u = f11V n (n - 2) 3 (by omega) (by omega) from
                  Fin.ext (by dsimp [f11V]; omega), hdPrev3]; simp
          · have hnotUp : ¬ u.val / 5 = (n - 2) + 1 := by
              by_cases hc : u.val / 5 = (n - 2) + 1
              · simp [hc] at hadj
              · exact hc
            simp [hsame, hnotUp] at hadj
    intro v hvK
    dsimp only [f11K] at hvK
    have hvK' := of_decide_eq_false hvK
    have hvLt := v.isLt
    have hcases : (v.val / 5 = n - 1 ∧ (v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 2 ∨
        v.val % 5 = 3 ∨ v.val % 5 = 4)) ∨
        (v.val / 5 = n - 2 ∧ (v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 3 ∨ v.val % 5 = 4)) := by
      have hmod := Nat.mod_lt v.val (by omega : 0 < 5); omega
    have hV : ∀ i o (hi : i < n) (ho : o < 5), v.val / 5 = i → v.val % 5 = o →
        v = f11V n i o hi ho := fun _ _ _ _ _ _ => Fin.ext (by dsimp [f11V]; omega)
    let mA := fun {k : Nat} {x : Fin (5 * n)} => mem_attractor_of_attrIter G U pl (f11M n) (k := k) (v := x)
    rcases hcases with ⟨hvd, hm⟩ | ⟨hvd, hm⟩
    · rcases hm with h0 | h1 | h2 | h3 | h4
      · rw [hV _ 0 (by omega) (by omega) hvd h0]; exact mA (Nat.zero_le _) (hM0 0 (by omega))
      · rw [hV _ 1 (by omega) (by omega) hvd h1]; exact mA (Nat.zero_le _) (hM0 1 (by omega))
      · rw [hV _ 2 (by omega) (by omega) hvd h2]; exact mA (Nat.zero_le _) (hM0 2 (by omega))
      · rw [hV _ 3 (by omega) (by omega) hvd h3]; exact mA (by omega) hd1
      · rw [hV _ 4 (by omega) (by omega) hvd h4]; exact mA (by omega) he2
    · rcases hm with h0 | h1 | h3 | h4
      · rw [hV _ 0 (by omega) (by omega) hvd h0]; exact mA (by omega) haPrev4
      · rw [hV _ 1 (by omega) (by omega) hvd h1]; exact mA (by omega) hbPrev2
      · rw [hV _ 3 (by omega) (by omega) hvd h3]; exact mA (by omega) hdPrev3
      · rw [hV _ 4 (by omega) (by omega) hvd h4]; exact mA (by omega) hePrev3
  funext v
  dsimp only [vsetDiff, U]
  cases hvK : f11K n v with
  | true =>
      have hA : attractor G U pl (f11M n) v = false := by
        cases hAv : attractor G U pl (f11M n) v with
        | false => rfl
        | true => have := hSub v hAv; dsimp only at this; rw [hvK] at this; cases this
      rw [hA]; rfl
  | false => rw [hSup v hvK]; rfl

/-- First attractor in `K_n` (`n ≥ 3`): `Attr_{p_{n-1}}(K_n, {c_{n-2}}) = {c_{n-2}}`, leaving `G_{n-2}`. -/
theorem f11_K_A1 {n : Nat} (hn : 3 ≤ n) :
    let G := friedmann11Game n
    let U := f11K n
    let p := maxPrioInVSet G U
    let pl := p % 2 == 1
    let Z : VSet (5 * n) := fun v => U v && decide ((G.prio v).val = p)
    p = 3 * n - 2 ∧ pl = f11LevelPlayer (n - 1) ∧
    attractor G U pl Z = (fun v => decide (v.val = 5 * (n - 2) + 2)) ∧
    vsetDiff U (attractor G U pl Z) = f11SubG n (n - 2) := by
  intro G U p pl Z
  have hcIn : U (f11V n (n - 2) 2 (by omega) (by omega)) = true := by
    dsimp only [U, f11K, f11V]; simp
  have hp : p = 3 * n - 2 := by
    refine maxPrioInVSet_eq_of (z := f11V n (n - 2) 2 (by omega) (by omega)) hcIn ?_ ?_
    · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
      rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp; omega
    · intro v hv
      dsimp only [U, f11K] at hv
      rcases of_decide_eq_true hv with hlow | hceq
      · have hdiv : v.val / 5 + 1 ≤ n - 2 := by omega
        dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
        split
        · omega
        · split <;> omega
      · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
        rw [(by omega : v.val / 5 = n - 2), (by omega : v.val % 5 = 2)]; simp; omega
  have hpl : pl = f11LevelPlayer (n - 1) := by
    dsimp only [pl]; rw [hp, show n - 1 = (n - 2) + 1 by omega, f11LevelPlayer_succ]
    dsimp only [f11LevelOpp, f11LevelPlayer]
    rw [show 3 * (n - 2 + 1) + 2 = (3 * n - 2) + 1 by omega, ← parity_eq_not_succ]
  have hAtt : attractor G U pl Z = fun v => decide (v.val = 5 * (n - 2) + 2) := by
    let Cset : VSet (5 * n) := fun v => decide (v.val = 5 * (n - 2) + 2)
    have hSub : vsetSub (attractor G U pl Z) Cset := by
      refine attractor_sub_of_closed G U pl Z Cset ?_ ?_
      · intro v hvU hvZ
        dsimp only [Z] at hvZ
        have hvP : (G.prio v).val = 3 * n - 2 :=
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hvZ).2).trans hp
        dsimp only [U, f11K] at hvU
        rcases of_decide_eq_true hvU with hlow | hceq
        · have hdiv : v.val / 5 + 1 ≤ n - 2 := by omega
          dsimp only [G, friedmann11Game, f11Prio, f11PrioVal] at hvP
          split at hvP
          · omega
          · split at hvP <;> omega
        · exact decide_eq_true hceq
      · refine attrStep_closed_of_escape G U pl Cset ?_ ?_
        · intro v hvU hvC _ u huU hadj
          dsimp only [U, f11K] at hvU huU; dsimp only [Cset] at hvC ⊢
          have hvU' := of_decide_eq_true hvU
          have hvC' := of_decide_eq_false hvC
          have hvLow : v.val < 5 * (n - 2) := by omega
          by_cases huc : u.val = 5 * (n - 2) + 2
          · dsimp only [G, friedmann11Game, f11Adj] at hadj
            have hne1 : ¬ v.val / 5 = u.val / 5 := by omega
            have hne2 : ¬ v.val / 5 = u.val / 5 + 1 := by omega
            by_cases hup : u.val / 5 = v.val / 5 + 1
            · simp [hup, (by omega : u.val % 5 = 2)] at hadj
            · simp [hne1, hup, hne2] at hadj
          · simp [huc]
        · intro v hvU hvC _
          dsimp only [U, f11K] at hvU; dsimp only [Cset] at hvC
          have hvU' := of_decide_eq_true hvU
          have hvC' := of_decide_eq_false hvC
          have hvLow : v.val < 5 * (n - 2) := by omega
          obtain ⟨u, huLow, hadj⟩ := f11_low_stays_low (by omega : n - 2 ≤ n) hvLow
          exact ⟨u, by dsimp [U, f11K]; simp [huLow], hadj,
            by dsimp [Cset]; rw [decide_eq_false (by omega)]⟩
    funext v
    cases hvC : decide (v.val = 5 * (n - 2) + 2) with
    | false =>
        cases hAv : attractor G U pl Z v with
        | false => rfl
        | true => have h1 := hSub v hAv; dsimp only [Cset] at h1; rw [hvC] at h1; cases h1
    | true =>
        rw [show v = f11V n (n - 2) 2 (by omega) (by omega) from
          Fin.ext (by dsimp [f11V]; exact of_decide_eq_true hvC)]
        refine mem_attractor_of_attrIter G U pl Z (Nat.zero_le _) ?_
        dsimp only [attrIter, Z]
        rw [hcIn, Bool.true_and, Bool.true_and,
          decide_eq_true (by dsimp only [G]; rw [f11_prio_val_at (by omega) (by omega), hp]; simp; omega)]
  refine ⟨hp, hpl, hAtt, ?_⟩
  rw [hAtt]; funext v; dsimp only [vsetDiff, U, f11K, f11SubG]
  by_cases hlow : v.val < 5 * (n - 2)
  · simp [hlow]; omega
  · simp [hlow]

/-- Second attractor in `K_n` (`n ≥ 3`): `Attr_{q_{n-1}}(K_n, G_{n-2}) = K_n`, leaving `∅`. -/
theorem f11_K_B {n : Nat} (hn : 3 ≤ n) :
    let G := friedmann11Game n
    let U := f11K n
    let pl := f11LevelOpp (n - 1)
    attractor G U pl (f11SubG n (n - 2)) = U ∧
    vsetDiff U (attractor G U pl (f11SubG n (n - 2))) = (fun _ => false) := by
  intro G U pl
  have hAtt : attractor G U pl (f11SubG n (n - 2)) = U := by
    funext v
    cases hvU : U v with
    | false =>
        cases hAv : attractor G U pl (f11SubG n (n - 2)) v with
        | false => rfl
        | true =>
            have := attrIter_sub_U G U pl (f11SubG n (n - 2)) (5 * n + 1) v hAv
            rw [hvU] at this; cases this
    | true =>
        dsimp only [U, f11K] at hvU
        rcases of_decide_eq_true hvU with hlow | hceq
        · refine mem_attractor_of_attrIter G U pl (f11SubG n (n - 2)) (Nat.zero_le _) ?_
          dsimp only [attrIter, U, f11K, f11SubG]; simp [hlow]
        · rw [show v = f11V n (n - 2) 2 (by omega) (by omega) from
              Fin.ext (by dsimp [f11V]; exact hceq)]
          refine mem_attractor_of_attrIter G U pl (f11SubG n (n - 2)) (by omega : 1 ≤ 5 * n + 1) ?_
          rw [attrIter_succ]; dsimp only [attrStep]
          have hcU : U (f11V n (n - 2) 2 (by omega) (by omega)) = true := by
            dsimp only [U, f11K, f11V]; simp
          have hnotOwn :
              ¬ ((G.owner (f11V n (n - 2) 2 (by omega) (by omega)) == pl) = true) := by
            dsimp only [G, friedmann11Game, f11Owner]
            rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]
            simp [pl, show n - 1 = (n - 2) + 1 by omega, f11LevelOpp_succ]
            dsimp only [f11LevelOpp]; cases f11LevelPlayer (n - 2) <;> simp
          rw [hcU, Bool.true_and, Bool.or_eq_true]; right
          rw [f_ite_neg hnotOwn, List.all_eq_true]; intro u _
          cases huU : U u with
          | false => simp
          | true =>
              cases hadj : G.adj (f11V n (n - 2) 2 (by omega) (by omega)) u with
              | false => simp
              | true =>
                  dsimp only [U, f11K] at huU
                  rcases of_decide_eq_true huU with hulow | huc
                  · have hu0 : attrIter G U pl (f11SubG n (n - 2)) 0 u = true := by
                      dsimp only [attrIter, U, f11K, f11SubG]; simp [hulow]
                    rw [hu0]; simp
                  · dsimp only [G, friedmann11Game, f11Adj] at hadj
                    rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)] at hadj
                    simp [(by omega : u.val / 5 = n - 2), (by omega : u.val % 5 = 2)] at hadj
  refine ⟨hAtt, ?_⟩
  rw [hAtt]; funext v; simp [vsetDiff]

/-! ## Section 4: Exact Fibonacci Call Counts & Unconditional Exponential Lower Bound -/

/-- Standard Fibonacci sequence (`fib 0 = 0`, `fib 1 = 1`, `fib 2 = 1`, `fib 3 = 2`, ...). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Exact recurrence identity for `fib (n + 2)`. -/
theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-- Target exact call-count specification for `friedmann11Game n` (`n ≥ 1`):
`totalCalls = 5 * fib (n + 2) - 6`, `nonemptyCalls = 3 * fib (n + 2) - 4`, `emptyCalls = 2 * fib (n + 2) - 2`. -/
def f11ExpectedStats (n : Nat) : ZielonkaStats :=
  ⟨5 * fib (n + 2) - 6, 3 * fib (n + 2) - 4, 2 * fib (n + 2) - 2⟩

/-- Helper showing `fib (n + 2) ≥ 2` for all `n ≥ 1`. -/
theorem two_le_fib_add_two {n : Nat} (hn : 1 ≤ n) : 2 ≤ fib (n + 2) := by
  have haux : ∀ m : Nat, 2 ≤ fib (m + 3) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 3 = (m + 2) + 2 by omega, fib_succ_succ, show m + 2 + 1 = m + 3 by omega]; omega
  exact (show n + 2 = n - 1 + 3 by omega) ▸ haux (n - 1)

/-- Exact theorem characterizing the winning regions and recursive call-tree statistics of
`zielonkaWithStats (friedmann11Game n) b (fun _ => true)` for every `n ≥ 1` and `b ≥ 5 * n`. -/
theorem friedmann11_stats_strong :
    ∀ n : Nat, 1 ≤ n → ∀ b : Nat, 5 * n ≤ b →
      (zielonkaWithStats (friedmann11Game n) b (fun _ => true)).1.winFor (f11LevelOpp (n - 1)) =
        (fun _ => true) ∧
      (zielonkaWithStats (friedmann11Game n) b (fun _ => true)).1.winFor (f11LevelPlayer (n - 1)) =
        (fun _ => false) ∧
      (zielonkaWithStats (friedmann11Game n) b (fun _ => true)).2 = f11ExpectedStats n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn b hb
      let G := friedmann11Game n
      let U : VSet (5 * n) := fun _ => true
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hb' : 5 * n - 1 ≤ b' := by omega
      by_cases hn1 : n = 1
      · subst hn1
        have hfU : (List.finRange 5).find? (fun _ : Fin 5 => true) = some ⟨0, by omega⟩ := rfl
        have hA1 := f11_diff_A1 (n := 1) (Nat.le_refl 1)
        have hH1 : f11H 1 = f11M 1 := by
          funext v; simp only [f11H, f11M]
          have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 := by omega
          rcases this with h | h | h | h | h <;> simp [h]
        have hp : maxPrioInVSet (friedmann11Game 1) (fun _ => true) = 5 :=
          friedmann11Game_maxPrio (Nat.le_refl 1)
        have hpl : (maxPrioInVSet (friedmann11Game 1) (fun _ => true) % 2 == 1) =
            f11LevelPlayer 0 := by rw [hp]; rfl
        have hU1Eq : vsetDiff (fun _ : Fin 5 => true)
            (attractor (friedmann11Game 1) (fun _ => true) (f11LevelPlayer 0)
              (fun v => true && decide (((friedmann11Game 1).prio v).val =
                maxPrioInVSet (friedmann11Game 1) (fun _ => true)))) = f11M 1 := by
          rw [← hpl]; exact hA1.trans hH1
        have hSM := f11_solve_M (n := 1) (b := b') (Nat.le_refl 1) (by omega)
        have hOppEq : (!f11LevelPlayer 0) = f11LevelOpp 0 := rfl
        have hR1 :
            (zielonkaWithStats (friedmann11Game 1) b' (vsetDiff (fun _ => true)
              (attractor (friedmann11Game 1) (fun _ => true) (f11LevelPlayer 0)
                (fun v => true && decide (((friedmann11Game 1).prio v).val =
                  maxPrioInVSet (friedmann11Game 1) (fun _ => true)))))).1.winFor
              (f11LevelOpp 0) = f11M 1 ∧
            (zielonkaWithStats (friedmann11Game 1) b' (vsetDiff (fun _ => true)
              (attractor (friedmann11Game 1) (fun _ => true) (f11LevelPlayer 0)
                (fun v => true && decide (((friedmann11Game 1).prio v).val =
                  maxPrioInVSet (friedmann11Game 1) (fun _ => true)))))).2 = ⟨2, 1, 1⟩ := by
          rw [hU1Eq]; exact ⟨hSM.1, hSM.2.2⟩
        have hcIn : f11M 1 ⟨2, by omega⟩ = true := by simp [f11M]
        have hfOpp : ∃ w₀,
            (List.finRange 5).find? ((zielonkaWithStats (friedmann11Game 1) b'
              (vsetDiff (fun _ => true)
                (attractor (friedmann11Game 1) (fun _ => true)
                  (maxPrioInVSet (friedmann11Game 1) (fun _ => true) % 2 == 1)
                  (fun v => true && decide (((friedmann11Game 1).prio v).val =
                    maxPrioInVSet (friedmann11Game 1) (fun _ => true)))))).1.winFor
              (!(maxPrioInVSet (friedmann11Game 1) (fun _ => true) % 2 == 1))) = some w₀ := by
          rw [hpl, hOppEq, hR1.1]
          cases hc : (List.finRange 5).find? (f11M 1) with
          | some w => exact ⟨w, rfl⟩
          | none => have := find?_fin_none hc ⟨2, by omega⟩; rw [hcIn] at this; cases this
        have hStep := zielonkaWithStats_step_some (friedmann11Game 1) b' (fun _ => true)
          hfU hfOpp.choose_spec
        rw [hpl, hOppEq] at hStep
        have hBG := f11_G1_B
        have hU2Eq :
            vsetDiff (fun _ : Fin 5 => true)
              (attractor (friedmann11Game 1) (fun _ => true) (f11LevelOpp 0)
                ((zielonkaWithStats (friedmann11Game 1) b' (vsetDiff (fun _ => true)
                  (attractor (friedmann11Game 1) (fun _ => true) (f11LevelPlayer 0)
                    (fun v => true && decide (((friedmann11Game 1).prio v).val =
                      maxPrioInVSet (friedmann11Game 1) (fun _ => true)))))).1.winFor
                  (f11LevelOpp 0))) = (fun _ => false) := by rw [hR1.1]; exact hBG.2
        have hBEq :
            attractor (friedmann11Game 1) (fun _ => true) (f11LevelOpp 0)
              ((zielonkaWithStats (friedmann11Game 1) b' (vsetDiff (fun _ => true)
                (attractor (friedmann11Game 1) (fun _ => true) (f11LevelPlayer 0)
                  (fun v => true && decide (((friedmann11Game 1).prio v).val =
                    maxPrioInVSet (friedmann11Game 1) (fun _ => true)))))).1.winFor
                (f11LevelOpp 0)) = (fun _ => true) := by rw [hR1.1]; exact hBG.1
        have hEm := zielonkaWithStats_empty (friedmann11Game 1) b'
        have hR2pl : (zielonkaWithStats (friedmann11Game 1) b' (fun _ => false)).1.winFor
            (f11LevelPlayer 0) = (fun _ => false) := by
          cases f11LevelPlayer 0 with | false => exact hEm.1 | true => exact hEm.2.1
        have hR2opp : (zielonkaWithStats (friedmann11Game 1) b' (fun _ => false)).1.winFor
            (f11LevelOpp 0) = (fun _ => false) := by
          cases f11LevelOpp 0 with | false => exact hEm.1 | true => exact hEm.2.1
        rw [hU2Eq, hBEq, hR1.2, hEm.2.2, hR2pl, hR2opp] at hStep
        have hUuni : vsetUnion (fun _ : Fin 5 => false) (fun _ : Fin 5 => true) =
            (fun _ : Fin 5 => true) := by funext v; rfl
        rw [hUuni] at hStep
        refine ⟨hStep.2.1, hStep.1, ?_⟩
        rw [hStep.2.2]; decide
      · have hn2 : 2 ≤ n := by omega
        have hSolveH : ∀ bH : Nat, 5 * n - 2 ≤ bH →
            (zielonkaWithStats G bH (f11H n)).1.winFor (f11LevelOpp (n - 1)) = f11M n ∧
            (zielonkaWithStats G bH (f11H n)).1.winFor (f11LevelPlayer (n - 1)) = f11SubG n (n - 1) ∧
            (zielonkaWithStats G bH (f11H n)).2 =
              ZielonkaStats.node2 (f11ExpectedStats (n - 1)) ⟨2, 1, 1⟩ := by
          intro bH hbH
          obtain ⟨bH', rfl⟩ : ∃ bH', bH = bH' + 1 := ⟨bH - 1, by omega⟩
          have hbH' : 5 * (n - 1) ≤ bH' := by omega
          have hcInH : f11H n (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
            dsimp only [f11H]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
          have hfH : ∃ v₀, (List.finRange (5 * n)).find? (f11H n) = some v₀ := by
            cases hc : (List.finRange (5 * n)).find? (f11H n) with
            | some w => exact ⟨w, rfl⟩
            | none =>
                have := find?_fin_none hc (f11V n (n - 1) 2 (by omega) (by omega))
                rw [hcInH] at this; cases this
          have hA2 := f11_H_A2 hn2
          let pH := maxPrioInVSet G (f11H n)
          let plH : Bool := pH % 2 == 1
          have hplH : plH = f11LevelOpp (n - 1) := by
            have hpEq : pH = 3 * n + 1 := by
              refine maxPrioInVSet_eq_of (z := f11V n (n - 1) 2 (by omega) (by omega)) hcInH ?_ ?_
              · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
                rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp; omega
              · intro v hv
                dsimp only [f11H] at hv
                rcases of_decide_eq_true hv with hlow | ⟨hvd, hvm⟩
                · have hdiv : v.val / 5 + 1 ≤ n - 1 := by omega
                  dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
                  split
                  · omega
                  · split <;> omega
                · dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]; rw [hvd]
                  by_cases hm2 : v.val % 5 = 2
                  · simp [hm2]; omega
                  · have hne3 : v.val % 5 ≠ 3 := by omega
                    simp [hm2, hne3]; omega
            dsimp only [plH]; rw [hpEq]; dsimp only [f11LevelOpp, f11LevelPlayer]
            rw [show 3 * (n - 1 + 1) + 2 = (3 * n + 1) + 1 by omega, ← parity_eq_not_succ]
          have hoppH : (!plH) = f11LevelPlayer (n - 1) := by
            rw [hplH]; dsimp only [f11LevelOpp]; exact Bool.not_not _
          have hU1Eq :
              vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))) = f11SubG n (n - 1) := hA2.2
          have hLift := zielonkaWithStats_f11LiftVSet (n := n) (m := n - 1) (by omega) bH' (fun _ => true)
          have ihSub := ih (n - 1) (by omega) (by omega) bH' hbH'
          rw [show n - 1 - 1 = n - 2 by omega] at ihSub
          have hGprev :
              (zielonkaWithStats G bH' (f11SubG n (n - 1))).1.winFor (f11LevelOpp (n - 2)) =
                f11SubG n (n - 1) ∧
              (zielonkaWithStats G bH' (f11SubG n (n - 1))).2 = f11ExpectedStats (n - 1) := by
            rw [f11SubG_eq_lift (n := n) (m := n - 1) (by omega)]
            have hwin :
                (zielonkaWithStats (friedmann11Game n) bH'
                  (f11LiftVSet (by omega : n - 1 ≤ n) (fun _ => true))).1.winFor
                    (f11LevelOpp (n - 2)) =
                  f11LiftVSet (by omega : n - 1 ≤ n)
                    ((zielonkaWithStats (friedmann11Game (n - 1)) bH' (fun _ => true)).1.winFor
                      (f11LevelOpp (n - 2))) := by
              cases f11LevelOpp (n - 2) with
              | false => exact hLift.1
              | true => exact hLift.2.1
            rw [hwin, ihSub.1, hLift.2.2, ihSub.2.2]; exact ⟨rfl, rfl⟩
          have hOppEq : (!plH) = f11LevelOpp (n - 2) := by
            rw [hoppH, show n - 1 = (n - 2) + 1 by omega, f11LevelPlayer_succ]
          have hWopp1 :
              (zielonkaWithStats G bH' (vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))))).1.winFor (!plH) =
                f11SubG n (n - 1) := by rw [hU1Eq, hOppEq]; exact hGprev.1
          have hS1 :
              (zielonkaWithStats G bH' (vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))))).2 =
                f11ExpectedStats (n - 1) := by rw [hU1Eq]; exact hGprev.2
          have hfOppH : ∃ w₀, (List.finRange (5 * n)).find?
              ((zielonkaWithStats G bH' (vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))))).1.winFor (!plH)) =
              some w₀ := by
            rw [hWopp1]
            have h0In : f11SubG n (n - 1) ⟨0, by omega⟩ = true := by
              dsimp only [f11SubG]; simp [show 0 < 5 * (n - 1) by omega]
            cases hc : (List.finRange (5 * n)).find? (f11SubG n (n - 1)) with
            | some w => exact ⟨w, rfl⟩
            | none => have := find?_fin_none hc ⟨0, by omega⟩; rw [h0In] at this; cases this
          have hStepH := zielonkaWithStats_step_some G bH' (f11H n) hfH.choose_spec hfOppH.choose_spec
          have hBH := f11_H_B hn2
          have hBHEq : attractor G (f11H n) (!plH)
              ((zielonkaWithStats G bH' (vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))))).1.winFor (!plH)) =
              f11SubG n (n - 1) := by rw [hWopp1, hoppH]; exact hBH.1
          have hU2Eq : vsetDiff (f11H n) (attractor G (f11H n) (!plH)
              ((zielonkaWithStats G bH' (vsetDiff (f11H n) (attractor G (f11H n) plH
                (fun v => f11H n v && decide ((G.prio v).val = pH))))).1.winFor (!plH))) =
              f11M n := by rw [hWopp1, hoppH]; exact hBH.2
          have hSM := f11_solve_M (n := n) (b := bH') (by omega) (by omega)
          have hplH' : (maxPrioInVSet G (f11H n) % 2 == 1) = plH := rfl
          rw [hplH'] at hStepH
          rw [hS1, hU2Eq, hBHEq, hplH] at hStepH
          rw [show (!(f11LevelOpp (n - 1))) = f11LevelPlayer (n - 1) from by
            dsimp [f11LevelOpp]; exact Bool.not_not _, hSM.1, hSM.2.1, hSM.2.2] at hStepH
          have hEmptyU : vsetUnion (fun _ : Fin (5 * n) => false) (f11SubG n (n - 1)) =
              f11SubG n (n - 1) := by funext v; simp [vsetUnion]
          rw [hEmptyU] at hStepH
          exact hStepH
        have hfU : ∃ v₀, (List.finRange (5 * n)).find? U = some v₀ := by
          cases hc : (List.finRange (5 * n)).find? U with
          | some w => exact ⟨w, rfl⟩
          | none => have := find?_fin_none hc ⟨0, by omega⟩; cases this
        have hp : maxPrioInVSet G U = 3 * n + 2 := friedmann11Game_maxPrio (by omega)
        have hpl : (maxPrioInVSet G U % 2 == 1) = f11LevelPlayer (n - 1) := by
          rw [hp]; dsimp only [f11LevelPlayer]; rw [show 3 * (n - 1 + 1) + 2 = 3 * n + 2 by omega]
        have hopp : (!(maxPrioInVSet G U % 2 == 1)) = f11LevelOpp (n - 1) := by rw [hpl]; rfl
        have hU1Eq := f11_diff_A1 (n := n) (by omega)
        have hH := hSolveH b' (by omega)
        let p := maxPrioInVSet G U
        let pl : Bool := p % 2 == 1
        let A₁ := attractor G U pl (fun v => U v && decide ((G.prio v).val = p))
        have hWopp1 : (zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl) = f11M n := by
          have h1 : vsetDiff U A₁ = f11H n := hU1Eq
          rw [h1, hopp]; exact hH.1
        have hS1 : (zielonkaWithStats G b' (vsetDiff U A₁)).2 =
            ZielonkaStats.node2 (f11ExpectedStats (n - 1)) ⟨2, 1, 1⟩ := by
          have h1 : vsetDiff U A₁ = f11H n := hU1Eq
          rw [h1]; exact hH.2.2
        have hcInM : f11M n (f11V n (n - 1) 2 (by omega) (by omega)) = true := by
          dsimp only [f11M]; rw [f11V_div (by omega) (by omega), f11V_mod (by omega) (by omega)]; simp
        have hfOpp : ∃ w₀,
            (List.finRange (5 * n)).find? ((zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl)) =
              some w₀ := by
          rw [hWopp1]
          cases hc : (List.finRange (5 * n)).find? (f11M n) with
          | some w => exact ⟨w, rfl⟩
          | none =>
              have := find?_fin_none hc (f11V n (n - 1) 2 (by omega) (by omega))
              rw [hcInM] at this; cases this
        have hStepG := zielonkaWithStats_step_some G b' U hfU.choose_spec hfOpp.choose_spec
        by_cases hn2eq : n = 2
        · subst hn2eq
          have hBG := f11_G2_B
          have hBEq : attractor G U (!pl) ((zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl)) = U := by
            rw [hWopp1, hopp]; exact hBG.1
          have hU2Eq : vsetDiff U (attractor G U (!pl)
              ((zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl))) = (fun _ => false) := by
            rw [hWopp1, hopp]; exact hBG.2
          have hEm := zielonkaWithStats_empty G b'
          have hR2pl : (zielonkaWithStats (friedmann11Game 2) b' (fun _ => false)).1.winFor
              (f11LevelPlayer 1) = (fun _ => false) := by
            cases f11LevelPlayer 1 with | false => exact hEm.1 | true => exact hEm.2.1
          have hR2opp : (zielonkaWithStats (friedmann11Game 2) b' (fun _ => false)).1.winFor
              (f11LevelOpp 1) = (fun _ => false) := by
            cases f11LevelOpp 1 with | false => exact hEm.1 | true => exact hEm.2.1
          rw [hU2Eq, hBEq, hS1, hEm.2.2, hpl,
            show (!(f11LevelPlayer (2 - 1))) = f11LevelOpp 1 from rfl, hR2pl, hR2opp] at hStepG
          have hUuni : vsetUnion (fun _ : Fin 10 => false) U = U := by funext v; rfl
          rw [hUuni] at hStepG
          refine ⟨hStepG.2.1, hStepG.1, ?_⟩
          rw [hStepG.2.2]; decide
        · have hn3 : 3 ≤ n := by omega
          have hBG_U2 : vsetDiff U (attractor G U (!pl)
              ((zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl))) = f11K n := by
            rw [hWopp1, hopp]; exact f11_G_B_ge3 hn3
          have hSolveK :
              (zielonkaWithStats G b' (f11K n)).1.winFor (f11LevelOpp (n - 1)) = f11K n ∧
              (zielonkaWithStats G b' (f11K n)).1.winFor (f11LevelPlayer (n - 1)) =
                (fun _ => false) ∧
              (zielonkaWithStats G b' (f11K n)).2 =
                ZielonkaStats.node2 (f11ExpectedStats (n - 2)) ⟨1, 0, 1⟩ := by
            obtain ⟨bK', hbK'⟩ : ∃ bK', b' = bK' + 1 := ⟨b' - 1, by omega⟩
            have hbK_ge : 5 * (n - 2) ≤ bK' := by omega
            rw [hbK']
            have hcInK : f11K n (f11V n (n - 2) 2 (by omega) (by omega)) = true := by
              dsimp only [f11K, f11V]; simp
            have hfK : ∃ u₀, (List.finRange (5 * n)).find? (f11K n) = some u₀ := by
              cases hc : (List.finRange (5 * n)).find? (f11K n) with
              | some w => exact ⟨w, rfl⟩
              | none =>
                  have := find?_fin_none hc (f11V n (n - 2) 2 (by omega) (by omega))
                  rw [hcInK] at this; cases this
            have hKA1 := f11_K_A1 hn3
            let pK := maxPrioInVSet G (f11K n)
            let plK : Bool := pK % 2 == 1
            have hplK : plK = f11LevelPlayer (n - 1) := hKA1.2.1
            have hoppK : (!plK) = f11LevelOpp (n - 1) := by rw [hplK]; rfl
            have hKU1 : vsetDiff (f11K n)
                (attractor G (f11K n) plK (fun v => f11K n v && decide ((G.prio v).val = pK))) =
                f11SubG n (n - 2) := hKA1.2.2.2
            have hLiftK := zielonkaWithStats_f11LiftVSet (n := n) (m := n - 2) (by omega)
              bK' (fun _ => true)
            have ihSubK := ih (n - 2) (by omega) (by omega) bK' hbK_ge
            rw [show n - 2 - 1 = n - 3 by omega] at ihSubK
            have hGprev2 :
                (zielonkaWithStats G bK' (f11SubG n (n - 2))).1.winFor (f11LevelOpp (n - 3)) =
                  f11SubG n (n - 2) ∧
                (zielonkaWithStats G bK' (f11SubG n (n - 2))).2 = f11ExpectedStats (n - 2) := by
              rw [f11SubG_eq_lift (n := n) (m := n - 2) (by omega)]
              have hwin :
                  (zielonkaWithStats (friedmann11Game n) bK'
                    (f11LiftVSet (by omega : n - 2 ≤ n) (fun _ => true))).1.winFor
                      (f11LevelOpp (n - 3)) =
                    f11LiftVSet (by omega : n - 2 ≤ n)
                      ((zielonkaWithStats (friedmann11Game (n - 2)) bK' (fun _ => true)).1.winFor
                        (f11LevelOpp (n - 3))) := by
                cases f11LevelOpp (n - 3) with
                | false => exact hLiftK.1
                | true => exact hLiftK.2.1
              rw [hwin, ihSubK.1, hLiftK.2.2, ihSubK.2.2]; exact ⟨rfl, rfl⟩
            have hOppKEq : (!plK) = f11LevelOpp (n - 3) := by
              rw [hoppK, show n - 1 = (n - 3) + 2 by omega, f11LevelOpp_succ, f11LevelPlayer_succ]
            have hKWopp1 :
                (zielonkaWithStats G bK' (vsetDiff (f11K n)
                  (attractor G (f11K n) plK
                    (fun v => f11K n v && decide ((G.prio v).val = pK))))).1.winFor (!plK) =
                  f11SubG n (n - 2) := by rw [hKU1, hOppKEq]; exact hGprev2.1
            have hKS1 :
                (zielonkaWithStats G bK' (vsetDiff (f11K n)
                  (attractor G (f11K n) plK
                    (fun v => f11K n v && decide ((G.prio v).val = pK))))).2 =
                  f11ExpectedStats (n - 2) := by rw [hKU1]; exact hGprev2.2
            have hfOppK : ∃ w₀, (List.finRange (5 * n)).find?
                ((zielonkaWithStats G bK' (vsetDiff (f11K n) (attractor G (f11K n) plK
                  (fun v => f11K n v && decide ((G.prio v).val = pK))))).1.winFor (!plK)) =
                some w₀ := by
              rw [hKWopp1]
              have h0In : f11SubG n (n - 2) ⟨0, by omega⟩ = true := by
                dsimp only [f11SubG]; simp [show 0 < 5 * (n - 2) by omega]
              cases hc : (List.finRange (5 * n)).find? (f11SubG n (n - 2)) with
              | some w => exact ⟨w, rfl⟩
              | none => have := find?_fin_none hc ⟨0, by omega⟩; rw [h0In] at this; cases this
            have hStepK := zielonkaWithStats_step_some G bK' (f11K n) hfK.choose_spec hfOppK.choose_spec
            have hKB := f11_K_B hn3
            have hKBEq : attractor G (f11K n) (!plK)
                ((zielonkaWithStats G bK' (vsetDiff (f11K n) (attractor G (f11K n) plK
                  (fun v => f11K n v && decide ((G.prio v).val = pK))))).1.winFor (!plK)) =
                f11K n := by rw [hKWopp1, hoppK]; exact hKB.1
            have hKU2Eq : vsetDiff (f11K n) (attractor G (f11K n) (!plK)
                ((zielonkaWithStats G bK' (vsetDiff (f11K n) (attractor G (f11K n) plK
                  (fun v => f11K n v && decide ((G.prio v).val = pK))))).1.winFor (!plK))) =
                (fun _ => false) := by rw [hKWopp1, hoppK]; exact hKB.2
            have hEmK := zielonkaWithStats_empty G bK'
            have hK2pl : (zielonkaWithStats G bK' (fun _ => false)).1.winFor
                (f11LevelPlayer (n - 1)) = (fun _ => false) := by
              cases f11LevelPlayer (n - 1) with | false => exact hEmK.1 | true => exact hEmK.2.1
            have hK2opp : (zielonkaWithStats G bK' (fun _ => false)).1.winFor
                (f11LevelOpp (n - 1)) = (fun _ => false) := by
              cases f11LevelOpp (n - 1) with | false => exact hEmK.1 | true => exact hEmK.2.1
            have hplK' : (maxPrioInVSet G (f11K n) % 2 == 1) = plK := rfl
            rw [hplK'] at hStepK
            rw [hKS1, hKU2Eq, hKBEq, hEmK.2.2, hplK,
              show (!(f11LevelPlayer (n - 1))) = f11LevelOpp (n - 1) from rfl,
              hK2pl, hK2opp] at hStepK
            have hKuni : vsetUnion (fun _ : Fin (5 * n) => false) (f11K n) = f11K n := by
              funext v; simp [vsetUnion]
            rw [hKuni] at hStepK
            exact ⟨hStepK.2.1, hStepK.1, hStepK.2.2⟩
          let B_G := attractor G U (!pl) ((zielonkaWithStats G b' (vsetDiff U A₁)).1.winFor (!pl))
          have hpl0 : pl = f11LevelPlayer (n - 1) := hpl
          have hopp0 : (!pl) = f11LevelOpp (n - 1) := hopp
          have hU2pl : (zielonkaWithStats G b' (vsetDiff U B_G)).1.winFor pl = (fun _ => false) := by
            rw [hBG_U2, hpl0]; exact hSolveK.2.1
          have hU2opp : (zielonkaWithStats G b' (vsetDiff U B_G)).1.winFor (!pl) = f11K n := by
            rw [hBG_U2, hopp0]; exact hSolveK.1
          have hU2st : (zielonkaWithStats G b' (vsetDiff U B_G)).2 =
              ZielonkaStats.node2 (f11ExpectedStats (n - 2)) ⟨1, 0, 1⟩ := by
            rw [hBG_U2]; exact hSolveK.2.2
          have hK_union_B : vsetUnion (f11K n) B_G = U := by
            funext v
            have hdiff := congrFun hBG_U2 v
            dsimp only [vsetDiff, U] at hdiff; dsimp only [vsetUnion, U]
            cases hBv : B_G v with
            | true => simp
            | false => dsimp only [B_G] at hBv; rw [← hdiff, hBv]; rfl
          have hpl' : (maxPrioInVSet G U % 2 == 1) = pl := rfl
          rw [hpl'] at hStepG
          rw [hS1, hU2st, hU2pl, hU2opp, hK_union_B, hopp0, hpl0] at hStepG
          refine ⟨hStepG.2.1, hStepG.1, ?_⟩
          rw [hStepG.2.2]
          have hfib1 : 2 ≤ fib (n - 1 + 2) := two_le_fib_add_two (by omega)
          have hfib2 : 2 ≤ fib (n - 2 + 2) := two_le_fib_add_two (by omega)
          have hfib_step : fib (n + 2) = fib (n - 1 + 2) + fib (n - 2 + 2) := by
            rw [show n + 2 = (n - 2 + 2) + 2 by omega,
              show n - 1 + 2 = (n - 2 + 2) + 1 by omega, fib_succ_succ]
          dsimp only [ZielonkaStats.node2, f11ExpectedStats]
          have ht : 1 + (1 + (5 * fib (n - 1 + 2) - 6) + 2) +
              (1 + (5 * fib (n - 2 + 2) - 6) + 1) = 5 * fib (n + 2) - 6 := by omega
          have hne : 1 + (1 + (3 * fib (n - 1 + 2) - 4) + 1) +
              (1 + (3 * fib (n - 2 + 2) - 4) + 0) = 3 * fib (n + 2) - 4 := by omega
          have he : (2 * fib (n - 1 + 2) - 2 + 1) + ((2 * fib (n - 2 + 2) - 2) + 1) =
              2 * fib (n + 2) - 2 := by omega
          rw [ht, hne, he]

/-- Exact total recursive call count of `zielonkaSolve (friedmann11Game n)` for all `n ≥ 1`:
`T(n) = 5 * fib (n + 2) - 6`. -/
theorem friedmann11Game_totalCalls {n : Nat} (hn : 1 ≤ n) :
    zielonkaTotalCalls (friedmann11Game n) = 5 * fib (n + 2) - 6 := by
  dsimp only [zielonkaTotalCalls, zielonkaStatsAux]
  have h := (friedmann11_stats_strong n hn (5 * n) (Nat.le_refl _)).2.2
  rw [h]; rfl

/-- Exact non-empty recursive call count of `zielonkaSolve (friedmann11Game n)` for all `n ≥ 1`:
`N(n) = 3 * fib (n + 2) - 4`. -/
theorem friedmann11Game_nonemptyCalls {n : Nat} (hn : 1 ≤ n) :
    zielonkaNonemptyCalls (friedmann11Game n) = 3 * fib (n + 2) - 4 := by
  dsimp only [zielonkaNonemptyCalls, zielonkaStatsAux]
  have h := (friedmann11_stats_strong n hn (5 * n) (Nat.le_refl _)).2.2
  rw [h]; rfl

/-- Exact empty-subgame base call count of `zielonkaSolve (friedmann11Game n)` for all `n ≥ 1`:
`E(n) = 2 * fib (n + 2) - 2`. -/
theorem friedmann11Game_emptyCalls {n : Nat} (hn : 1 ≤ n) :
    zielonkaEmptyCalls (friedmann11Game n) = 2 * fib (n + 2) - 2 := by
  dsimp only [zielonkaEmptyCalls, zielonkaStatsAux]
  have h := (friedmann11_stats_strong n hn (5 * n) (Nat.le_refl _)).2.2
  rw [h]; rfl

/-- Distance-parity relation for level players in `friedmann11Game`. -/
theorem f11LevelPlayer_parity_rel : ∀ d i : Nat,
    (d % 2 = 0 → f11LevelPlayer (i + d) = f11LevelPlayer i) ∧
    (d % 2 = 1 → f11LevelPlayer (i + d) = f11LevelOpp i)
  | 0, i => ⟨fun _ => rfl, fun h => by omega⟩
  | d + 1, i => by
      obtain ⟨h0, h1⟩ := f11LevelPlayer_parity_rel d i
      rw [show i + (d + 1) = (i + d) + 1 by omega, f11LevelPlayer_succ]
      constructor
      · intro he; have ho : d % 2 = 1 := by omega
        dsimp only [f11LevelOpp]; rw [h1 ho]; dsimp only [f11LevelOpp]; exact Bool.not_not _
      · intro ho; have he : d % 2 = 0 := by omega
        dsimp only [f11LevelOpp]; rw [h0 he]

/-- Explicit positional winning strategy for player `f11LevelOpp (n - 1)` across all of `G_n`. -/
def f11WinStrat (n : Nat) (v : Fin (5 * n)) : Fin (5 * n) :=
  let i := v.val / 5
  let off := v.val % 5
  if h : i + 1 < n ∧ (n - 1 - i) % 2 = 1 then
    if off == 1 then f11V n (i + 1) 3 h.1 (by omega)
    else f11V n i 1 (by omega) (by omega)
  else
    if off == 1 then f11V n i 2 (by omega) (by omega)
    else f11V n i 1 (by omega) (by omega)

/-- Every move prescribed by `f11WinStrat n` is a valid edge of `friedmann11Game n`. -/
theorem f11WinStrat_adj (n : Nat) (v : Fin (5 * n)) :
    (friedmann11Game n).adj v (f11WinStrat n v) = true := by
  have hvLt := v.isLt
  have hdiv : v.val / 5 < n := by omega
  have hmod : v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 2 ∨ v.val % 5 = 3 ∨
      v.val % 5 = 4 := by omega
  dsimp only [f11WinStrat, friedmann11Game, f11Adj]
  by_cases hc : v.val / 5 + 1 < n ∧ (n - 1 - v.val / 5) % 2 = 1
  · rw [dite_eq_left_of_eq_true (eq_true hc)]
    by_cases h1 : v.val % 5 = 1
    · have hb : (v.val % 5 == 1) = true := by simp [h1]
      rw [f_ite_pos hb, f11V_div hc.1 (by omega), f11V_mod hc.1 (by omega)]
      have hne : (v.val / 5 == v.val / 5 + 1) = false := beq_false_of_ne (by omega)
      simp [hne, h1]
    · have hb : ¬ ((v.val % 5 == 1) = true) := by simp [h1]
      rw [f_ite_neg hb, f11V_div hdiv (by omega), f11V_mod hdiv (by omega)]
      rcases hmod with h | h | h | h | h <;> simp [h] at h1 ⊢
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    by_cases h1 : v.val % 5 = 1
    · have hb : (v.val % 5 == 1) = true := by simp [h1]
      rw [f_ite_pos hb, f11V_div hdiv (by omega), f11V_mod hdiv (by omega)]
      simp [h1]
    · have hb : ¬ ((v.val % 5 == 1) = true) := by simp [h1]
      rw [f_ite_neg hb, f11V_div hdiv (by omega), f11V_mod hdiv (by omega)]
      rcases hmod with h | h | h | h | h <;> simp [h] at h1 ⊢

private theorem f11_isWalk_end_mem {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V}, l ≠ [] → IsWalk E l a b → b ∈ l
  | [], _, _, hne, _ => False.elim (hne rfl)
  | [_], _, _, _, ⟨_, h⟩ => h ▸ List.mem_cons_self
  | u :: v :: vs, _, _, _, ⟨_, hr⟩ =>
      List.mem_cons_of_mem u (f11_isWalk_end_mem (List.cons_ne_nil v vs) hr)

private theorem f11_isWalk_mem_has_pred {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V},
      IsWalk E l a b → ∀ v ∈ l, ∃ p ∈ a :: l, E p v = true
  | [], _, _, _, _, hv => by cases hv
  | u :: us, a, _, ⟨he, hr⟩, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact ⟨a, List.mem_cons_self, he⟩
      · obtain ⟨p, hp, hpe⟩ := f11_isWalk_mem_has_pred hr v hrest
        exact ⟨p, List.mem_cons_of_mem a hp, hpe⟩

private theorem f11_isWalk_mono_bounds {V : Nat} {E : Fin V → Fin V → Bool} (f : Fin V → Nat) :
    ∀ {l : List (Fin V)} {a b : Fin V},
      IsWalk E l a b →
      (∀ x ∈ a :: l, ∀ y ∈ l, E x y = true → f x ≤ f y) →
      f a ≤ f b ∧ ∀ v ∈ l, f a ≤ f v ∧ f v ≤ f b
  | [], a, _, rfl, _ => ⟨Nat.le_refl (f a), fun _ h => by cases h⟩
  | u :: us, a, b, ⟨he, hr⟩, hmono => by
      have hau : f a ≤ f u :=
        hmono a List.mem_cons_self u List.mem_cons_self he
      have hsub : ∀ x ∈ u :: us, ∀ y ∈ us, E x y = true → f x ≤ f y := fun x hx y hy =>
        hmono x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem u hy)
      obtain ⟨hub, hmem⟩ := f11_isWalk_mono_bounds f hr hsub
      refine ⟨Nat.le_trans hau hub, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact ⟨hau, hub⟩
      · obtain ⟨huv, hvb⟩ := hmem v hrest; exact ⟨Nat.le_trans hau huv, hvb⟩

private theorem f11_isWalk_strict_irrefl {V : Nat} {E : Fin V → Fin V → Bool} (f : Fin V → Nat) :
    ∀ {l : List (Fin V)} {a b : Fin V},
      l ≠ [] → IsWalk E l a b →
      (∀ x ∈ a :: l, ∀ y ∈ l, E x y = true → f x < f y) →
      f a < f b
  | [], _, _, hne, _, _ => False.elim (hne rfl)
  | [u], a, _, _, ⟨he, rfl⟩, hstr => hstr a List.mem_cons_self u List.mem_cons_self he
  | u :: u' :: us, a, b, _, ⟨he, hr⟩, hstr => by
      have hau : f a < f u := hstr a List.mem_cons_self u List.mem_cons_self he
      have hub : f u < f b := f11_isWalk_strict_irrefl f (List.cons_ne_nil u' us) hr
        (fun x hx y hy => hstr x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem u hy))
      omega

private theorem f11_maxPrioList_le {V P : Nat} (G : ParityGame V P) (B : Nat) :
    ∀ {l : List (Fin V)}, (∀ v ∈ l, (G.prio v).val ≤ B) → maxPrioList G l ≤ B
  | [], _ => Nat.zero_le B
  | v :: _vs, hle =>
      Nat.max_le.mpr ⟨hle v List.mem_cons_self,
        f11_maxPrioList_le G B (fun x hx => hle x (List.mem_cons_of_mem v hx))⟩

private theorem f11_le_maxPrioList {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)} {v : Fin V}, v ∈ l → (G.prio v).val ≤ maxPrioList G l
  | [], _, h => by cases h
  | u :: _, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (f11_le_maxPrioList G hrest) (Nat.le_max_right _ _)

/-- Exact winner characterization: player `f11LevelOpp (n - 1)` has an explicit positional
winning strategy from every vertex of `friedmann11Game n`. -/
theorem friedmann11Game_all_won_by_opp {n : Nat} (hn : 1 ≤ n) :
    ∀ v : Fin (5 * n),
      if f11LevelOpp (n - 1) then OddWinsFrom (friedmann11Game n) v
      else EvenWinsFrom (friedmann11Game n) v := by
  let G := friedmann11Game n
  let q := f11LevelOpp (n - 1)
  let σ := f11WinStrat n
  let subEdge : Fin (5 * n) → Fin (5 * n) → Bool :=
    fun x y => if G.owner x == q then decide (y = σ x) else G.adj x y
  have hAdj_of_sub : ∀ x y, subEdge x y = true → G.adj x y = true := by
    intro x y hxy; dsimp only [subEdge] at hxy
    by_cases hown : (G.owner x == q) = true
    · rw [f_ite_pos hown] at hxy; rw [of_decide_eq_true hxy]; exact f11WinStrat_adj n x
    · rw [f_ite_neg hown] at hxy; exact hxy
  have hOwn_eq : ∀ x : Fin (5 * n),
      (((n - 1 - x.val / 5) % 2 = 0) →
        G.owner x = if (x.val % 5 == 0 || x.val % 5 == 2) then q else !q) ∧
      (((n - 1 - x.val / 5) % 2 = 1) →
        G.owner x = if (x.val % 5 == 0 || x.val % 5 == 2) then !q else q) := by
    intro x
    have hxDiv : x.val / 5 ≤ n - 1 := by have := x.isLt; omega
    obtain ⟨h0, h1⟩ := f11LevelPlayer_parity_rel (n - 1 - x.val / 5) (x.val / 5)
    rw [show x.val / 5 + (n - 1 - x.val / 5) = n - 1 by omega] at h0 h1
    dsimp only [G, friedmann11Game, f11Owner]
    constructor
    · intro he
      have hp := h0 he
      have hq' : f11LevelOpp (x.val / 5) = q := by dsimp only [f11LevelOpp, q]; rw [hp]
      have hp' : f11LevelPlayer (x.val / 5) = !q := by dsimp only [q, f11LevelOpp]; rw [hp]; simp
      split <;> simp [hq', hp']
    · intro ho
      have hp := h1 ho
      have hq' : f11LevelOpp (x.val / 5) = !q := by
        rw [← hp]; dsimp only [q, f11LevelOpp]; exact (Bool.not_not _).symm
      have hp' : f11LevelPlayer (x.val / 5) = q := by
        rw [show f11LevelPlayer (x.val / 5) = !f11LevelOpp (x.val / 5) from by
          dsimp [f11LevelOpp]; exact (Bool.not_not _).symm, ← hp]; rfl
      split <;> simp [hq', hp']
  have hNoEnterOddC : ∀ u : Fin (5 * n),
      (n - 1 - u.val / 5) % 2 = 1 → u.val % 5 = 2 → ∀ x : Fin (5 * n), subEdge x u = false := by
    intro u hpar hu2 x
    cases hxy : subEdge x u with
    | false => rfl
    | true =>
        have hadj := hAdj_of_sub x u hxy
        dsimp only [G, friedmann11Game, f11Adj] at hadj
        have hxLt := x.isLt
        have hxDiv : x.val / 5 = u.val / 5 := by
          by_cases h1 : x.val / 5 = u.val / 5
          · exact h1
          · by_cases h2 : u.val / 5 = x.val / 5 + 1
            · simp [h2, hu2] at hadj
            · simp [h1, h2] at hadj; omega
        have hx13 : x.val % 5 = 1 ∨ x.val % 5 = 3 := by
          simp [hxDiv, hu2] at hadj
          have hmod := Nat.mod_lt x.val (by omega : 0 < 5)
          rcases (by omega : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨
              x.val % 5 = 4) with h | h | h | h | h <;> simp [h] at hadj ⊢
        have hxPar : (n - 1 - x.val / 5) % 2 = 1 := hxDiv ▸ hpar
        have hxOwn : G.owner x = q := by
          rw [(hOwn_eq x).2 hxPar]
          rcases hx13 with h | h <;> simp [h]
        dsimp only [subEdge] at hxy
        rw [f_ite_pos (by rw [hxOwn]; exact beq_iff_eq.mpr rfl)] at hxy
        have huEq := of_decide_eq_true hxy
        have hxTop : x.val / 5 + 1 < n := by have := u.isLt; omega
        dsimp only [σ, f11WinStrat] at huEq
        rw [dite_eq_left_of_eq_true (eq_true ⟨hxTop, hxPar⟩)] at huEq
        rcases hx13 with h1 | h3
        · simp [h1] at huEq; rw [huEq, f11V_mod hxTop (by omega)] at hu2; cases hu2
        · simp [h3] at huEq; rw [huEq, f11V_mod (by omega : x.val / 5 < n) (by omega)] at hu2; cases hu2
  have hMain : ∀ (v₀ : Fin (5 * n)) (stem cyc : List (Fin (5 * n))) (w : Fin (5 * n)),
      IsWalk subEdge stem v₀ w → cyc ≠ [] → IsWalk subEdge cyc w w →
      maxPrioList G cyc % 2 = if q then 1 else 0 := by
    intro _ _ cyc w _ hne hwalk
    have hwMem : w ∈ cyc := f11_isWalk_end_mem hne hwalk
    have hHasPred : ∀ z ∈ w :: cyc, ∃ p ∈ cyc, subEdge p z = true := by
      intro z hz
      rcases List.mem_cons.mp hz with hzw | hrest
      · rw [hzw]
        obtain ⟨p, hp, hpe⟩ := f11_isWalk_mem_has_pred hwalk w hwMem
        rcases List.mem_cons.mp hp with hpw | hpc
        · exact ⟨p, hpw ▸ hwMem, hpe⟩
        · exact ⟨p, hpc, hpe⟩
      · obtain ⟨p, hp, hpe⟩ := f11_isWalk_mem_has_pred hwalk z hrest
        rcases List.mem_cons.mp hp with hpw | hpc
        · rw [hpw] at hpe; exact ⟨w, hwMem, hpe⟩
        · exact ⟨p, hpc, hpe⟩
    have hLevelMono : ∀ x ∈ w :: cyc, ∀ y ∈ cyc, subEdge x y = true → x.val / 5 ≤ y.val / 5 := by
      intro x hx y _ hxy
      by_cases hlt : y.val / 5 < x.val / 5
      · have hadj := hAdj_of_sub x y hxy
        dsimp only [G, friedmann11Game, f11Adj] at hadj
        have h1 : ¬ x.val / 5 = y.val / 5 := by omega
        have h2 : ¬ y.val / 5 = x.val / 5 + 1 := by omega
        simp [h1, h2] at hadj
        have hx2 : x.val % 5 = 2 := hadj.2.1
        have hxPar : (n - 1 - x.val / 5) % 2 = 1 := by
          by_cases hp0 : (n - 1 - x.val / 5) % 2 = 0
          · have hxOwn : G.owner x = q := by rw [(hOwn_eq x).1 hp0]; simp [hx2]
            dsimp only [subEdge] at hxy
            rw [f_ite_pos (by rw [hxOwn]; exact beq_iff_eq.mpr rfl)] at hxy
            have hyEq := of_decide_eq_true hxy
            have hnot : ¬ (x.val / 5 + 1 < n ∧ (n - 1 - x.val / 5) % 2 = 1) := by omega
            dsimp only [σ, f11WinStrat] at hyEq
            rw [dite_eq_right_of_eq_false (eq_false hnot)] at hyEq
            simp [hx2] at hyEq
            rw [hyEq, f11V_div (by have := x.isLt; omega) (by omega)] at hlt
            omega
          · omega
        obtain ⟨p, _, hpx⟩ := hHasPred x hx
        have hF := hNoEnterOddC x hxPar hx2 p
        rw [hF] at hpx; cases hpx
      · omega
    obtain ⟨_, hLvlBounds⟩ := f11_isWalk_mono_bounds (fun z => z.val / 5) hwalk hLevelMono
    have hLvlEq : ∀ v ∈ cyc, v.val / 5 = w.val / 5 := fun v hv => by
      obtain ⟨h1, h2⟩ := hLvlBounds v hv; omega
    let k := w.val / 5
    have hkLt : k < n := by have := w.isLt; omega
    by_cases hkPar : (n - 1 - k) % 2 = 1
    · let pot : Fin (5 * n) → Nat := fun z =>
        if z.val % 5 = 1 then 2 else if z.val % 5 = 3 then 1 else 0
      have hStrict : ∀ x ∈ w :: cyc, ∀ y ∈ cyc, subEdge x y = true → pot x < pot y := by
        intro x hx y hy hxy
        have hxDiv : x.val / 5 = k := by
          rcases List.mem_cons.mp hx with hxw | hxc
          · rw [hxw]
          · exact hLvlEq x hxc
        have hyDiv : y.val / 5 = k := hLvlEq y hy
        have hxPar : (n - 1 - x.val / 5) % 2 = 1 := hxDiv ▸ hkPar
        have hadj := hAdj_of_sub x y hxy
        dsimp only [G, friedmann11Game, f11Adj] at hadj
        rw [hxDiv, hyDiv] at hadj; simp at hadj
        have hx1 : ¬ x.val % 5 = 1 := by
          intro hm1
          have hxOwn : G.owner x = q := by rw [(hOwn_eq x).2 hxPar]; simp [hm1]
          dsimp only [subEdge] at hxy
          rw [f_ite_pos (by rw [hxOwn]; exact beq_iff_eq.mpr rfl)] at hxy
          have hyEq := of_decide_eq_true hxy
          have hkTop : x.val / 5 + 1 < n := by omega
          dsimp only [σ, f11WinStrat] at hyEq
          rw [dite_eq_left_of_eq_true (eq_true ⟨hkTop, hxPar⟩)] at hyEq
          simp [hm1] at hyEq
          rw [hyEq, f11V_div hkTop (by omega)] at hyDiv; omega
        have hx34_not_q : ∀ _hm : x.val % 5 = 3 ∨ x.val % 5 = 4, y.val % 5 = 1 := by
          intro hm
          have hxOwn : G.owner x = q := by
            rw [(hOwn_eq x).2 hxPar]; rcases hm with h | h <;> simp [h]
          dsimp only [subEdge] at hxy
          rw [f_ite_pos (by rw [hxOwn]; exact beq_iff_eq.mpr rfl)] at hxy
          have hyEq := of_decide_eq_true hxy
          have hkTop : x.val / 5 + 1 < n := by omega
          dsimp only [σ, f11WinStrat] at hyEq
          rw [dite_eq_left_of_eq_true (eq_true ⟨hkTop, hxPar⟩)] at hyEq
          rcases hm with h | h <;> (simp [h] at hyEq; rw [hyEq, f11V_mod (by omega : x.val / 5 < n) (by omega)])
        have hmod := Nat.mod_lt x.val (by omega : 0 < 5)
        rcases (by omega : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨
            x.val % 5 = 4) with h0 | h1 | h2 | h3 | h4
        · simp [h0] at hadj; dsimp only [pot]
          rcases hadj with h | h <;> simp [h0, h]
        · exact False.elim (hx1 h1)
        · simp [h2] at hadj; dsimp only [pot]; simp [h2, hadj]
        · have hy1 := hx34_not_q (Or.inl h3); dsimp only [pot]; simp [h3, hy1]
        · have hy1 := hx34_not_q (Or.inr h4); dsimp only [pot]; simp [h4, hy1]
      have hlt := f11_isWalk_strict_irrefl pot hne hwalk hStrict
      omega
    · have hkPar0 : (n - 1 - k) % 2 = 0 := by omega
      have hNo04 : ∀ v ∈ cyc, v.val % 5 ≠ 0 ∧ v.val % 5 ≠ 4 := by
        intro v hv
        obtain ⟨p, hp, hpe⟩ := hHasPred v (List.mem_cons_of_mem w hv)
        have hpDiv : p.val / 5 = v.val / 5 := by rw [hLvlEq p hp, hLvlEq v hv]
        have hadj := hAdj_of_sub p v hpe
        dsimp only [G, friedmann11Game, f11Adj] at hadj
        rw [hpDiv] at hadj; simp at hadj
        have hvMod := Nat.mod_lt v.val (by omega : 0 < 5)
        rcases (by omega : v.val % 5 = 0 ∨ v.val % 5 = 1 ∨ v.val % 5 = 2 ∨ v.val % 5 = 3 ∨
            v.val % 5 = 4) with h0 | h1 | h2 | h3 | h4 <;>
          first | simp [h0] at hadj | simp [h4] at hadj | omega
      have hMod12 : ∀ v ∈ cyc, v.val % 5 = 1 ∨ v.val % 5 = 2 := by
        intro v hv
        obtain ⟨hnot0, hnot4⟩ := hNo04 v hv
        have hvMod := Nat.mod_lt v.val (by omega : 0 < 5)
        by_cases hv3 : v.val % 5 = 3
        · obtain ⟨p, hp, hpe⟩ := hHasPred v (List.mem_cons_of_mem w hv)
          have hpDiv : p.val / 5 = k := hLvlEq p hp
          have hvDiv : v.val / 5 = k := hLvlEq v hv
          have hadj := hAdj_of_sub p v hpe
          dsimp only [G, friedmann11Game, f11Adj] at hadj
          rw [hpDiv, hvDiv] at hadj; simp [hv3] at hadj
          have hpMod := Nat.mod_lt p.val (by omega : 0 < 5)
          have hp04 : p.val % 5 = 0 ∨ p.val % 5 = 4 := by
            rcases (by omega : p.val % 5 = 0 ∨ p.val % 5 = 1 ∨ p.val % 5 = 2 ∨
                p.val % 5 = 3 ∨ p.val % 5 = 4) with h | h | h | h | h <;> simp [h] at hadj ⊢
          obtain ⟨hpnot0, hpnot4⟩ := hNo04 p hp; omega
        · omega
      have hHas2 : ∃ c ∈ cyc, c.val % 5 = 2 := by
        rcases hMod12 w hwMem with hw1 | hw2
        · cases cyc with
          | nil => exact False.elim (hne rfl)
          | cons u us =>
              have huMem : u ∈ u :: us := List.mem_cons_self
              have hadj := hAdj_of_sub w u hwalk.1
              dsimp only [G, friedmann11Game, f11Adj] at hadj
              have hwDiv : w.val / 5 = k := rfl
              have huDiv : u.val / 5 = k := hLvlEq u huMem
              rw [hwDiv, huDiv] at hadj; simp [hw1] at hadj
              exact ⟨u, huMem, hadj⟩
        · exact ⟨w, hwMem, hw2⟩
      obtain ⟨c, hcMem, hc2⟩ := hHas2
      have hLe : maxPrioList G cyc ≤ 3 * (k + 1) + 1 := by
        refine f11_maxPrioList_le G (3 * (k + 1) + 1) (fun x hx => ?_)
        have hxDiv : x.val / 5 = k := hLvlEq x hx
        dsimp only [G, friedmann11Game, f11Prio, f11PrioVal]
        rcases hMod12 x hx with h1 | h2
        · simp [hxDiv, h1]
        · simp [hxDiv, h2]
      have hGe : 3 * (k + 1) + 1 ≤ maxPrioList G cyc := by
        have hcp := f11_le_maxPrioList G hcMem
        have hcDiv : c.val / 5 = k := hLvlEq c hcMem
        dsimp only [G, friedmann11Game, f11Prio, f11PrioVal] at hcp
        simp [hcDiv, hc2] at hcp; exact hcp
      have hmaxEq : maxPrioList G cyc = 3 * (k + 1) + 1 := by omega
      rw [hmaxEq]
      obtain ⟨hpar0, _⟩ := f11LevelPlayer_parity_rel (n - 1 - k) k
      rw [show k + (n - 1 - k) = n - 1 by omega] at hpar0
      have hpk := hpar0 hkPar0
      have hqEq : ((3 * (k + 1) + 1) % 2 == 1) = q := by
        dsimp only [q, f11LevelOpp]; rw [hpk]; dsimp only [f11LevelPlayer]
        rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by omega, parity_eq_not_succ]
      cases hqVal : f11LevelOpp (n - 1) with
      | false =>
          have hq' : q = false := hqVal
          rw [hq'] at hqEq ⊢
          have hmod0 : (3 * (k + 1) + 1) % 2 ≠ 1 := fun h => by simp [h] at hqEq
          simp; omega
      | true =>
          have hq' : q = true := hqVal
          rw [hq'] at hqEq ⊢
          have hmod1 : (3 * (k + 1) + 1) % 2 = 0 ∨ (3 * (k + 1) + 1) % 2 = 1 := by omega
          rcases hmod1 with h0 | h1
          · simp [h0] at hqEq
          · exact h1
  intro v
  cases hq : f11LevelOpp (n - 1) with
  | false =>
      have hse : subEdge = evenSubgraphEdge G σ := by
        funext x y; dsimp only [subEdge, evenSubgraphEdge]; rw [show q = false from hq]
      dsimp only [EvenWinsFrom, IsEvenWinningStratFrom, ValidEvenStrat]
      refine ⟨σ, ⟨fun x _ => f11WinStrat_adj n x, fun stem cyc w hs hne hc => ?_⟩⟩
      rw [← hse] at hs hc
      have hres := hMain v stem cyc w hs hne hc; rw [show q = false from hq] at hres; exact hres
  | true =>
      have hse : subEdge = oddSubgraphEdge G σ := by
        funext x y; dsimp only [subEdge, oddSubgraphEdge]; rw [show q = true from hq]
      dsimp only [OddWinsFrom, IsOddWinningStratFrom, ValidOddStrat]
      refine ⟨σ, ⟨fun x _ => f11WinStrat_adj n x, fun stem cyc w hs hne hc => ?_⟩⟩
      rw [← hse] at hs hc
      have hres := hMain v stem cyc w hs hne hc; rw [show q = true from hq] at hres; exact hres

/-- Pure-`Nat` Fibonacci growth inequality: `8 * fib (k + 3) ≤ 5 * fib (k + 4)` for all `k ≥ 1`. -/
theorem eight_mul_fib_le_five_mul_fib_succ {k : Nat} (hk : 1 ≤ k) :
    8 * fib (k + 3) ≤ 5 * fib (k + 4) := by
  have hk1 : fib (k - 1) ≤ fib k := by
    have : ∀ m : Nat, fib m ≤ fib (m + 1) := by
      intro m
      cases m with
      | zero => exact Nat.zero_le 1
      | succ m' => rw [fib_succ_succ]; omega
    simpa [Nat.sub_add_cancel hk] using this (k - 1)
  have hrec0 : fib (k + 1) = fib k + fib (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, fib_succ_succ, Nat.sub_add_cancel hk]
  have hrec1 : fib (k + 2) = fib (k + 1) + fib k := rfl
  have hrec2 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
  have hrec3 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
  omega

/-- Pure-`Nat` exponential lower bound on Fibonacci numbers: `8 ^ n ≤ 5 ^ n * fib (n + 2)` (`Ω((8/5)^n)`). -/
theorem fib_exp_lower_bound (n : Nat) : 8 ^ n ≤ 5 ^ n * fib (n + 2) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
      have ih := fib_exp_lower_bound (k + 2)
      have hstep := eight_mul_fib_le_five_mul_fib_succ (k := k + 1) (by omega)
      calc
        8 ^ (k + 3) = 8 * 8 ^ (k + 2) := by rw [Nat.pow_succ]; omega
        _ ≤ 8 * (5 ^ (k + 2) * fib (k + 4)) := Nat.mul_le_mul_left 8 ih
        _ = 5 ^ (k + 2) * (8 * fib (k + 4)) := Nat.mul_left_comm 8 (5 ^ (k + 2)) (fib (k + 4))
        _ ≤ 5 ^ (k + 2) * (5 * fib (k + 5)) := Nat.mul_le_mul_left (5 ^ (k + 2)) hstep
        _ = 5 ^ (k + 3) * fib (k + 5) := by
            rw [← Nat.mul_assoc, show 5 ^ (k + 2) * 5 = 5 ^ (k + 3) from (Nat.pow_succ 5 (k + 2)).symm]

/-- Concrete call-count spot checks matching `T(n) = 4, 9, 19, 34, 59` and `N(n) = 2, 5, 11, 20, 35`. -/
theorem friedmann11Game_concrete_counts :
    zielonkaTotalCalls (friedmann11Game 1) = 4 ∧
    zielonkaTotalCalls (friedmann11Game 2) = 9 ∧
    zielonkaTotalCalls (friedmann11Game 3) = 19 ∧
    zielonkaTotalCalls (friedmann11Game 4) = 34 ∧
    zielonkaTotalCalls (friedmann11Game 5) = 59 ∧
    zielonkaNonemptyCalls (friedmann11Game 1) = 2 ∧
    zielonkaNonemptyCalls (friedmann11Game 2) = 5 ∧
    zielonkaNonemptyCalls (friedmann11Game 3) = 11 ∧
    zielonkaNonemptyCalls (friedmann11Game 4) = 20 ∧
    zielonkaNonemptyCalls (friedmann11Game 5) = 35 := by
  rw [friedmann11Game_totalCalls (n := 1) (by omega), friedmann11Game_totalCalls (n := 2) (by omega),
    friedmann11Game_totalCalls (n := 3) (by omega), friedmann11Game_totalCalls (n := 4) (by omega),
    friedmann11Game_totalCalls (n := 5) (by omega), friedmann11Game_nonemptyCalls (n := 1) (by omega),
    friedmann11Game_nonemptyCalls (n := 2) (by omega), friedmann11Game_nonemptyCalls (n := 3) (by omega),
    friedmann11Game_nonemptyCalls (n := 4) (by omega), friedmann11Game_nonemptyCalls (n := 5) (by omega)]
  decide

/-- **Unconditional Zielonka Exponential Lower Bound (Friedmann 2011):**
for every `n ≥ 1`, `friedmann11Game n` has `5 * n` vertices, `11 * n - 3` edges,
maximum priority `3 * n + 2`, exact recursive call counts `T(n) = 5 * fib (n + 2) - 6`
and `N(n) = 3 * fib (n + 2) - 4`, and satisfies the exponential pure-`Nat` bounds
`3 * 8 ^ n ≤ 5 ^ n * (zielonkaNonemptyCalls (friedmann11Game n) + 4)` and
`8 ^ n ≤ 5 ^ n * (zielonkaTotalCalls (friedmann11Game n) + 6)`. -/
theorem zielonka_exponential_lower_bound {n : Nat} (hn : 1 ≤ n) :
    vsetCard (fun _ : Fin (5 * n) => true) = 5 * n ∧
    f11EdgeCount n = 11 * n - 3 ∧
    maxPrioInVSet (friedmann11Game n) (fun _ => true) = 3 * n + 2 ∧
    zielonkaTotalCalls (friedmann11Game n) = 5 * fib (n + 2) - 6 ∧
    zielonkaNonemptyCalls (friedmann11Game n) = 3 * fib (n + 2) - 4 ∧
    3 * 8 ^ n ≤ 5 ^ n * (zielonkaNonemptyCalls (friedmann11Game n) + 4) ∧
    8 ^ n ≤ 5 ^ n * (zielonkaTotalCalls (friedmann11Game n) + 6) := by
  have hT := friedmann11Game_totalCalls hn; have hN := friedmann11Game_nonemptyCalls hn
  have hfib := fib_exp_lower_bound n; have h2 := two_le_fib_add_two hn
  refine ⟨friedmann11Game_vertexCount n, friedmann11Game_edgeCount hn, friedmann11Game_maxPrio hn, hT, hN, ?_, ?_⟩
  · rw [hN, show (3 * fib (n + 2) - 4) + 4 = 3 * fib (n + 2) by omega]
    calc 3 * 8 ^ n ≤ 3 * (5 ^ n * fib (n + 2)) := Nat.mul_le_mul_left 3 hfib
      _ = 5 ^ n * (3 * fib (n + 2)) := Nat.mul_left_comm 3 (5 ^ n) (fib (n + 2))
  · rw [hT, show (5 * fib (n + 2) - 6) + 6 = 5 * fib (n + 2) by omega]
    exact Nat.le_trans hfib (Nat.mul_le_mul_left (5 ^ n) (Nat.le_mul_of_pos_left _ (by omega)))

end PNP.Friedmann11ZielonkaExpLowerBoundCore
