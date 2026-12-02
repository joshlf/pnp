/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.GridTseitinBlockAndKTreeCore
import PNP.AC0FregeTseitinCore

/-!
# Parity-Preserving Grid Restrictions, Cycle Flips, and Shallow Decision Trees

Håstad's lower bound for Tseitin formulas on grids works with restrictions that do two things at
once: they fix some edge variables to constants, and they identify the edge variables along a path
with a single variable of a smaller Tseitin instance.  Such a restriction maps every axiom of the
big instance either to a tautology or to a weakening of an axiom of the small instance, so it turns
a refutation of the big instance into a refutation of the small one at the same depth.

This module formalizes that mechanism for arbitrary Tseitin graphs and for bounded-depth Frege
(`AC⁰`-Frege, the sequent system `AC0FregeRefutation`).

## Main definitions

- `routingSubst routeOf fixOf`: the substitution sending a `G`-edge either to an `H`-edge variable
  (`routeOf e = some f`) or to the constant `fixOf e`.
- `TseitinRoutingSpec`: the two parity conditions under which the substitution maps the Tseitin
  formula of `G` into the Tseitin formula of `H`.
- `IsTrail`, `EndParity`: trails in a Tseitin graph and the endpoint-parity property they satisfy.
- `trailRouteOf`, `trailFixOf`: the substitution induced by routing every `H`-edge along a trail of
  `G` and moving every odd charge of `H` to a single sink vertex of `G` along a flip trail.
- `DPLLTree.height`: height of a decision tree for the Tseitin search problem.

## Main results

- `routingClauseDerivation`: under `TseitinRoutingSpec`, every substituted axiom of the Tseitin
  formula of `G` has a depth-`2` derivation from the Tseitin formula of `H` of constant size.
- `routing_ac0Frege_pullback`: a depth-`d` refutation of the `G` instance of size `S` yields a
  depth-`max d 2` refutation of the `H` instance of size at most `S * routingBound D DH`.
- `trailRouting_ac0Frege_pullback`: the same conclusion when the substitution comes from
  edge-disjoint trails, with the `G` instance carrying a single odd charge at the sink.
- `parityAt_flip_even`: flipping an edge set of even degree everywhere (for example a closed
  trail) preserves every vertex parity, so no Tseitin constraint can detect such a flip.
- `gridTseitin_shallow_dt_lb`: every decision tree solving the torus Tseitin search problem has
  height at least `N / 9 - 4`.

What is *not* formalized here is Håstad's grid switching lemma itself, which controls how
random restrictions of this kind simplify depth-`d` formulas.  The lower bounds in
`PNP.HastadGridTseitinLowerBound` instead use a single fixed restriction that embeds a known hard
instance into the grid.
-/

namespace PNP.HastadGridTseitinSwitchingCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence PNP.AC02FregeWRPBarrier PNP.AC0FregeTseitinCore
open PNP.GridTseitinBlockAndKTreeCore

/-! ### Section 1: The clauses of a parity constraint -/

/-- Every clause of `parityClausesAux vs t` lists the variables `vs` in order, and the values it
forbids (`!l.sign`) have parity `!t`. -/
theorem mem_parityClausesAux_spec {n : Nat} :
    ∀ (vs : List (Fin n)) (t : Bool) (c : Clause n),
      c ∈ parityClausesAux vs t → c.map Lit.var = vs ∧ xorList (fun l : Lit n => !l.sign) c = !t
  | [], t, c, hc => by
      cases t
      · simp [parityClausesAux] at hc
      · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
        subst hc
        exact ⟨rfl, rfl⟩
  | v :: vs, t, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · obtain ⟨h1, h2⟩ := mem_parityClausesAux_spec vs (!t) c' hc'
        refine ⟨by simp only [List.map_cons, h1], ?_⟩
        simp only [xorList, h2]
        cases t <;> rfl
      · obtain ⟨h1, h2⟩ := mem_parityClausesAux_spec vs t c' hc'
        refine ⟨by simp only [List.map_cons, h1], ?_⟩
        simp only [xorList, h2]
        cases t <;> rfl

/-- Conversely, a clause over the variables `vs` whose forbidden values have parity `!t` is a
clause of `parityClausesAux vs t`. -/
theorem mem_parityClausesAux_of_spec {n : Nat} :
    ∀ (vs : List (Fin n)) (t : Bool) (c : Clause n),
      c.map Lit.var = vs → xorList (fun l : Lit n => !l.sign) c = !t → c ∈ parityClausesAux vs t
  | [], t, c, h1, h2 => by
      have hc : c = [] := List.map_eq_nil_iff.mp h1
      subst hc
      cases t
      · simp [xorList] at h2
      · simp [parityClausesAux]
  | v :: vs, t, c, h1, h2 => by
      cases c with
      | nil => simp at h1
      | cons l c' =>
          simp only [List.map_cons, List.cons.injEq] at h1
          obtain ⟨hv, hvs⟩ := h1
          simp only [parityClausesAux, List.mem_append, List.mem_map]
          cases hs : l.sign
          · left
            refine ⟨c', mem_parityClausesAux_of_spec vs (!t) c' hvs ?_, ?_⟩
            · simp only [xorList, hs] at h2
              cases t <;> simp_all
            · cases l; simp_all
          · right
            refine ⟨c', mem_parityClausesAux_of_spec vs t c' hvs ?_, ?_⟩
            · simp only [xorList, hs] at h2
              cases t <;> simp_all
            · cases l; simp_all

/-- Reading off the variables of a clause built from a variable list. -/
theorem map_var_mk {n : Nat} (xs : List (Fin n)) (s : Fin n → Bool) :
    (xs.map fun f => (⟨f, s f⟩ : Lit n)).map Lit.var = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

/-- Clauses of a Tseitin formula come from the parity constraint of some vertex. -/
theorem mem_tseitinCNF_iff (G : TseitinGraph) (charge : Fin G.numV → Bool) (c : Clause G.numE) :
    c ∈ tseitinCNF G charge ↔ ∃ v, c ∈ parityClausesAux (incEdges G v) (charge v) := by
  simp only [tseitinCNF, List.mem_flatMap, List.mem_finRange, true_and]

/-! ### Section 2: Parity-sum toolkit -/

/-- Parity sums commute with mapping. -/
theorem xorList_map {α β : Type} (f : β → Bool) (g : α → β) (xs : List α) :
    xorList f (xs.map g) = xorList (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, xorList, ih]

/-- Parity sums only depend on the values on the list. -/
theorem xorList_congr {α : Type} (f g : α → Bool) (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    xorList f xs = xorList g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [xorList, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A constant factor can be pulled out of a parity sum. -/
theorem xorList_and_left {α : Type} (b : Bool) (f : α → Bool) (xs : List α) :
    xorList (fun x => b && f x) xs = (b && xorList f xs) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      simp only [xorList, ih]
      cases b <;> cases f x <;> cases xorList f xs <;> rfl

/-- A parity sum which is `true` has a witness. -/
theorem exists_of_xorList_true {α : Type} (f : α → Bool) (xs : List α) (h : xorList f xs = true) :
    ∃ x ∈ xs, f x = true := by
  by_contra hno
  simp only [not_exists, not_and, Bool.not_eq_true] at hno
  rw [xorList_eq_false_of_forall f xs hno] at h
  cases h

/-- On a duplicate-free list, the parity of the indicator of `x` is membership of `x`. -/
theorem xorList_decide_eq_memBool {α : Type} [DecidableEq α] (x : α) (ys : List α)
    (hnd : ys.Nodup) : xorList (fun y => decide (x = y)) ys = memBool x ys := by
  by_cases hx : x ∈ ys
  · rw [(memBool_iff x ys).mpr hx]
    have := xorList_point_mass true x ys hnd hx
    rw [← this]
    exact xorList_congr _ _ _ (fun y _ => by by_cases h : x = y <;> simp [h])
  · have hb : memBool x ys = false := by
      cases h : memBool x ys
      · rfl
      · exact absurd ((memBool_iff x ys).mp h) hx
    rw [hb]
    exact xorList_eq_false_of_forall _ _ (fun y hy => decide_eq_false (fun h => hx (h ▸ hy)))

/-- **Exchange of membership parities.**  For duplicate-free lists, the parity of
`|xs ∩ ys|` can be computed from either side. -/
theorem xorList_memBool_comm {α : Type} [DecidableEq α] (xs ys : List α) (hxs : xs.Nodup)
    (hys : ys.Nodup) :
    xorList (fun x => memBool x ys) xs = xorList (fun y => memBool y xs) ys := by
  have h1 : xorList (fun x => memBool x ys) xs =
      xorList (fun x => xorList (fun y => decide (x = y)) ys) xs :=
    xorList_congr _ _ _ (fun x _ => (xorList_decide_eq_memBool x ys hys).symm)
  have h2 : xorList (fun y => memBool y xs) ys =
      xorList (fun y => xorList (fun x => decide (x = y)) xs) ys :=
    xorList_congr _ _ _ (fun y _ => by
      rw [← xorList_decide_eq_memBool y xs hxs]
      exact xorList_congr _ _ _ (fun x _ => by
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]))
  rw [h1, h2, xorList_comm_swap]

/-! ### Section 3: Constant-size depth-`2` derivations -/

section Derivations

variable {m : Nat} {cnf : CNF m} {maxSz : Nat}

/-- From a derived line `⊢ Δ` with `Δ ⊆ fs`, finish with the line `⊢ ⋁ fs`. -/
def finishOrOfSubset (b : AC0FregeBuilder cnf 2 maxSz) (i : Nat) (Δ fs : List (AC02Formula m))
    (B : Nat) (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨[], Δ⟩)
    (hsub : ∀ x ∈ Δ, x ∈ fs) (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1) (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (b.steps.length + 2 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } :=
  let h1 := pushStruct b i [] Δ [] fs hi (fun _ h => by cases h) hsub rfl hnx
    (seqDepth_le_of_all [] fs 2 (fun _ h => by cases h)
      (fun φ hφ => Nat.le_trans (hd φ hφ) (by omega)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  packOrFinish h1.builder h1.idx fs h1.get_eq hnx hd hsz (by rw [h1.len_eq]; omega)

/-- `⊢ ⋁ fs` when `fs` contains the constant `true`. -/
def deriveOrConstTrue (fs : List (AC02Formula m)) (B : Nat)
    (hmem : AC02Formula.const true ∈ fs) (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1) (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (3 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } :=
  let h1 := pushSt (AC0FregeBuilder.empty cnf 2 maxSz) .constTrueR rfl
    (seqDepth_le_of_all [] [.const true] 2 (fun _ h => by cases h)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
  finishOrOfSubset h1.builder h1.idx [.const true] fs B h1.get_eq
    (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem) hnx hd hsz
    (by rw [h1.len_eq]; simp only [AC0FregeBuilder.empty, List.length_nil]; omega)

/-- `⊢ ⋁ fs` when `fs` contains `¬ false`. -/
def deriveOrNegConstFalse (fs : List (AC02Formula m)) (B : Nat)
    (hmem : AC02Formula.neg (.const false) ∈ fs) (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1) (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (4 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } :=
  let h1 := pushSt (AC0FregeBuilder.empty cnf 2 maxSz) .constFalseL rfl
    (seqDepth_le_of_all [.const false] [] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _)
      (fun _ h => by cases h))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
  let h2 := pushNegR h1.builder h1.idx (.const false) [] [] h1.get_eq
    (seqDepth_le_of_all [] [.neg (.const false)] 2 (fun _ h => by cases h)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        have := hsz; omega)
  finishOrOfSubset h2.builder h2.idx [.neg (.const false)] fs B h2.get_eq
    (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem) hnx hd hsz
    (by rw [h2.len_eq, h1.len_eq]; simp only [AC0FregeBuilder.empty, List.length_nil]; omega)

/-- `⊢ ⋁ fs` when `fs` contains both `x` and `¬ x` for a variable `x`. -/
def deriveOrComplementary (fs : List (AC02Formula m)) (B : Nat) (f : Fin m)
    (hpos : AC02Formula.var f ∈ fs) (hneg : AC02Formula.neg (.var f) ∈ fs)
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1) (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (4 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } :=
  let h1 := pushSt (AC0FregeBuilder.empty cnf 2 maxSz) (.ax (.var f)) rfl
    (seqDepth_le_of_all [.var f] [.var f] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
  let h2 := pushNegR h1.builder h1.idx (.var f) [] [.var f] h1.get_eq
    (seqDepth_le_of_all [] [.neg (.var f), .var f] 2 (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ
        · exact Nat.zero_le _
        · rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le _))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        have := hsz; omega)
  finishOrOfSubset h2.builder h2.idx [.neg (.var f), .var f] fs B h2.get_eq
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hneg
      · rcases List.mem_singleton.mp hx with rfl; exact hpos) hnx hd hsz
    (by rw [h2.len_eq, h1.len_eq]; simp only [AC0FregeBuilder.empty, List.length_nil]; omega)

/-- Push, for each `φ ∈ L`, the axiom `φ ⊢ φ` weakened to `φ ⊢ fs`. -/
def pushAxBranches (fs : List (AC02Formula m)) (hfsnx : fs.all AC02Formula.hasNoXor = true)
    (hfsd : ∀ φ ∈ fs, φ.depth ≤ 1) :
    ∀ (b : AC0FregeBuilder cnf 2 maxSz) (L : List (AC02Formula m)),
      (∀ φ ∈ L, φ ∈ fs) → (∀ φ ∈ L, φ.hasNoXor = true) → (∀ φ ∈ L, φ.depth ≤ 1) →
      (∀ φ ∈ L, 2 * φ.size + 1 ≤ maxSz) →
      (∀ φ ∈ L, φ.size + AC02Formula.size.sumSize fs + 1 ≤ maxSz) →
      BrRes b (L.map fun φ => (⟨[φ], fs⟩ : AC0Sequent m)) (2 * L.length)
  | b, [], _, _, _, _, _ =>
      ⟨b, [], fun _ _ h => h, rfl, fun q hq => by simp at hq, by simp⟩
  | b, φ :: L, hmem, hnx, hd, hs1, hs2 =>
      let h1 := pushSt b (.ax φ) (hnx φ List.mem_cons_self)
        (seqDepth_le_of_all [φ] [φ] 2
          (fun ψ hψ => by
            rcases List.mem_singleton.mp hψ with rfl
            exact Nat.le_trans (hd ψ List.mem_cons_self) (by omega))
          (fun ψ hψ => by
            rcases List.mem_singleton.mp hψ with rfl
            exact Nat.le_trans (hd ψ List.mem_cons_self) (by omega)))
        (by
          have := hs1 φ List.mem_cons_self
          dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
          omega)
      let h2 := pushStruct h1.builder h1.idx [φ] [φ] [φ] fs h1.get_eq (fun x hx => hx)
        (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem _ List.mem_cons_self)
        (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hnx φ List.mem_cons_self)
        hfsnx
        (seqDepth_le_of_all [φ] fs 2
          (fun ψ hψ => by
            rcases List.mem_singleton.mp hψ with rfl
            exact Nat.le_trans (hd ψ List.mem_cons_self) (by omega))
          (fun ψ hψ => Nat.le_trans (hfsd ψ hψ) (by omega)))
        (by
          have := hs2 φ List.mem_cons_self
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          omega)
      let r := pushAxBranches fs hfsnx hfsd h2.builder L
        (fun ψ hψ => hmem ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ => hnx ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ => hd ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ => hs1 ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ => hs2 ψ (List.mem_cons_of_mem _ hψ))
      ⟨r.builder, h2.idx :: r.idxs, monoExt_trans h1.mono (monoExt_trans h2.mono r.mono),
        by simp only [List.length_cons, List.length_map, r.len_idxs],
        fun q hq => by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact r.mono _ _ h2.get_eq
          · exact r.get_all q hq,
        by rw [r.len_eq, h2.len_eq, h1.len_eq, List.length_cons]; omega⟩

/-- **Weakening derivation.**  If every formula of the hypothesis clause `clauseToAC02 c₀`
(`c₀ ∈ cnf`) occurs in `fs`, then `⊢ ⋁ fs` has a short depth-`2` derivation. -/
def deriveOrWeakening (fs : List (AC02Formula m)) (B : Nat) (c₀ : Clause m) (hc₀ : c₀ ∈ cnf)
    (hsub : ∀ φ ∈ c₀.map litToAC02, φ ∈ fs) (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1) (hfsz : ∀ φ ∈ fs, φ.size ≤ 2)
    (hsz0 : 2 * c₀.length + 6 * fs.length + 8 ≤ maxSz)
    (hB : (6 + 2 * c₀.length + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } :=
  let L₀ := c₀.map litToAC02
  have hL₀nx : ∀ φ ∈ L₀, φ.hasNoXor = true := fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    dsimp only [litToAC02]; cases l.sign <;> rfl
  have hL₀d : ∀ φ ∈ L₀, φ.depth ≤ 1 := fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    rw [litToAC02_depth]; omega
  have hL₀s : ∀ φ ∈ L₀, φ.size ≤ 2 := fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
  have hsumL : ∀ (xs : List (AC02Formula m)), (∀ φ ∈ xs, φ.size ≤ 2) →
      AC02Formula.size.sumSize xs ≤ 2 * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons x xs ih =>
        have h1 := hxs x List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [AC02Formula.size.sumSize, List.length_cons]
        omega
  have hL₀sum : AC02Formula.size.sumSize L₀ ≤ 2 * c₀.length := by
    have := hsumL L₀ hL₀s; simpa [L₀] using this
  have hfssum : AC02Formula.size.sumSize fs ≤ 2 * fs.length := hsumL fs hfsz
  let O := AC02Formula.orList L₀
  have hOnx : O.hasNoXor = true := (allNoXor_eq_all L₀).trans (List.all_eq_true.mpr hL₀nx)
  have hOd : O.depth ≤ 2 := by
    change 1 + AC02Formula.depth.maxDepth L₀ ≤ 2
    have := maxDepth_le_of_all L₀ 1 hL₀d; omega
  have hOs : O.size = 1 + AC02Formula.size.sumSize L₀ := rfl
  let h1 := pushSt (AC0FregeBuilder.empty cnf 2 maxSz) (.hyp c₀) (decide_eq_true hc₀)
    (seqDepth_le_of_all [] [O] 2 (fun _ h => by cases h)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hOd))
    (by
      change 0 + (O.size + 0) + 1 ≤ maxSz
      omega)
  let h2 := pushStruct h1.builder h1.idx [] [O] [] (O :: fs) h1.get_eq (fun _ h => by cases h)
    (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self) rfl
    (by simp only [List.all_cons, hOnx, Bool.true_and]; exact hnx)
    (seqDepth_le_of_all [] (O :: fs) 2 (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ
        · exact hOd
        · exact Nat.le_trans (hd φ hφ) (by omega)))
    (by
      change 0 + (O.size + AC02Formula.size.sumSize fs) + 1 ≤ maxSz
      omega)
  let r := pushAxBranches fs hnx hd h2.builder L₀ hsub hL₀nx hL₀d
    (fun φ hφ => by have := hL₀s φ hφ; omega)
    (fun φ hφ => by have := hL₀s φ hφ; omega)
  let h3 := pushOrL r.builder r.idxs L₀ [] fs (by rw [r.len_idxs, List.length_map]) rfl hnx
    (fun q hq => by
      have hq' : (q.1, (⟨[q.2], fs⟩ : AC0Sequent m)) ∈
          r.idxs.zip (L₀.map fun φ => (⟨[φ], fs⟩ : AC0Sequent m)) := by
        rw [List.zip_map_right]
        exact List.mem_map_of_mem (f := Prod.map id fun φ => (⟨[φ], fs⟩ : AC0Sequent m)) hq
      exact r.get_all _ hq')
    (seqDepth_le_of_all [O] fs 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hOd)
      (fun φ hφ => Nat.le_trans (hd φ hφ) (by omega)))
    (by
      change O.size + 0 + AC02Formula.size.sumSize fs + 1 ≤ maxSz
      omega)
  let h4 := pushCut h3.builder h2.idx h3.idx O [] fs (h3.mono _ _ (r.mono _ _ h2.get_eq))
    h3.get_eq
    (seqDepth_le_of_all [] fs 2 (fun _ h => by cases h)
      (fun φ hφ => Nat.le_trans (hd φ hφ) (by omega)))
    (by
      change 0 + AC02Formula.size.sumSize fs + 1 ≤ maxSz
      omega)
  finishOrOfSubset h4.builder h4.idx fs fs B h4.get_eq (fun x hx => hx) hnx hd (by omega)
    (by
      rw [h4.len_eq, h3.len_eq, r.len_eq, h2.len_eq, h1.len_eq]
      simp only [AC0FregeBuilder.empty, List.length_nil, L₀, List.length_map]
      have : (0 + 1 + 1 + 2 * c₀.length + 1 + 1 + 2 + 2 * fs.length) ≤
          6 + 2 * c₀.length + 2 * fs.length := by omega
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right maxSz this) 1) hB)

end Derivations

/-! ### Section 4: Routing substitutions -/

/-- The substitution induced by a routing: a `G`-edge is sent to the `H`-edge variable it is
routed to, or to a constant if it is not routed. -/
def routingSubst {nG nH : Nat} (routeOf : Fin nG → Option (Fin nH)) (fixOf : Fin nG → Bool)
    (e : Fin nG) : AC02Formula nH :=
  match routeOf e with
  | some f => .var f
  | none => .const (fixOf e)

/-- Which `H`-vertex (if any) sits at a `G`-vertex, read as a membership test on `H`-edges. -/
def branchIncident (H : TseitinGraph) (o : Option (Fin H.numV)) (f : Fin H.numE) : Bool :=
  match o with
  | some v => memBool f (incEdges H v)
  | none => false

/-- The charge of the `H`-vertex (if any) sitting at a `G`-vertex. -/
def branchChargeOf (H : TseitinGraph) (χH : Fin H.numV → Bool) (o : Option (Fin H.numV)) : Bool :=
  match o with
  | some v => χH v
  | none => false

/-- **Parity conditions for a routing restriction.**
- `odd`: at every `G`-vertex `u`, an `H`-edge `f` is routed through an odd number of the edges at
  `u` exactly when `u` hosts an endpoint of `f`.
- `charge`: the charge of `u` equals the parity of the constants fixed to `true` at `u`, plus the
  charge of the `H`-vertex hosted at `u` (if any). -/
structure TseitinRoutingSpec (G H : TseitinGraph) (χG : Fin G.numV → Bool)
    (χH : Fin H.numV → Bool) (routeOf : Fin G.numE → Option (Fin H.numE))
    (fixOf : Fin G.numE → Bool) (branchOf : Fin G.numV → Option (Fin H.numV)) : Prop where
  odd : ∀ u f, xorList (fun e => decide (routeOf e = some f)) (incEdges G u) =
    branchIncident H (branchOf u) f
  charge : ∀ u, χG u = xor (xorList (fun e => (routeOf e).isNone && fixOf e) (incEdges G u))
    (branchChargeOf H χH (branchOf u))

/-- A routing restriction whose source graph is the `N × N` torus. -/
abbrev GridRestriction (N : Nat) (hN : 2 ≤ N) (H : TseitinGraph) (χH : Fin H.numV → Bool)
    (routeOf : Fin (torus2D N hN).numE → Option (Fin H.numE))
    (fixOf : Fin (torus2D N hN).numE → Bool)
    (branchOf : Fin (torus2D N hN).numV → Option (Fin H.numV)) : Prop :=
  TseitinRoutingSpec (torus2D N hN) H (vertexZeroCharge (torus2D N hN)) χH routeOf fixOf branchOf

/-- Literals substituted by a routing have depth `0`. -/
theorem substLit_routing_depth {nG nH : Nat} (routeOf : Fin nG → Option (Fin nH))
    (fixOf : Fin nG → Bool) (l : Lit nG) :
    (substLit (routingSubst routeOf fixOf) l).depth = 0 := by
  dsimp only [substLit, routingSubst]
  cases routeOf l.var <;> cases l.sign <;> rfl

/-- Literals substituted by a routing have size at most `2`. -/
theorem substLit_routing_size {nG nH : Nat} (routeOf : Fin nG → Option (Fin nH))
    (fixOf : Fin nG → Bool) (l : Lit nG) :
    (substLit (routingSubst routeOf fixOf) l).size ≤ 2 := by
  dsimp only [substLit, routingSubst]
  cases routeOf l.var <;> cases l.sign <;> simp [AC02Formula.size]

/-- Literals substituted by a routing contain no parity gates. -/
theorem substLit_routing_noXor {nG nH : Nat} (routeOf : Fin nG → Option (Fin nH))
    (fixOf : Fin nG → Bool) (l : Lit nG) :
    (substLit (routingSubst routeOf fixOf) l).hasNoXor = true := by
  dsimp only [substLit, routingSubst]
  cases routeOf l.var <;> cases l.sign <;> rfl

/-- **Semantic core of the weakening case.**  If no literal of the `G`-clause `c` becomes a
tautological constant and no two literals routed to the same `H`-variable have opposite signs,
then the routing maps `c` onto a weakening of an axiom of the Tseitin formula of `H`. -/
theorem routing_weakening_witness (G H : TseitinGraph) (χG : Fin G.numV → Bool)
    (χH : Fin H.numV → Bool) (routeOf : Fin G.numE → Option (Fin H.numE))
    (fixOf : Fin G.numE → Bool) (branchOf : Fin G.numV → Option (Fin H.numV))
    (hspec : TseitinRoutingSpec G H χG χH routeOf fixOf branchOf) (u : Fin G.numV)
    (c : Clause G.numE) (hc : c ∈ parityClausesAux (incEdges G u) (χG u))
    (hconst : ∀ l ∈ c, routeOf l.var = none → fixOf l.var = !l.sign)
    (hcons : ∀ l ∈ c, ∀ l' ∈ c, ∀ f, routeOf l.var = some f → routeOf l'.var = some f →
      l.sign = l'.sign) :
    ∃ v, ∃ c₀ : Clause H.numE, c₀ ∈ tseitinCNF H χH ∧ c₀.map Lit.var = incEdges H v ∧
      ∀ φ ∈ c₀.map litToAC02, φ ∈ c.map (substLit (routingSubst routeOf fixOf)) := by
  obtain ⟨hvars, hpar⟩ := mem_parityClausesAux_spec _ _ c hc
  -- the sign of `f`, read off any literal routed to `f`
  let signOf : Fin H.numE → Bool := fun f =>
    match c.find? (fun l => decide (routeOf l.var = some f)) with
    | some l => l.sign
    | none => true
  have hsignOf : ∀ l ∈ c, ∀ f, routeOf l.var = some f → signOf f = l.sign := by
    intro l hl f hf
    dsimp only [signOf]
    cases hfind : c.find? (fun l => decide (routeOf l.var = some f)) with
    | none =>
        exact absurd (decide_eq_true hf) (by
          have := List.find?_eq_none.mp hfind l hl
          simpa using this)
    | some l' =>
        have hl' := List.mem_of_find?_eq_some hfind
        have hf' : routeOf l'.var = some f := by
          have := List.find?_some hfind; simpa using this
        exact hcons l' hl' l hl f hf' hf
  -- every literal's forbidden value through the routing
  let g : Fin G.numE → Bool := fun e =>
    match routeOf e with
    | none => fixOf e
    | some f => !signOf f
  have hg : ∀ l ∈ c, (!l.sign) = g l.var := by
    intro l hl
    dsimp only [g]
    cases hr : routeOf l.var with
    | none => exact (hconst l hl hr).symm
    | some f => show (!l.sign) = !signOf f; rw [hsignOf l hl f hr]
  have hparG : xorList g (incEdges G u) = !χG u := by
    rw [← hvars, xorList_map, ← hpar]
    exact (xorList_congr _ _ _ hg).symm
  -- split `g` into its constant and routed parts
  let A : Fin G.numE → Bool := fun e => (routeOf e).isNone && fixOf e
  let Bp : Fin G.numE → Bool := fun e =>
    xorList (fun f => decide (routeOf e = some f) && !signOf f) (List.finRange H.numE)
  have hgsplit : ∀ e, g e = xor (A e) (Bp e) := by
    intro e
    dsimp only [g, A, Bp]
    cases hr : routeOf e with
    | none =>
        simp only [Option.isNone_none, Bool.true_and]
        rw [xorList_eq_false_of_forall _ _ (fun f _ => by simp)]
        simp
    | some f₀ =>
        simp only [Option.isNone_some, Bool.false_and, Bool.false_xor]
        have := xorList_point_mass (!signOf f₀) f₀ (List.finRange H.numE)
          (List.nodup_finRange _) (List.mem_finRange f₀)
        rw [← this]
        exact xorList_congr _ _ _ (fun f _ => by
          by_cases h : f₀ = f
          · subst h; simp
          · simp [h])
  have hBsum : xorList Bp (incEdges G u) =
      xorList (fun f => branchIncident H (branchOf u) f && !signOf f) (List.finRange H.numE) := by
    dsimp only [Bp]
    rw [xorList_comm_swap]
    refine xorList_congr _ _ _ (fun f _ => ?_)
    rw [← hspec.odd u f]
    have := xorList_and_left (!signOf f) (fun e => decide (routeOf e = some f)) (incEdges G u)
    rw [Bool.and_comm, ← this]
    exact xorList_congr _ _ _ (fun e _ => Bool.and_comm _ _)
  have htot : xorList g (incEdges G u) =
      xor (xorList A (incEdges G u)) (xorList Bp (incEdges G u)) := by
    rw [← xorList_xor_eq]
    exact xorList_congr _ _ _ (fun e _ => hgsplit e)
  have hchg := hspec.charge u
  cases hb : branchOf u with
  | none =>
      exfalso
      have hB0 : xorList Bp (incEdges G u) = false := by
        rw [hBsum, hb]
        exact xorList_eq_false_of_forall _ _ (fun f _ => by simp [branchIncident])
      rw [hb] at hchg
      simp only [branchChargeOf, Bool.xor_false] at hchg
      rw [htot, hB0, Bool.xor_false] at hparG
      dsimp only [A] at hparG
      rw [← hchg] at hparG
      cases χG u <;> simp at hparG
  | some v =>
      have hBv : xorList Bp (incEdges G u) = xorList (fun f => !signOf f) (incEdges H v) := by
        rw [hBsum, hb]
        simp only [branchIncident]
        unfold incEdges
        rw [xorList_filter_eq]
        refine xorList_congr _ _ _ (fun f _ => ?_)
        have hmb : memBool f ((List.finRange H.numE).filter fun e =>
            decide ((H.endpoints e).1 = v || (H.endpoints e).2 = v)) =
            decide ((H.endpoints f).1 = v || (H.endpoints f).2 = v) := by
          cases h : decide ((H.endpoints f).1 = v || (H.endpoints f).2 = v)
          · cases hm : memBool f ((List.finRange H.numE).filter fun e =>
                decide ((H.endpoints e).1 = v || (H.endpoints e).2 = v))
            · rfl
            · have := (List.mem_filter.mp ((memBool_iff _ _).mp hm)).2
              rw [h] at this; cases this
          · exact (memBool_iff _ _).mpr (List.mem_filter.mpr ⟨List.mem_finRange f, h⟩)
        rw [hmb]
        cases decide ((H.endpoints f).1 = v || (H.endpoints f).2 = v) <;> simp
      rw [hb] at hchg
      simp only [branchChargeOf] at hchg
      let c₀ : Clause H.numE := (incEdges H v).map fun f => ⟨f, signOf f⟩
      refine ⟨v, c₀, ?_, map_var_mk _ _, ?_⟩
      · rw [mem_tseitinCNF_iff]
        refine ⟨v, mem_parityClausesAux_of_spec _ _ c₀ (map_var_mk _ _) ?_⟩
        rw [xorList_map]
        change xorList (fun f => !signOf f) (incEdges H v) = !χH v
        have key : ∀ a x y : Bool, xor a x = !(xor a y) → x = !y := by decide
        rw [htot, hBv] at hparG
        dsimp only [A] at hparG
        rw [hchg] at hparG
        exact key _ _ _ hparG
      · intro φ hφ
        simp only [c₀, List.map_map, List.mem_map, Function.comp_apply] at hφ
        obtain ⟨f, hf, rfl⟩ := hφ
        have hodd := hspec.odd u f
        rw [hb] at hodd
        have hmem : branchIncident H (some v) f = true := by
          simp only [branchIncident]; exact (memBool_iff _ _).mpr hf
        rw [hmem] at hodd
        obtain ⟨e, he, hre⟩ := exists_of_xorList_true _ _ hodd
        have hre' : routeOf e = some f := of_decide_eq_true hre
        rw [← hvars] at he
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
        rw [List.mem_map]
        refine ⟨l, hl, ?_⟩
        dsimp only [substLit, routingSubst, litToAC02]
        rw [hre', hsignOf l hl f hre']

/-- Per-sequent size budget used by `routingClauseDerivation`. -/
def routingMaxSz (D DH : Nat) : Nat := 8 * (D + DH) + 16

/-- Derivation size budget used by `routingClauseDerivation`. -/
def routingBound (D DH : Nat) : Nat := (2 * D + 2 * DH + 8) * routingMaxSz D DH + 1

/-- **Every routed axiom is derivable.**  Under `TseitinRoutingSpec`, if `G` has degree `≤ D` and
`H` has degree `≤ DH`, every substituted axiom of the Tseitin formula of `G` has a depth-`2`
derivation from the Tseitin formula of `H` of symbol size at most `routingBound D DH`. -/
noncomputable def routingClauseDerivation (G H : TseitinGraph) (χG : Fin G.numV → Bool)
    (χH : Fin H.numV → Bool) (routeOf : Fin G.numE → Option (Fin H.numE))
    (fixOf : Fin G.numE → Bool) (branchOf : Fin G.numV → Option (Fin H.numV))
    (hspec : TseitinRoutingSpec G H χG χH routeOf fixOf branchOf) (D DH : Nat)
    (hdegG : ∀ u, (incEdges G u).length ≤ D) (hdegH : ∀ v, (incEdges H v).length ≤ DH)
    (c : Clause G.numE) (hc : c ∈ tseitinCNF G χG) :
    { πc : AC0FregeDerivation (tseitinCNF H χH) 2
        ⟨[], [substAC02 (routingSubst routeOf fixOf) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ routingBound D DH } := by
  classical
  rw [substAC02_clauseToAC02]
  let σ := routingSubst routeOf fixOf
  let fs := c.map (substLit σ)
  have hu : ∃ u, c ∈ parityClausesAux (incEdges G u) (χG u) := (mem_tseitinCNF_iff G χG c).mp hc
  have hclen : c.length ≤ D := by
    obtain ⟨u, hcu⟩ := hu
    have := congrArg List.length (mem_parityClausesAux_spec _ _ c hcu).1
    rw [List.length_map] at this
    rw [this]; exact hdegG u
  have hfslen : fs.length ≤ D := by simpa [fs] using hclen
  have hnx : fs.all AC02Formula.hasNoXor = true := List.all_eq_true.mpr (fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ; exact substLit_routing_noXor routeOf fixOf l)
  have hd : ∀ φ ∈ fs, φ.depth ≤ 1 := fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ; rw [substLit_routing_depth]; omega
  have hfsz : ∀ φ ∈ fs, φ.size ≤ 2 := fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ; exact substLit_routing_size routeOf fixOf l
  have hsumfs : AC02Formula.size.sumSize fs ≤ 2 * fs.length := by
    have : ∀ (xs : List (AC02Formula H.numE)), (∀ φ ∈ xs, φ.size ≤ 2) →
        AC02Formula.size.sumSize xs ≤ 2 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp [AC02Formula.size.sumSize]
      | cons x xs ih =>
          have h1 := hxs x List.mem_cons_self
          have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
          simp only [AC02Formula.size.sumSize, List.length_cons]
          omega
    exact this fs hfsz
  have hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ routingMaxSz D DH := by
    unfold routingMaxSz; omega
  have hBsmall : ∀ k, k ≤ 6 + 2 * DH + 2 * D →
      k * routingMaxSz D DH + 1 ≤ routingBound D DH := by
    intro k hk
    unfold routingBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
  by_cases hA1 : ∃ l ∈ c, routeOf l.var = none ∧ fixOf l.var = true ∧ l.sign = true
  · have hB3 := hBsmall (3 + 2 * fs.length) (by omega)
    refine deriveOrConstTrue fs _ ?_ hnx hd hsz hB3
    obtain ⟨l, hl, hr, hfx, hs⟩ := hA1
    refine List.mem_map.mpr ⟨l, hl, ?_⟩
    dsimp only [σ, substLit, routingSubst]
    rw [hs, hr, hfx]; rfl
  by_cases hA2 : ∃ l ∈ c, routeOf l.var = none ∧ fixOf l.var = false ∧ l.sign = false
  · have hB4 := hBsmall (4 + 2 * fs.length) (by omega)
    refine deriveOrNegConstFalse fs _ ?_ hnx hd hsz hB4
    obtain ⟨l, hl, hr, hfx, hs⟩ := hA2
    refine List.mem_map.mpr ⟨l, hl, ?_⟩
    dsimp only [σ, substLit, routingSubst]
    rw [hs, hr, hfx]; rfl
  by_cases hBc : ∃ f, (∃ l ∈ c, routeOf l.var = some f ∧ l.sign = true) ∧
      (∃ l' ∈ c, routeOf l'.var = some f ∧ l'.sign = false)
  · let f := Classical.choose hBc
    have hf := Classical.choose_spec hBc
    have hB4 := hBsmall (4 + 2 * fs.length) (by omega)
    refine deriveOrComplementary fs _ f ?_ ?_ hnx hd hsz hB4
    · obtain ⟨l, hl, hr, hs⟩ := hf.1
      refine List.mem_map.mpr ⟨l, hl, ?_⟩
      dsimp only [σ, substLit, routingSubst]; rw [hs, hr]; rfl
    · obtain ⟨l', hl', hr', hs'⟩ := hf.2
      refine List.mem_map.mpr ⟨l', hl', ?_⟩
      dsimp only [σ, substLit, routingSubst]; rw [hs', hr']; rfl
  have hconst : ∀ l ∈ c, routeOf l.var = none → fixOf l.var = !l.sign := by
    intro l hl hr
    cases hs : l.sign <;> cases hfx : fixOf l.var
    · exact absurd ⟨l, hl, hr, hfx, hs⟩ hA2
    · rfl
    · rfl
    · exact absurd ⟨l, hl, hr, hfx, hs⟩ hA1
  have hcons : ∀ l ∈ c, ∀ l' ∈ c, ∀ f, routeOf l.var = some f → routeOf l'.var = some f →
      l.sign = l'.sign := by
    intro l hl l' hl' f hr hr'
    cases hs : l.sign <;> cases hs' : l'.sign
    · rfl
    · exact absurd ⟨f, ⟨l', hl', hr', hs'⟩, ⟨l, hl, hr, hs⟩⟩ hBc
    · exact absurd ⟨f, ⟨l, hl, hr, hs⟩, ⟨l', hl', hr', hs'⟩⟩ hBc
    · rfl
  let u := Classical.choose hu
  have hcu := Classical.choose_spec hu
  have hw := routing_weakening_witness G H χG χH routeOf fixOf branchOf hspec u c hcu hconst hcons
  let v := Classical.choose hw
  have hw2 := Classical.choose_spec hw
  let c₀ := Classical.choose hw2
  have hc₀ := Classical.choose_spec hw2
  have hc₀len : c₀.length ≤ DH := by
    have := congrArg List.length hc₀.2.1
    rw [List.length_map] at this
    rw [this]; exact hdegH v
  have hB6 := hBsmall (6 + 2 * c₀.length + 2 * fs.length) (by omega)
  exact deriveOrWeakening fs _ c₀ hc₀.1 hc₀.2.2 hnx hd hfsz
    (by unfold routingMaxSz; omega) hB6

/-- **Pullback of bounded-depth Frege refutations along a routing restriction.**  A depth-`d`
refutation of the Tseitin formula of `G` of symbol size `S` yields a depth-`max d 2` refutation
of the Tseitin formula of `H` of symbol size at most `S * routingBound D DH`. -/
noncomputable def routing_ac0Frege_pullback (G H : TseitinGraph) (χG : Fin G.numV → Bool)
    (χH : Fin H.numV → Bool) (routeOf : Fin G.numE → Option (Fin H.numE))
    (fixOf : Fin G.numE → Bool) (branchOf : Fin G.numV → Option (Fin H.numV))
    (hspec : TseitinRoutingSpec G H χG χH routeOf fixOf branchOf) (D DH : Nat)
    (hdegG : ∀ u, (incEdges G u).length ≤ D) (hdegH : ∀ v, (incEdges H v).length ≤ DH)
    {d : Nat} (π : AC0FregeRefutation (tseitinCNF G χG) d) :
    { π' : AC0FregeRefutation (tseitinCNF H χH) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * routingBound D DH } := by
  have hBpos : 1 ≤ routingBound D DH := by unfold routingBound; omega
  obtain ⟨π', hπ'⟩ := ac0Frege_cnf_pullback (d₀ := 0) (s₀ := 1) (d_hyp := 2)
    (B := routingBound D DH) (routingSubst routeOf fixOf)
    (fun e => by dsimp only [routingSubst]; cases routeOf e <;> rfl)
    (fun e => by dsimp only [routingSubst]; cases routeOf e <;> exact Nat.le_refl 0)
    (Nat.le_refl 1)
    (fun e => by dsimp only [routingSubst]; cases routeOf e <;> exact Nat.le_refl 1)
    hBpos
    (routingClauseDerivation G H χG χH routeOf fixOf branchOf hspec D DH hdegG hdegH) π
  refine ⟨π', ?_⟩
  rw [Nat.max_eq_right hBpos] at hπ'
  exact hπ'

/-! ### Section 5: Trails and endpoint parity -/

/-- `IsTrail G s es t`: the edge list `es` walks from `s` to `t` in `G`. -/
inductive IsTrail (G : TseitinGraph) : Fin G.numV → List (Fin G.numE) → Fin G.numV → Prop
  | nil (u : Fin G.numV) : IsTrail G u [] u
  | cons {u w v : Fin G.numV} {es : List (Fin G.numE)} (e : Fin G.numE)
      (he : G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) (rest : IsTrail G w es v) :
      IsTrail G u (e :: es) v

/-- Concatenation of trails. -/
theorem IsTrail.append {G : TseitinGraph} {s w t : Fin G.numV} {es es' : List (Fin G.numE)}
    (h1 : IsTrail G s es w) (h2 : IsTrail G w es' t) : IsTrail G s (es ++ es') t := by
  induction h1 with
  | nil _ => exact h2
  | cons e he _ ih => exact .cons e he (ih h2)

/-- **Endpoint parity.**  The edges of `es` meet every vertex an even number of times, except
that they meet `s` and `t` an odd number of times (when `s ≠ t`). -/
def EndParity (G : TseitinGraph) (es : List (Fin G.numE)) (s t : Fin G.numV) : Prop :=
  ∀ u, xorList (fun e => memBool e es) (incEdges G u) = xor (decide (s = u)) (decide (t = u))

/-- Membership of an edge in `incEdges G v` is the parity of its endpoint indicators. -/
theorem memBool_incEdges_eq_xor (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    memBool e (incEdges G v) =
      xor (decide ((G.endpoints e).1 = v)) (decide ((G.endpoints e).2 = v)) := by
  have hne := G.no_self_loop e
  by_cases h1 : (G.endpoints e).1 = v
  · have h2 : ¬ (G.endpoints e).2 = v := fun h2 => hne (h1.trans h2.symm)
    rw [(memBool_iff _ _).mpr ((mem_incEdges_iff G v e).mpr (Or.inl h1))]
    simp [h1, h2]
  · by_cases h2 : (G.endpoints e).2 = v
    · rw [(memBool_iff _ _).mpr ((mem_incEdges_iff G v e).mpr (Or.inr h2))]
      simp [h1, h2]
    · have hm : memBool e (incEdges G v) = false := by
        cases hm : memBool e (incEdges G v)
        · rfl
        · rcases (mem_incEdges_iff G v e).mp ((memBool_iff _ _).mp hm) with h | h
          · exact absurd h h1
          · exact absurd h h2
      rw [hm]
      simp [h1, h2]

/-- Telescoping of endpoint indicators along a trail. -/
theorem IsTrail.incidence_xor {G : TseitinGraph} {s t : Fin G.numV} {es : List (Fin G.numE)}
    (h : IsTrail G s es t) (u : Fin G.numV) :
    xorList (fun e => xor (decide ((G.endpoints e).1 = u)) (decide ((G.endpoints e).2 = u))) es =
      xor (decide (s = u)) (decide (t = u)) := by
  induction h with
  | nil _ => simp [xorList]
  | @cons a w b es e he _ ih =>
      rw [xorList, ih]
      rcases he with h | h <;> rw [h] <;>
        cases decide (a = u) <;> cases decide (w = u) <;> cases decide (b = u) <;> rfl

/-- **Trails have endpoint parity.** -/
theorem IsTrail.endParity {G : TseitinGraph} {s t : Fin G.numV} {es : List (Fin G.numE)}
    (h : IsTrail G s es t) (hnd : es.Nodup) : EndParity G es s t := by
  intro u
  rw [xorList_memBool_comm (incEdges G u) es (nodup_incEdges G u) hnd,
    xorList_congr _ _ _ (fun e _ => memBool_incEdges_eq_xor G u e)]
  exact h.incidence_xor u

/-! ### Section 6: Routing along edge-disjoint trails -/

/-- The `H`-edge whose trail contains a given `G`-edge, if any. -/
def trailRouteOf {nG : Nat} {H : TseitinGraph} (route : Fin H.numE → List (Fin nG)) (e : Fin nG) :
    Option (Fin H.numE) :=
  (List.finRange H.numE).find? fun f => memBool e (route f)

/-- The constant fixed on a `G`-edge: the parity of the flip trails (of odd `H`-vertices) through
it. -/
def trailFixOf {nG : Nat} {H : TseitinGraph} (χH : Fin H.numV → Bool)
    (flip : Fin H.numV → List (Fin nG)) (e : Fin nG) : Bool :=
  xorList (fun v => χH v && memBool e (flip v)) (List.finRange H.numV)

/-- The `H`-vertex placed at a `G`-vertex, if any. -/
def branchInv {nG : Nat} {H : TseitinGraph} (branch : Fin H.numV → Fin nG) (u : Fin nG) :
    Option (Fin H.numV) :=
  (List.finRange H.numV).find? fun v => decide (branch v = u)

/-- With pairwise edge-disjoint trails, `trailRouteOf` finds the trail containing an edge. -/
theorem trailRouteOf_eq_some_iff {nG : Nat} {H : TseitinGraph} (route : Fin H.numE → List (Fin nG))
    (hdisj : ∀ f f' e, e ∈ route f → e ∈ route f' → f = f') (e : Fin nG) (f : Fin H.numE) :
    trailRouteOf route e = some f ↔ e ∈ route f := by
  constructor
  · intro h
    have h' : (List.finRange H.numE).find? (fun f => memBool e (route f)) = some f := h
    have h2 : memBool e (route f) = true :=
      List.find?_some (p := fun f => memBool e (route f)) h'
    exact (memBool_iff _ _).mp h2
  · intro he
    cases hfind : trailRouteOf route e with
    | none =>
        exfalso
        have := List.find?_eq_none.mp hfind f (List.mem_finRange f)
        exact this ((memBool_iff _ _).mpr he)
    | some f' =>
        have h' : (List.finRange H.numE).find? (fun f => memBool e (route f)) = some f' := hfind
        have h2 : memBool e (route f') = true :=
          List.find?_some (p := fun f => memBool e (route f)) h'
        have hf' := (memBool_iff _ _).mp h2
        rw [hdisj f' f e hf' he]

/-- An edge outside every trail is not routed. -/
theorem trailRouteOf_eq_none {nG : Nat} {H : TseitinGraph} (route : Fin H.numE → List (Fin nG))
    (e : Fin nG) (he : ∀ f, e ∉ route f) : trailRouteOf route e = none :=
  List.find?_eq_none.mpr (fun f _ h => he f ((memBool_iff _ _).mp h))

/-- With an injective placement, `branchInv` inverts it. -/
theorem branchInv_eq_some_iff {nG : Nat} {H : TseitinGraph} (branch : Fin H.numV → Fin nG)
    (hinj : Function.Injective branch) (u : Fin nG) (v : Fin H.numV) :
    branchInv branch u = some v ↔ branch v = u := by
  constructor
  · intro h
    have h' : (List.finRange H.numV).find? (fun v => decide (branch v = u)) = some v := h
    have h2 : decide (branch v = u) = true :=
      List.find?_some (p := fun v => decide (branch v = u)) h'
    exact of_decide_eq_true h2
  · intro hv
    cases hfind : branchInv branch u with
    | none =>
        exfalso
        exact List.find?_eq_none.mp hfind v (List.mem_finRange v) (decide_eq_true hv)
    | some v' =>
        have h' : (List.finRange H.numV).find? (fun v => decide (branch v = u)) = some v' := hfind
        have h2 : decide (branch v' = u) = true :=
          List.find?_some (p := fun v => decide (branch v = u)) h'
        have := of_decide_eq_true h2
        rw [hinj (this.trans hv.symm)]

/-- `branchInv` is `none` exactly off the image of the placement. -/
theorem branchInv_eq_none_iff {nG : Nat} {H : TseitinGraph} (branch : Fin H.numV → Fin nG)
    (u : Fin nG) : branchInv branch u = none ↔ ∀ v, branch v ≠ u := by
  constructor
  · intro h v hv
    exact List.find?_eq_none.mp h v (List.mem_finRange v) (decide_eq_true hv)
  · intro h
    exact List.find?_eq_none.mpr (fun v _ hv => h v (of_decide_eq_true hv))

/-- **Trail routings satisfy the routing parity conditions.**  Place the vertices of `H`
injectively in `G`, route every `H`-edge along a trail joining the placed endpoints (trails pairwise
edge-disjoint), pick a sink vertex `z`, and join every odd `H`-vertex to `z` by a flip trail
avoiding all routes.  Then the induced restriction maps the Tseitin formula of `G` with
a single odd charge at `z` into the Tseitin formula of `H`. -/
theorem trailRouting_spec (G H : TseitinGraph) (χH : Fin H.numV → Bool)
    (hodd : totalCharge H χH = true) (branch : Fin H.numV → Fin G.numV)
    (hinj : Function.Injective branch) (route : Fin H.numE → List (Fin G.numE))
    (hpar : ∀ f, EndParity G (route f) (branch (H.endpoints f).1) (branch (H.endpoints f).2))
    (hdisj : ∀ f f' e, e ∈ route f → e ∈ route f' → f = f') (z : Fin G.numV)
    (flip : Fin H.numV → List (Fin G.numE))
    (hfpar : ∀ v, χH v = true → EndParity G (flip v) (branch v) z)
    (hfdisj : ∀ v, χH v = true → ∀ e ∈ flip v, ∀ f, e ∉ route f) :
    TseitinRoutingSpec G H (fun u => decide (z = u)) χH (trailRouteOf route)
      (trailFixOf χH flip) (branchInv branch) where
  odd := by
    intro u f
    have h1 : xorList (fun e => decide (trailRouteOf route e = some f)) (incEdges G u) =
        xorList (fun e => memBool e (route f)) (incEdges G u) :=
      xorList_congr _ _ _ (fun e _ => by
        have hiff := trailRouteOf_eq_some_iff route hdisj e f
        cases hm : memBool e (route f)
        · exact decide_eq_false (fun h => by
            have := (memBool_iff _ _).mpr (hiff.mp h); rw [hm] at this; cases this)
        · exact decide_eq_true (hiff.mpr ((memBool_iff _ _).mp hm)))
    rw [h1, hpar f u]
    cases hb : branchInv branch u with
    | none =>
        have hn := (branchInv_eq_none_iff branch u).mp hb
        simp only [branchIncident, hn, decide_false, Bool.xor_false]
    | some v =>
        have hv := (branchInv_eq_some_iff branch hinj u v).mp hb
        subst hv
        simp only [branchIncident]
        rw [memBool_incEdges_eq_xor]
        simp only [hinj.eq_iff]
  charge := by
    intro u
    -- unrouted edges carry exactly the flip constants
    have hA : ∀ e, ((trailRouteOf route e).isNone && trailFixOf χH flip e) =
        trailFixOf χH flip e := by
      intro e
      cases hfx : trailFixOf χH flip e
      · simp
      · obtain ⟨v, _, hv⟩ := exists_of_xorList_true _ _ hfx
        rw [Bool.and_eq_true] at hv
        have hnone := trailRouteOf_eq_none route e
          (hfdisj v hv.1 e ((memBool_iff _ _).mp hv.2))
        simp [hnone]
    rw [xorList_congr _ _ _ (fun e _ => hA e)]
    unfold trailFixOf
    rw [xorList_comm_swap]
    have hstep : ∀ v, xorList (fun e => χH v && memBool e (flip v)) (incEdges G u) =
        xor (χH v && decide (branch v = u)) (χH v && decide (z = u)) := by
      intro v
      rw [xorList_and_left]
      cases hv : χH v
      · rfl
      · rw [hfpar v hv u]; simp
    rw [xorList_congr _ _ _ (fun v _ => hstep v), xorList_xor_eq]
    have hz' : xorList (fun v => χH v && decide (z = u)) (List.finRange H.numV) = decide (z = u) := by
      rw [show (fun v => χH v && decide (z = u)) = fun v => decide (z = u) && χH v from
        funext fun v => Bool.and_comm _ _, xorList_and_left]
      unfold totalCharge at hodd
      rw [hodd, Bool.and_true]
    rw [hz']
    have hbr : xorList (fun v => χH v && decide (branch v = u)) (List.finRange H.numV) =
        branchChargeOf H χH (branchInv branch u) := by
      cases hb : branchInv branch u with
      | none =>
          have hn := (branchInv_eq_none_iff branch u).mp hb
          exact xorList_eq_false_of_forall _ _ (fun v _ => by simp [hn v])
      | some v₀ =>
          have hv := (branchInv_eq_some_iff branch hinj u v₀).mp hb
          simp only [branchChargeOf]
          rw [← xorList_point_mass (χH v₀) v₀ (List.finRange H.numV) (List.nodup_finRange _)
            (List.mem_finRange v₀)]
          refine xorList_congr _ _ _ (fun v _ => ?_)
          by_cases hvv : v₀ = v
          · subst hvv; simp [hv]
          · have : ¬ branch v = u := fun h => hvv (hinj (hv.trans h.symm))
            simp [hvv, this]
    rw [hbr]
    cases decide (z = u) <;> cases branchChargeOf H χH (branchInv branch u) <;> rfl

/-- **Pullback along a trail routing.**  Under the hypotheses of `trailRouting_spec`, a depth-`d`
refutation of the Tseitin formula of `G` with a single odd charge at `z` of symbol size `S`
yields a depth-`max d 2` refutation of the Tseitin formula of `H` of size at most
`S * routingBound D DH`. -/
noncomputable def trailRouting_ac0Frege_pullback (G H : TseitinGraph) (χH : Fin H.numV → Bool)
    (hodd : totalCharge H χH = true) (branch : Fin H.numV → Fin G.numV)
    (hinj : Function.Injective branch) (route : Fin H.numE → List (Fin G.numE))
    (hpar : ∀ f, EndParity G (route f) (branch (H.endpoints f).1) (branch (H.endpoints f).2))
    (hdisj : ∀ f f' e, e ∈ route f → e ∈ route f' → f = f') (z : Fin G.numV)
    (flip : Fin H.numV → List (Fin G.numE))
    (hfpar : ∀ v, χH v = true → EndParity G (flip v) (branch v) z)
    (hfdisj : ∀ v, χH v = true → ∀ e ∈ flip v, ∀ f, e ∉ route f) (D DH : Nat)
    (hdegG : ∀ u, (incEdges G u).length ≤ D) (hdegH : ∀ v, (incEdges H v).length ≤ DH)
    {d : Nat} (π : AC0FregeRefutation (tseitinCNF G (fun u => decide (z = u))) d) :
    { π' : AC0FregeRefutation (tseitinCNF H χH) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * routingBound D DH } :=
  routing_ac0Frege_pullback G H _ χH _ _ _
    (trailRouting_spec G H χH hodd branch hinj route hpar hdisj z flip hfpar hfdisj)
    D DH hdegG hdegH π

/-! ### Section 7: Cycle flips are invisible to Tseitin constraints -/

/-- Flip the values of an assignment on the edges of `F`. -/
def flipSet {n : Nat} (a : Assignment n) (F : List (Fin n)) : Assignment n :=
  fun e => xor (a e) (memBool e F)

/-- Flipping `F` changes the parity at `u` by the number of edges of `F` at `u`. -/
theorem parityAt_flipSet (G : TseitinGraph) (a : Assignment G.numE) (F : List (Fin G.numE))
    (u : Fin G.numV) :
    parityAt G u (flipSet a F) =
      xor (parityAt G u a) (xorList (fun e => memBool e F) (incEdges G u)) :=
  xorList_xor_eq _ _ _

/-- **Cycle-flip invariance.**  Flipping an edge set that has even degree at every vertex
preserves every vertex parity. -/
theorem parityAt_flip_even (G : TseitinGraph) (a : Assignment G.numE) (F : List (Fin G.numE))
    (heven : ∀ u, xorList (fun e => memBool e F) (incEdges G u) = false) (u : Fin G.numV) :
    parityAt G u (flipSet a F) = parityAt G u a := by
  rw [parityAt_flipSet, heven u, Bool.xor_false]

/-- A closed trail without repeated edges has even degree at every vertex. -/
theorem closedTrail_even {G : TseitinGraph} {s : Fin G.numV} {F : List (Fin G.numE)}
    (h : IsTrail G s F s) (hnd : F.Nodup) (u : Fin G.numV) :
    xorList (fun e => memBool e F) (incEdges G u) = false := by
  rw [h.endParity hnd u]
  cases decide (s = u) <;> rfl

/-- Flipping a closed trail maps satisfying assignments of a Tseitin formula to satisfying
assignments: no clause of the formula can tell the two apart. -/
theorem tseitin_eval_flip_closedTrail (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {s : Fin G.numV} {F : List (Fin G.numE)} (h : IsTrail G s F s) (hnd : F.Nodup)
    (a : Assignment G.numE) :
    (tseitinCNF G charge).eval (flipSet a F) = (tseitinCNF G charge).eval a := by
  have hiff : ∀ b : Assignment G.numE,
      (tseitinCNF G charge).eval b = true ↔ ∀ v, parityAt G v b = charge v :=
    tseitinCNF_eval_iff G charge
  have heq : ∀ v, parityAt G v (flipSet a F) = parityAt G v a :=
    parityAt_flip_even G a F (closedTrail_even h hnd)
  cases h1 : (tseitinCNF G charge).eval a
  · cases h2 : (tseitinCNF G charge).eval (flipSet a F)
    · rfl
    · exfalso
      have := (hiff _).mp h2
      have h3 : (tseitinCNF G charge).eval a = true := (hiff a).mpr (fun v => (heq v) ▸ this v)
      rw [h1] at h3; cases h3
  · exact (hiff _).mpr (fun v => (heq v).trans ((hiff a).mp h1 v))

/-! ### Section 8: Shallow decision trees for the grid Tseitin search problem -/

/-- Height of a decision tree for the CNF search problem. -/
def dpllHeight {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 0
  | .branch _ l r => 1 + max (dpllHeight l) (dpllHeight r)

/-- A decision tree of height `h` has at most `2 ^ h` leaves. -/
theorem dpll_leaves_le_pow_height {n : Nat} (t : DPLLTree n) : t.leaves ≤ 2 ^ dpllHeight t := by
  induction t with
  | falsified _ => simp [DPLLTree.leaves, dpllHeight]
  | branch _ l r ihl ihr =>
      simp only [DPLLTree.leaves, dpllHeight]
      have hl : 2 ^ dpllHeight l ≤ 2 ^ max (dpllHeight l) (dpllHeight r) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hr : 2 ^ dpllHeight r ≤ 2 ^ max (dpllHeight l) (dpllHeight r) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Decision trees over the edge variables of the `N × N` torus. -/
abbrev GridDecisionTree (N : Nat) (hN : 2 ≤ N) : Type := DPLLTree (torus2D N hN).numE

/-- **Tree-like resolution lower bound for the torus.**  Every tree-like resolution refutation of
`grid2DTseitinCNF N hN` has at least `2 ^ (N / 9 - 4)` leaves. -/
theorem gridTseitin_treeRes_lb (N : Nat) (hN : 2 ≤ N) (t : TreeResProof (grid2DTseitinCNF N hN)) :
    2 ^ (N / 9 - 4) ≤ t.tree.leaves :=
  (tseitin_tree_resolution_exp_lower_bound (torus2D N hN) (vertexZeroCharge (torus2D N hN))
    (torus2D_connected N hN) (torus2D_charge_total N hN)
    (by change 3 ≤ N * N; nlinarith) 4 (N / 9) (torus2D_degree_le_four N hN)
    (torus2D_expansion N hN) t).1

/-- **Shallow decision-tree lower bound (`gridTseitin_shallow_dt_lb`).**  Every decision tree that
solves the search problem of `grid2DTseitinCNF N hN` (on every assignment it reaches a leaf naming a
clause falsified along its path) has height at least `N / 9 - 4`.  In particular no tree of height
`o(N)` can locate a violated parity constraint on the grid. -/
theorem gridTseitin_shallow_dt_lb (N : Nat) (hN : 2 ≤ N)
    (T : DPLLRefutation (grid2DTseitinCNF N hN)) : N / 9 - 4 ≤ dpllHeight T.tree := by
  have h1 := gridTseitin_treeRes_lb N hN T.toTreeRes
  have h2 : T.toTreeRes.tree.leaves ≤ T.tree.leaves := dpllToTreeRes_leaves_le _ _
  have h3 := dpll_leaves_le_pow_height T.tree
  exact (Nat.pow_le_pow_iff_right (by omega)).mp (h1.trans (h2.trans h3))

end PNP.HastadGridTseitinSwitchingCore
