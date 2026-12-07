/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWNearOptimalDAGToTreeSim
import PNP.PebblingSubstitutionTimeSpace

/-!
# Tree-Like Lower Bounds for XOR Pebbling Formulas and Tree-vs-DAG Separations

This module formalizes the lower-bound half of the Ben-Sasson–Impagliazzo–Wigderson comparison
of tree-like and general resolution (*Combinatorica* 24(4):585–603, 2004) for the 2-XOR
substituted pebbling formulas `pebXorCNF G` of fan-in-2 DAGs `G`.

## The vertex-decision game

A position is a partial labeling `lab : Fin numVerts → Option Bool` of the vertices of `G`
(`true` = "pebbled"/true). It is *contradictory* (`Contra`) if the sink is labeled true, some
source is labeled false, or some internal vertex is labeled false while both of its parents are
labeled true. In each round the Prover names an unlabeled vertex and the Delayer labels it.
`Surv G lab k` says the Delayer can answer `k` more rounds while avoiding contradictions before
each round; it is the vertex-level analogue of the Raz–McKenzie pebble game.

## From the vertex game to tree-like resolution

The XOR substitution lets the Delayer of the Pudlák–Impagliazzo Prover–Delayer game score one
point per vertex: on the first query to a variable of `v` she answers `*` (scoring), and on the
second query she fixes `x_v ⊕ y_v` to the label chosen by her vertex-game strategy. The resulting
`DelayerStrategy` (`pebXorDelayer`) and the published Prover–Delayer theorem give

- `pebXor_treeRes_lower_bound`: `Surv G (empty) k → 2 ^ k ≤ T.tree.leaves` for every tree-like
  refutation `T` of `pebXorCNF G`.

## Separations

- `pebXor_linear_dagRes`: every `pebXorCNF G` has a DAG-like refutation of size
  `≤ 26 * numVerts + 6` and width `≤ 6` (from the published linear configuration proof).
- `bsiw_separation_of_surv`: a single DAG with vertex-game value `k` gives a CNF with
  `≤ 8 * numVerts + 2` clauses of width `≤ 6` and linear DAG-like refutations, but every
  tree-like refutation has at least `2 ^ k` leaves.
- `binary_tree_vertex_game` and `binary_tree_treeRes_lower_bound`: the complete binary tree of
  height `h` has vertex-game value at least `h - 1` (an unconditional instance; this gives only
  a polynomial bound in the number of vertices).
- `HardVertexGameFamily` and `bsiw_conditional_separation`: for any family of linear-size DAGs
  with vertex-game value `Ω(m / log m)`, the formulas have `O(m)` DAG-like refutations while
  tree-like refutations need `2 ^ Ω(m / log m)` leaves, matching the simulation upper bound of the
  simulation module up to the `log log` factors discussed there.

**Honest scope.** BSIW lower-bound tree-like size by `2 ^ Ω(peb(G))` for black pebbling price
`peb(G)` and instantiate with the Paul–Tarjan–Celoni DAGs of price `Ω(n / log n)`. Here the
lower bound is proved in terms of the vertex-decision game value; the combinatorial relation
"black pebbling price `≤` game value `+ O(1)`" and the Paul–Tarjan–Celoni construction are not
formalized, so the `2 ^ Ω(n / log n)` separation is stated conditionally on
`HardVertexGameFamily`. The binary-tree instance is unconditional.

## References

- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603.
- Pavel Pudlák and Russell Impagliazzo (2000), *A lower bound for DLL algorithms for k-SAT*,
  SODA 2000, 128–136.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*,
  Combinatorica 19(3), 403–435.
-/

set_option linter.unusedSimpArgs false

namespace PNP

namespace BSIWExpTreeVsLinearDAGSeparation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ResolutionBlackboardSpaceCore
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.BSIWNearOptimalDAGToTreeSim

/-! ## Section 1: The vertex-decision game -/

/-- A partial labeling of the vertices of a pebbling DAG (`some true` = true/pebbled). -/
abbrev Labeling (G : PebDAG) : Type := Fin G.numVerts → Option Bool

/-- A labeling is contradictory if the sink is true, a source is false, or an internal vertex is
false while both of its parents are true. -/
def Contra (G : PebDAG) (lab : Labeling G) : Prop :=
  lab G.sink = some true ∨ (∃ v, G.parents v = none ∧ lab v = some false) ∨
    ∃ v u w, G.parents v = some (u, w) ∧ lab u = some true ∧ lab w = some true ∧
      lab v = some false

/-- `LExt lab lab'`: the labeling `lab'` extends `lab`. -/
def LExt {G : PebDAG} (lab lab' : Labeling G) : Prop :=
  ∀ v b, lab v = some b → lab' v = some b

/-- Contradictions persist under extension of labelings. -/
theorem Contra.mono {G : PebDAG} {lab lab' : Labeling G} (h : Contra G lab) (hext : LExt lab lab') :
    Contra G lab' := by
  rcases h with h | ⟨v, hv, h⟩ | ⟨v, u, w, hp, hu, hw, h⟩
  · exact Or.inl (hext _ _ h)
  · exact Or.inr (Or.inl ⟨v, hv, hext _ _ h⟩)
  · exact Or.inr (Or.inr ⟨v, u, w, hp, hext _ _ hu, hext _ _ hw, hext _ _ h⟩)

/-- Label vertex `v` with `b`. -/
def setLab {G : PebDAG} (lab : Labeling G) (v : Fin G.numVerts) (b : Bool) : Labeling G :=
  fun u => if u = v then some b else lab u

/-- `Surv G lab k`: in the vertex-decision game from position `lab`, the Delayer can answer `k`
more Prover queries, the position being non-contradictory before each answer. -/
def Surv (G : PebDAG) : Labeling G → Nat → Prop
  | _, 0 => True
  | lab, k + 1 => ¬ Contra G lab ∧ ∀ v, lab v = none → ∃ b, Surv G (setLab lab v b) k

/-- Survival for `k + 1` rounds implies survival for `k` rounds. -/
theorem Surv.pred {G : PebDAG} : ∀ {lab : Labeling G} {k : Nat}, Surv G lab (k + 1) → Surv G lab k
  | _, 0, _ => trivial
  | _, _ + 1, h => ⟨h.1, fun v hv => let ⟨b, hb⟩ := h.2 v hv; ⟨b, Surv.pred hb⟩⟩

/-- Survival is anti-monotone in the number of rounds. -/
theorem Surv.mono {G : PebDAG} {lab : Labeling G} {k k' : Nat} (h : Surv G lab k') (hk : k ≤ k') :
    Surv G lab k := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih (Surv.pred h)

/-- The empty labeling. -/
def emptyLab (G : PebDAG) : Labeling G := fun _ => none

/-- The Delayer always survives one round: the empty labeling is not contradictory. -/
theorem surv_one (G : PebDAG) : Surv G (emptyLab G) 1 := by
  refine ⟨?_, fun v _ => ⟨true, trivial⟩⟩
  rintro (h | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> simp [emptyLab] at h

/-! ## Section 2: Labelings induced by partial assignments -/

/-- The vertex labeling induced by a partial assignment to the XOR variables: `v` is labeled
`x_v ⊕ y_v` once both of its variables are assigned. -/
def labOf (G : PebDAG) (ρ : PartialAssign (2 * G.numVerts)) : Labeling G := fun v =>
  match ρ (xorVarX v), ρ (xorVarY v) with
  | some a, some b => some (a != b)
  | _, _ => none

/-- Evaluation of `labOf` when both variables of `v` are assigned. -/
theorem labOf_eq {G : PebDAG} {ρ : PartialAssign (2 * G.numVerts)} {v : Fin G.numVerts}
    {a b : Bool} (ha : ρ (xorVarX v) = some a) (hb : ρ (xorVarY v) = some b) :
    labOf G ρ v = some (a != b) := by
  simp [labOf, ha, hb]

/-- **Falsified clauses yield contradictory labelings.** If a partial assignment falsifies a clause
of `pebXorCNF G`, the induced vertex labeling is contradictory. -/
theorem contra_of_falsified (G : PebDAG) (ρ : PartialAssign (2 * G.numVerts))
    (h : CNF.hasFalsifiedClause ρ (pebXorCNF G) = true) : Contra G (labOf G ρ) := by
  obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp h
  have hfal := (Clause.falsifiedBy_iff ρ c).mp hf
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ⟨v, hv⟩ | hv
  · unfold pebXorVertexClauses at hv
    cases hp : G.parents v with
    | none =>
        rw [hp] at hv
        simp only [pebXorTrueClauses, List.mem_cons, List.not_mem_nil, or_false] at hv
        refine Or.inr (Or.inl ⟨v, hp, ?_⟩)
        rcases hv with rfl | rfl
        · have h1 := hfal ⟨xorVarX v, true⟩ (by simp)
          have h2 := hfal ⟨xorVarY v, true⟩ (by simp)
          rw [labOf_eq h1 h2]; rfl
        · have h1 := hfal ⟨xorVarX v, false⟩ (by simp)
          have h2 := hfal ⟨xorVarY v, false⟩ (by simp)
          rw [labOf_eq h1 h2]; rfl
    | some uw =>
        obtain ⟨u, w⟩ := uw
        rw [hp] at hv
        simp only [pebXorInternalClauses, List.mem_map] at hv
        obtain ⟨⟨au, aw, av⟩, _, rfl⟩ := hv
        refine Or.inr (Or.inr ⟨v, u, w, hp, ?_, ?_, ?_⟩)
        · have h1 := hfal ⟨xorVarX u, au⟩ (by simp [pebXorPropClause])
          have h2 := hfal ⟨xorVarY u, !au⟩ (by simp [pebXorPropClause])
          rw [labOf_eq h1 h2]; cases au <;> rfl
        · have h1 := hfal ⟨xorVarX w, aw⟩ (by simp [pebXorPropClause])
          have h2 := hfal ⟨xorVarY w, !aw⟩ (by simp [pebXorPropClause])
          rw [labOf_eq h1 h2]; cases aw <;> rfl
        · have h1 := hfal ⟨xorVarX v, av⟩ (by simp [pebXorPropClause])
          have h2 := hfal ⟨xorVarY v, av⟩ (by simp [pebXorPropClause])
          rw [labOf_eq h1 h2]; cases av <;> rfl
  · simp only [pebXorFalseClauses, List.mem_cons, List.not_mem_nil, or_false] at hv
    refine Or.inl ?_
    rcases hv with rfl | rfl
    · have h1 := hfal ⟨xorVarX G.sink, true⟩ (by simp)
      have h2 := hfal ⟨xorVarY G.sink, false⟩ (by simp)
      rw [labOf_eq h1 h2]; rfl
    · have h1 := hfal ⟨xorVarX G.sink, false⟩ (by simp)
      have h2 := hfal ⟨xorVarY G.sink, true⟩ (by simp)
      rw [labOf_eq h1 h2]; rfl

/-- Every XOR variable is the `x`- or the `y`-variable of some vertex. -/
theorem xorVar_cases {G : PebDAG} (t : Fin (2 * G.numVerts)) :
    ∃ v : Fin G.numVerts, t = xorVarX v ∨ t = xorVarY v := by
  have ht := t.isLt
  refine ⟨⟨t.val / 2, by omega⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t.val with h | h
  · left; ext; simp only [xorVarX]; omega
  · right; ext; simp only [xorVarY]; omega

/-- `TwoVars t o v`: `t` and `o` are the two XOR variables of `v`, in some order. -/
def TwoVars {G : PebDAG} (t o : Fin (2 * G.numVerts)) (v : Fin G.numVerts) : Prop :=
  (t = xorVarX v ∧ o = xorVarY v) ∨ (t = xorVarY v ∧ o = xorVarX v)

/-- Commutativity of Boolean XOR (`bne`). -/
theorem bne_comm' (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

/-- Combine two optional bits by XOR. -/
def xorOpt : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a != b)
  | _, _ => none

/-- `labOf` at `v` is the XOR of the two variables of `v`, in either order. -/
theorem labOf_twoVars {G : PebDAG} {ρ : PartialAssign (2 * G.numVerts)} {t o : Fin (2 * G.numVerts)}
    {v : Fin G.numVerts} (h : TwoVars t o v) : labOf G ρ v = xorOpt (ρ t) (ρ o) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [labOf, xorOpt]
  · simp only [labOf, xorOpt]
    cases ρ (xorVarX v) <;> cases ρ (xorVarY v) <;> simp [bne_comm']

/-- A variable of `v` is not a variable of any other vertex. -/
theorem twoVars_ne {G : PebDAG} {t o : Fin (2 * G.numVerts)} {v u : Fin G.numVerts}
    (h : TwoVars t o v) (huv : u ≠ v) : xorVarX u ≠ t ∧ xorVarY u ≠ t := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨fun he => huv (xorVarX_inj he), xorVarY_ne_xorVarX u v⟩
  · exact ⟨xorVarX_ne_xorVarY u v, fun he => huv (xorVarY_inj he)⟩

/-- Setting a variable of `v` leaves the labels of all other vertices unchanged. -/
theorem labOf_assignSet_ne {G : PebDAG} {ρ : PartialAssign (2 * G.numVerts)}
    {t o : Fin (2 * G.numVerts)} {v u : Fin G.numVerts} (h : TwoVars t o v) (huv : u ≠ v) (c : Bool) :
    labOf G (assignSet ρ t c) u = labOf G ρ u := by
  obtain ⟨hx, hy⟩ := twoVars_ne h huv
  simp only [labOf, assignSet_ne ρ hx, assignSet_ne ρ hy]

/-- The other variable of `v` is distinct from `t`. -/
theorem twoVars_o_ne {G : PebDAG} {t o : Fin (2 * G.numVerts)} {v : Fin G.numVerts}
    (h : TwoVars t o v) : o ≠ t := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact xorVarY_ne_xorVarX v v
  · exact xorVarX_ne_xorVarY v v

/-! ## Section 3: The XOR Delayer -/

/-- Merge two labelings, preferring the first. -/
def mergeLab {G : PebDAG} (a b : Labeling G) : Labeling G := fun v => (a v).or (b v)

/-- `HalfMatch ρ μ`: the pending labels `μ` are defined exactly at the vertices with exactly one
assigned XOR variable. -/
def HalfMatch {G : PebDAG} (ρ : PartialAssign (2 * G.numVerts)) (μ : Labeling G) : Prop :=
  ∀ v, (μ v).isSome = ((ρ (xorVarX v)).isSome != (ρ (xorVarY v)).isSome)

/-- The "exactly one variable assigned" bit of `v`, read through either ordering of its two
variables. -/
theorem halfBit_twoVars {G : PebDAG} (ρ : PartialAssign (2 * G.numVerts))
    {t o : Fin (2 * G.numVerts)} {v : Fin G.numVerts} (h : TwoVars t o v) :
    ((ρ (xorVarX v)).isSome != (ρ (xorVarY v)).isSome) = ((ρ t).isSome != (ρ o).isSome) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact bne_comm' _ _

/-- `HalfMatch` read through an arbitrary ordering of the two variables of `v`. -/
theorem halfMatch_twoVars {G : PebDAG} {ρ : PartialAssign (2 * G.numVerts)} {μ : Labeling G}
    {t o : Fin (2 * G.numVerts)} {v : Fin G.numVerts} (hm : HalfMatch ρ μ) (h : TwoVars t o v) :
    (μ v).isSome = ((ρ t).isSome != (ρ o).isSome) := by
  rw [hm v, halfBit_twoVars ρ h]

/-- The Delayer invariant: some pending labeling `μ` matches the half-queried vertices and the
merged position survives `k` more rounds of the vertex game. -/
def DelInv (G : PebDAG) (s : PartialAssign (2 * G.numVerts) × Nat) : Prop :=
  ∃ μ : Labeling G, HalfMatch s.1 μ ∧ Surv G (mergeLab (labOf G s.1) μ) s.2

/-- While the Delayer has points left, no clause is falsified. -/
theorem delInv_no_falsified (G : PebDAG) (s : PartialAssign (2 * G.numVerts) × Nat)
    (hs : DelInv G s) (hpos : 0 < s.2) : CNF.hasFalsifiedClause s.1 (pebXorCNF G) = false := by
  obtain ⟨μ, _, hsurv⟩ := hs
  obtain ⟨k, hk⟩ : ∃ k, s.2 = k + 1 := ⟨s.2 - 1, by omega⟩
  rw [hk] at hsurv
  have hnc := hsurv.1
  cases hf : CNF.hasFalsifiedClause s.1 (pebXorCNF G) with
  | false => rfl
  | true =>
      exfalso
      refine hnc ((contra_of_falsified G s.1 hf).mono ?_)
      intro v b hv
      simp [mergeLab, hv]

/-- The Delayer's move on a query to an unassigned variable `t`. -/
theorem delInv_move (G : PebDAG) (s : PartialAssign (2 * G.numVerts) × Nat) (hs : DelInv G s)
    (hpos : 0 < s.2) (t : Fin (2 * G.numVerts)) (ht : s.1 t = none) :
    (∃ s₀, DelInv G s₀ ∧ s₀.1 = assignSet s.1 t false ∧ s.2 ≤ s₀.2) ∨
    (∃ s₁, DelInv G s₁ ∧ s₁.1 = assignSet s.1 t true ∧ s.2 ≤ s₁.2) ∨
    (∃ s₀ s₁, DelInv G s₀ ∧ DelInv G s₁ ∧
      s₀.1 = assignSet s.1 t false ∧ s₁.1 = assignSet s.1 t true ∧
      s.2 ≤ s₀.2 + 1 ∧ s.2 ≤ s₁.2 + 1) := by
  obtain ⟨ρ, k⟩ := s
  obtain ⟨μ, hm, hsurv⟩ := hs
  simp only at hpos ht hsurv hm ⊢
  obtain ⟨v, hv⟩ := xorVar_cases t
  -- Name the other variable `o` of `v`.
  obtain ⟨o, htwo⟩ : ∃ o, TwoVars t o v := by
    rcases hv with rfl | rfl
    · exact ⟨xorVarY v, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨xorVarX v, Or.inr ⟨rfl, rfl⟩⟩
  have hot := twoVars_o_ne htwo
  have hhalf := halfMatch_twoVars hm htwo
  -- Labels of other vertices are unaffected by setting `t`.
  have hlabne : ∀ c u, u ≠ v → labOf G (assignSet ρ t c) u = labOf G ρ u :=
    fun c u huv => labOf_assignSet_ne htwo huv c
  have hhmne : ∀ c u, u ≠ v →
      ((assignSet ρ t c (xorVarX u)).isSome != (assignSet ρ t c (xorVarY u)).isSome) =
        ((ρ (xorVarX u)).isSome != (ρ (xorVarY u)).isSome) := by
    intro c u huv
    obtain ⟨hx, hy⟩ := twoVars_ne htwo huv
    rw [assignSet_ne ρ hx, assignSet_ne ρ hy]
  cases ho : ρ o with
  | none =>
      -- Fresh vertex: answer `*` and score one point.
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hμv : μ v = none := by
        rw [ht, ho] at hhalf
        simpa using hhalf
      have hlabv : labOf G ρ v = none := by rw [labOf_twoVars htwo, ht]; rfl
      have hmv : mergeLab (labOf G ρ) μ v = none := by simp [mergeLab, hlabv, hμv]
      obtain ⟨b, hb⟩ := hsurv.2 v hmv
      let μ' : Labeling G := setLab μ v b
      have hinv : ∀ c, DelInv G (assignSet ρ t c, k') := by
        intro c
        refine ⟨μ', fun u => ?_, ?_⟩
        · by_cases huv : u = v
          · rw [huv, halfBit_twoVars _ htwo]
            simp [μ', setLab, assignSet_self, assignSet_ne ρ hot, ho]
          · simp only [μ', setLab, huv, ↓reduceIte]
            rw [hhmne c u huv]
            exact hm u
        · have heq : mergeLab (labOf G (assignSet ρ t c)) μ' = setLab (mergeLab (labOf G ρ) μ) v b := by
            funext u
            by_cases huv : u = v
            · subst huv
              have : labOf G (assignSet ρ t c) u = none := by
                rw [labOf_twoVars htwo, assignSet_self, assignSet_ne ρ hot, ho]; rfl
              simp [mergeLab, μ', setLab, this]
            · simp [mergeLab, μ', setLab, huv, hlabne c u huv]
          simpa only [heq] using hb
      exact Or.inr (Or.inr ⟨(assignSet ρ t false, k'), (assignSet ρ t true, k'),
        hinv false, hinv true, rfl, rfl, by simp, by simp⟩)
  | some a =>
      -- Second variable of `v`: fix `x_v ⊕ y_v` to the pending label, scoring nothing.
      have hμv : (μ v).isSome = true := by rw [ht, ho] at hhalf; simpa using hhalf
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hμv
      let c : Bool := b != a
      let μ' : Labeling G := fun u => if u = v then none else μ u
      have hlabv' : labOf G (assignSet ρ t c) v = some b := by
        rw [labOf_twoVars htwo, assignSet_self, assignSet_ne ρ hot, ho]
        simp only [xorOpt, c]
        cases a <;> cases b <;> rfl
      have hlabv : labOf G ρ v = none := by rw [labOf_twoVars htwo, ht]; rfl
      have hinv : DelInv G (assignSet ρ t c, k) := by
        refine ⟨μ', fun u => ?_, ?_⟩
        · by_cases huv : u = v
          · rw [huv, halfBit_twoVars _ htwo]
            simp [μ', assignSet_self, assignSet_ne ρ hot, ho]
          · simp only [μ', huv, ↓reduceIte]
            rw [hhmne c u huv]
            exact hm u
        · have heq : mergeLab (labOf G (assignSet ρ t c)) μ' = mergeLab (labOf G ρ) μ := by
            funext u
            by_cases huv : u = v
            · subst huv
              simp [mergeLab, μ', hlabv', hlabv, hb]
            · simp [mergeLab, μ', huv, hlabne c u huv]
          simpa only [heq] using hsurv
      cases hc : c with
      | false =>
          exact Or.inl ⟨(assignSet ρ t c, k), hinv, by rw [hc], le_rfl⟩
      | true =>
          exact Or.inr (Or.inl ⟨(assignSet ρ t c, k), hinv, by rw [hc], le_rfl⟩)

/-- **The XOR Delayer.** A Pudlák–Impagliazzo Delayer strategy for `pebXorCNF G` whose potential
is the number of vertex-game rounds the Delayer can still survive. -/
def pebXorDelayer (G : PebDAG) : DelayerStrategy (pebXorCNF G) where
  State := PartialAssign (2 * G.numVerts) × Nat
  assignOf := Prod.fst
  pot := Prod.snd
  Inv := DelInv G
  no_falsified := delInv_no_falsified G
  move := delInv_move G

/-- The initial Delayer state is valid whenever the empty position survives `k` rounds. -/
theorem delInv_init (G : PebDAG) (k : Nat) (h : Surv G (emptyLab G) k) :
    DelInv G (emptyAssign (2 * G.numVerts), k) := by
  refine ⟨emptyLab G, fun v => by simp [emptyLab, emptyAssign], ?_⟩
  have heq : mergeLab (labOf G (emptyAssign (2 * G.numVerts))) (emptyLab G) = emptyLab G := by
    funext v; simp [mergeLab, labOf, emptyAssign, emptyLab]
  simpa only [heq] using h

/-- **Tree-like lower bound from the vertex game.** If the Delayer survives `k` rounds of the
vertex-decision game on `G`, every tree-like refutation of `pebXorCNF G` has at least `2 ^ k`
leaves (and hence at least `2 ^ k` nodes). -/
theorem pebXor_treeRes_lower_bound (G : PebDAG) (k : Nat) (h : Surv G (emptyLab G) k)
    (T : TreeResProof (pebXorCNF G)) : 2 ^ k ≤ T.tree.leaves ∧ 2 ^ k ≤ T.tree.size := by
  have hlb := prover_delayer_dpll_lower_bound (pebXorDelayer G) T.toDPLL.tree
    (emptyAssign (2 * G.numVerts), k) (delInv_init G k h) T.toDPLL.valid
  have hle : T.toDPLL.tree.leaves ≤ T.tree.leaves :=
    treeResToDPLL_leaves_le T.tree (emptyAssign _)
  have h1 : 2 ^ k ≤ T.tree.leaves := le_trans hlb hle
  exact ⟨h1, le_trans h1 T.tree.leaves_le_size⟩

/-! ## Section 4: Linear DAG-like refutations of XOR pebbling formulas -/

/-- **Linear DAG-like upper bound.** Every `pebXorCNF G` has a DAG-like refutation of size at most
`26 * numVerts + 6` and width at most `6`. -/
theorem pebXor_linear_dagRes (G : PebDAG) :
    ∃ π : DAGResProof (pebXorCNF G), π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6 := by
  obtain ⟨π, hlen, hw⟩ := pebXorCNF_linear_length_const_width G
  obtain ⟨hs, hw'⟩ := resConfig_to_dagRes_spec π
  exact ⟨resConfig_to_dagRes π, by omega, le_trans hw' hw⟩

/-- **Single-DAG separation.** If the vertex game on `G` has value at least `k`, then
`pebXorCNF G` has at most `8 * numVerts + 2` clauses, all of width at most `6`, it has DAG-like
refutations of size `≤ 26 * numVerts + 6`, and every tree-like refutation has at least `2 ^ k`
leaves. -/
theorem bsiw_separation_of_surv (G : PebDAG) (k : Nat) (h : Surv G (emptyLab G) k) :
    (pebXorCNF G).length ≤ 8 * G.numVerts + 2 ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
    (∃ π : DAGResProof (pebXorCNF G), π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6) ∧
    ∀ T : TreeResProof (pebXorCNF G), 2 ^ k ≤ T.tree.leaves ∧ 2 ^ k ≤ T.tree.size :=
  ⟨pebXorCNF_length_le G, cnfWidth_pebXorCNF_le_6 G, pebXor_linear_dagRes G,
   pebXor_treeRes_lower_bound G k h⟩

/-- **Both sides on one formula.** For every `G`, `pebXorCNF G` has a tree-like refutation with at
most `binSum (2 * numVerts) (k + 2 ^ (r - s))` leaves for a cut size `k` with
`k * (r - s + 1) ≤ 2 * s * (26 * numVerts + 6)` whenever `26 * numVerts + 6 ≤ 2 ^ r` and
`s ≤ r`; and every tree-like refutation has at least `2 ^ k'` leaves when the vertex game has
value `k'`. -/
theorem pebXor_tree_size_sandwich (G : PebDAG) (r s k' : Nat) (hr : 26 * G.numVerts + 6 ≤ 2 ^ r)
    (hs : s ≤ r) (hk' : Surv G (emptyLab G) k') :
    (∃ (T : TreeResProof (pebXorCNF G)) (k : Nat),
      k * (r - s + 1) ≤ 2 * s * (26 * G.numVerts + 6) ∧
        T.tree.leaves ≤ binSum (2 * G.numVerts) (k + 2 ^ (r - s))) ∧
    ∀ T : TreeResProof (pebXorCNF G), 2 ^ k' ≤ T.tree.leaves := by
  refine ⟨?_, fun T => (pebXor_treeRes_lower_bound G k' hk' T).1⟩
  obtain ⟨π, hπ, _⟩ := pebXor_linear_dagRes G
  obtain ⟨T, k, hk, hT⟩ := bsiw_dagRes_to_treeRes_valiant π r s (le_trans hπ hr) hs
  exact ⟨T, k, le_trans hk (Nat.mul_le_mul_left _ hπ), hT⟩

/-! ## Section 5: Hard families (hypothesis interface) and the conditional separation -/

/-- **Hard vertex-game families.** A family of fan-in-2 DAGs `G m` with
`numVerts ≤ sizeConst * (m + 1)` whose vertex-decision game has value at least
`m / (gameConst * (Nat.log 2 m + 1))`. BSIW obtain such families (with the black pebbling price
in place of the game value) from Paul–Tarjan–Celoni; this structure is a hypothesis and no
instance with superlogarithmic value is constructed here. -/
structure HardVertexGameFamily where
  -- The DAG of index `m`.
  G : Nat → PebDAG
  -- Linear-size constant.
  sizeConst : Nat
  -- Game-value constant.
  gameConst : Nat
  -- Size upper bound.
  size_le : ∀ m, (G m).numVerts ≤ sizeConst * (m + 1)
  -- Game value `Ω(m / log m)`.
  surv : ∀ m, Surv (G m) (emptyLab (G m)) (m / (gameConst * (Nat.log 2 m + 1)))

/-- **Conditional near-optimal separation.** For a hard vertex-game family, the formulas
`pebXorCNF (G m)` have `O(m)` clauses of width `≤ 6` and DAG-like refutations of size
`≤ 26 * sizeConst * (m + 1) + 6`, while every tree-like refutation has at least
`2 ^ (m / (gameConst * (log₂ m + 1)))` leaves. -/
theorem bsiw_conditional_separation (H : HardVertexGameFamily) (m : Nat) :
    (pebXorCNF (H.G m)).length ≤ 8 * (H.sizeConst * (m + 1)) + 2 ∧
    cnfWidth (pebXorCNF (H.G m)) ≤ 6 ∧
    (∃ π : DAGResProof (pebXorCNF (H.G m)), π.size ≤ 26 * (H.sizeConst * (m + 1)) + 6) ∧
    ∀ T : TreeResProof (pebXorCNF (H.G m)),
      2 ^ (m / (H.gameConst * (Nat.log 2 m + 1))) ≤ T.tree.leaves := by
  obtain ⟨hlen, hw, ⟨π, hπ, _⟩, hT⟩ := bsiw_separation_of_surv (H.G m) _ (H.surv m)
  have hs := H.size_le m
  exact ⟨by omega, hw, ⟨π, by omega⟩, fun T => (hT T).1⟩

/-! ## Section 6: An unconditional instance — complete binary trees -/

/-- Every positive heap index lies in the subtree of the root `1`. -/
theorem inHeapSubBool_one : ∀ m, 1 ≤ m → inHeapSubBool 1 m = true
  | 0, h => absurd h (by omega)
  | m + 1, _ => by
      unfold inHeapSubBool
      by_cases h1 : m + 1 = 1
      · simp [h1]
      · have hm : 1 ≤ (m + 1) / 2 := by omega
        have ih := inHeapSubBool_one ((m + 1) / 2) hm
        simp only [beq_iff_eq, h1, ↓reduceIte, Bool.false_eq_true]
        have : ¬ m + 1 < 1 := by omega
        simp only [this, ↓reduceIte]
        exact ih

/-- If the heap parent `m / 2` of `m ≥ 2` lies in the subtree of `a`, so does `m`. -/
theorem inHeapSubBool_of_half {a m : Nat} (hm : 2 ≤ m) (h : inHeapSubBool a (m / 2) = true) :
    inHeapSubBool a m = true := by
  obtain ⟨hle, _⟩ := inHeapSubBool_le h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold inHeapSubBool
  by_cases heq : m' + 1 = a
  · simp [heq]
  · have hnlt : ¬ m' + 1 < a := by omega
    simp only [beq_iff_eq, heq, ↓reduceIte, hnlt, Bool.false_eq_true]
    exact h

/-- If `m ≠ a` lies in the subtree of `a`, its heap parent `m / 2` also lies there. -/
theorem inHeapSubBool_half {a m : Nat} (h : inHeapSubBool a m = true) (hne : m ≠ a) :
    inHeapSubBool a (m / 2) = true := by
  obtain ⟨hle, hm1⟩ := inHeapSubBool_le h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold inHeapSubBool at h
  have hnlt : ¬ m' + 1 < a := by omega
  simpa only [beq_iff_eq, hne, ↓reduceIte, hnlt, Bool.false_eq_true] using h

/-- A member `m ≠ k` of the subtree of `k` lies in the subtree of a child of `k`. -/
theorem inHeapSubBool_child {k m : Nat} (hk : 1 ≤ k) :
    inHeapSubBool k m = true → m ≠ k →
      inHeapSubBool (2 * k) m = true ∨ inHeapSubBool (2 * k + 1) m = true := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm hne
      obtain ⟨hle, _⟩ := inHeapSubBool_le hm
      have hhalf := inHeapSubBool_half hm hne
      have hm2 : 2 ≤ m := by omega
      by_cases hq : m / 2 = k
      · rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · left
          have : m = 2 * k := by omega
          rw [this]; exact inHeapSubBool_self (by omega)
        · right
          have : m = 2 * k + 1 := by omega
          rw [this]; exact inHeapSubBool_self (by omega)
      · rcases ih (m / 2) (by omega) hhalf hq with h | h
        · exact Or.inl (inHeapSubBool_of_half hm2 h)
        · exact Or.inr (inHeapSubBool_of_half hm2 h)

/-- Vertices of the complete binary tree `T_h`. -/
abbrev TV (h : Nat) (hh : 1 ≤ h) : Type := Fin (treePebDAG h hh).numVerts

/-- The heap index `2^h - 1 - v` of a vertex of the complete binary tree. -/
def key {h : Nat} {hh : 1 ≤ h} (v : TV h hh) : Nat := 2 ^ h - 1 - v.val

/-- Vertex indices of `T_h` are below `2 ^ h - 1`. -/
theorem tv_lt {h : Nat} {hh : 1 ≤ h} (v : TV h hh) : v.val < 2 ^ h - 1 := v.isLt

/-- Heap indices of tree vertices are positive. -/
theorem one_le_key {h : Nat} {hh : 1 ≤ h} (v : TV h hh) : 1 ≤ key v := by
  have := tv_lt v; unfold key; omega

/-- The parents of a tree vertex have heap indices `2k` and `2k + 1`. -/
theorem tree_parents_some {h : Nat} {hh : 1 ≤ h} {v u w : TV h hh}
    (hp : (treePebDAG h hh).parents v = some (u, w)) :
    key u = 2 * key v ∧ key w = 2 * key v + 1 := by
  change treeParents h hh v = some (u, w) at hp
  unfold treeParents at hp
  dsimp only at hp
  split at hp
  · rename_i hk
    injection hp with hpair
    have hu : u.val = (2 ^ h - 1) - 2 * ((2 ^ h - 1) - v.val) :=
      congrArg (fun p => p.1.val) hpair |>.symm
    have hw : w.val = (2 ^ h - 1) - (2 * ((2 ^ h - 1) - v.val) + 1) :=
      congrArg (fun p => p.2.val) hpair |>.symm
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
      cases h with
      | zero => omega
      | succ h' => simp [Nat.pow_succ]; omega
    have := tv_lt v
    unfold key
    omega
  · cases hp

/-- Tree sources have large heap indices. -/
theorem tree_parents_none {h : Nat} {hh : 1 ≤ h} {v : TV h hh}
    (hp : (treePebDAG h hh).parents v = none) : 2 ^ h ≤ 2 * key v := by
  change treeParents h hh v = none at hp
  unfold treeParents at hp
  dsimp only at hp
  split at hp
  · cases hp
  · rename_i hk
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
      cases h with
      | zero => omega
      | succ h' => simp [Nat.pow_succ]; omega
    unfold key
    omega

/-- The sink of the complete binary tree is the heap root. -/
theorem key_sink (h : Nat) (hh : 1 ≤ h) : key (treePebDAG h hh).sink = 1 := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    cases h with
    | zero => omega
    | succ h' => simp [Nat.pow_succ]; omega
  have hp := Nat.one_le_pow (h - 1) 2 (by omega)
  change 2 ^ h - 1 - (2 ^ h - 2) = 1
  omega

/-- The chain invariant of the binary-tree Delayer around the frontier heap index `c`: false
vertices are ancestors (or equal) of `c`, nothing strictly below `c` is labeled, and no ancestor
of `c` is labeled true. -/
def ChainInv (h : Nat) (hh : 1 ≤ h) (lab : Labeling (treePebDAG h hh)) (c : Nat) : Prop :=
  (∀ v : TV h hh, lab v = some false → inHeapSubBool (key v) c = true) ∧
  (∀ v : TV h hh, lab v ≠ none →
    inHeapSubBool (2 * c) (key v) = false ∧ inHeapSubBool (2 * c + 1) (key v) = false) ∧
  (∀ v : TV h hh, inHeapSubBool (key v) c = true → lab v ≠ some true)

/-- Sibling heap subtrees are disjoint (Boolean form). -/
theorem heap_disj {k m : Nat} (hk : 1 ≤ k) (h1 : inHeapSubBool (2 * k) m = true)
    (h2 : inHeapSubBool (2 * k + 1) m = true) : False :=
  inHeapSubBool_disj_children hk ⟨h1, h2⟩

/-- Arithmetic for descending one level while keeping a budget of `m` rounds. -/
theorem child_bound {c m h : Nat} (hc1 : 1 ≤ c) (hc : c * 2 ^ (m + 1) < 2 ^ h) (b : Nat)
    (hb : b ≤ 1) : (2 * c + b) * 2 ^ m < 2 ^ h := by
  have hmh : m + 1 ≤ h := by
    by_contra hcon
    have h1 : 2 ^ h ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (m + 1) ≤ c * 2 ^ (m + 1) := Nat.le_mul_of_pos_left _ hc1
    omega
  have hsplit : 2 ^ h = 2 ^ (m + 1) * 2 ^ (h - (m + 1)) := by rw [← pow_add]; congr 1; omega
  rw [hsplit] at hc
  have hc' : c < 2 ^ (h - (m + 1)) := by
    rw [Nat.mul_comm] at hc
    exact Nat.lt_of_mul_lt_mul_left hc
  have h2 : (2 * c + b) * 2 ^ m < (c + 1) * 2 ^ (m + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ m := by positivity
    nlinarith
  have h3 : (c + 1) * 2 ^ (m + 1) ≤ 2 ^ (h - (m + 1)) * 2 ^ (m + 1) :=
    Nat.mul_le_mul_right _ hc'
  rw [hsplit]; nlinarith

/-- **Binary-tree Delayer.** From a chain-invariant position with frontier `c` and budget
`c * 2 ^ m < 2 ^ h`, the Delayer survives `m` rounds of the vertex game. -/
theorem binary_tree_surv (h : Nat) (hh : 1 ≤ h) :
    ∀ (m : Nat) (lab : Labeling (treePebDAG h hh)) (c : Nat), 1 ≤ c → c * 2 ^ m < 2 ^ h →
      ChainInv h hh lab c → Surv (treePebDAG h hh) lab m := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _; trivial
  | succ m ih =>
      intro lab c hc1 hcb hinv
      obtain ⟨I1, I2, I3⟩ := hinv
      have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
        cases h with
        | zero => omega
        | succ h' => simp [Nat.pow_succ]; omega
      have h2c : 2 * c < 2 ^ h := by
        have h2 : 2 ≤ 2 ^ (m + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
        have : c * 2 ≤ c * 2 ^ (m + 1) := Nat.mul_le_mul_left c h2
        omega
      refine ⟨?_, ?_⟩
      · -- No contradiction in the current position.
        rintro (hs | ⟨v, hp, hv⟩ | ⟨v, u, w, hp, hu, hw, hv⟩)
        · have := I3 (treePebDAG h hh).sink (by rw [key_sink]; exact inHeapSubBool_one c hc1)
          exact this hs
        · have hanc := I1 v hv
          have hle := (inHeapSubBool_le hanc).1
          have := tree_parents_none hp
          omega
        · have hanc := I1 v hv
          obtain ⟨hku, hkw⟩ := tree_parents_some hp
          by_cases hcv : c = key v
          · have := (I2 u (by rw [hu]; simp)).1
            rw [hku, ← hcv, inHeapSubBool_self (by omega)] at this
            cases this
          · rcases inHeapSubBool_child (one_le_key v) hanc hcv with h1 | h1
            · exact I3 u (by rw [hku]; exact h1) hu
            · exact I3 w (by rw [hkw]; exact h1) hw
      · intro v hvnone
        by_cases hanc : inHeapSubBool (key v) c = true
        · -- An ancestor of the frontier: label it false.
          refine ⟨false, ih _ c hc1 (lt_of_le_of_lt (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (by omega))) hcb) ⟨?_, ?_, ?_⟩⟩
          · intro u hu
            by_cases huv : u = v
            · subst huv; exact hanc
            · simp only [setLab, huv, ↓reduceIte] at hu; exact I1 u hu
          · intro u hu
            by_cases huv : u = v
            · subst huv
              have hle := (inHeapSubBool_le hanc).1
              constructor
              · cases hb : inHeapSubBool (2 * c) (key u)
                · rfl
                · have := (inHeapSubBool_le hb).1; omega
              · cases hb : inHeapSubBool (2 * c + 1) (key u)
                · rfl
                · have := (inHeapSubBool_le hb).1; omega
            · simp only [setLab, huv, ↓reduceIte] at hu; exact I2 u hu
          · intro u hu
            by_cases huv : u = v
            · subst huv; simp [setLab]
            · simp only [setLab, huv, ↓reduceIte]; exact I3 u hu
        · by_cases hin : inHeapSubBool (2 * c) (key v) = true ∨
              inHeapSubBool (2 * c + 1) (key v) = true
          · -- Strictly below the frontier: label it true and move to the sibling subtree.
            obtain ⟨β, hβ, hvβ⟩ : ∃ β, β ≤ 1 ∧ inHeapSubBool (2 * c + β) (key v) = true := by
              rcases hin with h0 | h1
              · exact ⟨0, by omega, by simpa using h0⟩
              · exact ⟨1, le_rfl, h1⟩
            let c' := 2 * c + (1 - β)
            have hc'b : c' * 2 ^ m < 2 ^ h := child_bound hc1 hcb (1 - β) (by omega)
            refine ⟨true, ih _ c' (by omega) hc'b ⟨?_, ?_, ?_⟩⟩
            · intro u hu
              by_cases huv : u = v
              · subst huv; simp [setLab] at hu
              · simp only [setLab, huv, ↓reduceIte] at hu
                have h1 := I1 u hu
                have := inHeapSubBool_of_half (a := key u) (m := c') (by omega)
                  (by rw [show c' / 2 = c by omega]; exact h1)
                exact this
            · intro u hu
              have hsub : ∀ γ, γ ≤ 1 → inHeapSubBool (2 * c' + γ) (key u) = true →
                  inHeapSubBool c' (key u) = true := by
                intro γ hγ hmem
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hγ with rfl | rfl
                · exact inHeapSubBool_parent (Or.inl (by simpa using hmem)) (by omega)
                · exact inHeapSubBool_parent (Or.inr hmem) (by omega)
              have hnot : inHeapSubBool c' (key u) = false := by
                by_cases huv : u = v
                · subst huv
                  cases hb : inHeapSubBool c' (key u)
                  · rfl
                  · exfalso
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with rfl | rfl
                    · exact heap_disj hc1 (by simpa using hvβ) (by simpa [c'] using hb)
                    · exact heap_disj hc1 (by simpa [c'] using hb) hvβ
                · simp only [setLab, huv, ↓reduceIte] at hu
                  obtain ⟨h0, h1⟩ := I2 u hu
                  cases hb : inHeapSubBool c' (key u)
                  · rfl
                  · exfalso
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with rfl | rfl
                    · simp only [c', Nat.sub_zero] at hb; rw [hb] at h1; cases h1
                    · simp only [c', Nat.sub_self, Nat.add_zero] at hb; rw [hb] at h0; cases h0
              constructor
              · cases hb : inHeapSubBool (2 * c') (key u)
                · rfl
                · rw [hsub 0 (by omega) (by simpa using hb)] at hnot; cases hnot
              · cases hb : inHeapSubBool (2 * c' + 1) (key u)
                · rfl
                · rw [hsub 1 le_rfl hb] at hnot; cases hnot
            · intro u hu
              by_cases huv : u = v
              · subst huv
                exfalso
                have hle1 := (inHeapSubBool_le hvβ).1
                have hle2 := (inHeapSubBool_le hu).1
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with rfl | rfl
                · simp only [c', Nat.sub_zero, Nat.add_zero] at hle1 hle2 hu
                  have hk : key u = 2 * c ∨ key u = 2 * c + 1 := by omega
                  rcases hk with hk | hk
                  · rw [hk] at hu
                    exact heap_disj hc1 hu (inHeapSubBool_self (by omega))
                  · rw [hk] at hvβ
                    exact heap_disj hc1 (by simpa using hvβ) (inHeapSubBool_self (by omega))
                · simp only [c', Nat.sub_self, Nat.add_zero] at hle2
                  omega
              · simp only [setLab, huv, ↓reduceIte]
                by_cases hkc : key u = c'
                · intro htrue
                  have hdec : lab u ≠ none := by rw [htrue]; simp
                  obtain ⟨h0, h1⟩ := I2 u hdec
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with rfl | rfl
                  · simp only [c', Nat.sub_zero] at hkc
                    rw [hkc, inHeapSubBool_self (by omega)] at h1; cases h1
                  · simp only [c', Nat.sub_self, Nat.add_zero] at hkc
                    rw [hkc, inHeapSubBool_self (by omega)] at h0; cases h0
                · have hup := inHeapSubBool_half hu (Ne.symm hkc)
                  rw [show c' / 2 = c by omega] at hup
                  exact I3 u hup
          · -- Elsewhere: label it true and keep the frontier.
            have hin0 : inHeapSubBool (2 * c) (key v) = false := by
              cases hb : inHeapSubBool (2 * c) (key v)
              · rfl
              · exact absurd (Or.inl hb) hin
            have hin1 : inHeapSubBool (2 * c + 1) (key v) = false := by
              cases hb : inHeapSubBool (2 * c + 1) (key v)
              · rfl
              · exact absurd (Or.inr hb) hin
            refine ⟨true, ih _ c hc1 (lt_of_le_of_lt (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by norm_num) (by omega))) hcb) ⟨?_, ?_, ?_⟩⟩
            · intro u hu
              by_cases huv : u = v
              · subst huv; simp [setLab] at hu
              · simp only [setLab, huv, ↓reduceIte] at hu; exact I1 u hu
            · intro u hu
              by_cases huv : u = v
              · subst huv; exact ⟨hin0, hin1⟩
              · simp only [setLab, huv, ↓reduceIte] at hu; exact I2 u hu
            · intro u hu
              by_cases huv : u = v
              · subst huv; exact absurd hu hanc
              · simp only [setLab, huv, ↓reduceIte]; exact I3 u hu

/-- **Vertex-game value of complete binary trees.** On the complete binary tree of height `h`, the
Delayer survives `h - 1` rounds of the vertex-decision game. -/
theorem binary_tree_vertex_game (h : Nat) (hh : 1 ≤ h) :
    Surv (treePebDAG h hh) (emptyLab _) (h - 1) := by
  refine binary_tree_surv h hh (h - 1) _ 1 le_rfl ?_ ⟨?_, ?_, ?_⟩
  · rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · intro v hv; simp [emptyLab] at hv
  · intro v hv; simp [emptyLab] at hv
  · intro v _; simp [emptyLab]

/-- **Unconditional binary-tree instance.** For the complete binary tree `T_h` (with `2 ^ h - 1`
vertices), `pebXorCNF T_h` has DAG-like refutations of size `≤ 26 * (2 ^ h - 1) + 6`, while every
tree-like refutation has at least `2 ^ (h - 1)` leaves. Since `2 ^ (h - 1)` is linear in the
number of vertices, this instance witnesses the lower-bound machinery but is not a
superpolynomial separation. -/
theorem binary_tree_treeRes_lower_bound (h : Nat) (hh : 1 ≤ h) :
    (∃ π : DAGResProof (pebXorCNF (treePebDAG h hh)),
      π.size ≤ 26 * (2 ^ h - 1) + 6 ∧ π.width ≤ 6) ∧
    ∀ T : TreeResProof (pebXorCNF (treePebDAG h hh)), 2 ^ (h - 1) ≤ T.tree.leaves :=
  ⟨pebXor_linear_dagRes (treePebDAG h hh),
   fun T => (pebXor_treeRes_lower_bound _ _ (binary_tree_vertex_game h hh) T).1⟩

end BSIWExpTreeVsLinearDAGSeparation

end PNP
