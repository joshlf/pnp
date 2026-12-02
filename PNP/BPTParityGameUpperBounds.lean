/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParityGamePropositionalCore
import PNP.LeastNumberPrincipleSeparations
import PNP.BussFregePHPPolyProof
import PNP.GameInductionAndKTurnSearchCore

/-!
# Polynomial-Size Proofs of Parity-Game Principles & Game Induction into Parity Games

This module proves upper bounds for the parity-game principles of
`PNP.ParityGamePropositionalCore`, following the program of Arnold Beckmann, Pavel Pudlák, and
Neil Thapen (*Parity games and propositional proofs*, ACM Trans. Comput. Logic 15(2), Article 17,
2014), and embeds `1`-turn game induction (`GI_1`, equivalent to `PLS`) into parity games.

1. **Section 1 — DAG-resolution composition toolkit:** clause renaming, subsumption lookup,
   absolute-offset linearization of tree-like derivations (`treeStepsAt`), and the composition
   theorem `dagRes_compose`: a DAG refutation of a formula `H` transfers along a variable renaming
   to any formula `F` from which (renamed) clauses of `H` have been derived up to subsumption.
2. **Section 2 — The hub family `hubGame n`:** an explicit `2`-priority game (priorities in
   `{0, 1}`) with an Even hub and `n + 1` Odd vertices forming a complete digraph.
   `hubPG_dagRes_poly_ub` constructs explicit `O(n^4)`-size DAG-resolution refutations of
   `pgDisjointCNF (hubGame n) hub` by deriving every clause of the Least Number Principle
   `lnpCNF (n + 1)` and reusing its `O(n^3)` refutation; `hubPG_frege_poly_ub` transfers this to
   Frege via `frege_p_simulates_dagRes`.
3. **Section 3 — `GI_1` embeds into `2`-priority parity games (`gi1_reduces_to_pg`):** every
   `GIKInstance 1` yields a one-player chain game with priorities in `{0, 1}`; every closed walk
   reachable from the root (a witness that either the all-moves strategy is not winning for
   Even or not winning for Odd) is mapped, querying only vertices on the walk, to a
   Skelley–Thapen solution `GIKSolution I`.

## Scope

The DAG-resolution and Frege upper bounds are proved for the explicit hub family; general
quasipolynomial Frege or polynomial Extended Frege bounds for all `k`-priority games are not
claimed here. The `GI_k` embedding is proved for `k = 1`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.BPTParityGameUpperBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.ParityGamePropositionalCore
open PNP.LeastNumberPrincipleSeparations (lnpCNF lnpVar lnpIrreflClause lnpTransClause lnpNoMinClause
  lnpIrreflClauses lnpTransClauses lnpNoMinClauses lnpCNF_poly_dagRes_refutation)
open PNP.OrderingPrincipleSeparation (decodeGtVar decodeGtVar_gtVar gtVar)
open PNP.GameInductionAndKTurnSearchCore (GIKInstance GIKSolution PlayBounded playStrategies_at)

/-! ## Section 1: DAG-Resolution Composition Toolkit -/

/-- Rename the variable of a literal. -/
def renLit {m n : Nat} (f : Fin m → Fin n) (l : Lit m) : Lit n := ⟨f l.var, l.sign⟩

/-- Rename every literal of a clause. -/
def renClause {m n : Nat} (f : Fin m → Fin n) (c : Clause m) : Clause n := c.map (renLit f)

/-- Membership is preserved by renaming. -/
theorem renClause_mem {m n : Nat} (f : Fin m → Fin n) {c : Clause m} {l : Lit m} (h : l ∈ c) :
    renLit f l ∈ renClause f c :=
  List.mem_map_of_mem h

/-- Boolean subsumption test `c₀ ⊆ c`. -/
def subsumesB {n : Nat} (c₀ c : Clause n) : Bool := c₀.all (fun l => decide (l ∈ c))

/-- Validity of a step list is compositional along concatenation. -/
theorem dagStepsValid_append' {n : Nat} {F : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid F prev (s₁ ++ s₂) =
        (dagStepsValid F prev s₁ && dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil,
      Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

/-- Index of the first clause of `B` subsuming `c`. -/
def findSub {n : Nat} (B : List (Clause n)) (c : Clause n) : Nat :=
  B.findIdx (fun c₀ => subsumesB c₀ c)

/-- `findSub` locates a subsuming clause whenever one exists. -/
theorem findSub_spec {n : Nat} {B : List (Clause n)} {c : Clause n}
    (h : ∃ c₀ ∈ B, subsumesB c₀ c = true) :
    findSub B c < B.length ∧ ∃ c₀, getElem? B (findSub B c) = some c₀ ∧ subsumesB c₀ c = true := by
  have hlt : findSub B c < B.length := List.findIdx_lt_length_of_exists h
  refine ⟨hlt, B[findSub B c]'hlt, List.getElem?_eq_getElem hlt, ?_⟩
  exact List.findIdx_getElem (w := hlt)

/-- Translation of one step of a refutation of `H` into a step over `F`: axioms become weakenings
of their subsuming clauses in the prefix `B`, and indices shift by `B.length`. -/
def transStep {m n : Nat} (f : Fin m → Fin n) (B : List (Clause n)) : DAGResStep m → DAGResStep n
  | .axiomClause c => .weaken (findSub B (renClause f c)) (renClause f c)
  | .weaken i c => .weaken (i + B.length) (renClause f c)
  | .resolve v i j c => .resolve (f v) (i + B.length) (j + B.length) (renClause f c)

/-- Translated steps derive the renamed clauses. -/
theorem transStep_clause {m n : Nat} (f : Fin m → Fin n) (B : List (Clause n)) (s : DAGResStep m) :
    (transStep f B s).clause = renClause f s.clause := by
  cases s <;> rfl

/-- Indexing past the prefix `B`. -/
theorem pg_getElem?_shift {α : Type} (B X : List α) (i : Nat) :
    getElem? (B ++ X) (i + B.length) = getElem? X i := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

/-- Translated step lists stay valid. -/
theorem trans_valid {m n : Nat} {H : CNF m} {F : CNF n} (f : Fin m → Fin n) (B : List (Clause n))
    (hB : ∀ c ∈ H, ∃ c₀ ∈ B, subsumesB c₀ (renClause f c) = true) :
    ∀ (ss : List (DAGResStep m)) (prevH : List (Clause m)),
      dagStepsValid H prevH ss = true →
      dagStepsValid F (B ++ prevH.map (renClause f)) (ss.map (transStep f B)) = true
  | [], _, _ => rfl
  | s :: ss, prevH, h => by
      simp only [dagStepsValid, Bool.and_eq_true] at h
      obtain ⟨hs, hss⟩ := h
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c =>
            have hc : c ∈ H := of_decide_eq_true hs
            obtain ⟨hlt, c₀, hget, hsub⟩ := findSub_spec (hB c hc)
            simp only [transStep, DAGResStep.isValid]
            rw [List.getElem?_append_left hlt, hget]
            exact hsub
        | weaken i c =>
            simp only [DAGResStep.isValid] at hs
            cases hget : prevH[i]? with
            | none => rw [hget] at hs; cases hs
            | some c₀ =>
                rw [hget] at hs
                simp only [transStep, DAGResStep.isValid]
                rw [pg_getElem?_shift, List.getElem?_map, hget]
                simp only [Option.map_some, List.all_eq_true, decide_eq_true_eq] at hs ⊢
                intro x hx
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
                exact renClause_mem f (hs l hl)
        | resolve v i j c =>
            simp only [DAGResStep.isValid] at hs
            cases hgi : prevH[i]? with
            | none => rw [hgi] at hs; cases hs
            | some cL =>
                cases hgj : prevH[j]? with
                | none => rw [hgi, hgj] at hs; cases hs
                | some cR =>
                    rw [hgi, hgj] at hs
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs
                    obtain ⟨⟨⟨hvL, hvR⟩, hsL⟩, hsR⟩ := hs
                    simp only [transStep, DAGResStep.isValid]
                    rw [pg_getElem?_shift, pg_getElem?_shift, List.getElem?_map, List.getElem?_map,
                      hgi, hgj]
                    simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true, Bool.or_eq_true]
                    refine ⟨⟨⟨renClause_mem f hvL, renClause_mem f hvR⟩, ?_⟩, ?_⟩
                    · intro x hx
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
                      rcases hsL l hl with heq | hmem
                      · exact Or.inl (by rw [heq]; rfl)
                      · exact Or.inr (renClause_mem f hmem)
                    · intro x hx
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
                      rcases hsR l hl with heq | hmem
                      · exact Or.inl (by rw [heq]; rfl)
                      · exact Or.inr (renClause_mem f hmem)
      · have h := trans_valid (F := F) f B hB ss (prevH ++ [s.clause]) hss
        rw [List.map_append, List.map_singleton, ← transStep_clause f B s, ← List.append_assoc] at h
        exact h

/-- **DAG-resolution composition (`dagRes_compose`):** let `π` refute `H` over `m` variables and
let `f` rename those variables into the `n` variables of `F`. If a valid step list `bsteps` over
`F` derives, for every clause `c` of `H`, some clause subsuming `renClause f c`, then `F` has a
DAG refutation of size exactly `bsteps.length + π.size`. -/
theorem dagRes_compose {m n : Nat} {H : CNF m} {F : CNF n} (π : DAGResProof H) (f : Fin m → Fin n)
    (bsteps : List (DAGResStep n)) (hb : dagStepsValid F [] bsteps = true)
    (hcov : ∀ c ∈ H, ∃ c₀ ∈ bsteps.map DAGResStep.clause, subsumesB c₀ (renClause f c) = true) :
    ∃ π' : DAGResProof F, π'.size = bsteps.length + π.size := by
  let B := bsteps.map DAGResStep.clause
  let tsteps := π.steps.map (transStep f B)
  have hvalid : dagStepsValid F [] (bsteps ++ tsteps) = true := by
    rw [dagStepsValid_append', Bool.and_eq_true]
    refine ⟨hb, ?_⟩
    have h := trans_valid (F := F) f B hcov π.steps [] π.valid
    simp only [List.map_nil, List.append_nil] at h
    simpa only [List.nil_append] using h
  have hne : bsteps ++ tsteps ≠ [] := by
    intro h
    have : tsteps = [] := (List.append_eq_nil_iff.mp h).2
    exact π.nonempty (List.map_eq_nil_iff.mp this)
  have htne : tsteps ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  refine ⟨⟨bsteps ++ tsteps, hvalid, hne, ?_⟩, ?_⟩
  · rw [List.getLast_append_of_ne_nil hne htne, List.getLast_map, transStep_clause, π.last_nil]
    rfl
  · show (bsteps ++ tsteps).length = bsteps.length + π.steps.length
    rw [List.length_append, List.length_map]

/-- Linearization of a tree-like derivation whose first step will sit at absolute index `off`. -/
def treeStepsAt {n : Nat} : TreeResTree n → Nat → List (DAGResStep n)
  | .leaf c, _ => [.axiomClause c]
  | .resolve v c l r, off =>
      treeStepsAt l off ++ treeStepsAt r (off + (treeStepsAt l off).length) ++
        [.resolve v (off + (treeStepsAt l off).length - 1)
          (off + (treeStepsAt l off).length + (treeStepsAt r (off + (treeStepsAt l off).length)).length - 1) c]

/-- The linearization has exactly `t.size` steps. -/
theorem treeStepsAt_length {n : Nat} : ∀ (t : TreeResTree n) (off : Nat),
    (treeStepsAt t off).length = t.size
  | .leaf _, _ => rfl
  | .resolve v c l r, off => by
      simp only [treeStepsAt, List.length_append, List.length_singleton, TreeResTree.size]
      rw [treeStepsAt_length l, treeStepsAt_length r]
      omega

/-- The last clause of the linearization is the root clause. -/
theorem treeStepsAt_getLast {n : Nat} : ∀ (t : TreeResTree n) (off : Nat),
    ((treeStepsAt t off).map DAGResStep.clause).getLast? = some t.rootClause
  | .leaf _, _ => rfl
  | .resolve v c l r, off => by
      simp only [treeStepsAt, List.map_append, List.map_singleton, List.getLast?_append,
        List.getLast?_singleton]
      rfl

/-- Indexing the last element of a nonempty appended block. -/
theorem pg_getElem?_last {α : Type} (pre L : List α) (hL : L ≠ []) :
    getElem? (pre ++ L) (pre.length + L.length - 1) = L.getLast? := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  rw [List.getElem?_append_right (by omega)]
  have : pre.length + L.length - 1 - pre.length = L.length - 1 := by omega
  rw [this, List.getLast?_eq_getElem?]

/-- **Validity of the absolute-offset linearization.** -/
theorem treeStepsAt_valid {n : Nat} {F : CNF n} : ∀ (t : TreeResTree n) (prev : List (Clause n)),
    t.isValid F = true → dagStepsValid F prev (treeStepsAt t prev.length) = true
  | .leaf c, prev, ht => by
      simp only [TreeResTree.isValid] at ht
      simp only [treeStepsAt, dagStepsValid, DAGResStep.isValid, ht, Bool.and_self]
  | .resolve v c l r, prev, ht => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hpL⟩, hpR⟩, hsL⟩, hsR⟩ := ht
      let sl := treeStepsAt l prev.length
      let p1 := prev ++ sl.map DAGResStep.clause
      have hp1 : p1.length = prev.length + sl.length := by
        simp only [p1, List.length_append, List.length_map]
      let sr := treeStepsAt r (prev.length + sl.length)
      have hL := treeStepsAt_valid l prev hlv
      have hR : dagStepsValid F p1 sr = true := by
        have h := treeStepsAt_valid r p1 hrv
        rw [hp1] at h
        exact h
      have hslne : sl.map DAGResStep.clause ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_map, List.length_nil, sl, treeStepsAt_length] at this
        exact absurd this (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one l.one_le_leaves |>
          fun h => Nat.lt_of_lt_of_le h l.leaves_le_size))
      have hsrne : sr.map DAGResStep.clause ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_map, List.length_nil, sr, treeStepsAt_length] at this
        exact absurd this (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one r.one_le_leaves |>
          fun h => Nat.lt_of_lt_of_le h r.leaves_le_size))
      have hgL : getElem? (p1 ++ sr.map DAGResStep.clause) (prev.length + sl.length - 1) =
          some l.rootClause := by
        have hlt : prev.length + sl.length - 1 < p1.length := by
          rw [hp1]
          have : 0 < sl.length := by
            have := List.length_pos_of_ne_nil hslne; rwa [List.length_map] at this
          omega
        rw [List.getElem?_append_left hlt]
        have h := pg_getElem?_last prev (sl.map DAGResStep.clause) hslne
        rw [List.length_map] at h
        rw [h]
        exact treeStepsAt_getLast l prev.length
      have hgR : getElem? (p1 ++ sr.map DAGResStep.clause) (prev.length + sl.length + sr.length - 1) =
          some r.rootClause := by
        have h := pg_getElem?_last p1 (sr.map DAGResStep.clause) hsrne
        rw [List.length_map, hp1] at h
        rw [h]
        exact treeStepsAt_getLast r (prev.length + sl.length)
      show dagStepsValid F prev (sl ++ sr ++
        [.resolve v (prev.length + sl.length - 1) (prev.length + sl.length + sr.length - 1) c]) = true
      rw [dagStepsValid_append', dagStepsValid_append', Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hL, hR⟩, ?_⟩
      have e : prev ++ (sl ++ sr).map DAGResStep.clause = p1 ++ sr.map DAGResStep.clause := by
        simp only [p1, List.map_append, List.append_assoc]
      rw [e]
      simp only [dagStepsValid, Bool.and_true, DAGResStep.isValid, hgL, hgR, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨hpL, hpR⟩, hsL⟩, hsR⟩

/-- Linearization of a list of tree-like derivations, placed one after another. -/
def treesStepsAt {n : Nat} : List (TreeResTree n) → Nat → List (DAGResStep n)
  | [], _ => []
  | t :: ts, off => treeStepsAt t off ++ treesStepsAt ts (off + t.size)

/-- The concatenated linearization is valid and contains every root clause. -/
theorem treesStepsAt_valid {n : Nat} {F : CNF n} : ∀ (ts : List (TreeResTree n))
    (prev : List (Clause n)), (∀ t ∈ ts, t.isValid F = true) →
      dagStepsValid F prev (treesStepsAt ts prev.length) = true ∧
      ∀ t ∈ ts, t.rootClause ∈ (treesStepsAt ts prev.length).map DAGResStep.clause
  | [], _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | t :: ts, prev, h => by
      have ht := treeStepsAt_valid t prev (h t List.mem_cons_self)
      let p1 := prev ++ (treeStepsAt t prev.length).map DAGResStep.clause
      have hp1 : p1.length = prev.length + t.size := by
        simp only [p1, List.length_append, List.length_map, treeStepsAt_length]
      obtain ⟨hts, hroots⟩ := treesStepsAt_valid ts p1 (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
      rw [hp1] at hts hroots
      refine ⟨?_, ?_⟩
      · show dagStepsValid F prev (treeStepsAt t prev.length ++ treesStepsAt ts (prev.length + t.size)) = true
        rw [dagStepsValid_append', Bool.and_eq_true]
        exact ⟨ht, hts⟩
      · intro t' ht'
        show t'.rootClause ∈ (treeStepsAt t prev.length ++ treesStepsAt ts (prev.length + t.size)).map
          DAGResStep.clause
        rw [List.map_append]
        rcases List.mem_cons.mp ht' with rfl | ht'
        · refine List.mem_append_left _ ?_
          exact List.mem_of_getLast? (treeStepsAt_getLast t' prev.length)
        · exact List.mem_append_right _ (hroots t' ht')

/-- The concatenated linearization has total size `Σ t.size`. -/
theorem treesStepsAt_length {n : Nat} : ∀ (ts : List (TreeResTree n)) (off : Nat),
    (treesStepsAt ts off).length = (ts.map TreeResTree.size).sum
  | [], _ => rfl
  | t :: ts, off => by
      simp only [treesStepsAt, List.length_append, treeStepsAt_length, treesStepsAt_length ts,
        List.map_cons, List.sum_cons]

/-- **Tree-lemma composition (`dagRes_compose_trees`):** if `F` has valid tree-like derivations
`ts` whose roots subsume every renamed clause of `H`, then a DAG refutation `π` of `H` yields a
DAG refutation of `F` of size `Σ_{t ∈ ts} t.size + π.size`. -/
theorem dagRes_compose_trees {m n : Nat} {H : CNF m} {F : CNF n} (π : DAGResProof H)
    (f : Fin m → Fin n) (ts : List (TreeResTree n)) (hts : ∀ t ∈ ts, t.isValid F = true)
    (hcov : ∀ c ∈ H, ∃ t ∈ ts, subsumesB t.rootClause (renClause f c) = true) :
    ∃ π' : DAGResProof F, π'.size = (ts.map TreeResTree.size).sum + π.size := by
  obtain ⟨hv, hroots⟩ := treesStepsAt_valid (F := F) ts [] hts
  obtain ⟨π', hπ'⟩ := dagRes_compose π f (treesStepsAt ts 0) hv (fun c hc => by
    obtain ⟨t, ht, hsub⟩ := hcov c hc
    exact ⟨t.rootClause, hroots t ht, hsub⟩)
  exact ⟨π', by rw [hπ', treesStepsAt_length]⟩

/-- Sufficient conditions for a resolution node to be valid. -/
theorem treeRes_resolve_valid {n : Nat} {F : CNF n} {v : Fin n} {c : Clause n}
    {l r : TreeResTree n} (hl : l.isValid F = true) (hr : r.isValid F = true)
    (hpl : (⟨v, true⟩ : Lit n) ∈ l.rootClause) (hpr : (⟨v, false⟩ : Lit n) ∈ r.rootClause)
    (hsl : ∀ x ∈ l.rootClause, x = ⟨v, true⟩ ∨ x ∈ c)
    (hsr : ∀ x ∈ r.rootClause, x = ⟨v, false⟩ ∨ x ∈ c) :
    (TreeResTree.resolve v c l r).isValid F = true := by
  simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨hl, hr⟩, hpl⟩, hpr⟩, hsl⟩, hsr⟩

/-- Validity of an axiom leaf. -/
theorem treeRes_leaf_valid {n : Nat} {F : CNF n} {c : Clause n} (hc : c ∈ F) :
    (TreeResTree.leaf c).isValid F = true := decide_eq_true hc

/-- Boolean subsumption from a membership-wise inclusion. -/
theorem subsumesB_of_subset {n : Nat} {c₀ c : Clause n} (h : ∀ x ∈ c₀, x ∈ c) :
    subsumesB c₀ c = true := by
  simp only [subsumesB, List.all_eq_true, decide_eq_true_eq]; exact h


/-! ## Section 2: The Hub Family and Its Polynomial-Size DAG-Resolution Refutations -/

/-- Kinds of witness variables lie below the game-structure kinds. -/
theorem plOff_add_lt_eight (pl : Bool) {j : Nat} (hj : j < 4) : plOff pl + j < 8 := by
  cases pl <;> simp only [plOff, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `gameSubst` leaves witness variables unchanged. -/
theorem gameSubst_witness {V P : Nat} (G : ParityGame V P) (x : Fin (pgNumVars V P))
    (hk : pgKindOf x < 8) : gameSubst G x = .atom (pgPos x) := by
  have h8 : pgKindOf x ≠ 8 := by omega
  have h9 : pgKindOf x ≠ 9 := by omega
  have h10 : pgKindOf x ≠ 10 := by omega
  simp only [gameSubst, h8, h9, h10, ↓reduceIte]

/-- Image of a witness literal under `gameSubst`. -/
theorem substLit_gameSubst_witness {V P : Nat} (G : ParityGame V P) (x : Fin (pgNumVars V P))
    (hk : pgKindOf x < 8) (s : Bool) : substLit (gameSubst G) ⟨x, s⟩ = .atom ⟨x, s⟩ := by
  unfold substLit
  rw [gameSubst_witness G x hk]
  cases s <;> rfl

/-- Choice variables are witness variables. -/
theorem pgKindOf_ch {V P : Nat} (pl : Bool) (v u : Fin V) :
    pgKindOf (pgChVar (P := P) pl v u) < 8 := by
  rw [pgChVar, pgKindOf_pgVar]; exact plOff_add_lt_eight pl (by decide)

/-- Region variables are witness variables. -/
theorem pgKindOf_reach {V P : Nat} (pl : Bool) (v : Fin V) :
    pgKindOf (pgReachVar (P := P) pl v) < 8 := by
  rw [pgReachVar, pgKindOf_pgVar]; exact plOff_add_lt_eight pl (by decide)

/-- Weak order variables are witness variables. -/
theorem pgKindOf_ge {V P : Nat} (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    pgKindOf (pgGeVar pl p v u) < 8 := by
  rw [pgGeVar, pgKindOf_pgVar]; exact plOff_add_lt_eight pl (by decide)

/-- Strict order variables are witness variables. -/
theorem pgKindOf_gt {V P : Nat} (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    pgKindOf (pgGtVar pl p v u) < 8 := by
  rw [pgGtVar, pgKindOf_pgVar]; exact plOff_add_lt_eight pl (by decide)

/-- Image of a choice literal under `gameSubst`. -/
@[simp] theorem substLit_gameSubst_ch {V P : Nat} (G : ParityGame V P) (pl : Bool) (v u : Fin V)
    (s : Bool) : substLit (gameSubst G) ⟨pgChVar pl v u, s⟩ = .atom ⟨pgChVar pl v u, s⟩ :=
  substLit_gameSubst_witness G _ (pgKindOf_ch pl v u) s

/-- Image of a region literal under `gameSubst`. -/
@[simp] theorem substLit_gameSubst_reach {V P : Nat} (G : ParityGame V P) (pl : Bool) (v : Fin V)
    (s : Bool) : substLit (gameSubst G) ⟨pgReachVar pl v, s⟩ = .atom ⟨pgReachVar pl v, s⟩ :=
  substLit_gameSubst_witness G _ (pgKindOf_reach pl v) s

/-- Image of a weak order literal under `gameSubst`. -/
@[simp] theorem substLit_gameSubst_ge {V P : Nat} (G : ParityGame V P) (pl : Bool) (p : Fin (P + 1))
    (v u : Fin V) (s : Bool) : substLit (gameSubst G) ⟨pgGeVar pl p v u, s⟩ = .atom ⟨pgGeVar pl p v u, s⟩ :=
  substLit_gameSubst_witness G _ (pgKindOf_ge pl p v u) s

/-- Image of a strict order literal under `gameSubst`. -/
@[simp] theorem substLit_gameSubst_gt {V P : Nat} (G : ParityGame V P) (pl : Bool) (p : Fin (P + 1))
    (v u : Fin V) (s : Bool) : substLit (gameSubst G) ⟨pgGtVar pl p v u, s⟩ = .atom ⟨pgGtVar pl p v u, s⟩ :=
  substLit_gameSubst_witness G _ (pgKindOf_gt pl p v u) s

/-- Image of an edge literal under `gameSubst`. -/
theorem substLit_gameSubst_adj {V P : Nat} (G : ParityGame V P) (v u : Fin V) (s : Bool) :
    substLit (gameSubst G) ⟨pgAdjVar v u, s⟩ = .fixed (G.adj v u == s) := by
  simp only [substLit, gameSubst, pgAdjVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, ↓reduceIte]

/-- Image of an ownership literal under `gameSubst`. -/
theorem substLit_gameSubst_own {V P : Nat} (G : ParityGame V P) (v : Fin V) (s : Bool) :
    substLit (gameSubst G) ⟨pgOwnVar (P := P) v, s⟩ = .fixed (G.owner v == s) := by
  simp only [substLit, gameSubst, pgOwnVar, pgKindOf_pgVar, pgVOf_pgVar, ↓reduceIte,
    Nat.reduceEqDiff]

/-- Image of a priority literal under `gameSubst`. -/
theorem substLit_gameSubst_pr {V P : Nat} (G : ParityGame V P) (v : Fin V) (q : Fin (P + 1))
    (s : Bool) : substLit (gameSubst G) ⟨pgPrVar v q, s⟩ = .fixed (decide (G.prio v = q) == s) := by
  simp only [substLit, gameSubst, pgPrVar, pgKindOf_pgVar, pgVOf_pgVar, pgPOf_pgVar, ↓reduceIte,
    Nat.reduceEqDiff]

/-- Hub vertex `h` (vertex `0`). -/
def hubV (n : Nat) : Fin (n + 2) := ⟨0, Nat.succ_pos _⟩

/-- Odd vertex `o_i` (vertex `i + 1`). -/
def oddV {n : Nat} (i : Fin (n + 1)) : Fin (n + 2) := i.succ

/-- **The hub family `hubGame n`:** vertex `0` is an Even hub and vertices `1, ..., n + 1` are
Odd; every vertex has an edge to every Odd vertex (and none to the hub), and all priorities are
`0` inside the priority range `{0, 1}`. Odd cannot win from the hub (every play stays among
priority-`0` vertices), and the Odd half of `pgDisjointCNF` embeds the Least Number Principle. -/
def hubGame (n : Nat) : ParityGame (n + 2) 1 where
  owner v := decide (v.val ≠ 0)
  prio _ := pgP0 1
  adj _ u := decide (u.val ≠ 0)
  has_succ _ := ⟨oddV 0, by simp [oddV]⟩

/-- The parity-game formula of the hub family. -/
abbrev hubF (n : Nat) : CNF (pgNumVars (n + 2) 1) := pgDisjointCNF (hubGame n) (hubV n)

/-- Odd's strict order variable at priority `0`. -/
abbrev hGt (n : Nat) (v u : Fin (n + 2)) : Fin (pgNumVars (n + 2) 1) := pgGtVar true (pgP0 1) v u

/-- Odd's weak order variable at priority `0`. -/
abbrev hGe (n : Nat) (v u : Fin (n + 2)) : Fin (pgNumVars (n + 2) 1) := pgGeVar true (pgP0 1) v u

/-- Odd's choice variable. -/
abbrev hCh (n : Nat) (v u : Fin (n + 2)) : Fin (pgNumVars (n + 2) 1) := pgChVar true v u

/-- Odd's region variable. -/
abbrev hReach (n : Nat) (v : Fin (n + 2)) : Fin (pgNumVars (n + 2) 1) := pgReachVar true v

/-- Priority `0` has Odd's losing parity. -/
theorem hub_p0_bad : (pgP0 1).val % 2 = pgBad true := rfl

/-- Odd vertices are owned by Odd. -/
@[simp] theorem hubGame_owner_odd {n : Nat} (i : Fin (n + 1)) : (hubGame n).owner (oddV i) = true := by
  simp [hubGame, oddV]

/-- The hub is owned by Even. -/
@[simp] theorem hubGame_owner_hub (n : Nat) : (hubGame n).owner (hubV n) = false := by
  simp [hubGame, hubV]

/-- Every vertex has an edge to every Odd vertex. -/
@[simp] theorem hubGame_adj_odd {n : Nat} (v : Fin (n + 2)) (i : Fin (n + 1)) :
    (hubGame n).adj v (oddV i) = true := by simp [hubGame, oddV]

/-- No vertex has an edge to the hub. -/
@[simp] theorem hubGame_adj_hub {n : Nat} (v : Fin (n + 2)) : (hubGame n).adj v (hubV n) = false := by
  simp [hubGame, hubV]

/-- All priorities are `0`. -/
@[simp] theorem hubGame_prio {n : Nat} (v : Fin (n + 2)) : (hubGame n).prio v = pgP0 1 := rfl

/-- The only priority above `0` is `1`. -/
theorem pgHighPr_p0 {V : Nat} (v : Fin V) :
    pgHighPr (P := 1) v (pgP0 1) = [pgPos (pgPrVar v ⟨1, by decide⟩)] := rfl

/-- `decide (0 = 1)` on priority slots. -/
@[simp] theorem pgP0_ne_one : decide (pgP0 1 = (⟨1, by decide⟩ : Fin 2)) = false := rfl

/-- `decide (0 = 0)` on priority slots. -/
@[simp] theorem pgP0_eq_self : decide (pgP0 1 = pgP0 1) = true := rfl

/-- Membership of a substituted clause in the hub formula. -/
theorem hub_mem {n : Nat} {c : Clause (pgNumVars (n + 2) 1)} (hsrc : c ∈ pgCNF (n + 2) 1 (hubV n))
    (hsat : clauseSatBy (gameSubst (hubGame n)) c = false) :
    c.flatMap (substKeep (gameSubst (hubGame n))) ∈ hubF n :=
  mem_cnfSubst.mpr ⟨c, hsrc, hsat, rfl⟩

/-- Odd's witness clauses are clauses of `pgCNF`. -/
theorem hub_src_odd {n : Nat} {c : Clause (pgNumVars (n + 2) 1)}
    (h : c ∈ pgPlayerClauses (n + 2) 1 true (hubV n)) : c ∈ pgCNF (n + 2) 1 (hubV n) :=
  List.mem_append_right _ h

/-- Simp set computing images of clauses under `gameSubst (hubGame n)`. -/
theorem hub_witness_keep {n : Nat} (x : Fin (pgNumVars (n + 2) 1)) (hk : pgKindOf x < 8) (s : Bool) :
    substKeep (gameSubst (hubGame n)) ⟨x, s⟩ = [⟨x, s⟩] := by
  simp only [substKeep, substLit_gameSubst_witness _ x hk]

/-- A witness literal is never satisfied by the constants of `gameSubst`. -/
theorem hub_witness_sat {n : Nat} (x : Fin (pgNumVars (n + 2) 1)) (hk : pgKindOf x < 8) (s : Bool) :
    (substLit (gameSubst (hubGame n)) ⟨x, s⟩ == .fixed true) = false := by
  rw [substLit_gameSubst_witness _ x hk]; rfl

/-- Images of clauses consisting of witness literals only are unchanged. -/
theorem hub_witness_clause {n : Nat} (c : Clause (pgNumVars (n + 2) 1))
    (hc : ∀ l ∈ c, pgKindOf l.var < 8) :
    clauseSatBy (gameSubst (hubGame n)) c = false ∧
      c.flatMap (substKeep (gameSubst (hubGame n))) = c := by
  induction c with
  | nil => exact ⟨rfl, rfl⟩
  | cons l c ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))
      have hk := hc l List.mem_cons_self
      refine ⟨?_, ?_⟩
      · simp only [clauseSatBy, List.any_cons] at ih1 ⊢
        rw [ih1, hub_witness_sat l.var hk l.sign]; rfl
      · rw [List.flatMap_cons, ih2, hub_witness_keep l.var hk l.sign]; rfl

/-- Witness-only clauses of Odd's player clauses belong to the hub formula. -/
theorem hub_mem_witness {n : Nat} {c : Clause (pgNumVars (n + 2) 1)}
    (h : c ∈ pgPlayerClauses (n + 2) 1 true (hubV n)) (hc : ∀ l ∈ c, pgKindOf l.var < 8) :
    c ∈ hubF n := by
  have hw := hub_witness_clause c hc
  have hm := hub_mem (hub_src_odd h) hw.1
  rw [hw.2] at hm
  exact hm

/-- The irreflexivity clause `¬gt(v, v)` is a clause of the hub formula. -/
theorem hub_mem_irr {n : Nat} (v : Fin (n + 2)) : [pgNeg (hGt n v v)] ∈ hubF n :=
  hub_mem_witness (pg_mem_player_order true (hubV n) _ hub_p0_bad
    (List.mem_append_right _ (pg_mem_irr true _ v)))
    (by intro l hl; rw [List.mem_singleton.mp hl]; exact pgKindOf_gt _ _ _ _)

/-- The inclusion clause `¬gt(v, u) ∨ ge(v, u)` is a clause of the hub formula. -/
theorem hub_mem_gt_ge {n : Nat} (v u : Fin (n + 2)) :
    [pgNeg (hGt n v u), pgPos (hGe n v u)] ∈ hubF n :=
  hub_mem_witness (pg_mem_player_order true (hubV n) _ hub_p0_bad
    (List.mem_append_right _ (pg_mem_gt_ge true _ v u)))
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact pgKindOf_gt _ _ _ _
      · exact pgKindOf_ge _ _ _ _)

/-- The composition clause `¬gt(v, u) ∨ ¬ge(u, w) ∨ gt(v, w)` is a clause of the hub formula. -/
theorem hub_mem_gt_comp {n : Nat} (v u w : Fin (n + 2)) :
    [pgNeg (hGt n v u), pgNeg (hGe n u w), pgPos (hGt n v w)] ∈ hubF n :=
  hub_mem_witness (pg_mem_player_order true (hubV n) _ hub_p0_bad
    (List.mem_append_right _ (pg_mem_gt_comp true _ v u w)))
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact pgKindOf_gt _ _ _ _
      · exact pgKindOf_ge _ _ _ _
      · exact pgKindOf_gt _ _ _ _)

/-- Odd's choice clause at `v` is a clause of the hub formula. -/
theorem hub_mem_choice {n : Nat} (v : Fin (n + 2)) :
    (List.finRange (n + 2)).map (fun u => pgPos (hCh n v u)) ∈ hubF n :=
  hub_mem_witness (pg_mem_player_choice true (hubV n) v)
    (by
      intro l hl
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      exact pgKindOf_ch _ _ _)

/-- The start clause `reach(h)` is a clause of the hub formula. -/
theorem hub_mem_reach0 (n : Nat) : [pgPos (hReach n (hubV n))] ∈ hubF n :=
  hub_mem_witness (pg_mem_player_reach0 true (hubV n))
    (by intro l hl; rw [List.mem_singleton.mp hl]; exact pgKindOf_reach _ _)

/-- Odd may not choose the hub: `¬ch(o_i, h)` is a clause of the hub formula. -/
theorem hub_mem_noHub {n : Nat} (i : Fin (n + 1)) : [pgNeg (hCh n (oddV i) (hubV n))] ∈ hubF n := by
  have hm := hub_mem (hub_src_odd (pg_mem_player_legal true (hubV n) (oddV i) (hubV n)))
    (by
      simp only [clauseSatBy, pgNeg, pgPos, List.any_cons, List.any_nil,
        hub_witness_sat _ (pgKindOf_ch _ _ _), substLit_gameSubst_adj, hubGame_adj_hub]
      rfl)
  have he : [pgNeg (pgChVar (P := 1) true (oddV i) (hubV n)), pgPos (pgAdjVar (oddV i) (hubV n))].flatMap
      (substKeep (gameSubst (hubGame n))) = [pgNeg (hCh n (oddV i) (hubV n))] := by
    simp only [pgNeg, pgPos, List.flatMap_cons, List.flatMap_nil, substKeep, substLit_gameSubst_ch,
      substLit_gameSubst_adj, hubGame_adj_hub]
    rfl
  rw [he] at hm
  exact hm

/-- The hub propagates the region: `¬reach(h) ∨ reach(o_i)` is a clause of the hub formula. -/
theorem hub_mem_reachStep {n : Nat} (i : Fin (n + 1)) :
    [pgNeg (hReach n (hubV n)), pgPos (hReach n (oddV i))] ∈ hubF n := by
  have hm := hub_mem (hub_src_odd (pg_mem_player_reachStep true false (hubV n) (hubV n) (oddV i)))
    (by
      simp only [clauseSatBy, pgEdgeGuard, Bool.false_eq_true, ↓reduceIte, pgNeg, pgPos,
        List.cons_append, List.nil_append, List.any_cons, List.any_nil,
        hub_witness_sat _ (pgKindOf_reach _ _), substLit_gameSubst_own, substLit_gameSubst_adj,
        hubGame_owner_hub, hubGame_adj_odd]
      rfl)
  have he : ((pgNeg (pgReachVar (P := 1) true (hubV n)) :: pgEdgeGuard true false (hubV n) (oddV i)) ++
      [pgPos (pgReachVar true (oddV i))]).flatMap (substKeep (gameSubst (hubGame n))) =
      [pgNeg (hReach n (hubV n)), pgPos (hReach n (oddV i))] := by
    simp only [pgEdgeGuard, Bool.false_eq_true, ↓reduceIte, pgNeg, pgPos, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, substLit_gameSubst_reach,
      substKeep, substLit_gameSubst_own, substLit_gameSubst_adj, hubGame_owner_hub, hubGame_adj_odd]
  rw [he] at hm
  exact hm

/-- Strict decrease along Odd's chosen edges: `¬reach(o_i) ∨ ¬ch(o_i, o_j) ∨ gt(o_i, o_j)` is a
clause of the hub formula. -/
theorem hub_mem_edge {n : Nat} (i j : Fin (n + 1)) :
    [pgNeg (hReach n (oddV i)), pgNeg (hCh n (oddV i) (oddV j)), pgPos (hGt n (oddV i) (oddV j))] ∈
      hubF n := by
  have hsrc := hub_src_odd (pg_mem_player_order true (hubV n) _ hub_p0_bad
    (List.mem_append_left _ (pg_mem_edge_gt true true (pgP0 1) (oddV i) (oddV j))))
  have hm := hub_mem hsrc
    (by
      simp only [clauseSatBy, pgOrderGuard, pgEdgeGuard, ↓reduceIte, pgHighPr_p0, pgNeg, pgPos,
        List.cons_append, List.nil_append, List.append_assoc, List.any_cons, List.any_nil,
        hub_witness_sat _ (pgKindOf_reach _ _), hub_witness_sat _ (pgKindOf_ch _ _ _),
        hub_witness_sat _ (pgKindOf_gt _ _ _ _), substLit_gameSubst_own, substLit_gameSubst_pr,
        hubGame_owner_odd, hubGame_prio, pgP0_ne_one, pgP0_eq_self]
      rfl)
  have he : ((pgOrderGuard (P := 1) true true (pgP0 1) (oddV i) (oddV j) ++
      [pgNeg (pgPrVar (oddV i) (pgP0 1))]) ++ [pgPos (pgGtVar true (pgP0 1) (oddV i) (oddV j))]).flatMap
      (substKeep (gameSubst (hubGame n))) =
      [pgNeg (hReach n (oddV i)), pgNeg (hCh n (oddV i) (oddV j)), pgPos (hGt n (oddV i) (oddV j))] := by
    simp only [pgOrderGuard, pgEdgeGuard, ↓reduceIte, pgHighPr_p0, pgNeg, pgPos, List.cons_append,
      List.nil_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
      substLit_gameSubst_reach, substLit_gameSubst_ch,
      substLit_gameSubst_gt, substKeep, substLit_gameSubst_own,
      substLit_gameSubst_pr, hubGame_owner_odd, hubGame_prio, pgP0_ne_one, pgP0_eq_self]
  rw [he] at hm
  exact hm


/-- Renaming of the Least Number Principle variables into the hub formula:
`e_{j, i} ↦ gt(o_i, o_j)` ("`o_j` lies strictly below `o_i` in Odd's priority-`0` order"). -/
def hubRen (n : Nat) (x : Fin ((n + 1) * (n + 1))) : Fin (pgNumVars (n + 2) 1) :=
  hGt n (oddV (decodeGtVar (n + 1) x).2) (oddV (decodeGtVar (n + 1) x).1)

/-- The renaming on encoded LNP variables. -/
@[simp] theorem hubRen_lnpVar (n : Nat) (j i : Fin (n + 1)) :
    hubRen n (lnpVar (n + 1) j i) = hGt n (oddV i) (oddV j) := by
  simp only [hubRen, lnpVar, decodeGtVar_gtVar]

/-- Tree deriving the renamed irreflexivity clause (an axiom). -/
def hubIrrTree (n : Nat) (i : Fin (n + 1)) : TreeResTree (pgNumVars (n + 2) 1) :=
  .leaf [pgNeg (hGt n (oddV i) (oddV i))]

/-- Tree deriving the renamed transitivity clause from `gt ∘ ge ⊆ gt` and `gt ⊆ ge`. -/
def hubTransTree (n : Nat) (i j k : Fin (n + 1)) : TreeResTree (pgNumVars (n + 2) 1) :=
  .resolve (hGe n (oddV j) (oddV i))
    [pgNeg (hGt n (oddV j) (oddV i)), pgNeg (hGt n (oddV k) (oddV j)), pgPos (hGt n (oddV k) (oddV i))]
    (.leaf [pgNeg (hGt n (oddV j) (oddV i)), pgPos (hGe n (oddV j) (oddV i))])
    (.leaf [pgNeg (hGt n (oddV k) (oddV j)), pgNeg (hGe n (oddV j) (oddV i)), pgPos (hGt n (oddV k) (oddV i))])

/-- Renamed no-minimal-element clause `⋁_j gt(o_i, o_j)`. -/
def hubT (n : Nat) (i : Fin (n + 1)) : Clause (pgNumVars (n + 2) 1) :=
  (List.finRange (n + 1)).map (fun j => pgPos (hGt n (oddV i) (oddV j)))

/-- Remaining choice literals `ch(o_i, o_j)` for `j ≥ m`. -/
def hubChList (n : Nat) (i : Fin (n + 1)) (m : Nat) : Clause (pgNumVars (n + 2) 1) :=
  ((List.finRange (n + 1)).filter (fun j => decide (m ≤ j.val))).map (fun j => pgPos (hCh n (oddV i) (oddV j)))

/-- Intermediate clause `¬reach(o_i) ∨ ⋁_j gt(o_i, o_j) ∨ ⋁_{j ≥ m} ch(o_i, o_j)`. -/
def hubK (n : Nat) (i : Fin (n + 1)) (m : Nat) : Clause (pgNumVars (n + 2) 1) :=
  pgNeg (hReach n (oddV i)) :: (hubT n i ++ hubChList n i m)

/-- Odd's strict-decrease clause along the edge `o_i → o_j`. -/
def hubEdgeClause (n : Nat) (i j : Fin (n + 1)) : Clause (pgNumVars (n + 2) 1) :=
  [pgNeg (hReach n (oddV i)), pgNeg (hCh n (oddV i) (oddV j)), pgPos (hGt n (oddV i) (oddV j))]

/-- Chain of resolutions eliminating Odd's choice literals at `o_i` one by one. -/
def hubKTree (n : Nat) (i : Fin (n + 1)) : Nat → TreeResTree (pgNumVars (n + 2) 1)
  | 0 => .resolve (hCh n (oddV i) (hubV n)) (hubK n i 0)
      (.leaf ((List.finRange (n + 2)).map (fun u => pgPos (hCh n (oddV i) u))))
      (.leaf [pgNeg (hCh n (oddV i) (hubV n))])
  | m + 1 =>
      if h : m < n + 1 then
        .resolve (hCh n (oddV i) (oddV ⟨m, h⟩)) (hubK n i (m + 1)) (hubKTree n i m)
          (.leaf (hubEdgeClause n i ⟨m, h⟩))
      else hubKTree n i m

/-- Derivation of `reach(o_i)` from `reach(h)`. -/
def hubReachTree (n : Nat) (i : Fin (n + 1)) : TreeResTree (pgNumVars (n + 2) 1) :=
  .resolve (hReach n (hubV n)) [pgPos (hReach n (oddV i))] (.leaf [pgPos (hReach n (hubV n))])
    (.leaf [pgNeg (hReach n (hubV n)), pgPos (hReach n (oddV i))])

/-- Tree deriving the renamed no-minimal-element clause at `o_i`. -/
def hubNoMinTree (n : Nat) (i : Fin (n + 1)) : TreeResTree (pgNumVars (n + 2) 1) :=
  .resolve (hReach n (oddV i)) (hubT n i) (hubReachTree n i) (hubKTree n i (n + 1))

/-- The elimination chain is valid, has the intended root, and has size `3 + 2 m`. -/
theorem hubKTree_spec (n : Nat) (i : Fin (n + 1)) :
    ∀ m : Nat, m ≤ n + 1 → (hubKTree n i m).isValid (hubF n) = true ∧
      (hubKTree n i m).rootClause = hubK n i m ∧ (hubKTree n i m).size = 3 + 2 * m
  | 0, _ => by
      refine ⟨?_, rfl, rfl⟩
      refine treeRes_resolve_valid (treeRes_leaf_valid (hub_mem_choice _))
        (treeRes_leaf_valid (hub_mem_noHub i)) (List.mem_map.mpr ⟨hubV n, List.mem_finRange _, rfl⟩)
        List.mem_cons_self ?_ ?_
      · intro x hx
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        cases u using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j =>
            refine Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
            exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j,
              decide_eq_true (Nat.zero_le _)⟩, rfl⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact Or.inl rfl
  | m + 1, hm => by
      have hlt : m < n + 1 := by omega
      obtain ⟨ihv, ihr, ihs⟩ := hubKTree_spec n i m (by omega)
      simp only [hubKTree, hlt, ↓reduceDIte]
      refine ⟨?_, rfl, ?_⟩
      · refine treeRes_resolve_valid ihv (treeRes_leaf_valid (hub_mem_edge i ⟨m, hlt⟩)) ?_
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_
        · rw [ihr]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨⟨m, hlt⟩,
            List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (Nat.le_refl m)⟩, rfl⟩))
        · intro x hx
          rw [ihr] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr List.mem_cons_self
          rcases List.mem_append.mp hx with hx | hx
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            have hmj : m ≤ j.val := of_decide_eq_true (List.mem_filter.mp hj).2
            by_cases hjm : j.val = m
            · have hje : j = ⟨m, hlt⟩ := Fin.ext hjm
              rw [hje]
              exact Or.inl rfl
            · refine Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
              exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j,
                decide_eq_true (by omega)⟩, rfl⟩
        · intro x hx
          simp only [TreeResTree.rootClause, hubEdgeClause, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.mpr ⟨⟨m, hlt⟩, List.mem_finRange _, rfl⟩)))
      · show 1 + (hubKTree n i m).size + 1 = 3 + 2 * (m + 1)
        rw [ihs]; omega

/-- The no-minimal-element derivation is valid, derives `hubT n i`, and has size `2 n + 9`. -/
theorem hubNoMinTree_spec (n : Nat) (i : Fin (n + 1)) :
    (hubNoMinTree n i).isValid (hubF n) = true ∧ (hubNoMinTree n i).rootClause = hubT n i ∧
      (hubNoMinTree n i).size = 2 * n + 9 := by
  obtain ⟨hkv, hkr, hks⟩ := hubKTree_spec n i (n + 1) (Nat.le_refl _)
  have hrv : (hubReachTree n i).isValid (hubF n) = true :=
    treeRes_resolve_valid (treeRes_leaf_valid (hub_mem_reach0 n))
      (treeRes_leaf_valid (hub_mem_reachStep i)) List.mem_cons_self List.mem_cons_self
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact Or.inl rfl)
      (fun x hx => by
        simp only [TreeResTree.rootClause, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self)
  refine ⟨?_, rfl, ?_⟩
  · refine treeRes_resolve_valid hrv hkv List.mem_cons_self (by rw [hkr]; exact List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact Or.inl rfl) ?_
    intro x hx
    rw [hkr] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr hx
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := of_decide_eq_true (List.mem_filter.mp hj).2
      exact absurd j.isLt (by omega)
  · show 1 + (hubReachTree n i).size + (hubKTree n i (n + 1)).size = 2 * n + 9
    rw [hks]; show 1 + 3 + (3 + 2 * (n + 1)) = 2 * n + 9; omega

/-- All lemma derivations used for the hub family. -/
def hubTrees (n : Nat) : List (TreeResTree (pgNumVars (n + 2) 1)) :=
  (List.finRange (n + 1)).map (hubIrrTree n) ++
  ((List.finRange (n + 1)).flatMap fun i => (List.finRange (n + 1)).flatMap fun j =>
    (List.finRange (n + 1)).map fun k => hubTransTree n i j k) ++
  (List.finRange (n + 1)).map (hubNoMinTree n)

/-- Every lemma derivation is valid for the hub formula and has size at most `2 n + 9`. -/
theorem hubTrees_spec (n : Nat) :
    ∀ t ∈ hubTrees n, t.isValid (hubF n) = true ∧ t.size ≤ 2 * n + 9 := by
  intro t ht
  simp only [hubTrees, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    true_and] at ht
  rcases ht with (⟨i, rfl⟩ | ⟨i, j, k, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨treeRes_leaf_valid (hub_mem_irr _), by show 1 ≤ 2 * n + 9; omega⟩
  · refine ⟨treeRes_resolve_valid (treeRes_leaf_valid (hub_mem_gt_ge _ _))
      (treeRes_leaf_valid (hub_mem_gt_comp _ _ _)) (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_, by show 3 ≤ 2 * n + 9; omega⟩
    · intro x hx
      simp only [TreeResTree.rootClause, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · intro x hx
      simp only [TreeResTree.rootClause, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨hv, _, hs⟩ := hubNoMinTree_spec n i
    exact ⟨hv, Nat.le_of_eq hs⟩

/-- Every renamed clause of `lnpCNF (n + 1)` is derived (exactly) by some lemma tree. -/
theorem hubTrees_cover (n : Nat) :
    ∀ c ∈ lnpCNF (n + 1), ∃ t ∈ hubTrees n, subsumesB t.rootClause (renClause (hubRen n) c) = true := by
  intro c hc
  simp only [lnpCNF, lnpIrreflClauses, lnpTransClauses, lnpNoMinClauses, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and] at hc
  rcases hc with (⟨i, rfl⟩ | ⟨i, j, _, k, _, rfl⟩) | ⟨i, rfl⟩
  · refine ⟨hubIrrTree n i, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), subsumesB_of_subset ?_⟩
    intro x hx
    simp only [renClause, renLit, lnpIrreflClause, List.map_cons, List.map_nil, hubRen_lnpVar]
    exact hx
  · refine ⟨hubTransTree n i j k, List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩⟩)), subsumesB_of_subset ?_⟩
    intro x hx
    simp only [renClause, renLit, lnpTransClause, List.map_cons, List.map_nil, hubRen_lnpVar]
    exact hx
  · refine ⟨hubNoMinTree n i, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩),
      subsumesB_of_subset ?_⟩
    intro x hx
    rw [(hubNoMinTree_spec n i).2.1] at hx
    simp only [renClause, lnpNoMinClause, List.map_map]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨j, hj, by simp only [Function.comp, renLit, hubRen_lnpVar]; rfl⟩

/-- Sum of sizes bounded by count times maximal size. -/
theorem pg_sum_size_le {n : Nat} : ∀ (ts : List (TreeResTree n)) (B : Nat),
    (∀ t ∈ ts, t.size ≤ B) → (ts.map TreeResTree.size).sum ≤ ts.length * B
  | [], _, _ => by simp
  | t :: ts, B, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h t List.mem_cons_self
      have h2 := pg_sum_size_le ts B (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
      omega

/-- Number of lemma derivations. -/
theorem hubTrees_length_le (n : Nat) :
    (hubTrees n).length ≤ (n + 1) + (n + 1) * ((n + 1) * (n + 1)) + (n + 1) := by
  unfold hubTrees
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h : ((List.finRange (n + 1)).flatMap fun i => (List.finRange (n + 1)).flatMap fun j =>
      (List.finRange (n + 1)).map fun k => hubTransTree n i j k).length ≤
      (n + 1) * ((n + 1) * (n + 1)) := by
    refine pg_len_flatMap_fin (fun i => ?_)
    refine pg_len_flatMap_fin (fun j => ?_)
    simp
  omega

/-- **Polynomial DAG-resolution refutations of the hub family (`hubPG_dagRes_poly_ub`):** for every
`n`, the `2`-priority parity-game disjointness formula `pgDisjointCNF (hubGame n) (hubV n)` on
`n + 2` vertices has an explicit DAG-resolution refutation of size
`≤ ((n + 1) + (n + 1)^3 + (n + 1)) * (2 n + 9) + 3 (n + 1)^3 + 3 (n + 1) = O(n^4)`. -/
theorem hubPG_dagRes_poly_ub (n : Nat) :
    ∃ π : DAGResProof (pgDisjointCNF (hubGame n) (hubV n)),
      π.size ≤ ((n + 1) + (n + 1) * ((n + 1) * (n + 1)) + (n + 1)) * (2 * n + 9) +
        (3 * (n + 1) ^ 3 + 3 * (n + 1)) := by
  obtain ⟨δ, hδ⟩ := lnpCNF_poly_dagRes_refutation (n + 1) (by omega)
  obtain ⟨π, hπ⟩ := dagRes_compose_trees δ (hubRen n) (hubTrees n)
    (fun t ht => (hubTrees_spec n t ht).1) (hubTrees_cover n)
  refine ⟨π, ?_⟩
  rw [hπ]
  have h1 := pg_sum_size_le (hubTrees n) (2 * n + 9) (fun t ht => (hubTrees_spec n t ht).2)
  have h2 := Nat.mul_le_mul_right (2 * n + 9) (hubTrees_length_le n)
  omega


/-- Explicit DAG-resolution size bound of the hub family. -/
def hubDagBound (n : Nat) : Nat :=
  ((n + 1) + (n + 1) * ((n + 1) * (n + 1)) + (n + 1)) * (2 * n + 9) + (3 * (n + 1) ^ 3 + 3 * (n + 1))

/-- **Polynomial Frege refutations of the hub family (`hubPG_frege_poly_ub`):** transferring the
DAG refutations through `dagRes_to_frege` gives Frege refutations of symbol size
`≤ 132 * (hubDagBound n + cnfSize F + #vars + 2) ^ 3`, polynomial in the formula size. -/
theorem hubPG_frege_poly_ub (n : Nat) :
    ∃ π : PNP.BussFregePHP.FregeRefutation (pgDisjointCNF (hubGame n) (hubV n)),
      π.symbolSize ≤ 132 * (hubDagBound n + PNP.BussFregePHP.cnfSize (pgDisjointCNF (hubGame n) (hubV n)) +
        pgNumVars (n + 2) 1 + 2) ^ 3 := by
  obtain ⟨δ, hδ⟩ := hubPG_dagRes_poly_ub n
  obtain ⟨π, hπ⟩ := PNP.BussFregePHP.dagRes_to_frege δ
    (PNP.BussFregePHP.cnfSize (pgDisjointCNF (hubGame n) (hubV n)))
    (fun c hc => by have := PNP.BussFregePHP.length_lt_cnfSize hc; omega)
  exact ⟨π, Nat.le_trans hπ (PNP.BussFregePHP.dagRes_overhead_le _ _ _ _ hδ)⟩

/-! ## Section 3: `GI_1` Embeds into `2`-Priority Parity Games -/

/-- Witnesses refuting the claim that positional strategies `σ` (Even) and `τ` (Odd) are both
winning from `v₀`: an illegal move, or a reachable closed walk of the wrong parity. This is the
total search problem underlying the parity-game disjointness principle. -/
inductive PGWitness {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) (σ τ : Fin V → Fin V) : Type where
  | evenCycle (stem cyc : List (Fin V)) (w : Fin V)
      (hstem : IsWalk (evenSubgraphEdge G σ) stem v₀ w) (hne : cyc ≠ [])
      (hcyc : IsWalk (evenSubgraphEdge G σ) cyc w w) (hpar : maxPrioList G cyc % 2 = 1)
  | oddCycle (stem cyc : List (Fin V)) (w : Fin V)
      (hstem : IsWalk (oddSubgraphEdge G τ) stem v₀ w) (hne : cyc ≠ [])
      (hcyc : IsWalk (oddSubgraphEdge G τ) cyc w w) (hpar : maxPrioList G cyc % 2 = 0)
  | evenIllegal (v : Fin V) (hown : G.owner v = false) (hadj : G.adj v (σ v) = false)
  | oddIllegal (v : Fin V) (hown : G.owner v = true) (hadj : G.adj v (τ v) = false)

/-- The closed walk recorded by a witness (empty for illegal-move witnesses). -/
def PGWitness.cycle {V P : Nat} {G : ParityGame V P} {v₀ : Fin V} {σ τ : Fin V → Fin V} :
    PGWitness G v₀ σ τ → List (Fin V)
  | .evenCycle _ cyc _ _ _ _ _ => cyc
  | .oddCycle _ cyc _ _ _ _ _ => cyc
  | .evenIllegal _ _ _ => []
  | .oddIllegal _ _ _ => []

/-- **Totality of the parity-game witness problem (`pgWitness_total`):** for every game, start
vertex, and pair of positional strategies, a witness exists, since both strategies cannot be
winning (`evenWinsFrom_not_oddWinsFrom`). -/
theorem pgWitness_total {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) (σ τ : Fin V → Fin V) :
    Nonempty (PGWitness G v₀ σ τ) := by
  refine Classical.byContradiction fun h => ?_
  have hE : EvenWinsFrom G v₀ := by
    refine ⟨σ, fun v hv => ?_, fun stem cyc w h1 h2 h3 => ?_⟩
    · cases ha : G.adj v (σ v) with
      | true => rfl
      | false => exact absurd ⟨.evenIllegal v hv ha⟩ h
    · rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with h' | h'
      · exact h'
      · exact absurd ⟨.evenCycle stem cyc w h1 h2 h3 h'⟩ h
  have hO : OddWinsFrom G v₀ := by
    refine ⟨τ, fun v hv => ?_, fun stem cyc w h1 h2 h3 => ?_⟩
    · cases ha : G.adj v (τ v) with
      | true => rfl
      | false => exact absurd ⟨.oddIllegal v hv ha⟩ h
    · rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with h' | h'
      · exact absurd ⟨.oddCycle stem cyc w h1 h2 h3 h'⟩ h
      · exact h'
  exact evenWinsFrom_not_oddWinsFrom G v₀ ⟨hE, hO⟩

/-- Move vector carried by a Skelley–Thapen `GI_k` solution. -/
def giSolMoves {k : Nat} {I : GIKInstance k} : GIKSolution I → (Fin k → Nat)
  | .rootFail m _ _ => m
  | .stepFail _ m _ _ _ _ => m
  | .termFail m _ _ => m

section GI1

variable (I : GIKInstance 1)

/-- Every move vector of length `1` is constant. -/
theorem fin1_const (u : Fin 1 → Nat) : u = fun _ => u 0 :=
  funext fun r => by rw [Fin.fin_one_eq_zero r]

/-- Number of vertices `(a + 1) * (b + 1)` of the chain game of `I`. -/
def gi1V : Nat := (I.a + 1) * (I.b + 1)

/-- Root move `x₀` played by `rootWhite` at level `0`. -/
def gi1X0 : Nat := I.rootPlay (fun _ => 0) 0

/-- Step map `f_i(x)` played by the reduction `stepRed i` on move `x`. -/
def gi1F (i x : Nat) : Nat := I.botPlay i (fun _ => x) 0

/-- `x₀ ≤ b`. -/
theorem gi1X0_le : gi1X0 I ≤ I.b :=
  (I.plays_bounded 0 (m := fun _ => 0) (fun _ => Nat.zero_le _)).1 0

/-- `f_i(x) ≤ b` for `x ≤ b`. -/
theorem gi1F_le (i x : Nat) (hx : x ≤ I.b) : gi1F I i x ≤ I.b :=
  (I.plays_bounded i (m := fun _ => x) (fun _ => hx)).2.2.1 0

/-- Vertex `(i, x)` of the chain game. -/
def gi1Enc (i x : Nat) (hi : i ≤ I.a) (hx : x ≤ I.b) : Fin (gi1V I) :=
  ⟨i * (I.b + 1) + x, pg_mr_lt (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hx)⟩

/-- Level of a vertex. -/
def gi1Lvl (v : Fin (gi1V I)) : Nat := v.val / (I.b + 1)

/-- Move of a vertex. -/
def gi1Mv (v : Fin (gi1V I)) : Nat := v.val % (I.b + 1)

/-- Levels are at most `a`. -/
theorem gi1Lvl_le (v : Fin (gi1V I)) : gi1Lvl I v ≤ I.a := by
  have h : v.val < (I.a + 1) * (I.b + 1) := v.isLt
  have := (Nat.div_lt_iff_lt_mul (Nat.succ_pos I.b)).mpr h
  exact Nat.le_of_lt_succ this

/-- Moves are at most `b`. -/
theorem gi1Mv_le (v : Fin (gi1V I)) : gi1Mv I v ≤ I.b :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos I.b))

/-- Level of an encoded vertex. -/
@[simp] theorem gi1Lvl_enc (i x : Nat) (hi : i ≤ I.a) (hx : x ≤ I.b) :
    gi1Lvl I (gi1Enc I i x hi hx) = i :=
  pg_mr_div (Nat.lt_succ_of_le hx)

/-- Move of an encoded vertex. -/
@[simp] theorem gi1Mv_enc (i x : Nat) (hi : i ≤ I.a) (hx : x ≤ I.b) :
    gi1Mv I (gi1Enc I i x hi hx) = x :=
  pg_mr_mod (Nat.lt_succ_of_le hx)

/-- Truth value `W(i, x)` of the game-induction payoff at a vertex. -/
def gi1W (v : Fin (gi1V I)) : Bool := I.payoff (gi1Lvl I v) (fun _ => gi1Mv I v)

/-- Successor in the chain game: `(i, x) ↦ (i + 1, f_i(x))` below level `a`, and back to the root
`(0, x₀)` from level `a`. -/
def gi1Succ (v : Fin (gi1V I)) : Fin (gi1V I) :=
  if h : gi1Lvl I v < I.a then
    gi1Enc I (gi1Lvl I v + 1) (gi1F I (gi1Lvl I v) (gi1Mv I v)) h (gi1F_le I _ _ (gi1Mv_le I v))
  else gi1Enc I 0 (gi1X0 I) (Nat.zero_le _) (gi1X0_le I)

/-- Root vertex `(0, x₀)`. -/
def gi1Root : Fin (gi1V I) := gi1Enc I 0 (gi1X0 I) (Nat.zero_le _) (gi1X0_le I)

/-- **Chain game of a `GI_1` instance:** one-player (all vertices Even) deterministic game on
`(a + 1) * (b + 1)` vertices with priorities in `{0, 1}`: priority `0` where the payoff `W` holds
and `1` where it fails. -/
def gi1Game : ParityGame (gi1V I) 1 where
  owner _ := false
  prio v := if gi1W I v then pgP0 1 else ⟨1, by decide⟩
  adj v u := decide (u = gi1Succ I v)
  has_succ v := ⟨gi1Succ I v, decide_eq_true rfl⟩

/-- In the chain game both strategy subgraphs are the successor graph. -/
theorem gi1_even_edge (v u : Fin (gi1V I)) :
    evenSubgraphEdge (gi1Game I) (gi1Succ I) v u = decide (u = gi1Succ I v) := by
  simp [evenSubgraphEdge, gi1Game]

/-- In the chain game both strategy subgraphs are the successor graph. -/
theorem gi1_odd_edge (v u : Fin (gi1V I)) :
    oddSubgraphEdge (gi1Game I) (gi1Succ I) v u = decide (u = gi1Succ I v) := by
  simp [oddSubgraphEdge, gi1Game]

/-- Level and move of a successor. -/
theorem gi1Succ_spec (v : Fin (gi1V I)) :
    (gi1Lvl I v < I.a → gi1Lvl I (gi1Succ I v) = gi1Lvl I v + 1 ∧
      gi1Mv I (gi1Succ I v) = gi1F I (gi1Lvl I v) (gi1Mv I v)) ∧
    (¬ gi1Lvl I v < I.a → gi1Lvl I (gi1Succ I v) = 0 ∧ gi1Mv I (gi1Succ I v) = gi1X0 I) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [gi1Succ, h, ↓reduceDIte, gi1Lvl_enc, gi1Mv_enc, and_self]
  · simp only [gi1Succ, h, ↓reduceDIte, gi1Lvl_enc, gi1Mv_enc, and_self]

/-- Walks staying below level `a` increase the level by their length. -/
theorem gi1_walk_lvl :
    ∀ {l : List (Fin (gi1V I))} {u v : Fin (gi1V I)},
      IsWalk (fun x y => decide (y = gi1Succ I x)) l u v → gi1Lvl I u < I.a →
      (∀ x ∈ l, gi1Lvl I x < I.a) → gi1Lvl I v = gi1Lvl I u + l.length
  | [], u, v, h, _, _ => by rw [show u = v from h]; rfl
  | y :: l, u, v, ⟨he, hw⟩, hu, hall => by
      have hy : y = gi1Succ I u := of_decide_eq_true he
      have hly : gi1Lvl I y = gi1Lvl I u + 1 := by rw [hy]; exact ((gi1Succ_spec I u).1 hu).1
      have h := gi1_walk_lvl hw (hall y List.mem_cons_self)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [h, hly, List.length_cons]; omega


/-- `topPlay` on a constant `1`-move vector. -/
theorem gi1_topPlay (i x : Nat) : I.topPlay i (fun _ => x) = fun _ => x := by
  funext r
  rw [Fin.fin_one_eq_zero r]
  simp [GIKInstance.topPlay]

/-- `botPlay` on a constant `1`-move vector plays `f_i(x)`. -/
theorem gi1_botPlay (i x : Nat) : I.botPlay i (fun _ => x) = fun _ => gi1F I i x :=
  fin1_const _

/-- `rootPlay` always plays `x₀`. -/
theorem gi1_rootPlay (m : Fin 1 → Nat) : I.rootPlay m = fun _ => gi1X0 I := by
  funext r
  rw [Fin.fin_one_eq_zero r]
  have hpm : ∀ u : Fin 1 → Nat, PNP.GameInductionAndKTurnSearchCore.prefixMask 0 u = fun _ => 0 :=
    fun u => funext fun j => by simp [PNP.GameInductionAndKTurnSearchCore.prefixMask]
  unfold gi1X0 GIKInstance.rootPlay
  rw [playStrategies_at, playStrategies_at]
  simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte, hpm]

/-- `termPlay` on a constant `1`-move vector replays it. -/
theorem gi1_termPlay (x : Nat) : I.termPlay (fun _ => x) = fun _ => x := by
  funext r
  rw [Fin.fin_one_eq_zero r]
  unfold GIKInstance.termPlay
  rw [playStrategies_at]
  simp

/-- Priority `0` exactly where the payoff holds. -/
theorem gi1_prio_zero_iff (v : Fin (gi1V I)) : ((gi1Game I).prio v).val = 0 ↔ gi1W I v = true := by
  simp only [gi1Game]
  cases gi1W I v <;> simp [pgP0]

end GI1

/-- Every vertex of a nonempty closed walk has a predecessor on the walk. -/
theorem pg_cycle_pred {V : Nat} {E : Fin V → Fin V → Bool} {cyc : List (Fin V)} {w x : Fin V}
    (hne : cyc ≠ []) (hcyc : IsWalk E cyc w w) (hx : x ∈ cyc) : ∃ p ∈ cyc, E p x = true := by
  obtain ⟨l1, l3, hsplit⟩ := List.append_of_mem hx
  have hw : w ∈ cyc := pg_walk_end_mem hne hcyc
  have hcyc' := hcyc
  rw [hsplit] at hcyc'
  obtain ⟨b, hw1, hbx, _⟩ := pg_walk_split hcyc'
  refine ⟨b, ?_, hbx⟩
  cases l1 with
  | nil =>
      have hwb : w = b := hw1
      rw [← hwb]; exact hw
  | cons c l1' =>
      have hb := pg_walk_end_mem (List.cons_ne_nil _ _) hw1
      rw [hsplit]; exact List.mem_append_left _ hb

/-- Least-number principle for natural numbers (classical). -/
theorem pg_exists_min (P : Nat → Prop) : ∀ n : Nat, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro hn
      by_cases h : ∃ k < n, P k
      · obtain ⟨k, hk, hPk⟩ := h; exact ih k hk hPk
      · exact ⟨n, hn, fun k hk hPk => h ⟨k, hk, hPk⟩⟩

/-- **`GI_1` reduces to the parity-game witness problem (`gi1_reduces_to_pg`):** for every
`1`-turn game-induction instance `I` (equivalently, a `PLS` instance), every witness refuting the
claim that the successor strategy wins the chain game `gi1Game I` from the root, for either player,
yields a Skelley–Thapen solution of `I` whose move is read off a vertex of the witness's closed
walk. The chain game has priorities in `{0, 1}`, so `GI_1` embeds into `2`-priority parity games:
- a walk of even maximal priority passes through level `a` with the payoff true (`termFail`);
- a walk of odd maximal priority has a payoff-false vertex of minimal level, whose predecessor
  on the walk yields `stepFail` (or `rootFail` at level `0`). -/
theorem gi1_reduces_to_pg (I : GIKInstance 1)
    (W : PGWitness (gi1Game I) (gi1Root I) (gi1Succ I) (gi1Succ I)) :
    ∃ v ∈ W.cycle, ∃ s : GIKSolution I, giSolMoves s = fun _ => gi1Mv I v := by
  have hE : evenSubgraphEdge (gi1Game I) (gi1Succ I) = fun v u => decide (u = gi1Succ I v) :=
    funext fun v => funext fun u => gi1_even_edge I v u
  have hO : oddSubgraphEdge (gi1Game I) (gi1Succ I) = fun v u => decide (u = gi1Succ I v) :=
    funext fun v => funext fun u => gi1_odd_edge I v u
  have hle1 : ∀ l : List (Fin (gi1V I)), maxPrioList (gi1Game I) l ≤ 1 :=
    fun l => pg_maxPrioList_le (gi1Game I) l
  cases W with
  | evenIllegal v hown hadj => simp [gi1Game] at hadj
  | oddIllegal v hown hadj => simp [gi1Game] at hown
  | oddCycle stem cyc w hstem hne hcyc hpar =>
      rw [hO] at hcyc
      have hmax0 : maxPrioList (gi1Game I) cyc = 0 := by have := hle1 cyc; omega
      have hall : ∀ x ∈ cyc, gi1W I x = true := fun x hx =>
        (gi1_prio_zero_iff I x).mp (Nat.le_zero.mp (hmax0 ▸ pg_le_maxPrioList _ hx))
      have htop : ∃ x ∈ cyc, gi1Lvl I x = I.a := by
        refine Classical.byContradiction fun hno => ?_
        have hlt : ∀ x ∈ cyc, gi1Lvl I x < I.a := fun x hx =>
          Nat.lt_of_le_of_ne (gi1Lvl_le I x) (fun h => hno ⟨x, hx, h⟩)
        have hw := pg_walk_end_mem hne hcyc
        have h := gi1_walk_lvl I hcyc (hlt w hw) hlt
        have hpos : 0 < cyc.length := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨x, hx, hxa⟩ := htop
      refine ⟨x, hx, .termFail (fun _ => gi1Mv I x) (fun _ => gi1Mv_le I x) ?_, rfl⟩
      rw [gi1_termPlay, ← hxa]
      exact hall x hx
  | evenCycle stem cyc w hstem hne hcyc hpar =>
      rw [hE] at hcyc
      have hmax1 : maxPrioList (gi1Game I) cyc = 1 := by have := hle1 cyc; omega
      obtain ⟨x, hx, hxp⟩ := pg_maxPrioList_attained (gi1Game I) hne
      have hxF : gi1W I x = false := by
        cases h : gi1W I x with
        | false => rfl
        | true => have := (gi1_prio_zero_iff I x).mpr h; omega
      obtain ⟨i, ⟨y, hy, hyF, hyi⟩, hmin⟩ :=
        pg_exists_min (fun i => ∃ y ∈ cyc, gi1W I y = false ∧ gi1Lvl I y = i) _ ⟨x, hx, hxF, rfl⟩
      obtain ⟨p, hp, hpy⟩ := pg_cycle_pred hne hcyc hy
      have hys : y = gi1Succ I p := of_decide_eq_true hpy
      by_cases hpa : gi1Lvl I p < I.a
      · obtain ⟨hl, hm⟩ := (gi1Succ_spec I p).1 hpa
        have hpT : gi1W I p = true := by
          cases h : gi1W I p with
          | true => rfl
          | false =>
              refine absurd ⟨p, hp, h, rfl⟩ (hmin (gi1Lvl I p) ?_)
              rw [← hyi, hys, hl]; omega
        refine ⟨p, hp, .stepFail (gi1Lvl I p) (fun _ => gi1Mv I p) hpa (fun _ => gi1Mv_le I p) ?_ ?_, rfl⟩
        · rw [gi1_topPlay]; exact hpT
        · rw [gi1_botPlay]
          have h := hyF
          rw [hys] at h
          unfold gi1W at h
          rw [hl, hm] at h
          exact h
      · obtain ⟨hl, hm⟩ := (gi1Succ_spec I p).2 hpa
        refine ⟨y, hy, .rootFail (fun _ => gi1Mv I y) (fun _ => gi1Mv_le I y) ?_, rfl⟩
        rw [gi1_rootPlay]
        have h := hyF
        rw [hys] at h
        unfold gi1W at h
        rw [hl, hm] at h
        exact h

end PNP.BPTParityGameUpperBounds
