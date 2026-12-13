/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GTT18VarSpaceAndDPSDGameCore
import PNP.ResolutionDepthAndSearchTreeCore
import PNP.GraphBranchWidthAndTreeWidthCore

/-!
# Edge Cops-Robber Games, Tseitin Resolution Dualities, and Line-Graph Reductions (`GTT18/20 §4–5`)

This module formalizes the graph-searching characterizations of Resolution width, variable space,
and depth on Tseitin formulas from Galesi–Talebanfard–Torán (*SAT 2018* / *ACM ToCT 2020*,
Sections 4–5), strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **Connected Components, Residual Parity, & Initial-Width Lower Bound (`Section 1`):**
   - `WalkAvoids`, computable component set `compOf G C r`, algebraic boundary-cut parity
     `resParity` with disjoint-union additivity (`resParity_disjoint_union`), and
     `walkAvoids_flip` preserving assignments outside the Robber walk.
   - Proves that every `DAGResProof (tseitinCNF G charge)` on a connected odd-charged graph
     must download an axiom clause from every vertex, forcing `Δ(G) ≤ π.width`
     (`tseitin_dagRes_maxDeg_le_width`).

2. **Edge Cops-Robber Games on `TseitinGraph` (`Section 2`):**
   - Formalizes visible edge cops (`CopsWinEdgeGame`, `ec`), monotone visible edge cops
     (`CopsWinMonEdgeGame`, `ec_mon`), invisible edge cops (`CopsWinInvisEdgeGame`, `iec`),
     clean monotone invisible edge cops (`CopsWinCleanMonInvisEdgeGame`), and lazy edge cops
     (`CopsWinLazyEdgeGame`, `lec`).

3. **Tseitin Game Dualities (`Section 3`, `Theorems 7, 9, 10`, `Corollary 8`, Repaired `Cor 11`):**
   - `tseitin_pebbleGame_implies_copsWinEdgeGame` (`ec ≤ sd`) and
     `copsWinMonEdgeGame_implies_pebbleGame` (`sd ≤ ec_mon`), yielding width upper/lower bounds
     for `Corollary 8`.
   - `nisdSpoilerWins_implies_copsWinInvisEdgeGame` (`iec ≤ Vs`).
   - Exact constructive equivalence `lazyEdgeGame_iff_searchDTHeight` (`Theorem 10`:
     `lec(G) = D(T(G, ϕ) ⊢)`).
   - Out-of-component lazy pruning (`[GTT18-E4]`) and repaired `Corollary 11` (`[GTT18-E3]`),
     compiling any lazy strategy into an `OrderedResProof` of depth `≤ k` (`width` -> `depth`).

4. **Line-Graph Reductions & Repaired `KP` Node-Searching (`Section 4`, `Theorems 13–14, 17–18`):**
   - Defines `lineHypergraph G` (`L(G)`), vertex Cops-Robber games (`vc`, `vc_mon`, `ivc`, `ivc_mon`),
     and proves `ec(G) = vc(L(G))`, `ec_mon(G) = vc_mon(L(G))`, and `iec(G) = ivc(L(G))`.
   - Formalizes repaired vertex+edge Kirousis–Papadimitriou node-searching `KPNodeSearch`
     (`[GTT18-E1]`), proves `iec(G) = kp(L(G))` across all connected graphs with `2 ≤ G.numV`, and
     gives explicit counterexamples showing edge-only `KP` fails on `K_2` (`0 ≠ 1`) and
     degree-1 leaves of `P_3`.

## References

- Nicola Galesi, Navid Talebanfard, and Jacobo Torán (2018/2020), *Cops-Robber games and the
  resolution of Tseitin formulas*, *SAT 2018* `doi:10.1007/978-3-319-94144-8_19` /
  *ACM Trans. Comput. Theory* 12(2), Art. 9 `doi:10.1145/3378667` / *ECCC TR18-170*.
- Lefteris M. Kirousis and Christos H. Papadimitriou (1986), *Searching and pebbling*,
  *Theoret. Comput. Sci.* 47(2), 205–218.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GTT18EdgeCopsRobberTseitinCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.SubResolutionHierarchyCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.GTT18VarSpaceAndDPSDGameCore

/-! ## Section 1: WalkAvoids, Residual Parity, & Tseitin Initial-Width Lower Bound -/

/-- Incident relation between edge `e` and vertex `v` in a `TseitinGraph`. -/
def EdgeInc (G : TseitinGraph) (e : Fin G.numE) (v : Fin G.numV) : Prop :=
  (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v

/-- Decidability of `EdgeInc`. -/
instance decidableEdgeInc (G : TseitinGraph) (e : Fin G.numE) (v : Fin G.numV) :
    Decidable (EdgeInc G e v) :=
  instDecidableOr

/-- Membership in `incEdges G v` characterizes `EdgeInc G e v`. -/
theorem mem_incEdges_iff {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdges G v ↔ EdgeInc G e v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.or_eq_true, EdgeInc]

/-- Duplicate-free finset of edges incident to vertex `v` in `G`. -/
def incEdgesFinset (G : TseitinGraph) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)

/-- Membership in `incEdgesFinset G v` characterizes `EdgeInc G e v`. -/
@[simp] theorem mem_incEdgesFinset_iff {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdgesFinset G v ↔ EdgeInc G e v := by
  simp only [incEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    Bool.or_eq_true, EdgeInc]

/-- Exact equivalence between list containment in `incEdges G v` and `incEdgesFinset G v`. -/
theorem incEdges_subset_iff {G : TseitinGraph} (v : Fin G.numV) (C : Finset (Fin G.numE)) :
    (∀ e ∈ incEdges G v, e ∈ C) ↔ incEdgesFinset G v ⊆ C := by
  constructor
  · intro h e he
    exact h e (mem_incEdges_iff.mpr (mem_incEdgesFinset_iff.mp he))
  · intro h e he
    exact h (mem_incEdgesFinset_iff.mpr (mem_incEdges_iff.mp he))

/-- Undirected walk in `G` avoiding all cop-occupied edges in `C : Finset (Fin G.numE)`. -/
inductive WalkAvoids (G : TseitinGraph) (C : Finset (Fin G.numE)) :
    Fin G.numV → Fin G.numV → Prop where
  | nil (u : Fin G.numV) : WalkAvoids G C u u
  | step {u m v : Fin G.numV} (e : Fin G.numE) :
      e ∉ C →
      (G.endpoints e = (u, m) ∨ G.endpoints e = (m, u)) →
      WalkAvoids G C m v →
      WalkAvoids G C u v

/-- Transitivity of `WalkAvoids`. -/
theorem walkAvoids_trans {G : TseitinGraph} {C : Finset (Fin G.numE)} {u m v : Fin G.numV}
    (h₁ : WalkAvoids G C u m) (h₂ : WalkAvoids G C m v) : WalkAvoids G C u v := by
  induction h₁ with
  | nil _ => exact h₂
  | step e he hpair _ ih => exact .step e he hpair (ih h₂)

/-- Symmetry of `WalkAvoids`. -/
theorem walkAvoids_symm {G : TseitinGraph} {C : Finset (Fin G.numE)} {u v : Fin G.numV}
    (h : WalkAvoids G C u v) : WalkAvoids G C v u := by
  induction h with
  | nil x => exact .nil x
  | step e he hpair _ ih =>
      have hswap : G.endpoints e = (_, _) ∨ G.endpoints e = (_, _) := hpair.elim Or.inr Or.inl
      exact walkAvoids_trans ih (.step e he hswap (.nil _))

/-- Monotonicity of `WalkAvoids` when relaxing the cop set (`C₁ ⊆ C₂`). -/
theorem walkAvoids_mono {G : TseitinGraph} {C₁ C₂ : Finset (Fin G.numE)} (hsub : C₁ ⊆ C₂)
    {u v : Fin G.numV} (h : WalkAvoids G C₂ u v) : WalkAvoids G C₁ u v := by
  induction h with
  | nil x => exact .nil x
  | step e he hpair _ ih => exact .step e (fun h1 => he (hsub h1)) hpair ih

/-- Every plain `Walk G u v` is a `WalkAvoids G ∅ u v`. -/
theorem walk_to_walkAvoids_empty {G : TseitinGraph} {u v : Fin G.numV} (h : Walk G u v) :
    WalkAvoids G ∅ u v := by
  induction h with
  | nil x => exact .nil x
  | step e he _ ih => exact .step e (Finset.notMem_empty e) he ih

/-- Every `WalkAvoids G C u v` embeds into a plain `Walk G u v`. -/
theorem walkAvoids_to_walk {G : TseitinGraph} {C : Finset (Fin G.numE)} {u v : Fin G.numV}
    (h : WalkAvoids G C u v) : Walk G u v := by
  induction h with
  | nil x => exact .nil x
  | step e _ he _ ih => exact .step e he ih

/-- Single-step BFS expansion along cop-free edges avoiding `C`. -/
def expandAvoidsBool (G : TseitinGraph) (C : Finset (Fin G.numE))
    (reached : Fin G.numV → Bool) (v : Fin G.numV) : Bool :=
  reached v || (List.finRange G.numE).any fun e =>
    decide (e ∉ C) &&
      ((reached (G.endpoints e).1 && decide ((G.endpoints e).2 = v)) ||
       (reached (G.endpoints e).2 && decide ((G.endpoints e).1 = v)))

/-- Iterate `expandAvoidsBool` `steps` times starting from `{r}`. -/
def reachAvoidsIter (G : TseitinGraph) (C : Finset (Fin G.numE)) (r : Fin G.numV) :
    Nat → Fin G.numV → Bool
  | 0 => fun v => decide (v = r)
  | n + 1 => expandAvoidsBool G C (reachAvoidsIter G C r n)

/-- Computable Boolean reachability test in `G \ C` from `r` to `v`. -/
def walkAvoidsBool (G : TseitinGraph) (C : Finset (Fin G.numE)) (r v : Fin G.numV) : Bool :=
  reachAvoidsIter G C r G.numV v

private theorem reachAvoidsIter_mono {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} : ∀ {n m : Nat}, n ≤ m → ∀ v : Fin G.numV,
      reachAvoidsIter G C r n v = true → reachAvoidsIter G C r m v = true := by
  intro n m hle v hv
  let rec hdiff : ∀ d w, reachAvoidsIter G C r n w = true → reachAvoidsIter G C r (n + d) w = true
    | 0, _, hw => hw
    | d + 1, w, hw => by
        dsimp only [reachAvoidsIter, expandAvoidsBool]
        rw [show n.add d = n + d from rfl, hdiff d w hw, Bool.true_or]
  exact (Nat.add_sub_of_le hle) ▸ hdiff (m - n) v hv

private theorem reachAvoidsIter_sound {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} : ∀ (n : Nat) (v : Fin G.numV),
      reachAvoidsIter G C r n v = true → WalkAvoids G C r v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      dsimp only [reachAvoidsIter] at hv
      rw [decide_eq_true_eq] at hv
      rw [hv]
      exact .nil r
  | succ n ih =>
      intro v hv
      dsimp only [reachAvoidsIter, expandAvoidsBool] at hv
      rw [Bool.or_eq_true] at hv
      rcases hv with hprev | hadj
      · exact ih v hprev
      · rw [List.any_eq_true] at hadj
        obtain ⟨e, _, he⟩ := hadj
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
        rcases he with ⟨heC, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
        · have hwalk := ih (G.endpoints e).1 h1
          have hpair : G.endpoints e = ((G.endpoints e).1, v) := Prod.ext rfl h2
          exact walkAvoids_trans hwalk (.step e heC (Or.inl hpair) (.nil v))
        · have hwalk := ih (G.endpoints e).2 h2
          have hpair : G.endpoints e = (v, (G.endpoints e).2) := Prod.ext h1 rfl
          exact walkAvoids_trans hwalk (.step e heC (Or.inr hpair) (.nil v))

private theorem expandAvoidsBool_step_edge {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {f : Fin G.numV → Bool} {u v : Fin G.numV} {e : Fin G.numE}
    (heC : e ∉ C) (hpair : G.endpoints e = (u, v) ∨ G.endpoints e = (v, u))
    (hu : f u = true) : expandAvoidsBool G C f v = true := by
  dsimp only [expandAvoidsBool]
  rw [Bool.or_eq_true]
  right
  refine List.any_eq_true.mpr ⟨e, List.mem_finRange e, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨heC, ?_⟩
  rcases hpair with h | h
  · rw [h]; simp [hu]
  · rw [h]; simp [hu]

private theorem reachAvoidsIter_fixpoint {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} :
    ∃ k ≤ G.numV, ∀ v : Fin G.numV,
      reachAvoidsIter G C r (k + 1) v = reachAvoidsIter G C r k v := by
  let S (k : Nat) : Finset (Fin G.numV) :=
    Finset.univ.filter (fun v => reachAvoidsIter G C r k v = true)
  by_contra hnone
  have hlt : ∀ m ≤ G.numV, (S m).card + 1 ≤ (S (m + 1)).card := by
    intro m hm
    have hex : ∃ v, reachAvoidsIter G C r (m + 1) v = true ∧
        reachAvoidsIter G C r m v = false := by
      cases hf : (List.finRange G.numV).find? fun v =>
          reachAvoidsIter G C r (m + 1) v != reachAvoidsIter G C r m v with
      | some v =>
          have hp := List.find?_some hf; simp only [bne_iff_ne, ne_eq] at hp
          cases h0 : reachAvoidsIter G C r m v with
          | true => exact False.elim (hp ((reachAvoidsIter_mono (Nat.le_succ m) v h0).trans h0.symm))
          | false => cases h1 : reachAvoidsIter G C r (m + 1) v with
            | false => exact False.elim (hp (h1.trans h0.symm))
            | true => exact ⟨v, h1, h0⟩
      | none =>
          exfalso; apply hnone; refine ⟨m, hm, fun v => ?_⟩
          simpa using List.find?_eq_none.mp hf v (List.mem_finRange v)
    obtain ⟨v₀, hv1, hv0⟩ := hex
    have hss : S m ⊂ S (m + 1) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact reachAvoidsIter_mono (Nat.le_succ m) w hw
      · have hm1 : v₀ ∈ S (m + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
        rw [← heq, Finset.mem_filter] at hm1; rw [hv0] at hm1; exact Bool.false_ne_true hm1.2
    exact Finset.card_lt_card hss
  have h1c : 1 ≤ (S 0).card := Finset.card_pos.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true rfl⟩⟩
  have hcard : ∀ m ≤ G.numV, m + 1 ≤ (S m).card := by
    intro m hm; induction m with
    | zero => exact h1c
    | succ m ih =>
        have h1 := hlt m (Nat.le_of_succ_le hm)
        have h2 := ih (Nat.le_of_succ_le hm)
        omega
  have hbig := hcard G.numV (Nat.le_refl _)
  have hle : (S G.numV).card ≤ G.numV := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (S G.numV)
  omega

/-- Exact reflection of `walkAvoidsBool`: reachable in `G.numV` BFS steps iff `Nonempty (WalkAvoids)`. -/
theorem walkAvoidsBool_eq_true_iff {G : TseitinGraph} (C : Finset (Fin G.numE))
    (r v : Fin G.numV) :
    walkAvoidsBool G C r v = true ↔ Nonempty (WalkAvoids G C r v) := by
  constructor
  · intro hb
    exact ⟨reachAvoidsIter_sound G.numV v hb⟩
  · rintro ⟨hw⟩
    obtain ⟨k, hkle, hfix⟩ := reachAvoidsIter_fixpoint (G := G) (C := C) (r := r)
    have hstab : ∀ w, reachAvoidsIter G C r (k + 1) w = reachAvoidsIter G C r k w := hfix
    have hwalk : ∀ {a b : Fin G.numV}, reachAvoidsIter G C r k a = true →
        WalkAvoids G C a b → reachAvoidsIter G C r k b = true := by
      intro a b ha hab
      induction hab with
      | nil _ => exact ha
      | step e he hpair _ ih =>
          apply ih
          rw [← hstab]
          exact expandAvoidsBool_step_edge he hpair ha
    have hrk : reachAvoidsIter G C r k r = true :=
      reachAvoidsIter_mono (Nat.zero_le k) r (decide_eq_true rfl)
    have hvk : reachAvoidsIter G C r k v = true := hwalk hrk hw
    exact reachAvoidsIter_mono hkle v hvk

/-- Connected component `compOf G C r` of vertex `r` in `G \ C`. -/
def compOf (G : TseitinGraph) (C : Finset (Fin G.numE)) (r : Fin G.numV) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => walkAvoidsBool G C r v

/-- Exact membership characterization of `compOf G C r`. -/
@[simp] theorem mem_compOf_iff {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r v : Fin G.numV} :
    v ∈ compOf G C r ↔ Nonempty (WalkAvoids G C r v) := by
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, walkAvoidsBool_eq_true_iff]

/-- Every vertex lies in its own component `compOf G C r`. -/
theorem self_mem_compOf (G : TseitinGraph) (C : Finset (Fin G.numE)) (r : Fin G.numV) :
    r ∈ compOf G C r :=
  mem_compOf_iff.mpr ⟨.nil r⟩

/-- Equal components for mutually reachable vertices in `G \ C`. -/
theorem compOf_eq_of_mem {G : TseitinGraph} {C : Finset (Fin G.numE)} {r u : Fin G.numV}
    (hu : u ∈ compOf G C r) : compOf G C u = compOf G C r := by
  ext w
  simp only [mem_compOf_iff] at hu ⊢
  obtain ⟨hru⟩ := hu
  exact ⟨fun ⟨huw⟩ => ⟨walkAvoids_trans hru huw⟩,
         fun ⟨hrw⟩ => ⟨walkAvoids_trans (walkAvoids_symm hru) hrw⟩⟩

/-- Monotonicity of `compOf` under cop-set restriction (`C₁ ⊆ C₂`). -/
theorem compOf_subset_of_subset {G : TseitinGraph} {C₁ C₂ : Finset (Fin G.numE)}
    (hsub : C₁ ⊆ C₂) (r : Fin G.numV) : compOf G C₂ r ⊆ compOf G C₁ r := by
  intro v hv
  exact mem_compOf_iff.mpr ⟨walkAvoids_mono hsub (mem_compOf_iff.mp hv).some⟩

/-- Every component `compOf G C r` is closed under cop-free edges `e ∉ C`. -/
theorem compOf_closed_edge {G : TseitinGraph} {C : Finset (Fin G.numE)} {r u v : Fin G.numV}
    {e : Fin G.numE} (hu : u ∈ compOf G C r) (heC : e ∉ C)
    (hpair : G.endpoints e = (u, v) ∨ G.endpoints e = (v, u)) :
    v ∈ compOf G C r := by
  obtain ⟨hw⟩ := mem_compOf_iff.mp hu
  exact mem_compOf_iff.mpr ⟨walkAvoids_trans hw (.step e heC hpair (.nil v))⟩

/-- An edge crossing the boundary of `compOf G C r` must be cop-occupied (`∈ C`). -/
theorem crossing_edge_mem_of_compOf {G : TseitinGraph} {C : Finset (Fin G.numE)} {r : Fin G.numV}
    {e : Fin G.numE}
    (hcross : ((G.endpoints e).1 ∈ compOf G C r) ≠ ((G.endpoints e).2 ∈ compOf G C r)) :
    e ∈ C := by
  by_cases heC : e ∈ C
  · exact heC
  · exfalso
    by_cases h1 : (G.endpoints e).1 ∈ compOf G C r
    · have h2 : (G.endpoints e).2 ∈ compOf G C r :=
        compOf_closed_edge h1 heC (Or.inl Prod.mk.eta.symm)
      exact hcross (propext ⟨fun _ => h2, fun _ => h1⟩)
    · have h2 : (G.endpoints e).2 ∈ compOf G C r := by
        by_contra h2n
        exact hcross (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2n h)⟩)
      have h1' : (G.endpoints e).1 ∈ compOf G C r :=
        compOf_closed_edge h2 heC (Or.inr Prod.mk.eta.symm)
      exact h1 h1'

/-- Helper: XOR fold over a list of elements. -/
def xorBoolList {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  xs.foldl (fun acc x => xor acc (f x)) false

private theorem xorBoolList_acc {α : Type} (xs : List α) (f : α → Bool) (init : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) init = xor init (xorBoolList xs f) := by
  induction xs generalizing init with
  | nil => simp [xorBoolList]
  | cons x xs ih =>
      simp only [xorBoolList, List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f x)), ih (f x), Bool.xor_assoc]

private theorem xorBoolList_eq_xorList {α : Type} (xs : List α) (f : α → Bool) :
    xorBoolList xs f = xorList f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [xorBoolList, List.foldl_cons]
      rw [Bool.false_xor, xorBoolList_acc, ih, xorList]

private theorem xorBoolList_xor {α : Type} (xs : List α) (f g : α → Bool) :
    xorBoolList xs (fun x => xor (f x) (g x)) = xor (xorBoolList xs f) (xorBoolList xs g) := by
  rw [xorBoolList_eq_xorList, xorBoolList_eq_xorList, xorBoolList_eq_xorList]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [xorList]
      rw [ih]
      cases f x <;> cases g x <;> cases xorList f xs <;> cases xorList g xs <;> rfl

private theorem xorBoolList_congr {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xorBoolList xs f = xorBoolList xs g := by
  rw [xorBoolList_eq_xorList, xorBoolList_eq_xorList]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [xorList]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem xorBoolList_false {α : Type} (xs : List α) :
    xorBoolList xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [xorBoolList, List.foldl_cons]
      rw [Bool.false_xor, xorBoolList_acc, ih]; rfl

/-- Vertex charge XOR across `S : Finset (Fin G.numV)`. -/
def vertexParity (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : Finset (Fin G.numV)) : Bool :=
  xorBoolList (List.finRange G.numV) fun v => if decide (v ∈ S) then charge v else false

/-- Boundary cut XOR across edges having exactly one endpoint in `S`, evaluated on `ρ`. -/
def cutEdgeParity (G : TseitinGraph) (ρ : PartialAssign G.numE)
    (S : Finset (Fin G.numV)) : Bool :=
  xorBoolList (List.finRange G.numE) fun e =>
    if xor (decide ((G.endpoints e).1 ∈ S)) (decide ((G.endpoints e).2 ∈ S)) then
      (ρ e).getD false
    else false

/-- Algebraic residual charge parity `resParity G charge ρ S` of a vertex subset `S` relative to
partial assignment `ρ`. -/
def resParity (G : TseitinGraph) (charge : Fin G.numV → Bool) (ρ : PartialAssign G.numE)
    (S : Finset (Fin G.numV)) : Bool :=
  xor (vertexParity G charge S) (cutEdgeParity G ρ S)

/-- Additivity of `resParity` over disjoint finite vertex sets `S₁ ∪ S₂`. -/
theorem resParity_disjoint_union (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (ρ : PartialAssign G.numE) {S₁ S₂ : Finset (Fin G.numV)} (hdisj : Disjoint S₁ S₂) :
    resParity G charge ρ (S₁ ∪ S₂) =
      xor (resParity G charge ρ S₁) (resParity G charge ρ S₂) := by
  have hv : vertexParity G charge (S₁ ∪ S₂) =
      xor (vertexParity G charge S₁) (vertexParity G charge S₂) := by
    dsimp only [vertexParity]
    rw [← xorBoolList_xor]
    apply xorBoolList_congr
    intro v _
    have hnot : ¬ (v ∈ S₁ ∧ v ∈ S₂) := fun ⟨h1, h2⟩ =>
      Finset.disjoint_left.mp hdisj h1 h2
    by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂
    · exact False.elim (hnot ⟨h1, h2⟩)
    · simp [Finset.mem_union, h1, h2]
    · simp [Finset.mem_union, h1, h2]
    · simp [Finset.mem_union, h1, h2]
  have he : cutEdgeParity G ρ (S₁ ∪ S₂) =
      xor (cutEdgeParity G ρ S₁) (cutEdgeParity G ρ S₂) := by
    dsimp only [cutEdgeParity]
    rw [← xorBoolList_xor]
    apply xorBoolList_congr
    intro e _
    have hnot1 : ¬ ((G.endpoints e).1 ∈ S₁ ∧ (G.endpoints e).1 ∈ S₂) := fun ⟨h1, h2⟩ =>
      Finset.disjoint_left.mp hdisj h1 h2
    have hnot2 : ¬ ((G.endpoints e).2 ∈ S₁ ∧ (G.endpoints e).2 ∈ S₂) := fun ⟨h1, h2⟩ =>
      Finset.disjoint_left.mp hdisj h1 h2
    by_cases ha1 : (G.endpoints e).1 ∈ S₁ <;> by_cases ha2 : (G.endpoints e).1 ∈ S₂ <;>
      by_cases hb1 : (G.endpoints e).2 ∈ S₁ <;> by_cases hb2 : (G.endpoints e).2 ∈ S₂ <;>
      first
      | exact False.elim (hnot1 ⟨ha1, ha2⟩)
      | exact False.elim (hnot2 ⟨hb1, hb2⟩)
      | simp [Finset.mem_union, ha1, ha2, hb1, hb2]
  dsimp only [resParity]
  rw [hv, he]
  cases vertexParity G charge S₁ <;> cases vertexParity G charge S₂ <;>
    cases cutEdgeParity G ρ S₁ <;> cases cutEdgeParity G ρ S₂ <;> rfl

/-- Empty set has zero residual parity (`resParity ... ∅ = false`). -/
@[simp] theorem resParity_empty (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (ρ : PartialAssign G.numE) : resParity G charge ρ ∅ = false := by
  have hv : vertexParity G charge ∅ = false := by
    dsimp only [vertexParity]
    refine (xorBoolList_congr (List.finRange G.numV) fun v _ => ?_).trans
      (xorBoolList_false (List.finRange G.numV))
    simp only [Finset.notMem_empty, decide_false, Bool.false_eq_true, ↓reduceIte]
  have he : cutEdgeParity G ρ ∅ = false := by
    dsimp only [cutEdgeParity]
    refine (xorBoolList_congr (List.finRange G.numE) fun e _ => ?_).trans
      (xorBoolList_false (List.finRange G.numE))
    simp only [Finset.notMem_empty, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
  dsimp only [resParity]
  rw [hv, he]; rfl

/-- Universal set has residual parity equal to `totalCharge G charge`. -/
@[simp] theorem resParity_univ (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (ρ : PartialAssign G.numE) : resParity G charge ρ Finset.univ = totalCharge G charge := by
  have hv : vertexParity G charge Finset.univ = totalCharge G charge := by
    dsimp only [vertexParity, totalCharge]
    rw [xorBoolList_eq_xorList]
    congr 1; funext v; simp only [Finset.mem_univ, decide_true, ↓reduceIte]
  have he : cutEdgeParity G ρ Finset.univ = false := by
    dsimp only [cutEdgeParity]
    refine (xorBoolList_congr (List.finRange G.numE) fun e _ => ?_).trans
      (xorBoolList_false (List.finRange G.numE))
    simp only [Finset.mem_univ, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
  dsimp only [resParity]
  rw [hv, he, Bool.xor_false]

/-- Residual parity depends only on `ρ` restricted to edges crossing `S`. -/
theorem resParity_congr_boundary (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {ρ₁ ρ₂ : PartialAssign G.numE} {S : Finset (Fin G.numV)}
    (hagree : ∀ e : Fin G.numE,
      ((G.endpoints e).1 ∈ S ↔ (G.endpoints e).2 ∉ S) → ρ₁ e = ρ₂ e) :
    resParity G charge ρ₁ S = resParity G charge ρ₂ S := by
  dsimp only [resParity]
  congr 1
  dsimp only [cutEdgeParity]
  apply xorBoolList_congr
  intro e _
  by_cases h1 : (G.endpoints e).1 ∈ S <;> by_cases h2 : (G.endpoints e).2 ∈ S
  · simp [h1, h2]
  · simp only [h1, h2, decide_true, decide_false, Bool.xor_false, ↓reduceIte]
    rw [hagree e (by simp [h1, h2])]
  · simp only [h1, h2, decide_true, decide_false, Bool.false_xor, ↓reduceIte]
    rw [hagree e (by simp [h1, h2])]
  · simp [h1, h2]

/-- Every edge assignment `a` falsifies at least one clause of `parityClausesAux vs target`
iff `xorList a vs ≠ target`. -/
theorem parityClausesAux_contains_falsified {n : Nat} (vs : List (Fin n)) (target : Bool)
    (a : Assignment n) (hneq : xorList a vs ≠ target) :
    ∃ c ∈ parityClausesAux vs target,
      ∀ lt ∈ c, a lt.var = !lt.sign ∧ lt.var ∈ vs := by
  induction vs generalizing target with
  | nil =>
      cases target with
      | false =>
          dsimp only [xorList] at hneq
          exact False.elim (hneq rfl)
      | true =>
          exact ⟨[], by simp [parityClausesAux], fun _ h => nomatch h⟩
  | cons v vs ih =>
      dsimp only [xorList] at hneq
      cases hav : a v with
      | true =>
          have hsub : xorList a vs ≠ !target := by
            intro h
            apply hneq
            rw [hav, Bool.true_xor, h]
            cases target <;> rfl
          obtain ⟨c₀, hc₀, hlit⟩ := ih (!target) hsub
          refine ⟨⟨v, false⟩ :: c₀, ?_, ?_⟩
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | hrest
            · exact ⟨hav, List.mem_cons_self⟩
            · obtain ⟨ha, hm⟩ := hlit lt hrest
              exact ⟨ha, List.mem_cons_of_mem v hm⟩
      | false =>
          have hsub : xorList a vs ≠ target := by
            intro h
            apply hneq
            rw [hav, Bool.false_xor, h]
          obtain ⟨c₀, hc₀, hlit⟩ := ih target hsub
          refine ⟨⟨v, true⟩ :: c₀, ?_, ?_⟩
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | hrest
            · exact ⟨hav, List.mem_cons_self⟩
            · obtain ⟨ha, hm⟩ := hlit lt hrest
              exact ⟨ha, List.mem_cons_of_mem v hm⟩

private theorem xorList_single_true {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (v : α) (hv : v ∈ xs) (f : α → Bool) :
    xorList (fun w => if decide (w = v) then f w else false) xs = f v := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
      have hx_nin := (List.nodup_cons.mp hnd).1
      have hxs_nd := (List.nodup_cons.mp hnd).2
      dsimp only [xorList]
      by_cases hxv : x = v
      · subst hxv
        have hrest : xorList (fun w => if decide (w = x) then f w else false) xs = false := by
          clear ih hxs_nd hv hnd
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
              have hyx : y ≠ x := fun h => hx_nin (h ▸ List.mem_cons_self)
              dsimp only [xorList]
              simp only [decide_eq_false hyx, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
              exact ihy (fun h => hx_nin (List.mem_cons_of_mem y h))
        rw [hrest, decide_eq_true rfl]
        simp only [↓reduceIte, Bool.xor_false]
      · have hvx : v ∈ xs := (List.mem_cons.mp hv).resolve_left (fun h => hxv h.symm)
        simp only [decide_eq_false hxv, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        exact ih hxs_nd hvx

private theorem xorList_filter_eq {α : Type} (a : α → Bool) (p : α → Bool) (xs : List α) :
    xorList a (xs.filter p) = xorList (fun x => if p x then a x else false) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, xorList, Bool.false_xor]; exact ih
      · simp only [hp, ↓reduceIte, xorList, ih]

/-- On a singleton `{v}`, `resParity G charge ρ {v} = true` and `incEdgesFinset G v ⊆ Dom(ρ)`
yield a clause in `tseitinCNF G charge` falsified by `ρ`. -/
theorem falsified_clause_of_resParity_singleton {G : TseitinGraph} {charge : Fin G.numV → Bool}
    {ρ : PartialAssign G.numE} {v : Fin G.numV}
    (hodd : resParity G charge ρ {v} = true)
    (hcov : ∀ e ∈ incEdges G v, (ρ e).isSome = true) :
    CNF.hasFalsifiedClause ρ (tseitinCNF G charge) = true := by
  let a : Assignment G.numE := fun e => (ρ e).getD false
  have hvp : vertexParity G charge {v} = charge v := by
    dsimp only [vertexParity]
    rw [xorBoolList_eq_xorList]
    have h1 : (fun w : Fin G.numV =>
        if decide (w ∈ ({v} : Finset (Fin G.numV))) then charge w else false) =
        (fun w : Fin G.numV => if decide (w = v) then charge w else false) := by
      funext w; simp [Finset.mem_singleton]
    rw [h1]
    exact xorList_single_true (List.finRange G.numV) (List.nodup_finRange G.numV) v
      (List.mem_finRange v) charge
  have hcp : cutEdgeParity G ρ {v} = parityAt G v a := by
    dsimp only [cutEdgeParity, parityAt, incEdges]
    rw [xorBoolList_eq_xorList, xorList_filter_eq]
    congr 1; funext e
    by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
    · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
    · simp [Finset.mem_singleton, h1, h2, a]
    · simp [Finset.mem_singleton, h1, h2, a]
    · simp [Finset.mem_singleton, h1, h2, a]
  dsimp only [resParity] at hodd
  rw [hvp, hcp] at hodd
  have hneq : parityAt G v a ≠ charge v := by
    revert hodd
    cases parityAt G v a <;> cases charge v <;> decide
  obtain ⟨c, hc_mem, hc_lit⟩ := parityClausesAux_contains_falsified (incEdges G v) (charge v) a hneq
  have hc_cnf : c ∈ tseitinCNF G charge :=
    List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc_mem⟩
  have hc_fal : Clause.falsifiedBy ρ c = true := by
    rw [Clause.falsifiedBy_iff]
    intro lt hlt
    obtain ⟨ha_lt, hmem_lt⟩ := hc_lit lt hlt
    have hsome := hcov lt.var hmem_lt
    cases hrv : ρ lt.var with
    | none => rw [hrv] at hsome; cases hsome
    | some b =>
        have ha_eq : a lt.var = b := by simp [a, hrv]
        rw [ha_eq] at ha_lt
        rw [ha_lt]
  exact List.any_eq_true.mpr ⟨c, hc_cnf, hc_fal⟩

/-- Partition induction on `S`: if `S` is `G \ C`-closed and has `resParity = true`,
some component `compOf G C r ⊆ S` also has `resParity = true`. -/
theorem exists_odd_compOf_subset {G : TseitinGraph} {charge : Fin G.numV → Bool}
    {ρ : PartialAssign G.numE} {C : Finset (Fin G.numE)} {S : Finset (Fin G.numV)}
    (hclosed : ∀ u ∈ S, compOf G C u ⊆ S)
    (hodd : resParity G charge ρ S = true) :
    ∃ r ∈ S, resParity G charge ρ (compOf G C r) = true := by
  have haux : ∀ (m : Nat) (T : Finset (Fin G.numV)), T.card ≤ m →
      (∀ u ∈ T, compOf G C u ⊆ T) →
      resParity G charge ρ T = true →
      ∃ r ∈ T, resParity G charge ρ (compOf G C r) = true := by
    intro m
    induction m with
    | zero =>
        intro T hcard _ hoddT
        have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hT0
        rw [resParity_empty] at hoddT; cases hoddT
    | succ m ih =>
        intro T hcard hclT hoddT
        cases hf : (List.finRange G.numV).find? (fun v => decide (v ∈ T)) with
        | none =>
            have hT0 : T = ∅ := by
              ext v
              simp only [Finset.notMem_empty, iff_false]
              intro hv
              have hn := List.find?_eq_none.mp hf v (List.mem_finRange v)
              simp [hv] at hn
            subst hT0
            rw [resParity_empty] at hoddT; cases hoddT
        | some r =>
            have hrT : r ∈ T := of_decide_eq_true (List.find?_some (p := fun v => decide (v ∈ T)) hf)
            let K := compOf G C r
            have hKsub : K ⊆ T := hclT r hrT
            by_cases hKodd : resParity G charge ρ K = true
            · exact ⟨r, hrT, hKodd⟩
            · have hKfalse : resParity G charge ρ K = false := Bool.eq_false_iff.mpr hKodd
              let T' := T \ K
              have hdisj : Disjoint K T' := Finset.disjoint_iff_ne.mpr
                fun _ hx _ hy heq => (Finset.mem_sdiff.mp hy).2 (heq ▸ hx)
              have hunion : K ∪ T' = T := Finset.union_sdiff_of_subset hKsub
              have hpar_eq := resParity_disjoint_union G charge ρ hdisj
              rw [hunion, hoddT, hKfalse, Bool.false_xor] at hpar_eq
              have hclT' : ∀ u ∈ T', compOf G C u ⊆ T' := by
                intro u hu w hw
                obtain ⟨huT, huK⟩ := Finset.mem_sdiff.mp hu
                refine Finset.mem_sdiff.mpr ⟨hclT u huT hw, fun hwK => ?_⟩
                apply huK
                have h1 := mem_compOf_iff.mp hwK
                have h2 := mem_compOf_iff.mp hw
                exact mem_compOf_iff.mpr ⟨walkAvoids_trans h1.some (walkAvoids_symm h2.some)⟩
              have hposK : 0 < K.card := Finset.card_pos.mpr ⟨r, self_mem_compOf G C r⟩
              have hcard_sum : K.card + T'.card = T.card := by
                rw [← Finset.card_union_of_disjoint hdisj, hunion]
              have hcardT' : T'.card ≤ m := by omega
              obtain ⟨y, hyT', hyodd⟩ := ih T' hcardT' hclT' hpar_eq.symm
              exact ⟨y, (Finset.mem_sdiff.mp hyT').1, hyodd⟩
  exact haux S.card S (Nat.le_refl _) hclosed hodd

/-- Flipping edges along a `WalkAvoids G C u v` keeps `a` unchanged on `C` and toggles parity
only at `u` and `v`. -/
theorem walkAvoids_flip {G : TseitinGraph} {C : Finset (Fin G.numE)} {u v : Fin G.numV}
    (hw : WalkAvoids G C u v) (a : Assignment G.numE) :
    ∃ a' : Assignment G.numE,
      (∀ e ∈ C, a' e = a e) ∧
      ∀ w : Fin G.numV,
        parityAt G w a' = xor (xor (decide (w = u)) (decide (w = v))) (parityAt G w a) := by
  induction hw with
  | nil x =>
      refine ⟨a, fun _ _ => rfl, fun w => ?_⟩
      rw [Bool.xor_self, Bool.false_xor]
  | @step u m v e heC hpair _ ih =>
      obtain ⟨a₁, ha₁C, ha₁p⟩ := ih
      refine ⟨flipEdge a₁ e, ?_, fun w => ?_⟩
      · intro g hgC
        have hne : g ≠ e := fun h => heC (h ▸ hgC)
        dsimp only [flipEdge]
        simp only [hne, ↓reduceIte]
        exact ha₁C g hgC
      · rw [parityAt_flipEdge, ha₁p w]
        have hpar : xor (decide ((G.endpoints e).1 = w)) (decide ((G.endpoints e).2 = w)) =
            xor (decide (w = u)) (decide (w = m)) := by
          rcases hpair with h | h <;> rw [h] <;> dsimp only <;>
            by_cases hwu : w = u <;> by_cases hwm : w = m
          · subst hwu; subst hwm; rfl
          · subst hwu; simp [hwm, Ne.symm hwm]
          · subst hwm; simp [hwu, Ne.symm hwu]
          · simp [hwu, hwm, Ne.symm hwu, Ne.symm hwm]
          · subst hwu; subst hwm; rfl
          · subst hwu; simp [hwm, Ne.symm hwm]
          · subst hwm; simp [hwu, Ne.symm hwu]
          · simp [hwu, hwm, Ne.symm hwu, Ne.symm hwm]
        rw [hpar]
        cases decide (w = u) <;> cases decide (w = m) <;> cases decide (w = v) <;>
          cases parityAt G w a <;> rfl

/-- Exact duplicate-free finset domain of `ρ : PartialAssign n`. -/
def assignDomFinset {n : Nat} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- Exact membership characterization of `assignDomFinset`. -/
@[simp] theorem mem_assignDomFinset_iff {n : Nat} {ρ : PartialAssign n} {v : Fin n} :
    v ∈ assignDomFinset ρ ↔ (ρ v).isSome = true := by
  simp only [assignDomFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `assignDomFinset` cardinality equals `assignCard`. -/
theorem assignDomFinset_card {n : Nat} (ρ : PartialAssign n) :
    (assignDomFinset ρ).card = assignCard ρ := by
  dsimp only [assignDomFinset, assignCard, assignDom]
  have h1 : (Finset.univ.filter fun v : Fin n => (ρ v).isSome).card =
      ((List.finRange n).filter fun v : Fin n => (ρ v).isSome).length := by
    have hnd1 : (List.finRange n).Nodup := List.nodup_finRange n
    have hnd2 : ((List.finRange n).filter fun v : Fin n => (ρ v).isSome).Nodup := hnd1.filter _
    rw [← List.toFinset_card_of_nodup hnd2]
    congr 1
    ext v
    simp [List.mem_finRange]
  exact h1

/-- Restrict total edge assignment `a` to `C : Finset (Fin n)`. -/
def restrictToFinset {n : Nat} (a : Assignment n) (C : Finset (Fin n)) : PartialAssign n :=
  fun v => if v ∈ C then some (a v) else none

/-- `assignDomFinset (restrictToFinset a C) = C`. -/
@[simp] theorem assignDomFinset_restrictToFinset {n : Nat} (a : Assignment n) (C : Finset (Fin n)) :
    assignDomFinset (restrictToFinset a C) = C := by
  ext v
  by_cases hv : v ∈ C <;> simp [restrictToFinset, hv]

/-- Restrict `ρ : PartialAssign n` to `C : Finset (Fin n)`. -/
def subAssignFinset {n : Nat} (ρ : PartialAssign n) (C : Finset (Fin n)) : PartialAssign n :=
  fun v => if v ∈ C then ρ v else none

/-- `subAssignFinset ρ C` is a `SubAssign` of `ρ`. -/
theorem subAssignFinset_subAssign {n : Nat} (ρ : PartialAssign n) (C : Finset (Fin n)) :
    SubAssign (subAssignFinset ρ C) ρ := by
  intro v b hv
  dsimp only [subAssignFinset] at hv
  split_ifs at hv with hc
  exact hv

/-- On `C ⊆ assignDomFinset ρ`, `assignDomFinset (subAssignFinset ρ C) = C`. -/
theorem assignDomFinset_subAssignFinset {n : Nat} {ρ : PartialAssign n} {C : Finset (Fin n)}
    (hsub : C ⊆ assignDomFinset ρ) :
    assignDomFinset (subAssignFinset ρ C) = C := by
  ext v
  by_cases hv : v ∈ C
  · have hsome := mem_assignDomFinset_iff.mp (hsub hv)
    simp [subAssignFinset, hv, hsome]
  · simp [subAssignFinset, hv]

/-- Single-failure soundness lemma: if `a` satisfies all vertices `w ≠ r` and falsifies `r`
while `¬ (incEdgesFinset G r ⊆ C)`, then `restrictToFinset a C` is locally consistent with
`tseitinCNF G charge`. -/
theorem locallyConsistent_restrict_of_single_bad {G : TseitinGraph} {charge : Fin G.numV → Bool}
    {r : Fin G.numV} {C : Finset (Fin G.numE)} {a : Assignment G.numE}
    (hgood : ∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w)
    (hfree : ∃ e ∈ incEdges G r, e ∉ C) :
    LocallyConsistent (tseitinCNF G charge) (restrictToFinset a C) := by
  rw [locallyConsistent_iff]
  intro c hc
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨w, _, hcw⟩ := hc
  by_cases hwr : w = r
  · subst hwr
    obtain ⟨e₀, he₀_inc, he₀_notC⟩ := hfree
    -- Every clause in `parityClausesAux (incEdges G w) (charge w)` uses all variables in `incEdges G w`.
    have hhas : ∀ (vs : List (Fin G.numE)) (t : Bool) (cl : Clause G.numE),
        cl ∈ parityClausesAux vs t → ∀ e ∈ vs, ∃ lt ∈ cl, lt.var = e := by
      intro vs
      induction vs with
      | nil => intro _ _ _ _ he; cases he
      | cons x xs ih =>
          intro t cl hcl e he
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
          rcases List.mem_cons.mp he with rfl | hxs
          · rcases hcl with ⟨c₀, _, rfl⟩ | ⟨c₀, _, rfl⟩ <;>
              exact ⟨_, List.mem_cons_self, rfl⟩
          · rcases hcl with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
            · obtain ⟨lt, hlt, hv⟩ := ih (!t) c₀ hc₀ e hxs
              exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩
            · obtain ⟨lt, hlt, hv⟩ := ih t c₀ hc₀ e hxs
              exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩
    obtain ⟨lt, hlt_c, hlt_var⟩ := hhas _ _ c hcw e₀ he₀_inc
    cases hf : c.falsifiedBy (restrictToFinset a C) with
    | false => rfl
    | true =>
        exfalso
        have hfl := (Clause.falsifiedBy_iff (restrictToFinset a C) c).mp hf lt hlt_c
        rw [hlt_var] at hfl
        simp [restrictToFinset, he₀_notC] at hfl
  · cases hf : c.falsifiedBy (restrictToFinset a C) with
    | false => rfl
    | true =>
        exfalso
        have hev : (parityClausesAux (incEdges G w) (charge w)).eval a = true := by
          rw [parityClausesAux_eval]
          exact beq_iff_eq.mpr (hgood w hwr)
        have hce : c.eval a = true := List.all_eq_true.mp hev c hcw
        obtain ⟨lt, hlt, hlte⟩ := (Clause.eval_eq_true_iff c a).mp hce
        have hfl := (Clause.falsifiedBy_iff _ c).mp hf lt hlt
        by_cases hm : lt.var ∈ C
        · simp [restrictToFinset, hm] at hfl
          dsimp only [Lit.eval] at hlte
          rw [hfl] at hlte
          cases lt.sign <;> simp at hlte
        · simp [restrictToFinset, hm] at hfl

/-- Existence of a locally consistent `odd` component whenever `totalCharge G charge = true`
and `LocallyConsistent (tseitinCNF G charge) ρ`. -/
theorem exists_odd_comp_of_locallyConsistent {G : TseitinGraph} {charge : Fin G.numV → Bool}
    (hodd : totalCharge G charge = true) {ρ : PartialAssign G.numE}
    (hlc : LocallyConsistent (tseitinCNF G charge) ρ) :
    ∃ r : Fin G.numV,
      resParity G charge ρ (compOf G (assignDomFinset ρ) r) = true ∧
      ¬ (∀ e ∈ incEdges G r, e ∈ assignDomFinset ρ) := by
  have hcl : ∀ u ∈ (Finset.univ : Finset (Fin G.numV)),
      compOf G (assignDomFinset ρ) u ⊆ Finset.univ := fun _ _ _ _ => Finset.mem_univ _
  have huniv : resParity G charge ρ Finset.univ = true := by
    rw [resParity_univ]; exact hodd
  obtain ⟨r, _, hrodd⟩ := exists_odd_compOf_subset hcl huniv
  refine ⟨r, hrodd, fun hcov => ?_⟩
  have hsing : compOf G (assignDomFinset ρ) r = {r} := by
    ext w
    rw [mem_compOf_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hw⟩
      cases hw with
      | nil _ => rfl
      | step e he hpair _ =>
          exfalso
          apply he
          apply hcov
          rw [mem_incEdges_iff]
          rcases hpair with h | h <;> simp [EdgeInc, h]
    · intro h
      rw [h]
      exact ⟨.nil _⟩
  rw [hsing] at hrodd
  have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he =>
    mem_assignDomFinset_iff.mp (hcov e he)
  have hfal := falsified_clause_of_resParity_singleton hrodd hcov'
  unfold LocallyConsistent at hlc
  rw [hlc] at hfal; cases hfal

/-- Every clause in `parityClausesAux vs target` (with `vs.Nodup`) contains at least one
literal per edge in `vs`, hence has `clauseWidth ≥ vs.length`. -/
theorem parityClausesAux_width_ge {n : Nat} {vs : List (Fin n)} (hnd : vs.Nodup)
    (target : Bool) {c : Clause n} (hc : c ∈ parityClausesAux vs target) :
    vs.length ≤ clauseWidth c := by
  have hall : ∀ e ∈ vs, e ∈ c.map Lit.var := by
    intro e he
    have hhas : ∀ (ws : List (Fin n)) (t : Bool) (cl : Clause n),
        cl ∈ parityClausesAux ws t → ∀ x ∈ ws, ∃ lt ∈ cl, lt.var = x := by
      intro ws
      induction ws with
      | nil => intro _ _ _ _ hx; cases hx
      | cons w ws ih =>
          intro t cl hcl x hx
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
          rcases List.mem_cons.mp hx with rfl | hws
          · rcases hcl with ⟨c₀, _, rfl⟩ | ⟨c₀, _, rfl⟩ <;> exact ⟨_, List.mem_cons_self, rfl⟩
          · rcases hcl with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
            · obtain ⟨lt, hlt, hv⟩ := ih (!t) c₀ hc₀ x hws
              exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩
            · obtain ⟨lt, hlt, hv⟩ := ih t c₀ hc₀ x hws
              exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩
    obtain ⟨lt, hlt, rfl⟩ := hhas vs target c hc e he
    exact List.mem_map.mpr ⟨lt, hlt, rfl⟩
  have hinj : ∀ x ∈ vs, ∀ y ∈ vs, x = y → x = y := fun _ _ _ _ h => h
  have hlen_vars : vs.length ≤ ((dedupLits c).map Lit.var).length := by
    have hsub : ∀ e ∈ vs, e ∈ (dedupLits c).map Lit.var := fun e he => by
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (hall e he)
      exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt, rfl⟩
    exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
  rw [List.length_map] at hlen_vars
  exact hlen_vars

/-- Any `DAGResProof (tseitinCNF G charge)` on a connected odd-charged graph downloads at least
one axiom clause from every vertex `v`, forcing `TseitinHasMaxDeg G π.width`. -/
theorem tseitin_dagRes_maxDeg_le_width (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G)
    (π : DAGResProof (tseitinCNF G charge)) :
    TseitinHasMaxDeg G π.width := by
  intro v
  let otherVerts : List (Fin G.numV) := (List.finRange G.numV).filter (fun w => decide (w ≠ v))
  have hprop : ∃ v₀ : Fin G.numV, v₀ ∉ otherVerts := ⟨v, by simp [otherVerts]⟩
  obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn otherVerts hprop
  have ha_other : ∀ w : Fin G.numV, w ≠ v → parityAt G w a = charge w := by
    intro w hne
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at ha
    exact ha w (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hne⟩)
  -- Check that some step in `π.steps` is `.axiomClause c` with `c ∈ parityClausesAux (incEdges G v) (charge v)`.
  have hsound_if_none : ∀ (ss : List (DAGResStep G.numE)) (prev : List (Clause G.numE)),
      dagStepsValid (tseitinCNF G charge) prev ss = true →
      (∀ c ∈ prev, c.eval a = true) →
      (∀ c ∈ parityClausesAux (incEdges G v) (charge v), DAGResStep.axiomClause c ∉ ss) →
      ∀ c ∈ prev ++ ss.map DAGResStep.clause, c.eval a = true := by
    intro ss
    induction ss with
    | nil => intro prev _ hprev _; simpa using hprev
    | cons s ss ih =>
        intro prev hv hprev hno c hc
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        have hsc : s.clause.eval a = true := by
          cases s with
          | axiomClause cl =>
              have hcl_cnf : cl ∈ tseitinCNF G charge := of_decide_eq_true hv.1
              rw [tseitinCNF, List.mem_flatMap] at hcl_cnf
              obtain ⟨w, _, hcw⟩ := hcl_cnf
              by_cases hwr : w = v
              · subst hwr
                exact False.elim (hno cl hcw List.mem_cons_self)
              · have hev : (parityClausesAux (incEdges G w) (charge w)).eval a = true := by
                  rw [parityClausesAux_eval]; exact beq_iff_eq.mpr (ha_other w hwr)
                exact List.all_eq_true.mp hev cl hcw
          | weaken idx cl =>
              dsimp only [DAGResStep.isValid] at hv
              cases hget : prev[idx]? with
              | none => rw [hget] at hv; cases hv.1
              | some c₀ =>
                  rw [hget] at hv
                  have hc₀_ev := hprev c₀ (List.mem_of_getElem? hget)
                  obtain ⟨lt, hlt, hlte⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀_ev
                  have hlt' : lt ∈ cl := of_decide_eq_true (List.all_eq_true.mp hv.1 lt hlt)
                  exact (Clause.eval_eq_true_iff cl a).mpr ⟨lt, hlt', hlte⟩
          | resolve piv iL iR cl =>
              dsimp only [DAGResStep.isValid] at hv
              cases hL : prev[iL]? with
              | none => rw [hL] at hv; cases hv.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hv; cases hv.1
                  | some cR =>
                      rw [hL, hR] at hv
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hv
                      have hcL_ev := hprev cL (List.mem_of_getElem? hL)
                      have hcR_ev := hprev cR (List.mem_of_getElem? hR)
                      obtain ⟨ltL, hltL, hltLe⟩ := (Clause.eval_eq_true_iff cL a).mp hcL_ev
                      obtain ⟨ltR, hltR, hltRe⟩ := (Clause.eval_eq_true_iff cR a).mp hcR_ev
                      rcases hv.1.1.2 ltL hltL with rfl | hmemL
                      · rcases hv.1.2 ltR hltR with rfl | hmemR
                        · dsimp only [Lit.eval] at hltLe hltRe
                          rw [beq_iff_eq] at hltLe hltRe
                          rw [hltLe] at hltRe
                          cases hltRe
                        · exact (Clause.eval_eq_true_iff cl a).mpr ⟨ltR, hmemR, hltRe⟩
                      · exact (Clause.eval_eq_true_iff cl a).mpr ⟨ltL, hmemL, hltLe⟩
        have hprev' : ∀ c' ∈ prev ++ [s.clause], c'.eval a = true := fun c' hc' => by
          rcases List.mem_append.mp hc' with hp | hs
          · exact hprev c' hp
          · rw [List.mem_singleton.mp hs]; exact hsc
        have hno' : ∀ c' ∈ parityClausesAux (incEdges G v) (charge v),
            DAGResStep.axiomClause c' ∉ ss := fun c' hc' hmem =>
          hno c' hc' (List.mem_cons_of_mem s hmem)
        have hih := ih (prev ++ [s.clause]) hv.2 hprev' hno' c
        have hassoc : prev ++ (s :: ss).map DAGResStep.clause =
            prev ++ [s.clause] ++ ss.map DAGResStep.clause := by simp
        rw [hassoc] at hc
        exact hih hc
  by_cases hex : ∃ c ∈ parityClausesAux (incEdges G v) (charge v),
      DAGResStep.axiomClause c ∈ π.steps
  · obtain ⟨c, hc_par, hc_mem⟩ := hex
    have hnd : (incEdges G v).Nodup := (List.nodup_finRange G.numE).filter _
    have hcw := parityClausesAux_width_ge hnd (charge v) hc_par
    have hle : clauseWidth c ≤ π.width := by
      have h0 := clauseWidth_le_dagStepsWidth hc_mem
      exact h0
    exact Nat.le_trans hcw hle
  · exfalso
    have hno : ∀ c ∈ parityClausesAux (incEdges G v) (charge v),
        DAGResStep.axiomClause c ∉ π.steps := fun c hc hm => hex ⟨c, hc, hm⟩
    have hnil_mem : [] ∈ [] ++ π.steps.map DAGResStep.clause := by
      rw [List.nil_append]
      have hlast : ([] : Clause G.numE) ∈ π.steps.map DAGResStep.clause := by
        rw [← π.last_nil]
        exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
      exact hlast
    have hnil_ev := hsound_if_none π.steps [] π.valid (fun _ h => nomatch h) hno [] hnil_mem
    cases hnil_ev

/-- On any connected `TseitinGraph` with `2 ≤ G.numV`, every vertex has at least `1` incident edge. -/
theorem incEdges_nonempty_of_connected {G : TseitinGraph} (hconn : IsConnected G)
    (h2 : 2 ≤ G.numV) (v : Fin G.numV) :
    ∃ e : Fin G.numE, e ∈ incEdges G v := by
  have h1lt : 1 < G.numV := Nat.lt_of_lt_of_le (by decide) h2
  have h0lt : 0 < G.numV := Nat.lt_trans Nat.zero_lt_one h1lt
  let w : Fin G.numV := if v.val = 0 then ⟨1, h1lt⟩ else ⟨0, h0lt⟩
  have hne : v ≠ w := by
    dsimp only [w]
    split_ifs with h0
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · intro h; have := congrArg Fin.val h; dsimp only at this; exact h0 this
  have hw := hconn v w
  generalize hw_eq : w = w' at hne hw
  cases hw with
  | nil _ => exact False.elim (hne rfl)
  | step e hpair _ =>
      refine ⟨e, mem_incEdges_iff.mpr ?_⟩
      rcases hpair with h | h <;> simp [EdgeInc, h]

/-- On any connected `TseitinGraph` with `2 ≤ G.numV`, `1 ≤ G.numE`. -/
theorem numE_pos_of_connected {G : TseitinGraph} (hconn : IsConnected G) (h2 : 2 ≤ G.numV) :
    1 ≤ G.numE := by
  have h0lt : 0 < G.numV := Nat.lt_of_lt_of_le (by decide) h2
  obtain ⟨e, _⟩ := incEdges_nonempty_of_connected hconn h2 ⟨0, h0lt⟩
  exact Fin.pos e

/-! ## Section 2: Edge Cops-Robber Games (`ec`, `ec_mon`, `iec`, `iec_clean_mon`, `lec`) -/

/-- Operational visible edge Cops-Robber winning predicate `CopsWinEdgeGameAux G k C r`:
starting from cop set `C` (`|C| ≤ k`) and Robber at vertex `r`, cops can catch the Robber. -/
inductive CopsWinEdgeGameAux (G : TseitinGraph) (k : Nat) :
    Finset (Fin G.numE) → Fin G.numV → Prop where
  | caught (C : Finset (Fin G.numE)) (r : Fin G.numV) :
      C.card ≤ k →
      (∀ e ∈ incEdges G r, e ∈ C) →
      CopsWinEdgeGameAux G k C r
  | move (C C₀ : Finset (Fin G.numE)) (r : Fin G.numV) (e : Fin G.numE) :
      C.card ≤ k →
      C₀ ⊆ C →
      C₀.card + 1 ≤ k →
      (∀ r' : Fin G.numV, Nonempty (WalkAvoids G C₀ r r') →
        CopsWinEdgeGameAux G k (insert e C₀) r') →
      CopsWinEdgeGameAux G k C r

/-- Visible edge Cops-Robber game `ec(G) ≤ k`: cops catch every initial Robber placement `r₀`. -/
def CopsWinEdgeGame (G : TseitinGraph) (k : Nat) : Prop :=
  ∀ r₀ : Fin G.numV, CopsWinEdgeGameAux G k ∅ r₀

/-- Monotonicity of `CopsWinEdgeGame` in cop budget `k`. -/
theorem copsWinEdgeGame_mono {G : TseitinGraph} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    CopsWinEdgeGame G k₁ → CopsWinEdgeGame G k₂ := by
  intro hw r₀
  have haux : ∀ C r, CopsWinEdgeGameAux G k₁ C r → CopsWinEdgeGameAux G k₂ C r := by
    intro C r h
    induction h with
    | caught C r hc hcov => exact .caught C r (Nat.le_trans hc hle) hcov
    | move C C₀ r e hc hsub hlt _ ih =>
        exact .move C C₀ r e (Nat.le_trans hc hle) hsub (Nat.le_trans hlt hle) ih
  exact haux ∅ r₀ (hw r₀)

/-- Cop-free edges reachable from Robber's vertex `r` in `G \ C`. -/
def freeReachEdge (G : TseitinGraph) (C : Finset (Fin G.numE)) (r : Fin G.numV)
    (f : Fin G.numE) : Prop :=
  f ∉ C ∧ ∃ w : Fin G.numV, Nonempty (WalkAvoids G C r w) ∧ EdgeInc G f w

/-- Monotone visible edge Cops-Robber game `ec_mon(G) ≤ k`: every intermediate lift `C₀ ⊆ C`
must not expand the set of cop-free edges reachable by the Robber. -/
inductive CopsWinMonEdgeGameAux (G : TseitinGraph) (k : Nat) :
    Finset (Fin G.numE) → Fin G.numV → Prop where
  | caught (C : Finset (Fin G.numE)) (r : Fin G.numV) :
      C.card ≤ k →
      (∀ e ∈ incEdges G r, e ∈ C) →
      CopsWinMonEdgeGameAux G k C r
  | move (C C₀ : Finset (Fin G.numE)) (r : Fin G.numV) (e : Fin G.numE) :
      C.card ≤ k →
      C₀ ⊆ C →
      C₀.card + 1 ≤ k →
      (∀ f : Fin G.numE, freeReachEdge G C₀ r f → freeReachEdge G C r f) →
      (∀ r' : Fin G.numV, Nonempty (WalkAvoids G C₀ r r') →
        CopsWinMonEdgeGameAux G k (insert e C₀) r') →
      CopsWinMonEdgeGameAux G k C r

/-- Monotone visible edge Cops-Robber game `ec_mon(G) ≤ k`. -/
def CopsWinMonEdgeGame (G : TseitinGraph) (k : Nat) : Prop :=
  ∀ r₀ : Fin G.numV, CopsWinMonEdgeGameAux G k ∅ r₀

/-- Any monotone visible edge strategy yields a general visible edge strategy (`ec ≤ ec_mon`). -/
theorem copsWinMonEdgeGame_implies_edgeGame {G : TseitinGraph} {k : Nat} :
    CopsWinMonEdgeGame G k → CopsWinEdgeGame G k := by
  intro hm r₀
  have haux : ∀ C r, CopsWinMonEdgeGameAux G k C r → CopsWinEdgeGameAux G k C r := by
    intro C r h
    induction h with
    | caught C r hc hcov => exact .caught C r hc hcov
    | move C C₀ r e hc hsub hlt _ _ ih => exact .move C C₀ r e hc hsub hlt ih
  exact haux ∅ r₀ (hm r₀)

/-- Invisible-Robber survival suffix along a cop edge sequence `[C₀, C₁, ...]`. -/
def InvisRobberSurvivesFrom (G : TseitinGraph) :
    Finset (Fin G.numE) → Fin G.numV → List (Finset (Fin G.numE)) → Prop
  | _, _, [] => True
  | C₀, r₀, C₁ :: rest =>
      ∃ r₁ : Fin G.numV,
        Nonempty (WalkAvoids G (C₀ ∩ C₁) r₀ r₁) ∧
        (∃ e ∈ incEdges G r₁, e ∉ C₁) ∧
        InvisRobberSurvivesFrom G C₁ r₁ rest

/-- Robber survives an invisible-cop edge strategy `seq` if some trajectory avoids capture. -/
def InvisRobberSurvivesSeq (G : TseitinGraph) : List (Finset (Fin G.numE)) → Prop
  | [] => True
  | C₀ :: rest =>
      ∃ r₀ : Fin G.numV,
        (∃ e ∈ incEdges G r₀, e ∉ C₀) ∧
        InvisRobberSurvivesFrom G C₀ r₀ rest

/-- Invisible edge Cops-Robber game `iec(G) ≤ k`: there exists a non-empty sequence of cop
edge sets of cardinality `≤ k` defeating every invisible Robber trajectory. -/
def CopsWinInvisEdgeGame (G : TseitinGraph) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin G.numE)),
    seq ≠ [] ∧ (∀ C ∈ seq, C.card ≤ k) ∧ ¬ InvisRobberSurvivesSeq G seq

/-- Step-wise edge contamination update in the invisible edge game (`clean/monotone` formulation):
starting from contaminated edges `E₀` (`Finset.univ`), moving `Cᵢ → Cᵢ₊₁` contaminates every
edge not in `Cᵢ₊₁` reachable from `E_prev` avoiding `Cᵢ ∩ Cᵢ₊₁`. -/
def edgeContamStep (G : TseitinGraph) (Cprev Cnext : Finset (Fin G.numE))
    (contam : Finset (Fin G.numE)) : Finset (Fin G.numE) :=
  Finset.univ.filter fun f =>
    decide (f ∉ Cnext) &&
    (List.finRange G.numE).any fun e =>
      decide (e ∈ contam) && decide (e ∉ Cprev ∩ Cnext) &&
      (List.finRange G.numV).any fun r =>
        (List.finRange G.numV).any fun w =>
          decide (EdgeInc G e r) && decide (EdgeInc G f w) &&
          walkAvoidsBool G (Cprev ∩ Cnext) r w

/-- Step-by-step monotone edge contamination trace: every move shrinks contaminated edges
until zero contaminated edges remain. -/
def IsMonEdgeContamTrace (G : TseitinGraph) :
    Finset (Fin G.numE) → Finset (Fin G.numE) → List (Finset (Fin G.numE)) → Prop
  | _, contam, [] => contam = ∅
  | Cprev, contam, Cnext :: rest =>
      edgeContamStep G Cprev Cnext contam ⊆ contam ∧
      IsMonEdgeContamTrace G Cnext (edgeContamStep G Cprev Cnext contam) rest

/-- Clean monotone invisible edge Cops-Robber game `iec_mon(G) ≤ k`: `seq` clears every edge
monotonically (`contam` shrinks at every step without recontamination). -/
def CopsWinCleanMonInvisEdgeGame (G : TseitinGraph) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin G.numE)),
    seq ≠ [] ∧ (∀ C ∈ seq, C.card ≤ k) ∧
    ∀ C₀ rest, seq = C₀ :: rest →
      IsMonEdgeContamTrace G C₀ (Finset.univ \ C₀) rest

/-- Operational lazy edge Cops-Robber game `lec(G) ≤ k` (`CopsWinLazyEdgeGameAux G C r k`):
cops never lift edges, place at most `1` edge per round within remaining budget `k`, and catch
every Robber move inside `compOf G C r`. -/
inductive CopsWinLazyEdgeGameAux (G : TseitinGraph) :
    Finset (Fin G.numE) → Fin G.numV → Nat → Prop where
  | caught {C : Finset (Fin G.numE)} {r : Fin G.numV} (k : Nat) :
      (∀ e ∈ incEdges G r, e ∈ C) →
      CopsWinLazyEdgeGameAux G C r k
  | step {C : Finset (Fin G.numE)} {r : Fin G.numV} {k : Nat} (e : Fin G.numE) :
      (∀ r' : Fin G.numV, Nonempty (WalkAvoids G C r r') →
        CopsWinLazyEdgeGameAux G (insert e C) r' k) →
      CopsWinLazyEdgeGameAux G C r (k + 1)

/-- Lazy edge Cops-Robber game `lec(G) ≤ k`: starting from `C = ∅`, cops catch every initial
Robber vertex `r₀` in at most `k` edge placements. -/
def CopsWinLazyEdgeGame (G : TseitinGraph) (k : Nat) : Prop :=
  ∀ r₀ : Fin G.numV, CopsWinLazyEdgeGameAux G ∅ r₀ k

/-- Monotonicity of `CopsWinLazyEdgeGameAux` in remaining round budget `k`. -/
theorem copsWinLazyEdgeGameAux_mono {G : TseitinGraph} {C : Finset (Fin G.numE)} {r : Fin G.numV}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (h : CopsWinLazyEdgeGameAux G C r k₁) :
    CopsWinLazyEdgeGameAux G C r k₂ := by
  induction k₁ generalizing C r k₂ with
  | zero =>
      cases h with
      | caught _ hcov => exact .caught k₂ hcov
  | succ k₁ ih =>
      cases h with
      | caught _ hcov => exact .caught k₂ hcov
      | step e hnext =>
          cases k₂ with
          | zero => omega
          | succ k₂ =>
              exact .step e fun r' hr' => ih (Nat.le_of_succ_le_succ hle) (hnext r' hr')


/-! ## Section 3: Tseitin Edge-Game Dualities (`Thms 7, 9, 10`, `Cor 8`, Repaired `Cor 11`) -/

private theorem parityClausesAux_contains_var {n : Nat} (vs : List (Fin n)) (target : Bool)
    {cl : Clause n} (hcl : cl ∈ parityClausesAux vs target) :
    ∀ e ∈ vs, ∃ lt ∈ cl, lt.var = e := by
  induction vs generalizing target cl with
  | nil => intro _ he; cases he
  | cons x xs ih =>
      intro e he
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
      rcases List.mem_cons.mp he with rfl | hxs
      · rcases hcl with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, List.mem_cons_self, rfl⟩
      · rcases hcl with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
        · obtain ⟨lt, hlt, hv⟩ := ih (!target) hc₀ e hxs
          exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩
        · obtain ⟨lt, hlt, hv⟩ := ih target hc₀ e hxs
          exact ⟨lt, List.mem_cons_of_mem _ hlt, hv⟩

private theorem falsified_clause_forces_bad_vertex {G : TseitinGraph}
    {charge : Fin G.numV → Bool} {ρ : PartialAssign G.numE} {r : Fin G.numV}
    {a : Assignment G.numE}
    (hagree : ∀ e ∈ assignDomFinset ρ, ρ e = some (a e))
    (hgood : ∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w)
    (hfal : CNF.hasFalsifiedClause ρ (tseitinCNF G charge) = true) :
    ∀ e ∈ incEdges G r, e ∈ assignDomFinset ρ := by
  obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hfal
  rw [tseitinCNF, List.mem_flatMap] at hc_mem
  obtain ⟨w, _, hcw⟩ := hc_mem
  by_cases hwr : w = r
  · subst hwr
    intro e he
    obtain ⟨lt, hlt_c, hlt_var⟩ := parityClausesAux_contains_var (incEdges G w) (charge w) hcw e he
    have hfl := (Clause.falsifiedBy_iff ρ c).mp hc_fal lt hlt_c
    rw [hlt_var] at hfl
    exact mem_assignDomFinset_iff.mpr (by rw [hfl]; rfl)
  · exfalso
    have hev : (parityClausesAux (incEdges G w) (charge w)).eval a = true := by
      rw [parityClausesAux_eval]; exact beq_iff_eq.mpr (hgood w hwr)
    have hce : c.eval a = true := List.all_eq_true.mp hev c hcw
    obtain ⟨lt, hlt, hlte⟩ := (Clause.eval_eq_true_iff c a).mp hce
    have hfl := (Clause.falsifiedBy_iff ρ c).mp hc_fal lt hlt
    have hsome : lt.var ∈ assignDomFinset ρ := mem_assignDomFinset_iff.mpr (by rw [hfl]; rfl)
    have hval := hagree lt.var hsome
    rw [hfl] at hval
    have ha_eq : a lt.var = !lt.sign := (Option.some.inj hval).symm
    dsimp only [Lit.eval] at hlte
    rw [ha_eq] at hlte
    cases lt.sign <;> simp at hlte

private theorem single_bad_parity_eq_not {G : TseitinGraph} {charge : Fin G.numV → Bool}
    (hodd : totalCharge G charge = true) {r : Fin G.numV} {a : Assignment G.numE}
    (hgood : ∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w) :
    parityAt G r a = !charge r := by
  by_contra heq
  have hcr : parityAt G r a = charge r := by
    cases hpa : parityAt G r a <;> cases hch : charge r <;> simp_all
  have hall : ∀ v : Fin G.numV, parityAt G v a = charge v := fun v =>
    if h : v = r then h ▸ hcr else hgood v h
  have hxor : totalCharge G charge = xorList (fun v => parityAt G v a) (List.finRange G.numV) := by
    dsimp only [totalCharge]
    congr 1; funext v; exact (hall v).symm
  rw [xor_parityAt_all_false, hodd] at hxor
  cases hxor

private theorem walkAvoids_flip_bad {G : TseitinGraph} {charge : Fin G.numV → Bool}
    (hodd : totalCharge G charge = true) {C : Finset (Fin G.numE)} {r r' : Fin G.numV}
    (hw : WalkAvoids G C r r') {a : Assignment G.numE}
    (hgood : ∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w) :
    ∃ a' : Assignment G.numE,
      (∀ e ∈ C, a' e = a e) ∧
      ∀ w : Fin G.numV, w ≠ r' → parityAt G w a' = charge w := by
  have hbad := single_bad_parity_eq_not hodd hgood
  obtain ⟨a', ha'C, ha'p⟩ := walkAvoids_flip hw a
  refine ⟨a', ha'C, fun w hne => ?_⟩
  rw [ha'p w]
  by_cases hwr : w = r
  · subst hwr
    simp only [decide_true, decide_eq_false hne, Bool.xor_false, Bool.true_xor, hbad, Bool.not_not]
  · simp only [decide_eq_false hwr, decide_eq_false hne, Bool.xor_false, Bool.false_xor]
    exact hgood w hwr

/-- **GTT18 Theorem 7 (`sd ≥ ec`):**
Any Spoiler winning strategy in the `k`-pebble Atserias–Dalmau game on an odd-charged connected
`tseitinCNF G charge` compiles into a visible edge Cops-Robber strategy `CopsWinEdgeGame G k`. -/
theorem tseitin_pebbleGame_implies_copsWinEdgeGame (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {k : Nat} (hwin : SpoilerWinsPebbleGame (tseitinCNF G charge) k) :
    CopsWinEdgeGame G k := by
  obtain ⟨rounds, hrounds⟩ := hwin
  have haux : ∀ (m : Nat) (ρ : PartialAssign G.numE) (r : Fin G.numV) (a : Assignment G.numE),
      spoilerWinPos (tseitinCNF G charge) k m ρ = true →
      (assignDomFinset ρ).card ≤ k →
      (∀ e ∈ assignDomFinset ρ, ρ e = some (a e)) →
      (∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w) →
      CopsWinEdgeGameAux G k (assignDomFinset ρ) r := by
    intro m
    induction m with
    | zero =>
        intro ρ r a hpos hcard hagree hgood
        dsimp only [spoilerWinPos] at hpos
        exact .caught (assignDomFinset ρ) r hcard
          (falsified_clause_forces_bad_vertex hagree hgood hpos)
    | succ m ih =>
        intro ρ r a hpos hcard hagree hgood
        rcases (spoilerWinPos_succ_eq_true_iff (tseitinCNF G charge) k m ρ).mp hpos with
          hfal | ⟨ρ', ⟨hcard', hsub⟩, e, hF, hT⟩
        · exact .caught (assignDomFinset ρ) r hcard
            (falsified_clause_forces_bad_vertex hagree hgood hfal)
        · let C₀ := assignDomFinset ρ'
          have hsubC : C₀ ⊆ assignDomFinset ρ := by
            intro v hv
            rw [mem_assignDomFinset_iff] at hv ⊢
            cases hrv : ρ' v with
            | none => rw [hrv] at hv; cases hv
            | some b => rw [hsub v b hrv]; rfl
          have hcard0 : C₀.card + 1 ≤ k := by
            dsimp only [C₀]
            rwa [assignDomFinset_card]
          refine .move (assignDomFinset ρ) C₀ r e hcard hsubC hcard0 ?_
          intro r' ⟨hw⟩
          obtain ⟨a', ha'C, ha'good⟩ := walkAvoids_flip_bad hodd hw hgood
          let b := a' e
          let ρnext := assignSet ρ' e b
          have hdom_next : assignDomFinset ρnext = insert e C₀ := by
            ext x
            rw [Finset.mem_insert, mem_assignDomFinset_iff]
            by_cases hxe : x = e
            · subst hxe; simp [ρnext, assignSet_self]
            · simp only [ρnext, assignSet_ne ρ' hxe, C₀]
              rw [← mem_assignDomFinset_iff]
              exact ⟨Or.inr, fun h => h.elim (fun he => absurd he hxe) id⟩
          have hcard_next : (assignDomFinset ρnext).card ≤ k := by
            rw [hdom_next]
            exact Nat.le_trans (Finset.card_insert_le e C₀) hcard0
          have hagree_next : ∀ x ∈ assignDomFinset ρnext, ρnext x = some (a' x) := by
            intro x hx
            by_cases hxe : x = e
            · subst hxe; simp [ρnext, assignSet_self, b]
            · rw [hdom_next, Finset.mem_insert] at hx
              have hx0 : x ∈ C₀ := hx.resolve_left hxe
              have hxρ' := mem_assignDomFinset_iff.mp hx0
              cases hrv : ρ' x with
              | none => rw [hrv] at hxρ'; cases hxρ'
              | some v =>
                  have hxρ := hagree x (hsubC hx0)
                  rw [hsub x v hrv] at hxρ
                  have hvv : v = a x := Option.some.inj hxρ
                  have hax := ha'C x hx0
                  rw [← hvv] at hax
                  simp only [ρnext, assignSet_ne ρ' hxe, hrv, hax]
          have hwin_next : spoilerWinPos (tseitinCNF G charge) k m ρnext = true := by
            cases hb : b with
            | false => dsimp only [ρnext]; rw [hb]; exact hF
            | true => dsimp only [ρnext]; rw [hb]; exact hT
          rw [← hdom_next]
          exact ih ρnext r' a' hwin_next hcard_next hagree_next ha'good
  intro r₀
  let other : List (Fin G.numV) := (List.finRange G.numV).filter fun w => decide (w ≠ r₀)
  have hprop : ∃ v₀, v₀ ∉ other := ⟨r₀, by simp [other]⟩
  obtain ⟨a₀, ha₀⟩ := connected_subcharge_sat G charge hconn other hprop
  have hgood₀ : ∀ w : Fin G.numV, w ≠ r₀ → parityAt G w a₀ = charge w := fun w hne => by
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at ha₀
    exact ha₀ w (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hne⟩)
  have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by
    ext x; simp [emptyAssign]
  have hcard0 : (assignDomFinset (emptyAssign G.numE)).card ≤ k := by
    rw [hdom0, Finset.card_empty]; exact Nat.zero_le k
  rw [← hdom0]
  exact haux rounds (emptyAssign G.numE) r₀ a₀ hrounds hcard0
    (fun _ h => by simp [hdom0] at h) hgood₀

private theorem compOf_eq_of_freeReach_mono {G : TseitinGraph} {C C₀ : Finset (Fin G.numE)}
    {r : Fin G.numV} (hsub : C₀ ⊆ C)
    (hmon : ∀ f : Fin G.numE, freeReachEdge G C₀ r f → freeReachEdge G C r f) :
    compOf G C₀ r = compOf G C r := by
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨hwalk⟩ := mem_compOf_iff.mp hw
    have hrec : ∀ u, WalkAvoids G C₀ r u → WalkAvoids G C r u := by
      intro u hu
      have hwalk' : ∀ x y, WalkAvoids G C₀ x y →
          x ∈ compOf G C r → WalkAvoids G C x y := by
        intro x y hxy hx
        induction hxy with
        | nil z => exact .nil z
        | @step x m y e he0 hpair _ ih =>
            have hfr0 : freeReachEdge G C₀ r e := by
              refine ⟨he0, x, mem_compOf_iff.mp (compOf_subset_of_subset hsub r hx), ?_⟩
              rcases hpair with h | h <;> simp [EdgeInc, h]
            have hfrC : freeReachEdge G C r e := hmon e hfr0
            have hmC : m ∈ compOf G C r := compOf_closed_edge hx hfrC.1 hpair
            exact .step e hfrC.1 hpair (ih hmC)
      exact hwalk' r u hu (self_mem_compOf G C r)
    exact mem_compOf_iff.mpr ⟨hrec w hwalk⟩
  · exact compOf_subset_of_subset hsub r

private theorem numV_pos_of_totalCharge {G : TseitinGraph} {charge : Fin G.numV → Bool}
    (hodd : totalCharge G charge = true) : 0 < G.numV := by
  by_contra hle
  have hz : G.numV = 0 := Nat.eq_zero_of_not_pos hle
  have hlen : (List.finRange G.numV).length = 0 := by rw [List.length_finRange, hz]
  have hnil : List.finRange G.numV = [] := List.eq_nil_of_length_eq_zero hlen
  have hf : totalCharge G charge = false := by
    dsimp only [totalCharge]; rw [hnil]; rfl
  rw [hodd] at hf; cases hf

/-- **GTT18 Theorem 7 / Consistency Half (`ec_mon` blocks `k`-Consistency):**
Any winning monotone visible edge Cops-Robber strategy `CopsWinMonEdgeGame G k` makes
`KConsistencyFamily (tseitinCNF G charge) k` empty whenever `G` is connected and odd-charged. -/
theorem copsWinMonEdgeGame_implies_no_kConsistency (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {k : Nat} (hwin : CopsWinMonEdgeGame G k) :
    IsEmpty (KConsistencyFamily (tseitinCNF G charge) k) := by
  refine ⟨fun H => ?_⟩
  let r₀ : Fin G.numV := ⟨0, numV_pos_of_totalCharge hodd⟩
  have haux : ∀ C r, CopsWinMonEdgeGameAux G k C r →
      ∀ ρ : PartialAssign G.numE, H.mem ρ → assignDomFinset ρ = C →
        resParity G charge ρ (compOf G C r) = true → False := by
    intro C r hw
    induction hw with
    | caught C r hc hcov =>
        intro ρ hρ hdom hpar
        have hsing : compOf G C r = {r} := by
          ext w
          rw [mem_compOf_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hwr⟩
            cases hwr with
            | nil _ => rfl
            | step e he hpair _ =>
                exfalso; apply he; apply hcov; rw [mem_incEdges_iff]
                rcases hpair with h | h <;> simp [EdgeInc, h]
          · intro h; rw [h]; exact ⟨.nil _⟩
        rw [hsing] at hpar
        have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he => by
          rw [← mem_assignDomFinset_iff, hdom]; exact hcov e he
        have hfal := falsified_clause_of_resParity_singleton hpar hcov'
        have hlc := H.locally_consistent hρ
        unfold LocallyConsistent at hlc
        rw [hlc] at hfal; cases hfal
    | move C C₀ r e hc hsub hlt hmon hnext ih =>
        intro ρ hρ hdom hpar
        let ρ₀ := subAssignFinset ρ C₀
        have hsub_assign : SubAssign ρ₀ ρ := subAssignFinset_subAssign ρ C₀
        have hρ₀ : H.mem ρ₀ := H.downward_closed hρ hsub_assign
        have hdom₀ : assignDomFinset ρ₀ = C₀ := by
          apply assignDomFinset_subAssignFinset
          rw [hdom]; exact hsub
        have hcard₀ : assignCard ρ₀ + 1 ≤ k := by
          rwa [← assignDomFinset_card, hdom₀]
        have hexρ' : ∃ ρ' : PartialAssign G.numE,
            H.mem ρ' ∧ assignDomFinset ρ' = insert e C₀ ∧
            ∀ g ∈ C₀, ρ' g = ρ g := by
          by_cases heC₀ : e ∈ C₀
          · refine ⟨ρ₀, hρ₀, ?_, fun g hg => ?_⟩
            · rw [hdom₀, Finset.insert_eq_of_mem heC₀]
            · simp only [ρ₀, subAssignFinset, hg, ↓reduceIte]
          · obtain ⟨b, hb⟩ := H.forth e hρ₀ hcard₀
            refine ⟨assignSet ρ₀ e b, hb, ?_, fun g hg => ?_⟩
            · ext x
              rw [Finset.mem_insert, mem_assignDomFinset_iff]
              by_cases hxe : x = e
              · subst hxe; simp [assignSet_self]
              · have hx0 : (ρ₀ x).isSome = true ↔ x ∈ C₀ := by
                  rw [← mem_assignDomFinset_iff, hdom₀]
                simp [assignSet_ne ρ₀ hxe, hx0, hxe]
            · have hge : g ≠ e := fun h => heC₀ (h ▸ hg)
              simp only [assignSet_ne ρ₀ hge, ρ₀, subAssignFinset, hg, ↓reduceIte]
        obtain ⟨ρ', hρ', hdom', hagree'⟩ := hexρ'
        have hcomp_eq : compOf G C₀ r = compOf G C r := compOf_eq_of_freeReach_mono hsub hmon
        have hbdry : ∀ f : Fin G.numE,
            ((G.endpoints f).1 ∈ compOf G C r ↔ (G.endpoints f).2 ∉ compOf G C r) →
            f ∈ C₀ := by
          intro f hcross
          by_contra hfC₀
          have h12 : (G.endpoints f).1 ∈ compOf G C r ∨ (G.endpoints f).2 ∈ compOf G C r := by
            by_cases h1 : (G.endpoints f).1 ∈ compOf G C r
            · exact Or.inl h1
            · exact Or.inr (by_contra fun h2 => h1 (hcross.mpr h2))
          have hfr0 : freeReachEdge G C₀ r f := by
            refine ⟨hfC₀, ?_⟩
            rcases h12 with h1 | h2
            · refine ⟨(G.endpoints f).1, mem_compOf_iff.mp (hcomp_eq ▸ h1), Or.inl rfl⟩
            · refine ⟨(G.endpoints f).2, mem_compOf_iff.mp (hcomp_eq ▸ h2), Or.inr rfl⟩
          have hfrC : freeReachEdge G C r f := hmon f hfr0
          exact hfrC.1 (crossing_edge_mem_of_compOf fun heq => by
            have : (G.endpoints f).1 ∈ compOf G C r ↔ (G.endpoints f).2 ∈ compOf G C r := by
              rw [heq]
            by_cases h1 : (G.endpoints f).1 ∈ compOf G C r
            · exact hcross.mp h1 (this.mp h1)
            · exact h1 (hcross.mpr (fun h2 => h1 (this.mpr h2))))
        have hpar' : resParity G charge ρ' (compOf G C₀ r) = true := by
          rw [hcomp_eq]
          have hcg : resParity G charge ρ' (compOf G C r) = resParity G charge ρ (compOf G C r) :=
            resParity_congr_boundary G charge fun f hf => hagree' f (hbdry f hf)
          rw [hcg]; exact hpar
        have hclosed : ∀ u ∈ compOf G C₀ r, compOf G (insert e C₀) u ⊆ compOf G C₀ r := by
          intro u hu w hw
          have hu' : WalkAvoids G C₀ r u := (mem_compOf_iff.mp hu).some
          have hw' : WalkAvoids G C₀ u w :=
            walkAvoids_mono (Finset.subset_insert e C₀) (mem_compOf_iff.mp hw).some
          exact mem_compOf_iff.mpr ⟨walkAvoids_trans hu' hw'⟩
        obtain ⟨r', hr'mem, hr'odd⟩ := exists_odd_compOf_subset hclosed hpar'
        exact ih r' (mem_compOf_iff.mp hr'mem) ρ' hρ' hdom' hr'odd
  have huniv : compOf G ∅ r₀ = Finset.univ := by
    ext v
    simp only [mem_compOf_iff, Finset.mem_univ, iff_true]
    exact ⟨walk_to_walkAvoids_empty (hconn r₀ v)⟩
  have hpar0 : resParity G charge (emptyAssign G.numE) (compOf G ∅ r₀) = true := by
    rw [huniv, resParity_univ]; exact hodd
  have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by
    ext x; simp [emptyAssign]
  exact haux ∅ r₀ (hwin r₀) (emptyAssign G.numE) H.emptyAssign_mem hdom0 hpar0

/-- **GTT18 Theorem 7 (`sd ≤ ec_mon`):**
Any winning monotone edge Cops-Robber strategy `CopsWinMonEdgeGame G (w + 1)` yields both
`SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1)` and `HasNarrowWidthRefutation (tseitinCNF G charge) w`. -/
theorem copsWinMonEdgeGame_implies_pebbleGame (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {w : Nat} (hwin : CopsWinMonEdgeGame G (w + 1)) :
    SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1) ∧
      HasNarrowWidthRefutation (tseitinCNF G charge) w := by
  have hemp := copsWinMonEdgeGame_implies_no_kConsistency G charge hconn hodd hwin
  have had := atserias_dalmau_width_duality (tseitinCNF G charge) w
  exact ⟨had.1.mp (had.2.1.mpr hemp), had.2.1.mpr hemp⟩

/-- **GTT18 Corollary 8 (Upper Half):**
If `TseitinHasMaxDeg G w` and `CopsWinMonEdgeGame G (w + 1)`, then `tseitinCNF G charge`
admits a `DAGResProof` of width at most `w`. -/
theorem tseitin_width_le_of_copsWinMonEdgeGame (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {w : Nat} (hdeg : TseitinHasMaxDeg G w) (hwin : CopsWinMonEdgeGame G (w + 1)) :
    ∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ w := by
  have hc : cnfWidth (tseitinCNF G charge) ≤ w := tseitinCNF_width_le G charge w hdeg
  have hnarrow := (copsWinMonEdgeGame_implies_pebbleGame G charge hconn hodd hwin).2
  exact (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hc).mp hnarrow

/-- **GTT18 Corollary 8 (Lower Half):**
Any `DAGResProof (tseitinCNF G charge)` of width at most `w` forces BOTH `TseitinHasMaxDeg G w`
and `CopsWinEdgeGame G (w + 1)`. -/
theorem tseitin_width_le_implies_maxDeg_and_copsWinEdgeGame (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {w : Nat} (π : DAGResProof (tseitinCNF G charge)) (hw : π.width ≤ w) :
    TseitinHasMaxDeg G w ∧ CopsWinEdgeGame G (w + 1) := by
  have hdeg := tseitin_dagRes_maxDeg_le_width G charge hconn π
  have hmax : TseitinHasMaxDeg G w := fun v => Nat.le_trans (hdeg v) hw
  have hnarrow : HasNarrowWidthRefutation (tseitinCNF G charge) w :=
    (hasNarrowWidthRefutation_iff _ _).mpr ⟨π, Nat.le_trans (narrowWidth_le_width π) hw⟩
  have hpeb := (atserias_dalmau_width_duality (tseitinCNF G charge) w).1.mp hnarrow
  exact ⟨hmax, tseitin_pebbleGame_implies_copsWinEdgeGame G charge hconn hodd hpeb⟩

/-- **GTT18 Theorem 9 (`iec ≤ nisd = Vs`):**
Every non-interactive Spoiler winning strategy `NISDSpoilerWins (tseitinCNF G charge) k`
(equivalently `ResConfigProof.varSpace ≤ k`) compiles into `CopsWinInvisEdgeGame G k`. -/
theorem nisdSpoilerWins_implies_copsWinInvisEdgeGame (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {k : Nat} (hwin : NISDSpoilerWins (tseitinCNF G charge) k) :
    CopsWinInvisEdgeGame G k := by
  obtain ⟨seq, hne, hcard, hno⟩ := hwin
  refine ⟨seq, hne, hcard, fun hsurv => hno ?_⟩
  cases seq with
  | nil => exact False.elim (hne rfl)
  | cons C₀ rest =>
      obtain ⟨r₀, hfree₀, hfrom₀⟩ := hsurv
      let other₀ : List (Fin G.numV) := (List.finRange G.numV).filter fun w => decide (w ≠ r₀)
      obtain ⟨a₀, ha₀⟩ := connected_subcharge_sat G charge hconn other₀ ⟨r₀, by simp [other₀]⟩
      have hgood₀ : ∀ w : Fin G.numV, w ≠ r₀ → parityAt G w a₀ = charge w := fun w hne => by
        simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at ha₀
        exact ha₀ w (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hne⟩)
      have hfrom : ∀ (tail : List (Finset (Fin G.numE))) (C_p : Finset (Fin G.numE))
          (r_p : Fin G.numV) (a_p : Assignment G.numE),
          (∀ w : Fin G.numV, w ≠ r_p → parityAt G w a_p = charge w) →
          InvisRobberSurvivesFrom G C_p r_p tail →
          NISDDuplicatorSurvivesFrom (tseitinCNF G charge) C_p (restrictToFinset a_p C_p) tail := by
        intro tail
        induction tail with
        | nil => intro _ _ _ _ _; exact trivial
        | cons C₁ ts ih =>
            intro Cp rp ap hgoodp hrob
            obtain ⟨r₁, ⟨hw⟩, hfree₁, hrest₁⟩ := hrob
            obtain ⟨a₁, ha₁C, ha₁good⟩ := walkAvoids_flip_bad hodd hw hgoodp
            refine ⟨restrictToFinset a₁ C₁, ?_, ?_, ?_, ih C₁ r₁ a₁ ha₁good hrest₁⟩
            · intro v
              by_cases hv : v ∈ C₁ <;> simp [restrictToFinset, hv]
            · exact locallyConsistent_restrict_of_single_bad ha₁good hfree₁
            · intro v hv_p hv_1
              have hvp1 : v ∈ Cp ∩ C₁ := Finset.mem_inter.mpr ⟨hv_p, hv_1⟩
              simp [restrictToFinset, hv_p, hv_1, ha₁C v hvp1]
      refine ⟨restrictToFinset a₀ C₀, ?_, ?_, hfrom rest C₀ r₀ a₀ hgood₀ hfrom₀⟩
      · intro v
        by_cases hv : v ∈ C₀ <;> simp [restrictToFinset, hv]
      · exact locallyConsistent_restrict_of_single_bad hgood₀ hfree₀

/-- **GTT18 Theorem 10 (`lec(G) = D(T(G, ϕ) ⊢)`):**
Lazy edge Cops-Robber win within `k` turns holds iff `tseitinCNF G charge` admits a Search
Decision Tree (`SearchDT`) of height at most `k` (and `DAGResProof` of depth at most `k`). -/
theorem lazyEdgeGame_iff_searchDTHeight (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (k : Nat) :
    CopsWinLazyEdgeGame G k ↔ HasSearchDTHeight (tseitinCNF G charge) k := by
  constructor
  · intro hwin
    let r₀ : Fin G.numV := ⟨0, numV_pos_of_totalCharge hodd⟩
    have haux : ∀ (m : Nat) (C : Finset (Fin G.numE)) (r : Fin G.numV),
        CopsWinLazyEdgeGameAux G C r m →
        ∀ ρ : PartialAssign G.numE, assignDomFinset ρ = C →
        resParity G charge ρ (compOf G C r) = true →
        ∃ d : DPLLTree G.numE, d.isValid (tseitinCNF G charge) ρ = true ∧ searchDTHeight d ≤ m := by
      intro m
      induction m with
      | zero =>
          intro C r hw ρ hdom hpar
          cases hw with
          | caught _ hcov =>
              have hsing : compOf G C r = {r} := by
                ext w; rw [mem_compOf_iff, Finset.mem_singleton]
                constructor
                · rintro ⟨hw⟩
                  cases hw with
                  | nil _ => rfl
                  | step e he hpair _ =>
                      exfalso; apply he; apply hcov; rw [mem_incEdges_iff]
                      rcases hpair with h | h <;> simp [EdgeInc, h]
                · intro h; rw [h]; exact ⟨.nil _⟩
              rw [hsing] at hpar
              have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he => by
                rw [← mem_assignDomFinset_iff, hdom]; exact hcov e he
              have hfal := falsified_clause_of_resParity_singleton hpar hcov'
              obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hfal
              exact ⟨.falsified c,
                by simp [DPLLTree.isValid, hc_mem, hc_fal], Nat.le_refl 0⟩
      | succ m ih =>
          intro C r hw ρ hdom hpar
          cases hw with
          | caught _ hcov =>
              have hsing : compOf G C r = {r} := by
                ext w; rw [mem_compOf_iff, Finset.mem_singleton]
                constructor
                · rintro ⟨hw⟩
                  cases hw with
                  | nil _ => rfl
                  | step e he hpair _ =>
                      exfalso; apply he; apply hcov; rw [mem_incEdges_iff]
                      rcases hpair with h | h <;> simp [EdgeInc, h]
                · intro h; rw [h]; exact ⟨.nil _⟩
              rw [hsing] at hpar
              have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he => by
                rw [← mem_assignDomFinset_iff, hdom]; exact hcov e he
              have hfal := falsified_clause_of_resParity_singleton hpar hcov'
              obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hfal
              exact ⟨.falsified c,
                by simp [DPLLTree.isValid, hc_mem, hc_fal], Nat.zero_le _⟩
          | step e hnext =>
              by_cases heC : e ∈ C
              · have hins : insert e C = C := Finset.insert_eq_of_mem heC
                have hnext' := hnext r ⟨.nil r⟩
                rw [hins] at hnext'
                obtain ⟨d, hd_val, hd_ht⟩ := ih C r hnext' ρ hdom hpar
                exact ⟨d, hd_val, Nat.le_trans hd_ht (Nat.le_succ m)⟩
              · have hnone : (ρ e).isNone = true := by
                  cases hre : ρ e with
                  | none => rfl
                  | some _ =>
                      exfalso; apply heC
                      rw [← hdom, mem_assignDomFinset_iff, hre]; rfl
                have hbdry : ∀ f : Fin G.numE,
                    ((G.endpoints f).1 ∈ compOf G C r ↔ (G.endpoints f).2 ∉ compOf G C r) →
                    f ≠ e := fun f hcross heq => by
                  subst heq
                  apply heC
                  exact crossing_edge_mem_of_compOf fun heq => by
                    by_cases h1 : (G.endpoints f).1 ∈ compOf G C r
                    · exact hcross.mp h1 (heq ▸ h1)
                    · exact h1 (hcross.mpr fun h2 => h1 (heq.symm ▸ h2))
                have hclosed : ∀ u ∈ compOf G C r, compOf G (insert e C) u ⊆ compOf G C r := by
                  intro u hu w hw
                  have hu' := (mem_compOf_iff.mp hu).some
                  have hw' := walkAvoids_mono (Finset.subset_insert e C) (mem_compOf_iff.mp hw).some
                  exact mem_compOf_iff.mpr ⟨walkAvoids_trans hu' hw'⟩
                have hdom_b : ∀ b : Bool, assignDomFinset (assignSet ρ e b) = insert e C := by
                  intro b; ext x
                  rw [Finset.mem_insert, mem_assignDomFinset_iff]
                  by_cases hxe : x = e
                  · subst hxe; simp [assignSet_self]
                  · simp [assignSet_ne ρ hxe, ← mem_assignDomFinset_iff, hdom, hxe]
                have hpar_b : ∀ b : Bool, resParity G charge (assignSet ρ e b) (compOf G C r) = true := by
                  intro b
                  have hcg := resParity_congr_boundary G charge
                    (ρ₁ := assignSet ρ e b) (ρ₂ := ρ) (S := compOf G C r)
                    (fun f hf => assignSet_ne ρ (hbdry f hf) b)
                  rw [hcg]; exact hpar
                obtain ⟨rF, hrFmem, hrFodd⟩ := exists_odd_compOf_subset hclosed (hpar_b false)
                obtain ⟨rT, hrTmem, hrTodd⟩ := exists_odd_compOf_subset hclosed (hpar_b true)
                obtain ⟨dF, hdF_val, hdF_ht⟩ :=
                  ih (insert e C) rF (hnext rF (mem_compOf_iff.mp hrFmem))
                    (assignSet ρ e false) (hdom_b false) hrFodd
                obtain ⟨dT, hdT_val, hdT_ht⟩ :=
                  ih (insert e C) rT (hnext rT (mem_compOf_iff.mp hrTmem))
                    (assignSet ρ e true) (hdom_b true) hrTodd
                refine ⟨.branch e dF dT, ?_, ?_⟩
                · simp only [DPLLTree.isValid, Bool.and_eq_true]
                  exact ⟨⟨hnone, hdF_val⟩, hdT_val⟩
                · dsimp only [searchDTHeight]; omega
    have huniv : compOf G ∅ r₀ = Finset.univ := by
      ext v; simp only [mem_compOf_iff, Finset.mem_univ, iff_true]
      exact ⟨walk_to_walkAvoids_empty (hconn r₀ v)⟩
    have hpar0 : resParity G charge (emptyAssign G.numE) (compOf G ∅ r₀) = true := by
      rw [huniv, resParity_univ]; exact hodd
    have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by
      ext x; simp [emptyAssign]
    obtain ⟨d, hd_val, hd_ht⟩ := haux k ∅ r₀ (hwin r₀) (emptyAssign G.numE) hdom0 hpar0
    exact ⟨⟨d, hd_val⟩, hd_ht⟩
  · rintro ⟨T, hT⟩ r₀
    have haux : ∀ (d : DPLLTree G.numE) (ρ : PartialAssign G.numE) (r : Fin G.numV)
        (a : Assignment G.numE) (m : Nat),
        d.isValid (tseitinCNF G charge) ρ = true →
        searchDTHeight d ≤ m →
        (∀ e ∈ assignDomFinset ρ, ρ e = some (a e)) →
        (∀ w : Fin G.numV, w ≠ r → parityAt G w a = charge w) →
        CopsWinLazyEdgeGameAux G (assignDomFinset ρ) r m := by
      intro d
      induction d with
      | falsified c =>
          intro ρ r a m hv _ hagree hgood
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
          have hfal : CNF.hasFalsifiedClause ρ (tseitinCNF G charge) = true :=
            List.any_eq_true.mpr ⟨c, hv.1, hv.2⟩
          exact .caught m (falsified_clause_forces_bad_vertex hagree hgood hfal)
      | branch e l r_sub ihL ihR =>
          intro ρ r a m hv hht hagree hgood
          dsimp only [searchDTHeight] at hht
          cases m with
          | zero => omega
          | succ m' =>
              simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
              obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
              refine .step e fun r' ⟨hw⟩ => ?_
              obtain ⟨a', ha'C, ha'good⟩ := walkAvoids_flip_bad hodd hw hgood
              let b := a' e
              let ρ' := assignSet ρ e b
              have hdom' : assignDomFinset ρ' = insert e (assignDomFinset ρ) := by
                ext x; rw [Finset.mem_insert, mem_assignDomFinset_iff]
                by_cases hxe : x = e
                · subst hxe; simp [ρ', assignSet_self]
                · simp [ρ', assignSet_ne ρ hxe, hxe]
              have hagree' : ∀ x ∈ assignDomFinset ρ', ρ' x = some (a' x) := by
                intro x hx
                by_cases hxe : x = e
                · subst hxe; simp [ρ', assignSet_self, b]
                · rw [hdom', Finset.mem_insert] at hx
                  have hx0 := hx.resolve_left hxe
                  have hxρ := hagree x hx0
                  have haa' := ha'C x hx0
                  simp [ρ', assignSet_ne ρ hxe, hxρ, haa']
              rw [← hdom']
              cases hb : b with
              | false =>
                  have hv' : l.isValid (tseitinCNF G charge) ρ' = true := by
                    dsimp only [ρ']; rw [hb]; exact hlv
                  exact ihL ρ' r' a' m' hv' (by omega) hagree' ha'good
              | true =>
                  have hv' : r_sub.isValid (tseitinCNF G charge) ρ' = true := by
                    dsimp only [ρ']; rw [hb]; exact hrv
                  exact ihR ρ' r' a' m' hv' (by omega) hagree' ha'good
    let other : List (Fin G.numV) := (List.finRange G.numV).filter fun w => decide (w ≠ r₀)
    obtain ⟨a₀, ha₀⟩ := connected_subcharge_sat G charge hconn other ⟨r₀, by simp [other]⟩
    have hgood₀ : ∀ w : Fin G.numV, w ≠ r₀ → parityAt G w a₀ = charge w := fun w hne => by
      simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at ha₀
      exact ha₀ w (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hne⟩)
    have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by ext x; simp [emptyAssign]
    rw [← hdom0]
    exact haux T.tree (emptyAssign G.numE) r₀ a₀ k T.valid hT
      (fun _ h => by simp [hdom0] at h) hgood₀

/-! ### Out-of-Component Lazy Pruning (`[GTT18-E4]`) & Repaired `Corollary 11` (`[GTT18-E3]`) -/

private theorem compOf_congr_inc {G : TseitinGraph} {C₁ C₂ : Finset (Fin G.numE)}
    {r : Fin G.numV}
    (hcongr : ∀ f : Fin G.numE,
      ((G.endpoints f).1 ∈ compOf G C₁ r ∨ (G.endpoints f).2 ∈ compOf G C₁ r) →
      (f ∈ C₁ ↔ f ∈ C₂)) :
    compOf G C₁ r = compOf G C₂ r := by
  have hwalk12 : ∀ {w : Fin G.numV}, WalkAvoids G C₁ r w → WalkAvoids G C₂ r w := by
    intro w hw
    have hgen : ∀ x y, WalkAvoids G C₁ x y → x ∈ compOf G C₁ r → WalkAvoids G C₂ x y := by
      intro x y hxy hx
      induction hxy with
      | nil z => exact .nil z
      | @step x m y e he1 hpair _ ih =>
          have hinc : (G.endpoints e).1 ∈ compOf G C₁ r ∨ (G.endpoints e).2 ∈ compOf G C₁ r := by
            rcases hpair with h | h <;> simp [h, hx]
          have he2 : e ∉ C₂ := fun hm => he1 ((hcongr e hinc).mpr hm)
          exact .step e he2 hpair (ih (compOf_closed_edge hx he1 hpair))
    exact hgen r w hw (self_mem_compOf G C₁ r)
  have hwalk21 : ∀ {w : Fin G.numV}, WalkAvoids G C₂ r w → WalkAvoids G C₁ r w := by
    intro w hw
    have hgen : ∀ x y, WalkAvoids G C₂ x y → x ∈ compOf G C₁ r → WalkAvoids G C₁ x y := by
      intro x y hxy hx
      induction hxy with
      | nil z => exact .nil z
      | @step x m y e he2 hpair _ ih =>
          have hinc : (G.endpoints e).1 ∈ compOf G C₁ r ∨ (G.endpoints e).2 ∈ compOf G C₁ r := by
            rcases hpair with h | h <;> simp [h, hx]
          have he1 : e ∉ C₁ := fun hm => he2 ((hcongr e hinc).mp hm)
          exact .step e he1 hpair (ih (compOf_closed_edge hx he1 hpair))
    exact hgen r w hw (self_mem_compOf G C₁ r)
  ext w
  rw [mem_compOf_iff, mem_compOf_iff]
  exact ⟨fun ⟨h⟩ => ⟨hwalk12 h⟩, fun ⟨h⟩ => ⟨hwalk21 h⟩⟩

private theorem lazyWin_congr_out_of_comp {G : TseitinGraph} {k : Nat}
    {C₁ C₂ : Finset (Fin G.numE)} {r : Fin G.numV}
    (hwin : CopsWinLazyEdgeGameAux G C₁ r k)
    (hcongr : ∀ f : Fin G.numE,
      ((G.endpoints f).1 ∈ compOf G C₁ r ∨ (G.endpoints f).2 ∈ compOf G C₁ r) →
      (f ∈ C₁ ↔ f ∈ C₂)) :
    CopsWinLazyEdgeGameAux G C₂ r k := by
  induction k generalizing C₁ C₂ r with
  | zero =>
      cases hwin with
      | caught _ hcov =>
          refine .caught 0 fun e he => ?_
          have hr : r ∈ compOf G C₁ r := self_mem_compOf G C₁ r
          have hinc : (G.endpoints e).1 ∈ compOf G C₁ r ∨ (G.endpoints e).2 ∈ compOf G C₁ r := by
            rcases mem_incEdges_iff.mp he with h | h <;> simp [h, hr]
          exact (hcongr e hinc).mp (hcov e he)
  | succ k ih =>
      cases hwin with
      | caught _ hcov =>
          refine .caught (k + 1) fun e he => ?_
          have hr : r ∈ compOf G C₁ r := self_mem_compOf G C₁ r
          have hinc : (G.endpoints e).1 ∈ compOf G C₁ r ∨ (G.endpoints e).2 ∈ compOf G C₁ r := by
            rcases mem_incEdges_iff.mp he with h | h <;> simp [h, hr]
          exact (hcongr e hinc).mp (hcov e he)
      | step e hnext =>
          by_cases huseful :
              e ∉ C₁ ∧ ((G.endpoints e).1 ∈ compOf G C₁ r ∨ (G.endpoints e).2 ∈ compOf G C₁ r)
          · refine .step e fun r' hr' => ?_
            have hr'1 : r' ∈ compOf G C₁ r := by
              rw [compOf_congr_inc hcongr]
              exact mem_compOf_iff.mpr hr'
            have hr'mem : Nonempty (WalkAvoids G C₁ r r') := mem_compOf_iff.mp hr'1
            refine ih (hnext r' hr'mem) fun f hf => ?_
            have hsub1 : compOf G (insert e C₁) r' ⊆ compOf G C₁ r := fun w hw => by
              have h1 := mem_compOf_iff.mp hr'1
              have h2 := walkAvoids_mono (Finset.subset_insert e C₁) (mem_compOf_iff.mp hw).some
              exact mem_compOf_iff.mpr ⟨walkAvoids_trans h1.some h2⟩
            have hf1 : (G.endpoints f).1 ∈ compOf G C₁ r ∨ (G.endpoints f).2 ∈ compOf G C₁ r :=
              hf.elim (fun h => Or.inl (hsub1 h)) (fun h => Or.inr (hsub1 h))
            simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hfC)
              · exact Or.inl rfl
              · exact Or.inr ((hcongr f hf1).mp hfC)
            · rintro (rfl | hfC)
              · exact Or.inl rfl
              · exact Or.inr ((hcongr f hf1).mpr hfC)
          · have hcongr_ins : ∀ f : Fin G.numE,
                ((G.endpoints f).1 ∈ compOf G (insert e C₁) r ∨
                 (G.endpoints f).2 ∈ compOf G (insert e C₁) r) →
                (f ∈ insert e C₁ ↔ f ∈ C₂) := by
              intro f hf
              have hf1 : (G.endpoints f).1 ∈ compOf G C₁ r ∨ (G.endpoints f).2 ∈ compOf G C₁ r := by
                have hsub := compOf_subset_of_subset (Finset.subset_insert e C₁) r
                exact hf.elim (fun h => Or.inl (hsub h)) (fun h => Or.inr (hsub h))
              by_cases hfe : f = e
              · subst hfe
                by_cases heC : f ∈ C₁
                · simp [Finset.mem_insert, heC, (hcongr f hf1).mp heC]
                · exfalso; exact huseful ⟨heC, hf1⟩
              · simp [Finset.mem_insert, hfe, hcongr f hf1]
            exact copsWinLazyEdgeGameAux_mono (Nat.le_succ k)
              (ih (hnext r ⟨.nil r⟩) hcongr_ins)

/-- Computable Boolean check for pruned lazy edge Cops-Robber win (`hasLazyWinBool G C r k`):
every move places a fresh edge `e ∉ C` incident to `compOf G C r`. -/
def hasLazyWinBool (G : TseitinGraph) :
    Nat → Finset (Fin G.numE) → Fin G.numV → Bool
  | 0, C, r => (incEdges G r).all (fun e => decide (e ∈ C))
  | k' + 1, C, r =>
      (incEdges G r).all (fun e => decide (e ∈ C)) ||
      (List.finRange G.numE).any fun e =>
        decide (e ∉ C) &&
        decide ((G.endpoints e).1 ∈ compOf G C r || (G.endpoints e).2 ∈ compOf G C r) &&
        (List.finRange G.numV).all fun r' =>
          !(decide (r' ∈ compOf G C r)) || hasLazyWinBool G k' (insert e C) r'

private theorem hasLazyWinBool_mono {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (hb : hasLazyWinBool G k₁ C r = true) : hasLazyWinBool G k₂ C r = true := by
  induction k₁ generalizing C r k₂ with
  | zero =>
      cases k₂ with
      | zero => exact hb
      | succ k₂' =>
          dsimp only [hasLazyWinBool] at hb ⊢
          rw [hb, Bool.true_or]
  | succ k₁ ih =>
      cases k₂ with
      | zero => omega
      | succ k₂' =>
          dsimp only [hasLazyWinBool] at hb ⊢
          rw [Bool.or_eq_true] at hb ⊢
          rcases hb with hcov | hmove
          · exact Or.inl hcov
          · right
            rw [List.any_eq_true] at hmove ⊢
            obtain ⟨e, he_mem, he_ok⟩ := hmove
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at he_ok ⊢
            refine ⟨e, he_mem, he_ok.1, fun r' hr' => ?_⟩
            rcases he_ok.2 r' hr' with hnot | hrec
            · exact Or.inl hnot
            · exact Or.inr (ih (Nat.le_of_succ_le_succ hle) hrec)

private theorem hasLazyWinBool_of_aux {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} {k : Nat} (hw : CopsWinLazyEdgeGameAux G C r k) :
    hasLazyWinBool G k C r = true := by
  induction k generalizing C r with
  | zero =>
      cases hw with
      | caught _ hcov =>
          dsimp only [hasLazyWinBool]
          rw [List.all_eq_true]
          exact fun e he => decide_eq_true (hcov e he)
  | succ k ih =>
      cases hw with
      | caught _ hcov =>
          dsimp only [hasLazyWinBool]
          rw [Bool.or_eq_true, List.all_eq_true]
          exact Or.inl fun e he => decide_eq_true (hcov e he)
      | step e hnext =>
          by_cases huseful :
              e ∉ C ∧ ((G.endpoints e).1 ∈ compOf G C r ∨ (G.endpoints e).2 ∈ compOf G C r)
          · dsimp only [hasLazyWinBool]
            rw [Bool.or_eq_true]; right
            refine List.any_eq_true.mpr ⟨e, List.mem_finRange e, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            refine ⟨⟨huseful.1, ?_⟩, fun r' _ => ?_⟩
            · rcases huseful.2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr h2
            · by_cases hr' : r' ∈ compOf G C r
              · exact Or.inr (ih (hnext r' (mem_compOf_iff.mp hr')))
              · exact Or.inl hr'
          · have hcongr : ∀ f : Fin G.numE,
                ((G.endpoints f).1 ∈ compOf G (insert e C) r ∨
                 (G.endpoints f).2 ∈ compOf G (insert e C) r) →
                (f ∈ insert e C ↔ f ∈ C) := by
              intro f hf
              have hf1 : (G.endpoints f).1 ∈ compOf G C r ∨ (G.endpoints f).2 ∈ compOf G C r := by
                have hsub := compOf_subset_of_subset (Finset.subset_insert e C) r
                exact hf.elim (fun h => Or.inl (hsub h)) (fun h => Or.inr (hsub h))
              by_cases hfe : f = e
              · subst hfe
                by_cases heC : f ∈ C
                · simp [Finset.mem_insert, heC]
                · exact False.elim (huseful ⟨heC, hf1⟩)
              · simp [Finset.mem_insert, hfe]
            have hcur := lazyWin_congr_out_of_comp (hnext r ⟨.nil r⟩) hcongr
            exact hasLazyWinBool_mono (Nat.le_succ k) (ih hcur)

private def lazyFindEdge (G : TseitinGraph) (C : Finset (Fin G.numE)) (r : Fin G.numV)
    (k : Nat) : Option (Fin G.numE) :=
  (List.finRange G.numE).find? fun e =>
    decide (e ∉ C) &&
    decide ((G.endpoints e).1 ∈ compOf G C r || (G.endpoints e).2 ∈ compOf G C r) &&
    (List.finRange G.numV).all fun r' =>
      !(decide (r' ∈ compOf G C r)) || hasLazyWinBool G k (insert e C) r'

private def collectLazyOrder (G : TseitinGraph) :
    Nat → Finset (Fin G.numE) → Fin G.numV → List (Fin G.numE)
  | 0, _, _ => []
  | k + 1, C, r =>
      if (incEdges G r).all (fun e => decide (e ∈ C)) then []
      else
        match lazyFindEdge G C r k with
        | none => []
        | some e =>
            let u := (G.endpoints e).1
            let v := (G.endpoints e).2
            let l1 := collectLazyOrder G k (insert e C) u
            let l2 := if v ∈ compOf G (insert e C) u then [] else collectLazyOrder G k (insert e C) v
            l1 ++ l2 ++ [e]

private theorem split_compOf_of_edge {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {r : Fin G.numV} {e : Fin G.numE}
    (heC : e ∉ C) (hinc : (G.endpoints e).1 ∈ compOf G C r ∨ (G.endpoints e).2 ∈ compOf G C r) :
    let u := (G.endpoints e).1
    let v := (G.endpoints e).2
    compOf G C r = compOf G (insert e C) u ∪ compOf G (insert e C) v := by
  intro u v
  have huC : u ∈ compOf G C r := by
    rcases hinc with h1 | h2
    · exact h1
    · exact compOf_closed_edge h2 heC (Or.inr Prod.mk.eta.symm)
  have hvC : v ∈ compOf G C r := compOf_closed_edge huC heC (Or.inl Prod.mk.eta.symm)
  apply Finset.Subset.antisymm
  · intro w hw
    have huw : WalkAvoids G C u w :=
      (mem_compOf_iff.mp ((compOf_eq_of_mem huC) ▸ hw)).some
    have hsplit : ∀ x y, WalkAvoids G C x y →
        WalkAvoids G (insert e C) x y ∨
          (WalkAvoids G (insert e C) u y ∨ WalkAvoids G (insert e C) v y) := by
      intro x y hxy
      induction hxy with
      | nil z => exact Or.inl (.nil z)
      | @step x m y f hf hpair _ ih =>
          by_cases hfe : f = e
          · subst hfe
            have hm_uv : m = u ∨ m = v := by
              rcases hpair with h | h <;> [exact Or.inr (congrArg Prod.snd h).symm;
                exact Or.inl (congrArg Prod.fst h).symm]
            rcases ih with hm_y | huv_y
            · right
              rcases hm_uv with rfl | rfl
              · exact Or.inl hm_y
              · exact Or.inr hm_y
            · exact Or.inr huv_y
          · have hf' : f ∉ insert e C := fun h =>
              (Finset.mem_insert.mp h).elim hfe hf
            rcases ih with hm_y | huv_y
            · exact Or.inl (.step f hf' hpair hm_y)
            · exact Or.inr huv_y
    rw [Finset.mem_union, mem_compOf_iff, mem_compOf_iff]
    rcases hsplit u w huw with h | h | h
    · exact Or.inl ⟨h⟩
    · exact Or.inl ⟨h⟩
    · exact Or.inr ⟨h⟩
  · refine Finset.union_subset ?_ ?_
    · intro w hw
      have h1 := (mem_compOf_iff.mp huC).some
      have h2 := walkAvoids_mono (Finset.subset_insert e C) (mem_compOf_iff.mp hw).some
      exact mem_compOf_iff.mpr ⟨walkAvoids_trans h1 h2⟩
    · intro w hw
      have h1 := (mem_compOf_iff.mp hvC).some
      have h2 := walkAvoids_mono (Finset.subset_insert e C) (mem_compOf_iff.mp hw).some
      exact mem_compOf_iff.mpr ⟨walkAvoids_trans h1 h2⟩

private theorem collectLazyOrder_spec {G : TseitinGraph} :
    ∀ (k : Nat) (C : Finset (Fin G.numE)) (r : Fin G.numV),
      (collectLazyOrder G k C r).Nodup ∧
      ∀ f ∈ collectLazyOrder G k C r,
        f ∉ C ∧ (G.endpoints f).1 ∈ compOf G C r ∧ (G.endpoints f).2 ∈ compOf G C r := by
  intro k
  induction k with
  | zero =>
      intro C r; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | succ k ih =>
      intro C r
      dsimp only [collectLazyOrder]
      split_ifs
      · exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      · cases hfind : lazyFindEdge G C r k with
        | none => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
        | some e =>
            have hpred := List.find?_some (p := fun e =>
              decide (e ∉ C) &&
              decide ((G.endpoints e).1 ∈ compOf G C r || (G.endpoints e).2 ∈ compOf G C r) &&
              (List.finRange G.numV).all fun r' =>
                !(decide (r' ∈ compOf G C r)) || hasLazyWinBool G k (insert e C) r') hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hpred
            have heC : e ∉ C := hpred.1.1
            have hinc : (G.endpoints e).1 ∈ compOf G C r ∨ (G.endpoints e).2 ∈ compOf G C r :=
              hpred.1.2
            have huC : (G.endpoints e).1 ∈ compOf G C r := by
              rcases hinc with h1 | h2
              · exact h1
              · exact compOf_closed_edge h2 heC (Or.inr Prod.mk.eta.symm)
            have hvC : (G.endpoints e).2 ∈ compOf G C r :=
              compOf_closed_edge huC heC (Or.inl Prod.mk.eta.symm)
            obtain ⟨hnd1, hmem1⟩ := ih (insert e C) (G.endpoints e).1
            obtain ⟨hnd2, hmem2⟩ := ih (insert e C) (G.endpoints e).2
            have hsub_u : compOf G (insert e C) (G.endpoints e).1 ⊆ compOf G C r := fun w hw =>
              mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp huC).some
                (walkAvoids_mono (Finset.subset_insert e C) (mem_compOf_iff.mp hw).some)⟩
            have hsub_v : compOf G (insert e C) (G.endpoints e).2 ⊆ compOf G C r := fun w hw =>
              mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp hvC).some
                (walkAvoids_mono (Finset.subset_insert e C) (mem_compOf_iff.mp hw).some)⟩
            dsimp only
            by_cases hvu : (G.endpoints e).2 ∈ compOf G (insert e C) (G.endpoints e).1
            · simp only [hvu, ↓reduceIte, List.append_nil]
              refine ⟨List.nodup_append.mpr ⟨hnd1, List.nodup_singleton e, ?_⟩, fun f hf => ?_⟩
              · intro f hf1 g hg2 heq
                rw [List.mem_singleton.mp hg2] at heq
                subst heq
                exact (hmem1 f hf1).1 (Finset.mem_insert_self f C)
              · rcases List.mem_append.mp hf with hf1 | hfe
                · obtain ⟨hf_nins, hf_1, hf_2⟩ := hmem1 f hf1
                  exact ⟨fun hc => hf_nins (Finset.mem_insert_of_mem hc), hsub_u hf_1, hsub_u hf_2⟩
                · rw [List.mem_singleton.mp hfe]
                  exact ⟨heC, huC, hvC⟩
            · simp only [hvu, ↓reduceIte]
              have hdisj_comp : ∀ w,
                  w ∈ compOf G (insert e C) (G.endpoints e).1 →
                  w ∉ compOf G (insert e C) (G.endpoints e).2 := by
                intro w hw1 hw2
                apply hvu
                have heq_w : compOf G (insert e C) w = compOf G (insert e C) (G.endpoints e).1 :=
                  compOf_eq_of_mem hw1
                exact heq_w ▸ mem_compOf_iff.mpr ⟨walkAvoids_symm (mem_compOf_iff.mp hw2).some⟩
              have hnd12 : (collectLazyOrder G k (insert e C) (G.endpoints e).1 ++
                  collectLazyOrder G k (insert e C) (G.endpoints e).2).Nodup := by
                refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
                intro f hf1 g hg2 heq
                subst heq
                exact hdisj_comp _ (hmem1 f hf1).2.1 (hmem2 f hg2).2.1
              refine ⟨List.nodup_append.mpr ⟨hnd12, List.nodup_singleton e, ?_⟩, fun f hf => ?_⟩
              · intro f hf12 g hg2 heq
                rw [List.mem_singleton.mp hg2] at heq
                subst heq
                rcases List.mem_append.mp hf12 with h1 | h2
                · exact (hmem1 f h1).1 (Finset.mem_insert_self f C)
                · exact (hmem2 f h2).1 (Finset.mem_insert_self f C)
              · rcases List.mem_append.mp hf with h12 | hfe
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨hf_nins, hf_1, hf_2⟩ := hmem1 f h1
                    exact ⟨fun hc => hf_nins (Finset.mem_insert_of_mem hc), hsub_u hf_1, hsub_u hf_2⟩
                  · obtain ⟨hf_nins, hf_1, hf_2⟩ := hmem2 f h2
                    exact ⟨fun hc => hf_nins (Finset.mem_insert_of_mem hc), hsub_v hf_1, hsub_v hf_2⟩
                · rw [List.mem_singleton.mp hfe]
                  exact ⟨heC, huC, hvC⟩

private def dpllDescOrdered {n : Nat} (π : VarOrder n) : PartialAssign n → DPLLTree n → Prop
  | _, .falsified _ => True
  | ρ, .branch v l r =>
      (∀ u : Fin n, (ρ u).isSome = true → (π.toFun v).val < (π.toFun u).val) ∧
      dpllDescOrdered π (assignSet ρ v false) l ∧
      dpllDescOrdered π (assignSet ρ v true) r

private theorem dpllToTreeRes_root_vars_dom {n : Nat} {cnf : CNF n} {d : DPLLTree n}
    {ρ : PartialAssign n} (hv : d.isValid cnf ρ = true) :
    ∀ lt ∈ (dpllToTreeRes d ρ).rootClause, (ρ lt.var).isSome = true := by
  intro lt hlt
  have hfal := (dpllToTreeRes_valid d ρ hv).2
  have hfl := (Clause.falsifiedBy_iff ρ _).mp hfal lt hlt
  rw [hfl]; rfl

private theorem dpMinLitElimSteps_append_local {n : Nat} (π : VarOrder n)
    (p : List (Clause n)) (xs ys : List (DAGResStep n)) :
    dpMinLitElimSteps π p (xs ++ ys) =
      (dpMinLitElimSteps π p xs &&
        dpMinLitElimSteps π (p ++ xs.map DAGResStep.clause) ys) := by
  induction xs generalizing p with
  | nil => simp [dpMinLitElimSteps]
  | cons x xs' ihx =>
      simp only [List.cons_append, dpMinLitElimSteps, ihx, Bool.and_assoc, List.map_cons]
      have hassoc : p ++ (x.clause :: xs'.map DAGResStep.clause) =
          (p ++ [x.clause]) ++ xs'.map DAGResStep.clause := by simp
      rw [hassoc]

private theorem dpMinLitElimSteps_shift_local {n : Nat} (π : VarOrder n)
    (pref p : List (Clause n)) (xs : List (DAGResStep n))
    (hdp : dpMinLitElimSteps π p xs = true) :
    dpMinLitElimSteps π (pref ++ p) (xs.map (shiftDAGStep pref.length)) = true := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs' ihx =>
      simp only [dpMinLitElimSteps, Bool.and_eq_true] at hdp
      simp only [List.map_cons, dpMinLitElimSteps, Bool.and_eq_true]
      let pp := pref ++ p
      refine ⟨?_, ?_⟩
      · cases x with
        | axiomClause _ => rfl
        | weaken idx cl =>
            dsimp only [dpMinLitElimStep] at hdp ⊢
            cases hg : p[idx]? with
            | none => rw [hg] at hdp; cases hdp.1
            | some c₀ =>
                rw [hg] at hdp
                have hg' : pp[pref.length + idx]? = some c₀ := by
                  dsimp only [pp]
                  rw [List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left]; exact hg
                dsimp only [shiftDAGStep, dpMinLitElimStep]
                change (match pp[pref.length + idx]? with
                  | none => false
                  | some c0 => c0.all (fun lt => decide (lt ∈ cl)) &&
                      cl.all (fun lt => decide (lt ∈ c0))) = true
                rw [hg']; exact hdp.1
        | resolve w iL iR cl =>
            dsimp only [dpMinLitElimStep] at hdp ⊢
            cases hL : p[iL]? with
            | none => rw [hL] at hdp; cases hdp.1
            | some cL =>
                cases hR : p[iR]? with
                | none => rw [hL, hR] at hdp; cases hdp.1
                | some cR =>
                    rw [hL, hR] at hdp
                    have hL' : pp[pref.length + iL]? = some cL := by
                      dsimp only [pp]
                      rw [List.getElem?_append_right (Nat.le_add_right _ _),
                        Nat.add_sub_cancel_left]; exact hL
                    have hR' : pp[pref.length + iR]? = some cR := by
                      dsimp only [pp]
                      rw [List.getElem?_append_right (Nat.le_add_right _ _),
                        Nat.add_sub_cancel_left]; exact hR
                    dsimp only [shiftDAGStep, dpMinLitElimStep]
                    change (match pp[pref.length + iL]?, pp[pref.length + iR]? with
                      | some cL, some cR => _ | _, _ => false) = true
                    rw [hL', hR']; exact hdp.1
      · have hnxt := ihx (p ++ [x.clause]) hdp.2
        have hcl : (shiftDAGStep pref.length x).clause = x.clause := by cases x <;> rfl
        rw [hcl, List.append_assoc]
        exact hnxt

private theorem treeResToDAGSteps_last_clause {n : Nat} (t : TreeResTree n) :
    treeResToDAGSteps t ≠ [] ∧
      let xs := (treeResToDAGSteps t).map DAGResStep.clause
      xs[(treeResToDAGSteps t).length - 1]? = some t.rootClause := by
  have hne := treeResToDAGSteps_ne_nil t
  have hpos := List.length_pos_of_ne_nil hne
  have hlen : (treeResToDAGSteps t).length - 1 <
      ((treeResToDAGSteps t).map DAGResStep.clause).length := by
    rw [List.length_map]; omega
  refine ⟨hne, ?_⟩
  dsimp only
  rw [List.getElem?_eq_getElem hlen, List.getElem_map, ← List.getLast_eq_getElem hne]
  have hcl : ∀ u : TreeResTree n,
      ((treeResToDAGSteps u).getLast (treeResToDAGSteps_ne_nil u)).clause = u.rootClause := by
    intro u
    cases u with
    | leaf _ => rfl
    | resolve _ _ l r => simp [treeResToDAGSteps]; rfl
  exact congrArg some (hcl t)

private theorem dpllToTreeRes_dpOrdered {n : Nat} {cnf : CNF n} (π : VarOrder n) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n),
      d.isValid cnf ρ = true →
      dpllDescOrdered π ρ d →
      dpMinLitElimSteps π [] (treeResToDAGSteps (dpllToTreeRes d ρ)) = true := by
  intro d
  induction d with
  | falsified c =>
      intro ρ _ _
      simp [dpllToTreeRes, treeResToDAGSteps, dpMinLitElimSteps, dpMinLitElimStep]
  | branch v l r ihL ihR =>
      intro ρ hv hord
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      obtain ⟨hv_lt, hordL, hordR⟩ := hord
      dsimp only [dpllToTreeRes]
      by_cases h0 : ⟨v, true⟩ ∈ (dpllToTreeRes l (assignSet ρ v false)).rootClause
      · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ⟨v, false⟩ ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause
        · simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let t₀ := dpllToTreeRes l (assignSet ρ v false)
          let t₁ := dpllToTreeRes r (assignSet ρ v true)
          let c := t₀.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                   t₁.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
          let sL := treeResToDAGSteps t₀
          let sR := treeResToDAGSteps t₁
          have hL_dp := ihL (assignSet ρ v false) hlv hordL
          have hR_dp := ihR (assignSet ρ v true) hrv hordR
          dsimp only [treeResToDAGSteps]
          change dpMinLitElimSteps π []
            (sL ++ sR.map (shiftDAGStep sL.length) ++
              [.resolve v (sL.length - 1) (sL.length + sR.length - 1) c]) = true
          rw [dpMinLitElimSteps_append_local, dpMinLitElimSteps_append_local,
            Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨hL_dp, ?_⟩, ?_⟩
          · rw [List.nil_append]
            have hsh := dpMinLitElimSteps_shift_local π (sL.map DAGResStep.clause) [] sR hR_dp
            rw [List.append_nil, List.length_map] at hsh
            exact hsh
          · simp only [dpMinLitElimSteps, Bool.and_true, List.nil_append]
            let prev := (sL ++ sR.map (shiftDAGStep sL.length)).map DAGResStep.clause
            change dpMinLitElimStep π prev
              (.resolve v (sL.length - 1) (sL.length + sR.length - 1) c) = true
            have hspecL := treeResToDAGSteps_last_clause t₀
            have hspecR := treeResToDAGSteps_last_clause t₁
            have hposL : 0 < sL.length := List.length_pos_of_ne_nil hspecL.1
            have hposR : 0 < sR.length := List.length_pos_of_ne_nil hspecR.1
            have hiL_lt : sL.length - 1 < (sL.map DAGResStep.clause).length := by
              rw [List.length_map]; omega
            have hgetL : prev[sL.length - 1]? = some t₀.rootClause := by
              dsimp only [prev]
              rw [List.map_append, List.getElem?_append_left hiL_lt]
              exact hspecL.2
            have hgetR : prev[sL.length + sR.length - 1]? = some t₁.rootClause := by
              dsimp only [prev]
              rw [List.map_append,
                List.getElem?_append_right (by rw [List.length_map]; omega),
                List.length_map]
              have hsub_eq : sL.length + sR.length - 1 - sL.length = sR.length - 1 := by omega
              rw [hsub_eq, List.map_map]
              have hmap : sR.map (DAGResStep.clause ∘ shiftDAGStep sL.length) =
                  sR.map DAGResStep.clause := by
                congr 1; funext s; cases s <;> rfl
              rw [hmap]
              exact hspecR.2
            dsimp only [dpMinLitElimStep]
            rw [hgetL, hgetR]
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · dsimp only [exactResValid]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨h0, h1⟩, ?_⟩, ?_⟩, ?_⟩
              · intro lt hlt
                by_cases heq : lt = ⟨v, true⟩
                · exact Or.inl heq
                · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
              · intro lt hlt
                by_cases heq : lt = ⟨v, false⟩
                · exact Or.inl heq
                · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
              · intro lt hlt
                rcases List.mem_append.mp hlt with hL' | hR'
                · obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hL'
                  exact Or.inl ⟨of_decide_eq_true hl2, hl1⟩
                · obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hR'
                  exact Or.inr ⟨of_decide_eq_true hr2, hr1⟩
            · intro lt hlt
              have hdom := dpllToTreeRes_root_vars_dom hlv lt hlt
              by_cases hlv_eq : lt.var = v
              · rw [hlv_eq]
              · rw [assignSet_ne ρ hlv_eq] at hdom
                exact Nat.le_of_lt (hv_lt lt.var hdom)
            · intro lt hlt
              have hdom := dpllToTreeRes_root_vars_dom hrv lt hlt
              by_cases hrv_eq : lt.var = v
              · rw [hrv_eq]
              · rw [assignSet_ne ρ hrv_eq] at hdom
                exact Nat.le_of_lt (hv_lt lt.var hdom)
            · intro lt hlt
              rcases List.mem_append.mp hlt with hL' | hR'
              · obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hL'
                have hne_lt : lt ≠ ⟨v, true⟩ := of_decide_eq_true hl2
                have hfal0 := (dpllToTreeRes_valid l (assignSet ρ v false) hlv).2
                have hfl := (Clause.falsifiedBy_iff (assignSet ρ v false) _).mp hfal0 lt hl1
                by_cases heqv : lt.var = v
                · exfalso
                  rw [heqv, assignSet_self] at hfl
                  have hsign : lt.sign = true := by
                    have := Option.some.inj hfl
                    cases hs : lt.sign <;> simp [hs] at this; rfl
                  apply hne_lt; cases lt; simp_all
                · apply hv_lt lt.var
                  rw [assignSet_ne ρ heqv] at hfl
                  rw [hfl]; rfl
              · obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hR'
                have hne_lt : lt ≠ ⟨v, false⟩ := of_decide_eq_true hr2
                have hfal1 := (dpllToTreeRes_valid r (assignSet ρ v true) hrv).2
                have hfl := (Clause.falsifiedBy_iff (assignSet ρ v true) _).mp hfal1 lt hr1
                by_cases heqv : lt.var = v
                · exfalso
                  rw [heqv, assignSet_self] at hfl
                  have hsign : lt.sign = false := by
                    have := Option.some.inj hfl
                    cases hs : lt.sign <;> simp [hs] at this; rfl
                  apply hne_lt; cases lt; simp_all
                · apply hv_lt lt.var
                  rw [assignSet_ne ρ heqv] at hfl
                  rw [hfl]; rfl
        · simp only [decide_eq_false h1, Bool.not_false, ↓reduceIte]
          exact ihR (assignSet ρ v true) hrv hordR
      · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
        exact ihL (assignSet ρ v false) hlv hordL

private theorem idxOf_getElem_of_nodup {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length), xs.idxOf (xs[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, 0, _ => by simp [List.idxOf_cons]
  | x :: xs, hnd, i + 1, hi => by
      have hx_nin := (List.nodup_cons.mp hnd).1
      have hxs_nd := (List.nodup_cons.mp hnd).2
      have hne : x ≠ xs[i]'(Nat.lt_of_succ_lt_succ hi) := fun heq =>
        hx_nin (heq ▸ List.getElem_mem _)
      simp only [List.getElem_cons_succ, List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte,
        idxOf_getElem_of_nodup xs hxs_nd i (Nat.lt_of_succ_lt_succ hi)]

private def varOrderOfList {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup)
    (hcov : ∀ v : Fin n, v ∈ xs) : VarOrder n :=
  have hlen : xs.length = n := by
    refine Nat.le_antisymm ?_ ?_
    · have h := PigeonholeTreeResolution.nodup_length_le_of_subset xs (List.finRange n) hnd
        fun v _ => List.mem_finRange v
      rwa [List.length_finRange] at h
    · have h := PigeonholeTreeResolution.nodup_length_le_of_subset (List.finRange n) xs
        (List.nodup_finRange n) fun v _ => hcov v
      rwa [List.length_finRange] at h
  { toFun := fun v => ⟨xs.idxOf v, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (hcov v)) hlen⟩
    invFun := fun k => xs[k.val]'(by rw [hlen]; exact k.isLt)
    left_inv := fun v => by simp
    right_inv := fun k => Fin.ext (idxOf_getElem_of_nodup xs hnd k.val (by rw [hlen]; exact k.isLt)) }

private def preservesOrder {α : Type} [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, xs.idxOf a < xs.idxOf b → ys.idxOf a < ys.idxOf b

private theorem idxOf_append_left_of_mem {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (ha : a ∈ xs) : (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.cons_append, List.idxOf_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · have ha' := (List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm)
        simp [hxa, beq_iff_eq, ih ha']

private theorem idxOf_append_right_of_not_mem {α : Type} [DecidableEq α] {xs ys : List α}
    {a : α} (hna : a ∉ xs) : (xs ++ ys).idxOf a = xs.length + ys.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, List.idxOf_cons, List.length_cons]
      have hne : x ≠ a := fun h => hna (h ▸ List.mem_cons_self)
      have hna' : a ∉ xs := fun h => hna (List.mem_cons_of_mem x h)
      simp [hne, beq_iff_eq, ih hna', Nat.add_assoc, Nat.add_comm 1]

/-- **Repaired GTT18 Corollary 11 (`[GTT18-E3]`, `[GTT18-E4]`):**
Any lazy edge Cops-Robber winning strategy `CopsWinLazyEdgeGame G k` compiles via
out-of-component pruning and post-order edge concatenation into an `OrderedResProof π`
of `tseitinCNF G charge` of **depth** at most `k` (along ONE global variable order `π`). -/
theorem lazyEdgeGame_implies_orderedRes_depth_le (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {k : Nat} (hwin : CopsWinLazyEdgeGame G k) :
    ∃ π : VarOrder G.numE, ∃ δ : OrderedResProof π (tseitinCNF G charge),
      dagResDepth δ.toDAGResProof ≤ k := by
  let r₀ : Fin G.numV := ⟨0, numV_pos_of_totalCharge hodd⟩
  let L : List (Fin G.numE) := collectLazyOrder G k ∅ r₀
  let allL : List (Fin G.numE) := L ++ (List.finRange G.numE).filter fun e => decide (e ∉ L)
  have hLnd := (collectLazyOrder_spec (G := G) k ∅ r₀).1
  have hall_nd : allL.Nodup := by
    refine List.nodup_append.mpr ⟨hLnd, (List.nodup_finRange _).filter _, ?_⟩
    intro a ha b hb heq
    subst heq
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hb' ha
  have hall_cov : ∀ e : Fin G.numE, e ∈ allL := fun e => by
    by_cases heL : e ∈ L
    · exact List.mem_append_left _ heL
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true heL⟩)
  let π := varOrderOfList allL hall_nd hall_cov
  have hpo0 : preservesOrder L allL := fun a ha b hb hlt => by
    rwa [idxOf_append_left_of_mem ha, idxOf_append_left_of_mem hb]
  have haux : ∀ (m : Nat) (C : Finset (Fin G.numE)) (r : Fin G.numV)
      (ρ : PartialAssign G.numE),
      hasLazyWinBool G m C r = true →
      assignDomFinset ρ = C →
      resParity G charge ρ (compOf G C r) = true →
      preservesOrder (collectLazyOrder G m C r) allL →
      (∀ u ∈ C, ∀ x ∈ collectLazyOrder G m C r, allL.idxOf x < allL.idxOf u) →
      ∃ d : DPLLTree G.numE,
        d.isValid (tseitinCNF G charge) ρ = true ∧
        searchDTHeight d ≤ m ∧
        dpllDescOrdered π ρ d := by
    intro m
    induction m with
    | zero =>
        intro C r ρ hbool hdom hpar _ _
        dsimp only [hasLazyWinBool] at hbool
        simp only [List.all_eq_true, decide_eq_true_eq] at hbool
        have hsing : compOf G C r = {r} := by
          ext w; rw [mem_compOf_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hw⟩
            cases hw with
            | nil _ => rfl
            | step e he hpair _ =>
                exfalso; apply he; apply hbool; rw [mem_incEdges_iff]
                rcases hpair with h | h <;> simp [EdgeInc, h]
          · intro h; rw [h]; exact ⟨.nil _⟩
        rw [hsing] at hpar
        have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he => by
          rw [← mem_assignDomFinset_iff, hdom]; exact hbool e he
        obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp
          (falsified_clause_of_resParity_singleton hpar hcov')
        exact ⟨.falsified c, by simp [DPLLTree.isValid, hc_mem, hc_fal], Nat.le_refl 0, trivial⟩
    | succ m ih =>
        intro C r ρ hbool hdom hpar hpo hanc
        dsimp only [hasLazyWinBool] at hbool
        cases hcov : (incEdges G r).all (fun e => decide (e ∈ C)) with
        | true =>
            rw [List.all_eq_true] at hcov
            have hsing : compOf G C r = {r} := by
              ext w; rw [mem_compOf_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨hw⟩
                cases hw with
                | nil _ => rfl
                | step e he hpair _ =>
                    exfalso; apply he; apply of_decide_eq_true (hcov e _); rw [mem_incEdges_iff]
                    rcases hpair with h | h <;> simp [EdgeInc, h]
              · intro h; rw [h]; exact ⟨.nil _⟩
            rw [hsing] at hpar
            have hcov' : ∀ e ∈ incEdges G r, (ρ e).isSome = true := fun e he => by
              rw [← mem_assignDomFinset_iff, hdom]; exact of_decide_eq_true (hcov e he)
            obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp
              (falsified_clause_of_resParity_singleton hpar hcov')
            exact ⟨.falsified c, by simp [DPLLTree.isValid, hc_mem, hc_fal], Nat.zero_le _, trivial⟩
        | false =>
            rw [hcov, Bool.false_or] at hbool
            obtain ⟨e0, _, he0⟩ := List.any_eq_true.mp hbool
            have hfind_ex : ∃ e, lazyFindEdge G C r m = some e := by
              cases hf : lazyFindEdge G C r m with
              | some e => exact ⟨e, rfl⟩
              | none =>
                  exfalso
                  exact List.find?_eq_none.mp hf e0 (List.mem_finRange e0) he0
            obtain ⟨e, he_find⟩ := hfind_ex
            have hpred := List.find?_some (p := fun x =>
              decide (x ∉ C) &&
              decide ((G.endpoints x).1 ∈ compOf G C r || (G.endpoints x).2 ∈ compOf G C r) &&
              (List.finRange G.numV).all fun r' =>
                !(decide (r' ∈ compOf G C r)) || hasLazyWinBool G m (insert x C) r') he_find
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
              List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpred
            have heC : e ∉ C := hpred.1.1
            have hinc : (G.endpoints e).1 ∈ compOf G C r ∨ (G.endpoints e).2 ∈ compOf G C r :=
              hpred.1.2
            let u := (G.endpoints e).1
            let v := (G.endpoints e).2
            have huC : u ∈ compOf G C r := by
              rcases hinc with h1 | h2
              · exact h1
              · exact compOf_closed_edge h2 heC (Or.inr Prod.mk.eta.symm)
            have hvC : v ∈ compOf G C r := compOf_closed_edge huC heC (Or.inl Prod.mk.eta.symm)
            have hwin_u : hasLazyWinBool G m (insert e C) u = true :=
              (hpred.2 u (List.mem_finRange u)).resolve_left (fun hn => hn huC)
            have hwin_v : hasLazyWinBool G m (insert e C) v = true :=
              (hpred.2 v (List.mem_finRange v)).resolve_left (fun hn => hn hvC)
            have hcol_eq : collectLazyOrder G (m + 1) C r =
                collectLazyOrder G m (insert e C) u ++
                  (if v ∈ compOf G (insert e C) u then []
                   else collectLazyOrder G m (insert e C) v) ++ [e] := by
              dsimp only [collectLazyOrder]
              rw [hcov]; simp only [Bool.false_eq_true, ↓reduceIte, he_find]; rfl
            let l1 := collectLazyOrder G m (insert e C) u
            let l2 := if v ∈ compOf G (insert e C) u then []
              else collectLazyOrder G m (insert e C) v
            have hcol_nd := (collectLazyOrder_spec (G := G) (m + 1) C r).1
            rw [hcol_eq] at hcol_nd hpo hanc
            have he_mem_col : e ∈ l1 ++ l2 ++ [e] :=
              List.mem_append_right _ (List.mem_singleton.mpr rfl)
            have hnone : (ρ e).isNone = true := by
              cases hre : ρ e with
              | none => rfl
              | some _ =>
                  exfalso; apply heC
                  rw [← hdom, mem_assignDomFinset_iff, hre]; rfl
            have he_lt_anc : ∀ w : Fin G.numE, (ρ w).isSome = true →
                (π.toFun e).val < (π.toFun w).val := fun w hw => by
              have hwC : w ∈ C := by rw [← hdom, mem_assignDomFinset_iff]; exact hw
              exact hanc w hwC e he_mem_col
            have hpo_l1 : preservesOrder l1 allL := fun a ha b hb hlt => by
              apply hpo a (List.mem_append_left _ (List.mem_append_left _ ha))
                b (List.mem_append_left _ (List.mem_append_left _ hb))
              rw [List.append_assoc, idxOf_append_left_of_mem ha, idxOf_append_left_of_mem hb]
              exact hlt
            have hanc_l1 : ∀ w ∈ insert e C, ∀ x ∈ l1, allL.idxOf x < allL.idxOf w := by
              intro w hw x hx
              have hx_col : x ∈ l1 ++ l2 ++ [e] :=
                List.mem_append_left _ (List.mem_append_left _ hx)
              rcases Finset.mem_insert.mp hw with hwe | hwC
              · rw [hwe]
                apply hpo x hx_col e he_mem_col
                have hnd12 : (l1 ++ l2).Nodup := (List.nodup_append.mp hcol_nd).1
                have he_nin : e ∉ l1 ++ l2 := fun hm =>
                  (List.nodup_append.mp hcol_nd).2.2 e hm e List.mem_cons_self rfl
                rw [List.append_assoc, idxOf_append_left_of_mem hx]
                have h_rhs : ((l1 ++ l2) ++ [e]).idxOf e = (l1 ++ l2).length := by
                  rw [idxOf_append_right_of_not_mem he_nin, List.idxOf_cons_self, Nat.add_zero]
                rw [← List.append_assoc, h_rhs]
                have hlt1 : l1.idxOf x < l1.length := List.idxOf_lt_length_iff.mpr hx
                have hlen1 : l1.length ≤ (l1 ++ l2).length := by simp
                omega
              · exact hanc w hwC x hx_col
            have hbdry : ∀ f : Fin G.numE,
                ((G.endpoints f).1 ∈ compOf G C r ↔ (G.endpoints f).2 ∉ compOf G C r) →
                f ≠ e := fun f hcross heq => by
              subst heq; apply heC
              exact crossing_edge_mem_of_compOf fun heq => by
                by_cases h1 : (G.endpoints f).1 ∈ compOf G C r
                · exact hcross.mp h1 (heq ▸ h1)
                · exact h1 (hcross.mpr fun h2 => h1 (heq.symm ▸ h2))
            have hdom_b : ∀ b : Bool, assignDomFinset (assignSet ρ e b) = insert e C := by
              intro b; ext x; rw [Finset.mem_insert, mem_assignDomFinset_iff]
              by_cases hxe : x = e
              · subst hxe; simp [assignSet_self]
              · simp [assignSet_ne ρ hxe, ← mem_assignDomFinset_iff, hdom, hxe]
            have hpar_b : ∀ b : Bool, resParity G charge (assignSet ρ e b) (compOf G C r) = true := by
              intro b
              have hcg := resParity_congr_boundary G charge
                (ρ₁ := assignSet ρ e b) (ρ₂ := ρ) (S := compOf G C r)
                (fun f hf => assignSet_ne ρ (hbdry f hf) b)
              rw [hcg]; exact hpar
            have hsplit := split_compOf_of_edge heC hinc
            dsimp only at hsplit
            have pick_branch : ∀ b : Bool, ∃ d_b : DPLLTree G.numE,
                d_b.isValid (tseitinCNF G charge) (assignSet ρ e b) = true ∧
                searchDTHeight d_b ≤ m ∧
                dpllDescOrdered π (assignSet ρ e b) d_b := by
              intro b
              by_cases hvu : v ∈ compOf G (insert e C) u
              · have heq_ku : compOf G C r = compOf G (insert e C) u := by
                  rw [hsplit]
                  refine Finset.Subset.antisymm (Finset.union_subset (Finset.Subset.refl _) ?_)
                    Finset.subset_union_left
                  rw [compOf_eq_of_mem hvu]
                have hpar_u : resParity G charge (assignSet ρ e b) (compOf G (insert e C) u) = true := by
                  rw [← heq_ku]; exact hpar_b b
                exact ih (insert e C) u (assignSet ρ e b) hwin_u (hdom_b b) hpar_u hpo_l1 hanc_l1
              · have hdisj_uv : Disjoint (compOf G (insert e C) u) (compOf G (insert e C) v) := by
                  refine Finset.disjoint_left.mpr fun w hw1 hw2 => hvu ?_
                  have heq_w : compOf G (insert e C) w = compOf G (insert e C) u :=
                    compOf_eq_of_mem hw1
                  exact heq_w ▸ mem_compOf_iff.mpr ⟨walkAvoids_symm (mem_compOf_iff.mp hw2).some⟩
                have hsum := resParity_disjoint_union G charge (assignSet ρ e b) hdisj_uv
                rw [← hsplit, hpar_b b] at hsum
                cases hpu : resParity G charge (assignSet ρ e b) (compOf G (insert e C) u) with
                | true =>
                    exact ih (insert e C) u (assignSet ρ e b) hwin_u (hdom_b b) hpu hpo_l1 hanc_l1
                | false =>
                    have hpv : resParity G charge (assignSet ρ e b) (compOf G (insert e C) v) = true := by
                      rw [hpu, Bool.false_xor] at hsum; exact hsum.symm
                    have hl2_eq : l2 = collectLazyOrder G m (insert e C) v := by
                      dsimp only [l2]; simp only [hvu, ↓reduceIte]
                    have hpo_l2 : preservesOrder (collectLazyOrder G m (insert e C) v) allL := by
                      intro a ha b' hb' hlt
                      have ha2 : a ∈ l2 := hl2_eq ▸ ha
                      have hb2 : b' ∈ l2 := hl2_eq ▸ hb'
                      have hnd12 : (l1 ++ l2).Nodup := (List.nodup_append.mp hcol_nd).1
                      have hna : a ∉ l1 := fun hm =>
                        (List.nodup_append.mp hnd12).2.2 a hm a ha2 rfl
                      have hnb : b' ∉ l1 := fun hm =>
                        (List.nodup_append.mp hnd12).2.2 b' hm b' hb2 rfl
                      apply hpo a (List.mem_append_left _ (List.mem_append_right _ ha2))
                        b' (List.mem_append_left _ (List.mem_append_right _ hb2))
                      have ha_lhs : ((l1 ++ l2) ++ [e]).idxOf a = l1.length + l2.idxOf a := by
                        rw [idxOf_append_left_of_mem (List.mem_append_right _ ha2),
                          idxOf_append_right_of_not_mem hna]
                      have hb_lhs : ((l1 ++ l2) ++ [e]).idxOf b' = l1.length + l2.idxOf b' := by
                        rw [idxOf_append_left_of_mem (List.mem_append_right _ hb2),
                          idxOf_append_right_of_not_mem hnb]
                      rw [ha_lhs, hb_lhs, hl2_eq]
                      omega
                    have hanc_l2 : ∀ w ∈ insert e C,
                        ∀ x ∈ collectLazyOrder G m (insert e C) v, allL.idxOf x < allL.idxOf w := by
                      intro w hw x hx
                      have hx2 : x ∈ l2 := hl2_eq ▸ hx
                      have hx_col : x ∈ l1 ++ l2 ++ [e] :=
                        List.mem_append_left _ (List.mem_append_right _ hx2)
                      rcases Finset.mem_insert.mp hw with hwe | hwC
                      · rw [hwe]
                        apply hpo x hx_col e he_mem_col
                        have hnd12 : (l1 ++ l2).Nodup := (List.nodup_append.mp hcol_nd).1
                        have he_nin : e ∉ l1 ++ l2 := fun hm =>
                          (List.nodup_append.mp hcol_nd).2.2 e hm e List.mem_cons_self rfl
                        rw [idxOf_append_left_of_mem (List.mem_append_right _ hx2),
                          idxOf_append_right_of_not_mem he_nin, List.idxOf_cons_self, Nat.add_zero]
                        exact List.idxOf_lt_length_iff.mpr (List.mem_append_right _ hx2)
                      · exact hanc w hwC x hx_col
                    exact ih (insert e C) v (assignSet ρ e b) hwin_v (hdom_b b) hpv hpo_l2 hanc_l2
            obtain ⟨dF, hdF_val, hdF_ht, hdF_ord⟩ := pick_branch false
            obtain ⟨dT, hdT_val, hdT_ht, hdT_ord⟩ := pick_branch true
            refine ⟨.branch e dF dT, ?_, ?_, ⟨he_lt_anc, hdF_ord, hdT_ord⟩⟩
            · simp only [DPLLTree.isValid, Bool.and_eq_true]
              exact ⟨⟨hnone, hdF_val⟩, hdT_val⟩
            · dsimp only [searchDTHeight]; omega
  have huniv : compOf G ∅ r₀ = Finset.univ := by
    ext v; simp only [mem_compOf_iff, Finset.mem_univ, iff_true]
    exact ⟨walk_to_walkAvoids_empty (hconn r₀ v)⟩
  have hpar0 : resParity G charge (emptyAssign G.numE) (compOf G ∅ r₀) = true := by
    rw [huniv, resParity_univ]; exact hodd
  have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by ext x; simp [emptyAssign]
  have hbool0 : hasLazyWinBool G k ∅ r₀ = true := hasLazyWinBool_of_aux (hwin r₀)
  obtain ⟨d, hd_val, hd_ht, hd_ord⟩ :=
    haux k ∅ r₀ (emptyAssign G.numE) hbool0 hdom0 hpar0 hpo0 (fun _ h => nomatch h)
  let T : SearchDT (tseitinCNF G charge) := ⟨d, hd_val⟩
  let δ : DAGResProof (tseitinCNF G charge) := searchDTToDAGRes T
  have hdp : dpMinLitElimSteps π [] δ.steps = true :=
    dpllToTreeRes_dpOrdered π d (emptyAssign G.numE) hd_val hd_ord
  refine ⟨π, dpMinLit_to_orderedRes δ hdp, ?_⟩
  exact Nat.le_trans (searchDTToDAGRes_spec T).1 hd_ht

/-! ## Section 4: Line Hypergraphs, Vertex Cops-Robber Games, & Repaired `KP` (`[GTT18-E1]`) -/

/-- Boolean check whether two edges `e₁, e₂` of `G` share at least one endpoint vertex. -/
def sharesEndpoint (G : TseitinGraph) (e₁ e₂ : Fin G.numE) : Bool :=
  let a := G.endpoints e₁; let b := G.endpoints e₂
  decide (a.1 = b.1) || decide (a.1 = b.2) || decide (a.2 = b.1) || decide (a.2 = b.2)

/-- Symmetry of `sharesEndpoint`. -/
theorem sharesEndpoint_comm (G : TseitinGraph) (e₁ e₂ : Fin G.numE) :
    sharesEndpoint G e₁ e₂ = sharesEndpoint G e₂ e₁ := by
  apply Bool.eq_iff_iff.mpr
  simp only [sharesEndpoint, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl h.symm))
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inl (Or.inl (Or.inr h.symm))
  · exact Or.inr h.symm
  · exact Or.inl (Or.inl (Or.inl h.symm))
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inl (Or.inl (Or.inr h.symm))
  · exact Or.inr h.symm

/-- Canonical list of ordered distinct incident edge pairs `(e₁, e₂)` (`e₁ < e₂`) forming
the hyperedges of the line graph `L(G)`. -/
def linePairs (G : TseitinGraph) : List (Fin G.numE × Fin G.numE) :=
  (prodList (List.finRange G.numE) (List.finRange G.numE)).filter fun p =>
    decide (p.1.val < p.2.val) && sharesEndpoint G p.1 p.2

/-- **Line Graph / Rank-2 Hypergraph `L(G)`** of a `TseitinGraph G`: vertices are edges
`Fin G.numE`, and hyperedges connect distinct edges of `G` sharing a common endpoint. -/
def lineHypergraph (G : TseitinGraph) : FiniteHypergraph where
  numV := G.numE
  numE := (linePairs G).length
  inc p e :=
    let lp := linePairs G
    let pr := lp[p]
    decide (e = pr.1) || decide (e = pr.2)

/-- Every hyperedge of `lineHypergraph G` has cardinality at most `2` (`HasMaxRank 2`). -/
theorem lineHypergraph_hasMaxRank_two (G : TseitinGraph) :
    (lineHypergraph G).HasMaxRank 2 := by
  intro p
  dsimp only [FiniteHypergraph.incVerts, lineHypergraph]
  let lp := linePairs G
  let pr := lp[p]
  have hsub : ∀ e ∈ canonSubset G.numE (fun e => decide (e = pr.1) || decide (e = pr.2)),
      e ∈ [pr.1, pr.2] := by
    intro e he
    rw [mem_canonSubset, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
    exact he.elim (fun h1 => h1 ▸ List.mem_cons_self)
      (fun h2 => List.mem_cons_of_mem _ (h2 ▸ List.mem_cons_self))
  exact Nat.le_trans (PigeonholeTreeResolution.nodup_length_le_of_subset _ [pr.1, pr.2]
    (canonSubset_nodup _ _) hsub) (by simp)

/-- Undirected hypergraph adjacency: `u ≠ v` and some hyperedge contains both `u` and `v`. -/
def HyperAdj (H : FiniteHypergraph) (u v : Fin H.numV) : Prop :=
  u ≠ v ∧ ∃ p : Fin H.numE, H.inc p u = true ∧ H.inc p v = true

/-- Boolean decision procedure for `HyperAdj H u v`. -/
def hyperAdjBool (H : FiniteHypergraph) (u v : Fin H.numV) : Bool :=
  decide (u ≠ v) && (List.finRange H.numE).any fun p => H.inc p u && H.inc p v

/-- Correctness of `hyperAdjBool`: returns `true` iff `HyperAdj H u v`. -/
theorem hyperAdjBool_eq_true_iff (H : FiniteHypergraph) (u v : Fin H.numV) :
    hyperAdjBool H u v = true ↔ HyperAdj H u v := by
  simp only [hyperAdjBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and, HyperAdj]

/-- Symmetry of `HyperAdj`. -/
theorem hyperAdj_symm {H : FiniteHypergraph} {u v : Fin H.numV} (h : HyperAdj H u v) :
    HyperAdj H v u :=
  ⟨h.1.symm, h.2.elim fun p hp => ⟨p, hp.2, hp.1⟩⟩

/-- Adjacency in `lineHypergraph G` characterizes distinct edges of `G` sharing an endpoint. -/
theorem hyperAdj_line_iff (G : TseitinGraph) (e₁ e₂ : Fin G.numE) :
    HyperAdj (lineHypergraph G) e₁ e₂ ↔ e₁ ≠ e₂ ∧ sharesEndpoint G e₁ e₂ = true := by
  constructor
  · rintro ⟨hne, p, h1, h2⟩
    refine ⟨hne, ?_⟩
    let lp := linePairs G
    have hmem : lp[p] ∈ lp := List.getElem_mem p.isLt
    have hsh := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2).2
    dsimp only [lineHypergraph] at h1 h2
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact hsh
    · exact sharesEndpoint_comm G _ _ ▸ hsh
    · exact absurd rfl hne
  · rintro ⟨hne, hsh⟩
    refine ⟨hne, ?_⟩
    have hlt_or : e₁.val < e₂.val ∨ e₂.val < e₁.val := by
      have : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hmem : (e₁, e₂) ∈ linePairs G := by
        dsimp only [linePairs]; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mem_prodList.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, hlt, hsh⟩
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨i, hi⟩, ?_, ?_⟩ <;>
        · let lp := linePairs G
          dsimp only [lineHypergraph]
          change (decide (_ = lp[i].1) || decide (_ = lp[i].2)) = true
          rw [heq]; simp
    · have hmem : (e₂, e₁) ∈ linePairs G := by
        dsimp only [linePairs]; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mem_prodList.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, hlt,
          sharesEndpoint_comm G e₁ e₂ ▸ hsh⟩
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨i, hi⟩, ?_, ?_⟩ <;>
        · let lp := linePairs G
          dsimp only [lineHypergraph]
          change (decide (_ = lp[i].1) || decide (_ = lp[i].2)) = true
          rw [heq]; simp

/-- Vertex walk in a hypergraph `H` from `u` to `v` avoiding vertex cop set `Z`. -/
inductive WalkAvoidsV (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) :
    Fin H.numV → Fin H.numV → Type where
  | nil (u : Fin H.numV) : u ∉ Z → WalkAvoidsV H Z u u
  | step (u : Fin H.numV) : u ∉ Z → ∀ {m v : Fin H.numV},
      HyperAdj H u m → WalkAvoidsV H Z m v → WalkAvoidsV H Z u v

/-- Start vertex of a `WalkAvoidsV` avoids `Z`. -/
theorem walkAvoidsV_fst_not_mem {H : FiniteHypergraph} {Z : Finset (Fin H.numV)}
    {u v : Fin H.numV} (w : WalkAvoidsV H Z u v) : u ∉ Z :=
  match w with | .nil _ h => h | .step _ h _ _ => h

/-- Target vertex of a `WalkAvoidsV` avoids `Z`. -/
theorem walkAvoidsV_snd_not_mem {H : FiniteHypergraph} {Z : Finset (Fin H.numV)}
    {u v : Fin H.numV} (w : WalkAvoidsV H Z u v) : v ∉ Z := by
  induction w with | nil _ h => exact h | step _ _ _ _ ih => exact ih

/-- Transitivity of `WalkAvoidsV`. -/
def walkAvoidsV_trans {H : FiniteHypergraph} {Z : Finset (Fin H.numV)} {u m v : Fin H.numV} :
    WalkAvoidsV H Z u m → WalkAvoidsV H Z m v → WalkAvoidsV H Z u v
  | .nil _ _, w₂ => w₂
  | .step u hu hadj rest, w₂ => .step u hu hadj (walkAvoidsV_trans rest w₂)

/-- Symmetry of `WalkAvoidsV`. -/
def walkAvoidsV_symm {H : FiniteHypergraph} {Z : Finset (Fin H.numV)} {u v : Fin H.numV} :
    WalkAvoidsV H Z u v → WalkAvoidsV H Z v u
  | .nil u hu => .nil u hu
  | .step u hu hadj rest =>
      walkAvoidsV_trans (walkAvoidsV_symm rest)
        (.step _ (walkAvoidsV_fst_not_mem rest) (hyperAdj_symm hadj) (.nil u hu))

/-- Downward monotonicity of `WalkAvoidsV` when cops lift (`Z₁ ⊆ Z₂`). -/
def walkAvoidsV_mono {H : FiniteHypergraph} {Z₁ Z₂ : Finset (Fin H.numV)} (hsub : Z₁ ⊆ Z₂)
    {u v : Fin H.numV} : WalkAvoidsV H Z₂ u v → WalkAvoidsV H Z₁ u v
  | .nil u hu => .nil u (fun h => hu (hsub h))
  | .step u hu hadj rest => .step u (fun h => hu (hsub h)) hadj (walkAvoidsV_mono hsub rest)

private def reachVStep (H : FiniteHypergraph) (Z S : Finset (Fin H.numV)) : Finset (Fin H.numV) :=
  S ∪ Finset.univ.filter fun w =>
    decide (w ∉ Z) && (List.finRange H.numV).any fun u => decide (u ∈ S) && hyperAdjBool H u w

private def reachVIter (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) :
    Nat → Finset (Fin H.numV) → Finset (Fin H.numV)
  | 0, S => S
  | n + 1, S => reachVIter H Z n (reachVStep H Z S)

/-- Computable BFS reachability along `WalkAvoidsV H Z u v`. -/
def walkVBool (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) (u v : Fin H.numV) : Bool :=
  decide (u ∉ Z) && decide (v ∈ reachVIter H Z H.numV {u})

private theorem reachVIter_add (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) (m : Nat) :
    ∀ (n : Nat) (S : Finset (Fin H.numV)),
      reachVIter H Z (m + n) S = reachVIter H Z m (reachVIter H Z n S)
  | 0, _ => rfl
  | n + 1, S => reachVIter_add H Z m n (reachVStep H Z S)

private theorem reachVIter_succ (H : FiniteHypergraph) (Z : Finset (Fin H.numV))
    (n : Nat) (S : Finset (Fin H.numV)) :
    reachVIter H Z (n + 1) S = reachVStep H Z (reachVIter H Z n S) := by
  have h : n + 1 = 1 + n := Nat.add_comm n 1; rw [h, reachVIter_add]; rfl

private theorem reachVIter_subset (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) :
    ∀ (n : Nat) (S : Finset (Fin H.numV)), S ⊆ reachVIter H Z n S
  | 0, _ => Finset.Subset.refl _
  | n + 1, S =>
      Finset.Subset.trans Finset.subset_union_left (reachVIter_subset H Z n (reachVStep H Z S))

private theorem reachVIter_fixpoint (H : FiniteHypergraph) (Z : Finset (Fin H.numV))
    (u : Fin H.numV) :
    reachVStep H Z (reachVIter H Z H.numV {u}) = reachVIter H Z H.numV {u} := by
  by_contra hne
  have hlt : ∀ m ≤ H.numV, reachVIter H Z m {u} ⊂ reachVIter H Z (m + 1) {u} := by
    intro m hm
    rw [reachVIter_succ, Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hne ?_⟩
    have hconst : ∀ d, reachVIter H Z (m + d) {u} = reachVIter H Z m {u} := by
      intro d; induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, reachVIter_succ, ih, ← heq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    have hstep_eq : reachVStep H Z (reachVIter H Z H.numV {u}) =
        reachVIter H Z (H.numV + 1) {u} := (reachVIter_succ H Z H.numV {u}).symm
    have he1 : reachVIter H Z (H.numV + 1) {u} = reachVIter H Z (m + (d + 1)) {u} :=
      congrArg (fun k => reachVIter H Z k {u}) (by omega)
    have he2 : reachVIter H Z H.numV {u} = reachVIter H Z (m + d) {u} :=
      congrArg (fun k => reachVIter H Z k {u}) hd
    rw [hstep_eq, he1, he2, hconst (d + 1), hconst d]
  have hcard : ∀ m ≤ H.numV, m + 1 ≤ (reachVIter H Z m {u}).card := by
    intro m hm; induction m with
    | zero => simp [reachVIter]
    | succ m ih =>
        have hc := Finset.card_lt_card (hlt m (Nat.le_of_succ_le hm))
        have ihm := ih (Nat.le_of_succ_le hm); omega
  have hbig := hcard H.numV (Nat.le_refl _)
  have hle : (reachVIter H Z H.numV {u}).card ≤ H.numV := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (reachVIter H Z H.numV {u})
  omega

/-- Correctness of computable `walkVBool`: `true` iff `Nonempty (WalkAvoidsV H Z u v)`. -/
theorem walkVBool_eq_true_iff (H : FiniteHypergraph) (Z : Finset (Fin H.numV)) (u v : Fin H.numV) :
    walkVBool H Z u v = true ↔ Nonempty (WalkAvoidsV H Z u v) := by
  dsimp only [walkVBool]; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hv⟩
    have hstep : ∀ n (S : Finset (Fin H.numV)),
        (∀ x ∈ S, Nonempty (WalkAvoidsV H Z u x)) →
        ∀ w ∈ reachVIter H Z n S, Nonempty (WalkAvoidsV H Z u w) := by
      intro n; induction n with
      | zero => exact fun S hS w hw => hS w hw
      | succ n ih =>
          intro S hS w hw
          refine ih (reachVStep H Z S) (fun x hx => ?_) w hw
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact hS x hx1
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
              decide_eq_true_eq, List.any_eq_true, List.mem_finRange] at hx2
            obtain ⟨hxZ, y, hyS, hadj⟩ := hx2
            obtain ⟨wy⟩ := hS y hyS
            exact ⟨walkAvoidsV_trans wy
              (.step y (walkAvoidsV_snd_not_mem wy) ((hyperAdjBool_eq_true_iff _ _ _).mp hadj)
                (.nil x hxZ))⟩
    exact hstep H.numV {u} (fun x hx => by
      rw [Finset.mem_singleton.mp hx]; exact ⟨.nil u hu⟩) v hv
  · rintro ⟨hw⟩
    refine ⟨walkAvoidsV_fst_not_mem hw, ?_⟩
    have hreach : ∀ {a b : Fin H.numV}, WalkAvoidsV H Z a b →
        a ∈ reachVIter H Z H.numV {u} → b ∈ reachVIter H Z H.numV {u} := by
      intro a b hab ha
      induction hab with
      | nil _ _ => exact ha
      | step p _ hadj rest ih =>
          apply ih; rw [← reachVIter_fixpoint H Z u]; refine Finset.mem_union_right _ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, List.any_eq_true, List.mem_finRange]
          exact ⟨walkAvoidsV_fst_not_mem rest, p, ha, (hyperAdjBool_eq_true_iff _ _ _).mpr hadj⟩
    exact hreach hw (reachVIter_subset H Z H.numV {u} (Finset.mem_singleton_self u))

private theorem sharesEndpoint_step {G : TseitinGraph} {C : Finset (Fin G.numE)}
    {e₁ e₂ : Fin G.numE} (he1 : e₁ ∉ C) (he2 : e₂ ∉ C) (hsh : sharesEndpoint G e₁ e₂ = true)
    {u v : Fin G.numV} (hu : EdgeInc G e₁ u) (hv : EdgeInc G e₂ v) :
    Nonempty (WalkAvoids G C u v) := by
  dsimp only [sharesEndpoint] at hsh; simp only [Bool.or_eq_true, decide_eq_true_eq] at hsh
  have ej : ∀ (e : Fin G.numE) (_ : e ∉ C) {a b : Fin G.numV},
      EdgeInc G e a → EdgeInc G e b → Nonempty (WalkAvoids G C a b) := by
    intro e he a b ha hb
    by_cases hab : a = b
    · subst hab; exact ⟨.nil a⟩
    · rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
      · exact False.elim (hab (ha1.symm.trans hb1))
      · exact ⟨.step e he (Or.inl (Prod.ext ha1 hb2)) (.nil b)⟩
      · exact ⟨.step e he (Or.inr (Prod.ext hb1 ha2)) (.nil b)⟩
      · exact False.elim (hab (ha2.symm.trans hb2))
  rcases hsh with ((h | h) | h) | h
  · exact ⟨walkAvoids_trans (ej e₁ he1 hu (Or.inl rfl)).some (ej e₂ he2 (Or.inl h.symm) hv).some⟩
  · exact ⟨walkAvoids_trans (ej e₁ he1 hu (Or.inl rfl)).some (ej e₂ he2 (Or.inr h.symm) hv).some⟩
  · exact ⟨walkAvoids_trans (ej e₁ he1 hu (Or.inr rfl)).some (ej e₂ he2 (Or.inl h.symm) hv).some⟩
  · exact ⟨walkAvoids_trans (ej e₁ he1 hu (Or.inr rfl)).some (ej e₂ he2 (Or.inr h.symm) hv).some⟩

/-- Lift a vertex walk in `lineHypergraph G \ Z` to an edge walk `WalkAvoids G Z u v`
between any chosen incident endpoints `u` of `e₁` and `v` of `e₂`. -/
theorem walkAvoidsV_to_edgeWalk {G : TseitinGraph} {Z : Finset (Fin G.numE)}
    {e₁ e₂ : Fin G.numE} (hw : WalkAvoidsV (lineHypergraph G) Z e₁ e₂)
    {u v : Fin G.numV} (hu : EdgeInc G e₁ u) (hv : EdgeInc G e₂ v) :
    Nonempty (WalkAvoids G Z u v) := by
  have aux : ∀ {a b : Fin (lineHypergraph G).numV}, WalkAvoidsV (lineHypergraph G) Z a b →
      ∀ u v : Fin G.numV, EdgeInc G a u → EdgeInc G b v → Nonempty (WalkAvoids G Z u v) := by
    intro a b hab
    induction hab with
    | nil e he => intro u v hu' hv'; exact sharesEndpoint_step he he (by simp [sharesEndpoint]) hu' hv'
    | @step a ha m b hadj rest ih =>
        intro u v hu' hv'
        have hmZ := walkAvoidsV_fst_not_mem rest
        have h1 := sharesEndpoint_step ha hmZ ((hyperAdj_line_iff G a m).mp hadj).2 hu' (Or.inl rfl)
        exact ⟨walkAvoids_trans h1.some (ih (G.endpoints m).1 v (Or.inl rfl) hv').some⟩
  exact aux hw u v hu hv

/-- Map an edge walk `WalkAvoids G Z u v` to a vertex walk in `lineHypergraph G \ Z` between
any unguarded incident edges `e₁ ∋ u` and `e₂ ∋ v`. -/
theorem edgeWalk_to_walkAvoidsV {G : TseitinGraph} {Z : Finset (Fin G.numE)}
    {u v : Fin G.numV} (hw : WalkAvoids G Z u v) {e₁ e₂ : Fin G.numE}
    (he1Z : e₁ ∉ Z) (he2Z : e₂ ∉ Z) (hu : EdgeInc G e₁ u) (hv : EdgeInc G e₂ v) :
    Nonempty (WalkAvoidsV (lineHypergraph G) Z e₁ e₂) := by
  have join_at : ∀ {x : Fin G.numV} {f₁ f₂ : Fin (lineHypergraph G).numV},
      f₁ ∉ Z → f₂ ∉ Z → EdgeInc G f₁ x → EdgeInc G f₂ x →
      Nonempty (WalkAvoidsV (lineHypergraph G) Z f₁ f₂) := by
    intro x f₁ f₂ h1 h2 hx1 hx2
    by_cases heq : f₁ = f₂
    · subst heq; exact ⟨WalkAvoidsV.nil f₁ h1⟩
    · have hsh : sharesEndpoint G f₁ f₂ = true := by
        dsimp only [sharesEndpoint]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hx1 with ha | ha <;> rcases hx2 with hb | hb
        · exact Or.inl (Or.inl (Or.inl (ha.trans hb.symm)))
        · exact Or.inl (Or.inl (Or.inr (ha.trans hb.symm)))
        · exact Or.inl (Or.inr (ha.trans hb.symm))
        · exact Or.inr (ha.trans hb.symm)
      exact ⟨WalkAvoidsV.step f₁ h1 ((hyperAdj_line_iff G f₁ f₂).mpr ⟨heq, hsh⟩)
        (WalkAvoidsV.nil f₂ h2)⟩
  have aux : ∀ {a b : Fin G.numV}, WalkAvoids G Z a b →
      ∀ f₁ f₂ : Fin (lineHypergraph G).numV, f₁ ∉ Z → f₂ ∉ Z →
      EdgeInc G f₁ a → EdgeInc G f₂ b → Nonempty (WalkAvoidsV (lineHypergraph G) Z f₁ f₂) := by
    intro a b hab
    induction hab with
    | nil x => intro f₁ f₂ h1 h2 ha hb; exact join_at h1 h2 ha hb
    | @step x m y f hf hpair rest ih =>
        intro f₁ f₂ h1 h2 ha hb
        have hfx : EdgeInc G f x := by rcases hpair with h | h <;> simp [EdgeInc, h]
        have hfm : EdgeInc G f m := by rcases hpair with h | h <;> simp [EdgeInc, h]
        exact ⟨walkAvoidsV_trans (join_at h1 hf ha hfx).some (ih f f₂ hf h2 hfm hb).some⟩
  exact aux hw e₁ e₂ he1Z he2Z hu hv

/-- Operational visible vertex Cops-Robber winning predicate on `FiniteHypergraph H`. -/
inductive CopsWinVertexGameAux (H : FiniteHypergraph) (k : Nat) :
    Finset (Fin H.numV) → Fin H.numV → Prop where
  | caught (Z : Finset (Fin H.numV)) (r : Fin H.numV) :
      Z.card ≤ k → r ∈ Z → CopsWinVertexGameAux H k Z r
  | move (Z Z₀ : Finset (Fin H.numV)) (r v : Fin H.numV) :
      Z.card ≤ k → Z₀ ⊆ Z → Z₀.card + 1 ≤ k →
      (∀ r' : Fin H.numV, Nonempty (WalkAvoidsV H Z₀ r r') →
        CopsWinVertexGameAux H k (insert v Z₀) r') →
      CopsWinVertexGameAux H k Z r

/-- Visible vertex Cops-Robber game `vc(H) ≤ k`: cops catch every initial vertex `r₀`. -/
def CopsWinVertexGame (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∀ r₀ : Fin H.numV, CopsWinVertexGameAux H k ∅ r₀

/-- Monotone visible vertex Cops-Robber game `vc_mon(H) ≤ k`: intermediate lifts never expand
the vertex component reachable by the Robber. -/
inductive CopsWinMonVertexGameAux (H : FiniteHypergraph) (k : Nat) :
    Finset (Fin H.numV) → Fin H.numV → Prop where
  | caught (Z : Finset (Fin H.numV)) (r : Fin H.numV) :
      Z.card ≤ k → r ∈ Z → CopsWinMonVertexGameAux H k Z r
  | move (Z Z₀ : Finset (Fin H.numV)) (r v : Fin H.numV) :
      Z.card ≤ k → Z₀ ⊆ Z → Z₀.card + 1 ≤ k →
      (∀ w : Fin H.numV, Nonempty (WalkAvoidsV H Z₀ r w) → Nonempty (WalkAvoidsV H Z r w)) →
      (∀ r' : Fin H.numV, Nonempty (WalkAvoidsV H Z₀ r r') →
        CopsWinMonVertexGameAux H k (insert v Z₀) r') →
      CopsWinMonVertexGameAux H k Z r

/-- Monotone visible vertex Cops-Robber game `vc_mon(H) ≤ k`. -/
def CopsWinMonVertexGame (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∀ r₀ : Fin H.numV, CopsWinMonVertexGameAux H k ∅ r₀

/-- Monotone vertex Cops-Robber strategies specialize to general vertex strategies (`vc ≤ vc_mon`). -/
theorem copsWinMonVertexGame_implies_vertexGame {H : FiniteHypergraph} {k : Nat} :
    CopsWinMonVertexGame H k → CopsWinVertexGame H k := by
  intro hm r₀
  have haux : ∀ Z r, CopsWinMonVertexGameAux H k Z r → CopsWinVertexGameAux H k Z r := by
    intro Z r h; induction h with
    | caught Z r hc hr => exact .caught Z r hc hr
    | move Z Z₀ r v hc hsub hlt _ _ ih => exact .move Z Z₀ r v hc hsub hlt ih
  exact haux ∅ r₀ (hm r₀)

/-- Invisible vertex-Robber survival suffix along a vertex cop sequence `[Z₀, Z₁, ...]`. -/
def InvisVertexRobberSurvivesFrom (H : FiniteHypergraph) :
    Finset (Fin H.numV) → Fin H.numV → List (Finset (Fin H.numV)) → Prop
  | _, _, [] => True
  | Z₀, r₀, Z₁ :: rest =>
      ∃ r₁ : Fin H.numV,
        Nonempty (WalkAvoidsV H (Z₀ ∩ Z₁) r₀ r₁) ∧
        r₁ ∉ Z₁ ∧
        InvisVertexRobberSurvivesFrom H Z₁ r₁ rest

/-- Invisible vertex-Robber survival along a vertex cop sequence `seq`. -/
def InvisVertexRobberSurvivesSeq (H : FiniteHypergraph) : List (Finset (Fin H.numV)) → Prop
  | [] => True
  | Z₀ :: rest => ∃ r₀ : Fin H.numV, r₀ ∉ Z₀ ∧ InvisVertexRobberSurvivesFrom H Z₀ r₀ rest

/-- Invisible vertex Cops-Robber game `ivc(H) ≤ k`: non-empty cop sequence of size `≤ k`
catching every invisible vertex-Robber trajectory. -/
def CopsWinInvisVertexGame (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin H.numV)),
    seq ≠ [] ∧ (∀ Z ∈ seq, Z.card ≤ k) ∧ ¬ InvisVertexRobberSurvivesSeq H seq

/-- One step of Kirousis–Papadimitriou vertex+edge node-searching contamination update (`[GTT18-E1]`). -/
def kpVertContamStep (H : FiniteHypergraph) (Zprev Znext contam : Finset (Fin H.numV)) :
    Finset (Fin H.numV) :=
  Finset.univ.filter fun w =>
    decide (w ∉ Znext) &&
    (List.finRange H.numV).any fun u =>
      decide (u ∈ contam) && decide (u ∉ Zprev ∩ Znext) && walkVBool H (Zprev ∩ Znext) u w

/-- Contaminated vertices remaining at the end of vertex cop sweep `Zprev :: rest`. -/
def kpContamAfter (H : FiniteHypergraph) :
    Finset (Fin H.numV) → Finset (Fin H.numV) → List (Finset (Fin H.numV)) →
      Finset (Fin H.numV)
  | _, contam, [] => contam
  | Zprev, contam, Znext :: rest =>
      kpContamAfter H Znext (kpVertContamStep H Zprev Znext contam) rest

/-- **Repaired Vertex+Edge Kirousis–Papadimitriou Node Searching (`KPNodeSearch H k`, `[GTT18-E1]`):**
a sequence `seq` of vertex sets of cardinality `≤ k` that occupies every vertex and covers
every hyperedge at some step while eliminating all vertex contamination (`kpContamAfter = ∅`). -/
def KPNodeSearch (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin H.numV)),
    seq ≠ [] ∧ (∀ Z ∈ seq, Z.card ≤ k) ∧
    (∀ v : Fin H.numV, ∃ Z ∈ seq, v ∈ Z) ∧
    (∀ e : Fin H.numE, ∃ Z ∈ seq, ∀ v : Fin H.numV, H.inc e v = true → v ∈ Z) ∧
    ∀ Z₀ rest, seq = Z₀ :: rest → kpContamAfter H Z₀ (Finset.univ \ Z₀) rest = ∅

/-- Edge-only Kirousis–Papadimitriou contamination update (vulnerable to `[GTT18-E1]`
`K_2` and degree-1 leaf vacuous clearing). -/
def edgeOnlyContamStep (H : FiniteHypergraph) (Zprev Znext : Finset (Fin H.numV))
    (contamE : Finset (Fin H.numE)) : Finset (Fin H.numE) :=
  Finset.univ.filter fun e' =>
    decide (¬ ∀ v : Fin H.numV, H.inc e' v = true → v ∈ Znext) &&
    (List.finRange H.numE).any fun e =>
      decide (e ∈ contamE) &&
      (List.finRange H.numV).any fun u =>
        (List.finRange H.numV).any fun v =>
          H.inc e u && H.inc e' v && walkVBool H (Zprev ∩ Znext) u v

/-- Edge-only contaminated hyperedges remaining after sweep `Zprev :: rest`. -/
def edgeOnlyContamAfter (H : FiniteHypergraph) :
    Finset (Fin H.numV) → Finset (Fin H.numE) → List (Finset (Fin H.numV)) →
      Finset (Fin H.numE)
  | _, contamE, [] => contamE
  | Zprev, contamE, Znext :: rest =>
      edgeOnlyContamAfter H Znext (edgeOnlyContamStep H Zprev Znext contamE) rest

/-- Naive edge-only `KP` search criterion (`[GTT18-E1]` negative foil). -/
def EdgeOnlyKPSearch (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin H.numV)),
    seq ≠ [] ∧ (∀ Z ∈ seq, Z.card ≤ k) ∧
    ∀ Z₀ rest, seq = Z₀ :: rest →
      edgeOnlyContamAfter H Z₀
        (Finset.univ.filter fun e => decide (¬ ∀ v : Fin H.numV, H.inc e v = true → v ∈ Z₀))
        rest = ∅

/-- GTT18's defective edge-only cleared-vertex invariant `Aᵢ`: vertices `v ∈ V(G)` all of whose
pairwise line-graph hyperedges `(e₁, e₂) ∈ C_v` avoid `contamE` (vacuous for `deg(v) ≤ 1`). -/
def edgeOnlyClearedVerts (G : TseitinGraph) (contamE : Finset (Fin (lineHypergraph G).numE)) :
    Finset (Fin G.numV) :=
  let lp := linePairs G
  Finset.univ.filter fun v =>
    decide (∀ p ∈ contamE, ¬ (∃ e₁ e₂, lp[p] = (e₁, e₂) ∧ EdgeInc G e₁ v ∧ EdgeInc G e₂ v))

/-- **GTT18 Theorem 13 (`ec(G) = vc(L(G))`):**
Visible edge Cops-Robber number on `G` equals visible vertex Cops-Robber number on `L(G)`. -/
theorem copsWinEdgeGame_iff_lineVertexGame (G : TseitinGraph) (k : Nat) :
    CopsWinEdgeGame G k ↔ CopsWinVertexGame (lineHypergraph G) k := by
  constructor
  · intro hedge e₀
    have hinv : ∀ C (r : Fin G.numV), CopsWinEdgeGameAux G k C r →
        ∀ e_rob : Fin (lineHypergraph G).numV, EdgeInc G e_rob r →
        CopsWinVertexGameAux (lineHypergraph G) k C e_rob := by
      intro C r hc; induction hc with
      | caught C r hcard hcov =>
          intro e_rob heinc
          exact CopsWinVertexGameAux.caught C e_rob hcard (hcov e_rob (mem_incEdges_iff.mpr heinc))
      | move C C₀ r e hcard hsub hcard0 _ ih =>
          intro e_rob heinc
          by_cases heC : e_rob ∈ C
          · exact CopsWinVertexGameAux.caught C e_rob hcard heC
          · exact CopsWinVertexGameAux.move C C₀ e_rob e hcard hsub hcard0 fun e' ⟨hwV⟩ =>
              ih (G.endpoints e').1 (walkAvoidsV_to_edgeWalk hwV heinc (Or.inl rfl)) e' (Or.inl rfl)
    exact hinv ∅ (G.endpoints e₀).1 (hedge (G.endpoints e₀).1) e₀ (Or.inl rfl)
  · intro hvtx r₀
    by_cases hcov0 : ∀ e ∈ incEdges G r₀, e ∈ (∅ : Finset (Fin G.numE))
    · exact .caught ∅ r₀ (by simp) hcov0
    · obtain ⟨e₀, he0_inc, he0_nin⟩ : ∃ e ∈ incEdges G r₀, e ∉ (∅ : Finset (Fin G.numE)) := by
        by_contra hn; exact hcov0 fun e he => by by_contra hn'; exact hn ⟨e, he, hn'⟩
      have hinv : ∀ (Z : Finset (Fin (lineHypergraph G).numV)) (e_rob : Fin (lineHypergraph G).numV),
          CopsWinVertexGameAux (lineHypergraph G) k Z e_rob →
          e_rob ∉ Z → ∀ r : Fin G.numV, EdgeInc G e_rob r → CopsWinEdgeGameAux G k Z r := by
        intro Z e_rob hv
        induction hv with
        | caught Z e_rob _ hz => intro hnin; exact False.elim (hnin hz)
        | move Z Z₀ e_rob e hcard hsub hcard0 _ ih =>
            intro hnin r heinc
            refine .move Z Z₀ r e hcard hsub hcard0 fun r' ⟨hwE⟩ => ?_
            by_cases hcov' : ∀ f ∈ incEdges G r', f ∈ insert e Z₀
            · exact .caught (insert e Z₀) r' (Nat.le_trans (Finset.card_insert_le e Z₀) hcard0) hcov'
            · obtain ⟨e', he'_inc, he'_nin⟩ : ∃ f ∈ incEdges G r', f ∉ insert e Z₀ := by
                by_contra hn; exact hcov' fun f hf => by by_contra hn'; exact hn ⟨f, hf, hn'⟩
              exact ih e' (edgeWalk_to_walkAvoidsV hwE (fun h => hnin (hsub h))
                (fun h => he'_nin (Finset.mem_insert_of_mem h)) heinc (mem_incEdges_iff.mp he'_inc))
                he'_nin r' (mem_incEdges_iff.mp he'_inc)
      exact hinv ∅ e₀ (hvtx e₀) he0_nin r₀ (mem_incEdges_iff.mp he0_inc)

/-- **GTT18 Theorem 14 (`ec_mon(G) = vc_mon(L(G))`):**
Monotone visible edge Cops-Robber number on `G` equals monotone visible vertex Cops-Robber number on `L(G)`. -/
theorem copsWinMonEdgeGame_iff_lineMonVertexGame (G : TseitinGraph) (k : Nat) :
    CopsWinMonEdgeGame G k ↔ CopsWinMonVertexGame (lineHypergraph G) k := by
  constructor
  · intro hedge e₀
    have hinv : ∀ C (r : Fin G.numV), CopsWinMonEdgeGameAux G k C r →
        ∀ e_rob : Fin (lineHypergraph G).numV, EdgeInc G e_rob r →
        CopsWinMonVertexGameAux (lineHypergraph G) k C e_rob := by
      intro C r hc; induction hc with
      | caught C r hcard hcov =>
          intro e_rob heinc
          exact CopsWinMonVertexGameAux.caught C e_rob hcard
            (hcov e_rob (mem_incEdges_iff.mpr heinc))
      | move C C₀ r e hcard hsub hcard0 hmono _ ih =>
          intro e_rob heinc
          by_cases heC : e_rob ∈ C
          · exact CopsWinMonVertexGameAux.caught C e_rob hcard heC
          · refine CopsWinMonVertexGameAux.move C C₀ e_rob e hcard hsub hcard0 ?_ fun e' ⟨hwV⟩ => ?_
            · intro w ⟨hwV⟩
              obtain ⟨hwC, u, ⟨hwCu⟩, hu⟩ := hmono w
                ⟨walkAvoidsV_snd_not_mem hwV, (G.endpoints w).1,
                  walkAvoidsV_to_edgeWalk hwV heinc (Or.inl rfl), Or.inl rfl⟩
              exact edgeWalk_to_walkAvoidsV hwCu heC hwC heinc hu
            · exact ih (G.endpoints e').1
                (walkAvoidsV_to_edgeWalk hwV heinc (Or.inl rfl)) e' (Or.inl rfl)
    exact hinv ∅ (G.endpoints e₀).1 (hedge (G.endpoints e₀).1) e₀ (Or.inl rfl)
  · intro hvtx r₀
    by_cases hcov0 : ∀ e ∈ incEdges G r₀, e ∈ (∅ : Finset (Fin G.numE))
    · exact .caught ∅ r₀ (by simp) hcov0
    · obtain ⟨e₀, he0_inc, he0_nin⟩ : ∃ e ∈ incEdges G r₀, e ∉ (∅ : Finset (Fin G.numE)) := by
        by_contra hn; exact hcov0 fun e he => by by_contra hn'; exact hn ⟨e, he, hn'⟩
      have hinv : ∀ (Z : Finset (Fin (lineHypergraph G).numV)) (e_rob : Fin (lineHypergraph G).numV),
          CopsWinMonVertexGameAux (lineHypergraph G) k Z e_rob →
          e_rob ∉ Z → ∀ r : Fin G.numV, EdgeInc G e_rob r → CopsWinMonEdgeGameAux G k Z r := by
        intro Z e_rob hv
        induction hv with
        | caught Z e_rob _ hz => intro hnin; exact False.elim (hnin hz)
        | move Z Z₀ e_rob e hcard hsub hcard0 hmono _ ih =>
            intro hnin r heinc
            refine .move Z Z₀ r e hcard hsub hcard0 ?_ fun r' ⟨hwE⟩ => ?_
            · intro f ⟨hfZ0, w, ⟨hw0⟩, hfw⟩
              obtain ⟨hwVZ⟩ := hmono f
                (edgeWalk_to_walkAvoidsV hw0 (fun h => hnin (hsub h)) hfZ0 heinc hfw)
              exact ⟨walkAvoidsV_snd_not_mem hwVZ, (G.endpoints f).1,
                walkAvoidsV_to_edgeWalk hwVZ heinc (Or.inl rfl), Or.inl rfl⟩
            · by_cases hcov' : ∀ f ∈ incEdges G r', f ∈ insert e Z₀
              · exact .caught (insert e Z₀) r' (Nat.le_trans (Finset.card_insert_le e Z₀) hcard0) hcov'
              · obtain ⟨e', he'_inc, he'_nin⟩ : ∃ f ∈ incEdges G r', f ∉ insert e Z₀ := by
                  by_contra hn; exact hcov' fun f hf => by by_contra hn'; exact hn ⟨f, hf, hn'⟩
                exact ih e' (edgeWalk_to_walkAvoidsV hwE (fun h => hnin (hsub h))
                  (fun h => he'_nin (Finset.mem_insert_of_mem h)) heinc (mem_incEdges_iff.mp he'_inc))
                  he'_nin r' (mem_incEdges_iff.mp he'_inc)
      exact hinv ∅ e₀ (hvtx e₀) he0_nin r₀ (mem_incEdges_iff.mp he0_inc)

/-- **GTT18 Theorem 17 (`iec(G) = ivc(L(G))`):**
Invisible edge Cops-Robber number on `G` equals invisible vertex Cops-Robber number on `L(G)`. -/
theorem copsWinInvisEdgeGame_iff_lineInvisVertexGame (G : TseitinGraph) (k : Nat) :
    CopsWinInvisEdgeGame G k ↔ CopsWinInvisVertexGame (lineHypergraph G) k := by
  have hev : ∀ rest C r e, e ∈ incEdges G r → e ∉ C → InvisRobberSurvivesFrom G C r rest →
      InvisVertexRobberSurvivesFrom (lineHypergraph G) C e rest := by
    intro rest; induction rest with
    | nil => intros; trivial
    | cons C₁ rest ih =>
        intro C r e heinc heC ⟨r₁, ⟨hwE⟩, ⟨e₁, he1_inc, he1C⟩, hrest⟩
        exact ⟨e₁, edgeWalk_to_walkAvoidsV hwE (fun h => heC (Finset.mem_inter.mp h).1)
          (fun h => he1C (Finset.mem_inter.mp h).2) (mem_incEdges_iff.mp heinc)
          (mem_incEdges_iff.mp he1_inc), he1C, ih C₁ r₁ e₁ he1_inc he1C hrest⟩
  have hve : ∀ rest Z e r, e ∉ Z → EdgeInc G e r →
      InvisVertexRobberSurvivesFrom (lineHypergraph G) Z e rest →
      InvisRobberSurvivesFrom G Z r rest := by
    intro rest; induction rest with
    | nil => intros; trivial
    | cons Z₁ rest ih =>
        intro Z e r _ heinc ⟨e₁, ⟨hwV⟩, he1Z, hrest⟩
        exact ⟨(G.endpoints e₁).1, walkAvoidsV_to_edgeWalk hwV heinc (Or.inl rfl),
          ⟨e₁, mem_incEdges_iff.mpr (Or.inl rfl), he1Z⟩,
          ih Z₁ e₁ (G.endpoints e₁).1 he1Z (Or.inl rfl) hrest⟩
  constructor <;> rintro ⟨seq, hne, hcard, hno⟩ <;> refine ⟨seq, hne, hcard, fun hsurv => hno ?_⟩
  · cases seq with
    | nil => exact absurd rfl hne
    | cons Z₀ rest =>
        obtain ⟨e₀, he0Z, hrest⟩ := hsurv
        exact ⟨(G.endpoints e₀).1, ⟨e₀, mem_incEdges_iff.mpr (Or.inl rfl), he0Z⟩,
          hve rest Z₀ e₀ (G.endpoints e₀).1 he0Z (Or.inl rfl) hrest⟩
  · cases seq with
    | nil => exact absurd rfl hne
    | cons C₀ rest =>
        obtain ⟨r₀, ⟨e₀, he0_inc, he0C⟩, hrest⟩ := hsurv
        exact ⟨e₀, he0C, hev rest C₀ r₀ e₀ he0_inc he0C hrest⟩

/-- Characterization of `kpContamAfter ≠ ∅` as `∃ u ∈ S, InvisVertexRobberSurvivesFrom`. -/
theorem kpContamAfter_ne_empty_iff (H : FiniteHypergraph) :
    ∀ (rest : List (Finset (Fin H.numV))) (Z₀ S : Finset (Fin H.numV)),
      (∀ u ∈ S, u ∉ Z₀) →
      (kpContamAfter H Z₀ S rest ≠ ∅ ↔ ∃ u ∈ S, InvisVertexRobberSurvivesFrom H Z₀ u rest) := by
  intro rest; induction rest with
  | nil =>
      intro Z₀ S _; simp only [kpContamAfter, ne_eq, ← Finset.nonempty_iff_ne_empty,
        Finset.Nonempty, InvisVertexRobberSurvivesFrom, and_true]
  | cons Z₁ rest ih =>
      intro Z₀ S hSZ; dsimp only [kpContamAfter]
      have hstep_sub : ∀ w ∈ kpVertContamStep H Z₀ Z₁ S, w ∉ Z₁ := by
        intro w hw; simp only [kpVertContamStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hw
        exact hw.1
      rw [ih Z₁ (kpVertContamStep H Z₀ Z₁ S) hstep_sub]
      constructor
      · rintro ⟨w, hw, hrest⟩
        simp only [kpVertContamStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange] at hw
        obtain ⟨hwZ1, u, ⟨huS, _⟩, hwalk⟩ := hw
        exact ⟨u, huS, w, (walkVBool_eq_true_iff _ _ _ _).mp hwalk, hwZ1, hrest⟩
      · rintro ⟨u, huS, w, hwV, hwZ1, hrest⟩
        refine ⟨w, ?_, hrest⟩
        simp only [kpVertContamStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange]
        exact ⟨hwZ1, u, ⟨huS, fun h => hSZ u huS (Finset.mem_inter.mp h).1⟩,
          (walkVBool_eq_true_iff _ _ _ _).mpr hwV⟩

/-- **Repaired `[GTT18-E1]` Vertex+Edge `KP` Equivalence:**
`KPNodeSearch H k` is strictly equivalent to `CopsWinInvisVertexGame H k` on every hypergraph `H`. -/
theorem kpNodeSearch_iff_copsWinInvisVertexGame (H : FiniteHypergraph) (k : Nat) :
    KPNodeSearch H k ↔ CopsWinInvisVertexGame H k := by
  constructor
  · rintro ⟨seq, hne, hcard, _, _, hkpa⟩
    refine ⟨seq, hne, hcard, fun hsurv => ?_⟩
    cases seq with
    | nil => exact absurd rfl hne
    | cons Z₀ rest =>
        obtain ⟨u₀, hu0Z, hrest⟩ := hsurv
        exact (kpContamAfter_ne_empty_iff H rest Z₀ (Finset.univ \ Z₀)
          (fun u hu => (Finset.mem_sdiff.mp hu).2)).mpr
          ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu0Z⟩, hrest⟩ (hkpa Z₀ rest rfl)
  · rintro ⟨seq, hne, hcard, hno⟩
    have hno_surv : ∀ Z₀ rest, seq = Z₀ :: rest →
        kpContamAfter H Z₀ (Finset.univ \ Z₀) rest = ∅ := by
      intro Z₀ rest heq; by_contra hne'
      obtain ⟨u₀, hu0, hrest⟩ := (kpContamAfter_ne_empty_iff H rest Z₀ (Finset.univ \ Z₀)
        (fun u hu => (Finset.mem_sdiff.mp hu).2)).mp hne'
      exact hno (heq ▸ ⟨u₀, (Finset.mem_sdiff.mp hu0).2, hrest⟩)
    have hcov_v : ∀ v : Fin H.numV, ∃ Z ∈ seq, v ∈ Z := by
      intro v; by_contra hnv
      have hmiss : ∀ Z ∈ seq, v ∉ Z := fun Z hZ hv => hnv ⟨Z, hZ, hv⟩
      cases seq with
      | nil => exact absurd rfl hne
      | cons Z₀ rest =>
          have hstay : ∀ rs Zp, v ∉ Zp → (∀ Z ∈ rs, v ∉ Z) →
              InvisVertexRobberSurvivesFrom H Zp v rs := by
            intro rs; induction rs with
            | nil => intros; trivial
            | cons Z₁ rs' ih =>
                intro Zp hvp hrs
                have hv1 := hrs Z₁ List.mem_cons_self
                exact ⟨v, ⟨.nil v (fun h => hvp (Finset.mem_inter.mp h).1)⟩, hv1,
                  ih Z₁ hv1 (fun Z hZ => hrs Z (List.mem_cons_of_mem _ hZ))⟩
          exact hno ⟨v, hmiss Z₀ List.mem_cons_self, hstay rest Z₀ (hmiss Z₀ List.mem_cons_self)
            (fun Z hZ => hmiss Z (List.mem_cons_of_mem _ hZ))⟩
    have hcov_e : ∀ e : Fin H.numE, ∃ Z ∈ seq, ∀ v : Fin H.numV, H.inc e v = true → v ∈ Z := by
      intro e; by_contra hne_cov
      have he_miss : ∀ Z ∈ seq, ∃ v : Fin H.numV, H.inc e v = true ∧ v ∉ Z := fun Z hZ => by
        by_contra hc; exact hne_cov ⟨Z, hZ, fun v hv => by by_contra hn; exact hc ⟨v, hv, hn⟩⟩
      cases seq with
      | nil => exact absurd rfl hne
      | cons Z₀ rest =>
          obtain ⟨v₀, hv0e, hv0Z⟩ := he_miss Z₀ List.mem_cons_self
          have he_surv : ∀ rs Zp (vp : Fin H.numV), H.inc e vp = true → vp ∉ Zp →
              (∀ Z ∈ rs, ∃ v, H.inc e v = true ∧ v ∉ Z) →
              InvisVertexRobberSurvivesFrom H Zp vp rs := by
            intro rs; induction rs with
            | nil => intros; trivial
            | cons Z₁ rs' ih =>
                intro Zp vp hvpe hvpZ hrs
                obtain ⟨v₁, hv1e, hv1Z⟩ := hrs Z₁ List.mem_cons_self
                have hvpi : vp ∉ Zp ∩ Z₁ := fun h => hvpZ (Finset.mem_inter.mp h).1
                have hv1i : v₁ ∉ Zp ∩ Z₁ := fun h => hv1Z (Finset.mem_inter.mp h).2
                have hwV : Nonempty (WalkAvoidsV H (Zp ∩ Z₁) vp v₁) := by
                  by_cases heq : vp = v₁
                  · subst heq; exact ⟨.nil vp hvpi⟩
                  · exact ⟨.step vp hvpi ⟨heq, e, hvpe, hv1e⟩ (.nil v₁ hv1i)⟩
                exact ⟨v₁, hwV, hv1Z, ih Z₁ v₁ hv1e hv1Z
                  (fun Z hZ => hrs Z (List.mem_cons_of_mem _ hZ))⟩
          exact hno ⟨v₀, hv0Z, he_surv rest Z₀ v₀ hv0e hv0Z
            (fun Z hZ => he_miss Z (List.mem_cons_of_mem _ hZ))⟩
    exact ⟨seq, hne, hcard, hcov_v, hcov_e, hno_surv⟩

/-- **Repaired GTT18 Theorem 18 (`[GTT18-E1]`, `iec(G) = kp(L(G))`):**
Invisible edge Cops-Robber number on `G` equals repaired vertex+edge `KPNodeSearch` on `L(G)`. -/
theorem copsWinInvisEdgeGame_iff_lineKPNodeSearch (G : TseitinGraph) (k : Nat) :
    CopsWinInvisEdgeGame G k ↔ KPNodeSearch (lineHypergraph G) k :=
  (copsWinInvisEdgeGame_iff_lineInvisVertexGame G k).trans
    (kpNodeSearch_iff_copsWinInvisVertexGame (lineHypergraph G) k).symm

/-- Canonical `K_2` Tseitin graph (`2` vertices, `1` edge). -/
def k2Graph : TseitinGraph where
  numV := 2
  numE := 1
  endpoints _ := (⟨0, by decide⟩, ⟨1, by decide⟩)
  no_self_loop _ := by decide

/-- Odd vertex charge on `K_2` (`charge 0 = true, charge 1 = false`). -/
def k2OddCharge : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

/-- Canonical `P_3` Tseitin graph (`0 —e₀— 1 —e₁— 2`). -/
def p3Graph : TseitinGraph where
  numV := 3
  numE := 2
  endpoints
    | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
    | ⟨1, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  no_self_loop e := by fin_cases e <;> decide

private theorem invis_stay_of_avail (G : TseitinGraph) (v : Fin G.numV) (k : Nat)
    (hav : ∀ C : Finset (Fin G.numE), C.card ≤ k → ∃ e ∈ incEdges G v, e ∉ C) :
    ∀ rs Cp, (∀ C ∈ rs, C.card ≤ k) → InvisRobberSurvivesFrom G Cp v rs
  | [], _, _ => trivial
  | C₁ :: rs', _, hrs =>
      ⟨v, ⟨.nil v⟩, hav C₁ (hrs C₁ List.mem_cons_self),
        invis_stay_of_avail G v k hav rs' C₁ (fun C hC => hrs C (List.mem_cons_of_mem _ hC))⟩

/-- **`[GTT18-E1]` Explicit `K_2` Refutation:**
Edge-only `KP` (`EdgeOnlyKPSearch`) trivially wins on `L(K_2)` with `0` cops (`0` edges),
whereas `iec(K_2) = kp(L(K_2)) = Vs(T(K_2, ϕ)) = 1 > 0`. -/
theorem k2_edgeOnlyKP_zero_vs_iec_one :
    EdgeOnlyKPSearch (lineHypergraph k2Graph) 0 ∧
      ¬ CopsWinInvisEdgeGame k2Graph 0 ∧
      ¬ KPNodeSearch (lineHypergraph k2Graph) 0 ∧
      ¬ NISDSpoilerWins (tseitinCNF k2Graph k2OddCharge) 0 ∧
      CopsWinInvisEdgeGame k2Graph 1 ∧
      KPNodeSearch (lineHypergraph k2Graph) 1 := by
  have hav0 : ∀ C : Finset (Fin k2Graph.numE), C.card ≤ 0 →
      ∃ e ∈ incEdges k2Graph ⟨0, by decide⟩, e ∉ C := fun C hc => by
    have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    exact ⟨⟨0, by decide⟩, by decide, fun hm => by rw [hC] at hm; exact Finset.notMem_empty _ hm⟩
  have hnot0 : ¬ CopsWinInvisEdgeGame k2Graph 0 := by
    rintro ⟨seq, hne, hcard, hno⟩; apply hno
    cases seq with
    | nil => exact absurd rfl hne
    | cons C₀ rest =>
        exact ⟨⟨0, by decide⟩, hav0 C₀ (hcard C₀ List.mem_cons_self),
          invis_stay_of_avail k2Graph ⟨0, by decide⟩ 0 hav0 rest C₀
            (fun C hC => hcard C (List.mem_cons_of_mem _ hC))⟩
  have hiec1 : CopsWinInvisEdgeGame k2Graph 1 := by
    refine ⟨[{⟨0, by decide⟩}], List.cons_ne_nil _ _, ?_, ?_⟩
    · intro Z hZ; rw [List.mem_singleton.mp hZ, Finset.card_singleton]
    · rintro ⟨_, ⟨e₀, _, he0Z⟩, _⟩
      have he0 : e₀ = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp e₀.isLt)
      subst he0; exact he0Z (Finset.mem_singleton_self _)
  refine ⟨⟨[∅], List.cons_ne_nil _ _, ?_, ?_⟩, hnot0, ?_, ?_, hiec1,
      (copsWinInvisEdgeGame_iff_lineKPNodeSearch k2Graph 1).mp hiec1⟩
  · intro Z hZ; rw [List.mem_singleton.mp hZ, Finset.card_empty]
  · intro Z₀ rest heq; cases heq; ext e; fin_cases e
  · intro hkp; exact hnot0 ((copsWinInvisEdgeGame_iff_lineKPNodeSearch k2Graph 0).mpr hkp)
  · intro hnisd; apply hnot0
    exact nisdSpoilerWins_implies_copsWinInvisEdgeGame k2Graph k2OddCharge (fun u v => by
      fin_cases u <;> fin_cases v
      · exact .nil _
      · exact .step ⟨0, by decide⟩ (Or.inl rfl) (.nil _)
      · exact .step ⟨0, by decide⟩ (Or.inr rfl) (.nil _)
      · exact .nil _) (by decide) hnisd

/-- **`[GTT18-E1]` Explicit `P_3` Degree-1 Leaf Vacuous-Clearing Refutation:**
Even at `Z = ∅`, GTT18's edge-only invariant `edgeOnlyClearedVerts p3Graph` vacuously marks both
degree-1 leaves `0` and `2` of `P_3` as cleared, whereas `CopsWinInvisEdgeGame p3Graph 1` is FALSE
and `CopsWinInvisEdgeGame p3Graph 2` holds. -/
theorem p3_edgeOnlyKP_leaf_vacuous :
    ⟨0, by decide⟩ ∈ edgeOnlyClearedVerts p3Graph Finset.univ ∧
      ⟨2, by decide⟩ ∈ edgeOnlyClearedVerts p3Graph Finset.univ ∧
      ¬ CopsWinInvisEdgeGame p3Graph 1 ∧
      CopsWinInvisEdgeGame p3Graph 2 := by
  have hdeg1_vac : ∀ v : Fin p3Graph.numV, (v = ⟨0, by decide⟩ ∨ v = ⟨2, by decide⟩) →
      v ∈ edgeOnlyClearedVerts p3Graph Finset.univ := by
    intro v hv
    dsimp only [edgeOnlyClearedVerts]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, decide_eq_true_eq.mpr ?_⟩
    rintro p _ ⟨e₁, e₂, hpr, he1, he2⟩
    have hmem := List.mem_iff_getElem.mpr ⟨p.val, p.isLt, hpr⟩
    dsimp only [linePairs] at hmem; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hlt := hmem.2.1
    rcases hv with rfl | rfl <;> fin_cases e₁ <;> fin_cases e₂ <;> simp_all [p3Graph, EdgeInc]
  have hav1 : ∀ C : Finset (Fin p3Graph.numE), C.card ≤ 1 →
      ∃ e ∈ incEdges p3Graph ⟨1, by decide⟩, e ∉ C := fun C hc => by
    by_cases h0 : (⟨0, by decide⟩ : Fin p3Graph.numE) ∈ C
    · refine ⟨⟨1, by decide⟩, mem_incEdges_iff.mpr (Or.inl rfl), fun h1 => ?_⟩
      have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin p3Graph.numE)) ⊆ C := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ h0) (fun hx1 => (Finset.mem_singleton.mp hx1) ▸ h1)
      have hc2 := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at hc2; omega
    · exact ⟨⟨0, by decide⟩, mem_incEdges_iff.mpr (Or.inr rfl), h0⟩
  refine ⟨hdeg1_vac _ (Or.inl rfl), hdeg1_vac _ (Or.inr rfl), ?_, ?_⟩
  · rintro ⟨seq, hne, hcard, hno⟩; apply hno
    cases seq with
    | nil => exact absurd rfl hne
    | cons C₀ rest =>
        exact ⟨⟨1, by decide⟩, hav1 C₀ (hcard C₀ List.mem_cons_self),
          invis_stay_of_avail p3Graph ⟨1, by decide⟩ 1 hav1 rest C₀
            (fun C hC => hcard C (List.mem_cons_of_mem _ hC))⟩
  · refine ⟨[Finset.univ], List.cons_ne_nil _ _, ?_, ?_⟩
    · intro Z hZ; rw [List.mem_singleton.mp hZ]; decide
    · rintro ⟨_, ⟨e₀, _, he0⟩, _⟩; exact he0 (Finset.mem_univ e₀)

end PNP.GTT18EdgeCopsRobberTseitinCore

