/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.PRSTExpanderSwitchingLemmaCore
import PNP.HastadGridTseitinLowerBound
import PNP.AlekhnovichRazborovTseitinWidthLB

/-!
# Bounded-Depth Frege Lower Bounds for Tseitin Formulas on an Explicit Expander Family

Pitassi, Rossman, Servedio and Tan (*STOC 2016*, `doi:10.1145/2897518.2897637`) show that Tseitin
formulas on bounded-degree expanders need exponential size in depth-`d` Frege up to depth
`Θ(√log n)`.  This module proves an unconditional, kernel-checked lower bound for Tseitin formulas
on an explicit family of bounded-degree expanders, at every fixed depth and at depth
`Θ(log log n)`.

## The graph family

`prstExpander m` lives on the `2 m (m + 1)` vertices of Ben-Sasson's graph `benSassonGraph m`.
Its edges are the edges of the explicit Margulis–Gabber–Galil-type expander `explicitMGTGraph`
(an `n`-cycle together with ten canonical permutations) on these vertices, together with the edges
of `benSassonGraph m`.  So it is connected, has degree at most `25`, and inherits cut expansion
`n / 93` from the expander part (adding edges never decreases expansion).

## How the lower bound is proved

The lower bound does *not* use the expander switching lemma of PRST.  Fixing every expander edge
to `false` (an `overlay` routing restriction) turns any depth-`d` refutation of the Tseitin formula
of `prstExpander m` into a depth-`max d 2` refutation of the Tseitin formula of `benSassonGraph m`,
at the cost of a constant factor `15361` in size.  Ben-Sasson's reduction from the onto-functional
pigeonhole principle, already formalized with the PHP switching lemma, then gives size at least
`2 ^ natRoot (5 ^ (d' + 5)) m` (`d' = max d 2`), that is `2 ^ (n ^ (1 / (2 · 5 ^ (d' + 5))))` up to
constants.  This exponent is much weaker than PRST's, so the bound is super-polynomial only up to
depth `Θ(log log n)` rather than `Θ(√log n)`.

## Main results

- `overlay_ac0Frege_pullback`: refutations for an overlay graph pull back to either layer.
- `mgtGraph_cutExpansion`: the expander part has cut expansion `n / 93`.
- `prstExpander_connected`, `prstExpander_degree_le`, `prstExpander_cutExpansion`: the family is a
  connected degree-`25` cut expander.
- `prst_ac0_frege_tseitin_lb`: for every depth `d` and `m ≥ (200 · 25 ^ (d' + 4)) ^ (5 ^ (d' + 5))`,
  every depth-`d` refutation has size at least `2 ^ natRoot (5 ^ (d' + 5)) m / 15361`.
- `prst_ac0_frege_tseitin_lb_vertices`: the same bound in terms of the number `n` of vertices.
- `prst_ac0_frege_tseitin_lb_anyCharge`: the same bound for every charge of odd total, by fixing
  the expander edges to a parity join (`exists_parity_join`).
- `prst_superconstant_depth_lb`: at depth `d`, an instance with `n ≤ 2 ^ (4 E ^ 2 + 2)` vertices
  needs size at least `2 ^ (2 ^ E) / 15361`, where `E = 5 ^ (max d 2 + 5)`; so depth `Θ(log log n)`
  still needs size `2 ^ (2 ^ Ω(√log n))`.
- `prst_ac02_vs_ac0Frege_separation`: depth-`6` `AC⁰[2]`-Frege refutes the same formulas in
  polynomial size.
- `prst_dagRes_width_lb`, `prst_shallow_tree_lb`, `prst_restriction_keeps_hardness`: resolution
  width, decision-tree height, and hardness under sparse restrictions.
-/

namespace PNP.PRSTPolylogFregeTseitinLB

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence PNP.AC02FregeWRPBarrier PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound PNP.AC0FregeTseitinSeparations
open PNP.GridTseitinBlockAndKTreeCore PNP.HastadGridTseitinSwitchingCore
open PNP.HastadGridTseitinLowerBound
open PNP.ExpanderRestrictionAndTseitinCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec explicitMGTGraph extNbrs mem_extNbrs_iff
  GraphConnected GraphReachIn explicitMGTGraph_vertexExpander explicitMGTGraph_connected)
open PNP.AlekhnovichRazborovTseitinWidthLB (simpleGraphToTseitin simpleGraphEdges
  explicit_mgt_tseitin_dagRes_exp_lb)

/-! ### Section 1: Overlay graphs -/

/-- `finRange (a + b)` lists the first `a` indices, then the last `b`. -/
theorem finRange_add_eq (a b : Nat) : List.finRange (a + b) =
    (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_append]
    split_ifs with h
    · simp
    · simp only [List.length_map, List.length_finRange, not_lt] at h
      simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange]
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega

/-- The overlay of two graphs on a common vertex set of size `N`: the disjoint union of their edge
sets. -/
abbrev overlayGraph (N : Nat) (H₁ H₂ : TseitinGraph) (h₁ : H₁.numV = N) (h₂ : H₂.numV = N) :
    TseitinGraph where
  numV := N
  numE := H₁.numE + H₂.numE
  endpoints := Fin.addCases (fun e => ((H₁.endpoints e).1.cast h₁, (H₁.endpoints e).2.cast h₁))
    (fun f => ((H₂.endpoints f).1.cast h₂, (H₂.endpoints f).2.cast h₂))
  no_self_loop e := by
    induction e using Fin.addCases with
    | left e =>
        rw [Fin.addCases_left]
        intro h
        exact H₁.no_self_loop e (Fin.ext (by simpa [Fin.ext_iff] using h))
    | right f =>
        rw [Fin.addCases_right]
        intro h
        exact H₂.no_self_loop f (Fin.ext (by simpa [Fin.ext_iff] using h))

section Overlay

variable (N : Nat) (H₁ H₂ : TseitinGraph) (h₁ : H₁.numV = N) (h₂ : H₂.numV = N)

/-- The endpoints of a first-layer edge. -/
theorem overlay_endpoints_left (e : Fin H₁.numE) :
    (overlayGraph N H₁ H₂ h₁ h₂).endpoints (Fin.castAdd H₂.numE e) =
      ((H₁.endpoints e).1.cast h₁, (H₁.endpoints e).2.cast h₁) :=
  by simp [overlayGraph]

/-- The endpoints of a second-layer edge. -/
theorem overlay_endpoints_right (f : Fin H₂.numE) :
    (overlayGraph N H₁ H₂ h₁ h₂).endpoints (Fin.natAdd H₁.numE f) =
      ((H₂.endpoints f).1.cast h₂, (H₂.endpoints f).2.cast h₂) :=
  by simp [overlayGraph]

/-- The edges of the overlay at a vertex: the first-layer edges, then the second-layer edges. -/
theorem incEdges_overlay (v : Fin N) :
    incEdges (overlayGraph N H₁ H₂ h₁ h₂) v =
      (incEdges H₁ (v.cast h₁.symm)).map (Fin.castAdd H₂.numE) ++
        (incEdges H₂ (v.cast h₂.symm)).map (Fin.natAdd H₁.numE) := by
  unfold incEdges
  rw [finRange_add_eq, List.filter_append, List.filter_map, List.filter_map]
  congr 2
  · apply List.filter_congr
    intro e _
    simp [Fin.ext_iff]
  · apply List.filter_congr
    intro f _
    simp [Fin.ext_iff]

/-- The overlay has degree at most the sum of the degrees. -/
theorem overlay_degree_le (D₁ D₂ : Nat) (hd₁ : ∀ v, (incEdges H₁ v).length ≤ D₁)
    (hd₂ : ∀ v, (incEdges H₂ v).length ≤ D₂) (v : Fin N) :
    (incEdges (overlayGraph N H₁ H₂ h₁ h₂) v).length ≤ D₁ + D₂ := by
  rw [incEdges_overlay, List.length_append, List.length_map, List.length_map]
  exact Nat.add_le_add (hd₁ _) (hd₂ _)

/-- A boundary in the first layer stays a boundary in the overlay. -/
theorem cutEdges_overlay_length_ge (S : List (Fin N)) :
    (cutEdges H₁ (S.map (Fin.cast h₁.symm))).length ≤
      (cutEdges (overlayGraph N H₁ H₂ h₁ h₂) S).length := by
  unfold cutEdges
  rw [finRange_add_eq, List.filter_append, List.filter_map, List.length_append, List.length_map]
  refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_apply, Fin.addCases_left]
  have key : ∀ a : Fin H₁.numV, memBool a (S.map (Fin.cast h₁.symm)) = memBool (a.cast h₁) S := by
    intro a
    apply Bool.eq_iff_iff.mpr
    rw [memBool_iff, memBool_iff, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa using hb
    · intro ha
      exact ⟨a.cast h₁, ha, by simp⟩
  rw [key, key]

/-- **Cut expansion transfers to the overlay.** -/
theorem overlay_cutExpansion (E : Nat) (hexp : CutExpansion H₁ E) :
    CutExpansion (overlayGraph N H₁ H₂ h₁ h₂) E := by
  intro S hnd hlo hhi
  have hnd' : (S.map (Fin.cast h₁.symm)).Nodup :=
    hnd.map (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))
  have hlen : (S.map (Fin.cast h₁.symm)).length = S.length := List.length_map _
  have h := hexp (S.map (Fin.cast h₁.symm)) hnd' (by rw [hlen, h₁]; exact hlo)
    (by rw [hlen, h₁]; exact hhi)
  exact h.trans (cutEdges_overlay_length_ge N H₁ H₂ h₁ h₂ S)

/-- Walks of the first layer are walks of the overlay. -/
theorem overlay_walk {a b : Fin H₁.numV} (hw : Walk H₁ a b) :
    Walk (overlayGraph N H₁ H₂ h₁ h₂) (a.cast h₁) (b.cast h₁) := by
  induction hw with
  | nil u => exact .nil _
  | step e he _ ih =>
      refine .step (Fin.castAdd H₂.numE e) ?_ ih
      rw [overlay_endpoints_left]
      rcases he with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- **Connectivity transfers to the overlay.** -/
theorem overlay_connected (hconn : IsConnected H₁) :
    IsConnected (overlayGraph N H₁ H₂ h₁ h₂) := by
  intro u v
  have h := overlay_walk N H₁ H₂ h₁ h₂ (hconn (u.cast h₁.symm) (v.cast h₁.symm))
  simpa using h

/-- Parity sums split over concatenations. -/
theorem xorList_append' {α : Type} (f : α → Bool) (xs ys : List α) :
    xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih => simp only [List.cons_append, xorList, ih, Bool.xor_assoc]

/-- The routing that keeps the second layer and fixes every first-layer edge to `false`. -/
def overlayRoute : Fin (H₁.numE + H₂.numE) → Option (Fin H₂.numE) :=
  Fin.addCases (fun _ => none) (fun f => some f)

/-- **The overlay routing satisfies the routing parity conditions.** -/
theorem overlay_routing_spec (χ : Fin H₂.numV → Bool) (χG : Fin N → Bool)
    (hχ : ∀ u, χG u = χ (u.cast h₂.symm)) :
    TseitinRoutingSpec (overlayGraph N H₁ H₂ h₁ h₂) H₂ χG χ (overlayRoute H₁ H₂)
      (fun _ => false) (fun u => some (u.cast h₂.symm)) where
  odd := by
    intro u f
    simp only [branchIncident]
    rw [incEdges_overlay, xorList_append', xorList_map, xorList_map]
    have h1 : xorList (fun e => decide (overlayRoute H₁ H₂ (Fin.castAdd H₂.numE e) = some f))
        (incEdges H₁ (u.cast h₁.symm)) = false := by
      refine xorList_eq_false_of_forall _ _ (fun e _ => ?_)
      simp [overlayRoute]
    have h2 : xorList (fun g => decide (overlayRoute H₁ H₂ (Fin.natAdd H₁.numE g) = some f))
        (incEdges H₂ (u.cast h₂.symm)) =
        xorList (fun g => decide (f = g)) (incEdges H₂ (u.cast h₂.symm)) := by
      refine xorList_congr _ _ _ (fun g _ => ?_)
      simp only [overlayRoute, Fin.addCases_right, Option.some.injEq]
      exact decide_eq_decide.mpr eq_comm
    rw [h1, h2, xorList_decide_eq_memBool f (incEdges H₂ (u.cast h₂.symm))
      ((List.nodup_finRange _).filter _), Bool.false_xor]
  charge := by
    intro u
    have h0 : xorList (fun e => (overlayRoute H₁ H₂ e).isNone && false)
        (incEdges (overlayGraph N H₁ H₂ h₁ h₂) u) = false :=
      xorList_eq_false_of_forall _ _ (fun e _ => Bool.and_false _)
    rw [h0, Bool.false_xor]
    exact hχ u

/-- **Pullback to the second layer (`overlay_ac0Frege_pullback`).**  A depth-`d` refutation of the
Tseitin formula of the overlay, with the charge of the second layer, yields a depth-`max d 2`
refutation of the Tseitin formula of the second layer, at most `routingBound (D₁ + D₂) D₂` times
larger. -/
noncomputable def overlay_ac0Frege_pullback (χ : Fin H₂.numV → Bool) (χG : Fin N → Bool)
    (hχ : ∀ u, χG u = χ (u.cast h₂.symm)) (D₁ D₂ : Nat)
    (hd₁ : ∀ v, (incEdges H₁ v).length ≤ D₁) (hd₂ : ∀ v, (incEdges H₂ v).length ≤ D₂) {d : Nat}
    (π : AC0FregeRefutation (tseitinCNF (overlayGraph N H₁ H₂ h₁ h₂) χG) d) :
    { π' : AC0FregeRefutation (tseitinCNF H₂ χ) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * routingBound (D₁ + D₂) D₂ } :=
  routing_ac0Frege_pullback (overlayGraph N H₁ H₂ h₁ h₂) H₂ χG χ (overlayRoute H₁ H₂)
    (fun _ => false) (fun u => some (u.cast h₂.symm))
    (overlay_routing_spec N H₁ H₂ h₁ h₂ χ χG hχ) (D₁ + D₂) D₂
    (overlay_degree_le N H₁ H₂ h₁ h₂ D₁ D₂ hd₁ hd₂) hd₂ π

end Overlay

/-! ### Section 2: The explicit expander layer -/

/-- The explicit expander on `N` vertices, as a Tseitin graph. -/
abbrev mgtGraph (N : Nat) : TseitinGraph := simpleGraphToTseitin (explicitMGTGraph N)

/-- The expander layer has `N` vertices. -/
theorem mgtGraph_numV (N : Nat) : (mgtGraph N).numV = N := rfl

/-- Membership in the edge list of a simple graph. -/
theorem mem_simpleGraphEdges' {n : Nat} (G : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩

/-- Adjacent vertices of a simple graph are joined by an edge of its Tseitin graph. -/
theorem exists_edge_of_adj' {n : Nat} (G : SimpleGraphSpec n) {a b : Fin n}
    (hadj : G.adj a b = true) :
    ∃ e : Fin (simpleGraphToTseitin G).numE,
      (simpleGraphToTseitin G).endpoints e = (a, b) ∨
        (simpleGraphToTseitin G).endpoints e = (b, a) := by
  have hne : a ≠ b := fun heq => by subst heq; rw [G.irrefl a] at hadj; cases hadj
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
      ((mem_simpleGraphEdges' G (a, b)).mpr ⟨hlt, hadj⟩)
    exact ⟨⟨idx, hlt_len⟩, Or.inl hidx⟩
  · have hadj' : G.adj b a = true := by rw [G.symm]; exact hadj
    obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
      ((mem_simpleGraphEdges' G (b, a)).mpr ⟨hgt, hadj'⟩)
    exact ⟨⟨idx, hlt_len⟩, Or.inr hidx⟩

/-- A connected simple graph gives a connected Tseitin graph. -/
theorem simpleGraphToTseitin_connected' {n : Nat} (G : SimpleGraphSpec n)
    (hconn : GraphConnected G) : IsConnected (simpleGraphToTseitin G) := by
  intro (u : Fin n) (v : Fin n)
  have hreach := hconn u v
  induction hreach with
  | refl _ => exact .nil _
  | @step a b c _ hadj _ ih =>
      obtain ⟨e, he⟩ := exists_edge_of_adj' G hadj
      exact .step e he ih

/-- Every outer neighbour of `U` is the outer endpoint of a boundary edge, so the boundary is at
least as large as the outer neighbourhood. -/
theorem cutEdges_ge_extNbrs {n : Nat} (G : SimpleGraphSpec n) (U : List (Fin n)) :
    (extNbrs G U).length ≤ (cutEdges (simpleGraphToTseitin G) U).length := by
  let outer : Fin (simpleGraphToTseitin G).numE → Option (Fin n) := fun e =>
    let p : Fin n × Fin n := (simpleGraphToTseitin G).endpoints e
    if p.1 ∉ U then some p.1 else if p.2 ∉ U then some p.2 else none
  have hnd : (extNbrs G U).Nodup := (List.nodup_finRange n).filter _
  have hsub : extNbrs G U ⊆ (cutEdges (simpleGraphToTseitin G) U).filterMap outer := by
    intro w hw
    obtain ⟨hwU, u, huU, hadj⟩ := (mem_extNbrs_iff G U w).mp hw
    obtain ⟨e, he⟩ := exists_edge_of_adj' G hadj
    refine List.mem_filterMap.mpr ⟨e, ?_, ?_⟩
    · rcases he with h | h
      · exact mem_cutEdges_of _ U e (by rw [h]; exact huU) (by rw [h]; exact hwU)
      · refine (PNP.GraphBranchWidthAndTreeWidthCore.cutEdges_mem_iff _ U e).mpr (Or.inr ?_)
        rw [h]; exact ⟨hwU, huU⟩
    · rcases he with h | h
      · simp [outer, h, huU, hwU]
      · simp [outer, h, hwU]
  exact (hnd.subperm hsub).length_le.trans (List.length_filterMap_le _ _)

/-- The expander layer has degree at most `22`. -/
theorem mgtGraph_degree_le (N : Nat) (hN : 64 ≤ N) (v : Fin (mgtGraph N).numV) :
    (incEdges (mgtGraph N) v).length ≤ 22 :=
  (explicit_mgt_tseitin_dagRes_exp_lb N hN (vertexZeroCharge _)
    (vertexZeroCharge_total _ (by change 0 < N; omega))).1 v

/-- The expander layer has at most `22 N` edges. -/
theorem mgtGraph_numE_le (N : Nat) (hN : 64 ≤ N) : (mgtGraph N).numE ≤ 22 * N :=
  (explicit_mgt_tseitin_dagRes_exp_lb N hN (vertexZeroCharge _)
    (vertexZeroCharge_total _ (by change 0 < N; omega))).2.1

/-- The expander layer is connected. -/
theorem mgtGraph_connected (N : Nat) (hN : 3 ≤ N) : IsConnected (mgtGraph N) :=
  simpleGraphToTseitin_connected' _ (explicitMGTGraph_connected N hN)

/-- **Cut expansion of the expander layer (`mgtGraph_cutExpansion`).**  Every balanced vertex set
of the explicit expander on `N ≥ 64` vertices has at least `N / 93` boundary edges. -/
theorem mgtGraph_cutExpansion (N : Nat) (hN : 64 ≤ N) : CutExpansion (mgtGraph N) (N / 93) := by
  unfold CutExpansion
  change ∀ S : List (Fin N), S.Nodup → N / 3 < S.length → S.length ≤ 2 * N / 3 →
    N / 93 ≤ (cutEdges (mgtGraph N) S).length
  intro S hnd hlo hhi
  have hvtx := explicitMGTGraph_vertexExpander N hN
  have hdiv : ∀ k : Nat, N / 3 ≤ 31 * k → N / 93 ≤ k := by
    intro k hk
    have := Nat.div_le_div_right (c := 31) hk
    rw [Nat.mul_div_right _ (by decide), Nat.div_div_eq_div_mul] at this
    exact this
  by_cases hhalf : S.length ≤ N / 2
  · have hex := hvtx S hnd (by omega) hhalf
    have hcut : (extNbrs (explicitMGTGraph N) S).length ≤ (cutEdges (mgtGraph N) S).length :=
      cutEdges_ge_extNbrs (explicitMGTGraph N) S
    exact hdiv _ (by omega)
  · -- Pass to the complement, which has the same boundary.
    let Sc : List (Fin N) := (List.finRange N).filter fun v => !memBool v S
    have hScnd : Sc.Nodup := (List.nodup_finRange N).filter _
    have hpos : ((List.finRange N).filter fun v => memBool v S).length = S.length := by
      apply List.Perm.length_eq
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange N).filter _) hnd]
      intro v
      simp [memBool_iff]
    have hsum := List.length_eq_length_filter_add (l := List.finRange N) (fun v => memBool v S)
    rw [List.length_finRange, hpos] at hsum
    have hSc_len : Sc.length = N - S.length := by
      change ((List.finRange N).filter fun v => !memBool v S).length = N - S.length
      omega
    have hex := hvtx Sc hScnd (by omega) (by omega)
    have hcut : (extNbrs (explicitMGTGraph N) Sc).length ≤ (cutEdges (mgtGraph N) Sc).length :=
      cutEdges_ge_extNbrs (explicitMGTGraph N) Sc
    have hsame : cutEdges (mgtGraph N) Sc = cutEdges (mgtGraph N) S := by
      unfold cutEdges
      apply List.filter_congr
      intro e _
      have hm : ∀ v : Fin N, memBool v Sc = !memBool v S := by
        intro v
        apply Bool.eq_iff_iff.mpr
        rw [memBool_iff]
        simp [Sc]
      have hm' : ∀ v : Fin (mgtGraph N).numV, memBool v Sc = !memBool v S := hm
      rw [hm', hm']
      cases memBool ((mgtGraph N).endpoints e).1 S <;>
        cases memBool ((mgtGraph N).endpoints e).2 S <;> rfl
    rw [hsame] at hcut
    exact hdiv _ (by omega)

/-! ### Section 3: The explicit expander family -/

/-- **The explicit expander family `prstExpander m`.**  The explicit expander on the
`2 m (m + 1)` vertices of `benSassonGraph m`, overlaid with the edges of `benSassonGraph m`. -/
abbrev prstExpander (m : Nat) : TseitinGraph :=
  overlayGraph (bsNumV m) (mgtGraph (bsNumV m)) (benSassonGraph m) rfl rfl

/-- `prstExpander m` has `2 m (m + 1)` vertices. -/
theorem prstExpander_numV (m : Nat) : (prstExpander m).numV = 2 * ((m + 1) * m) := rfl

/-- For `m ≥ 6` the vertex set is large enough for the expander bounds. -/
theorem bsNumV_ge_64 (m : Nat) (hm : 6 ≤ m) : 64 ≤ bsNumV m := by
  unfold bsNumV
  nlinarith

/-- `prstExpander m` has at most `22 n + bsNumE m` edges, where `n = 2 m (m + 1)`. -/
theorem prstExpander_numE_le (m : Nat) (hm : 6 ≤ m) :
    (prstExpander m).numE ≤ 22 * bsNumV m + bsNumE m :=
  Nat.add_le_add_right (mgtGraph_numE_le _ (bsNumV_ge_64 m hm)) _

/-- `prstExpander m` has degree at most `25`. -/
theorem prstExpander_degree_le (m : Nat) (hm : 6 ≤ m) (v : Fin (prstExpander m).numV) :
    (incEdges (prstExpander m) v).length ≤ 25 :=
  overlay_degree_le (bsNumV m) (mgtGraph (bsNumV m)) (benSassonGraph m) rfl rfl 22 3
    (mgtGraph_degree_le _ (bsNumV_ge_64 m hm)) (benSassonGraph_degree_le_three m) v

/-- `prstExpander m` is connected. -/
theorem prstExpander_connected (m : Nat) (hm : 6 ≤ m) : IsConnected (prstExpander m) :=
  overlay_connected (bsNumV m) (mgtGraph (bsNumV m)) (benSassonGraph m) rfl rfl
    (mgtGraph_connected _ (by have := bsNumV_ge_64 m hm; omega))

/-- **`prstExpander m` is a cut expander:** every balanced vertex set has at least `n / 93`
boundary edges, `n = 2 m (m + 1)`. -/
theorem prstExpander_cutExpansion (m : Nat) (hm : 6 ≤ m) :
    CutExpansion (prstExpander m) (bsNumV m / 93) :=
  overlay_cutExpansion (bsNumV m) (mgtGraph (bsNumV m)) (benSassonGraph m) rfl rfl _
    (mgtGraph_cutExpansion _ (bsNumV_ge_64 m hm))

/-- Ben-Sasson's charge has odd total charge on `prstExpander m`. -/
theorem prstExpander_charge_total (m : Nat) (hm : 1 ≤ m) :
    totalCharge (prstExpander m) (benSassonCharge m) = true :=
  benSassonCharge_total_true hm

/-! ### Section 4: The lower bound -/

/-- The constant overhead of the overlay pullback for degrees `25` and `3`. -/
theorem routingBound_25_3 : routingBound (22 + 3) 3 = 15361 := by
  unfold routingBound routingMaxSz; rfl

/-- **Bounded-depth Frege lower bound for Tseitin on the explicit expanders
(`prst_ac0_frege_tseitin_lb`).**  Let `d' = max d 2`, `E₀ = 5 ^ (d' + 4)`, `E = 5 ^ (d' + 5)` and
`N₀ = (200 E₀²) ^ E`.  For every `m ≥ N₀`, every depth-`d` `AC⁰`-Frege refutation `π` of the
Tseitin formula of `prstExpander m` with Ben-Sasson's charge satisfies
`2 ^ natRoot E m ≤ 15361 · |π|`. -/
theorem prst_ac0_frege_tseitin_lb (d : Nat) :
    let d' := max d 2
    let E₀ := 5 ^ (d' + 4)
    let E := 5 ^ (d' + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ m : Nat, N₀ ≤ m → ∀ π : AC0FregeRefutation (tseitinCNF (prstExpander m) (benSassonCharge m)) d,
      2 ^ natRoot E m ≤ π.symbolSize * 15361 := by
  intro d' E₀ E N₀ m hm π
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have h200 : 200 ≤ N₀ := by
    have h1 : 200 ≤ 200 * E₀ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (Nat.le_self_pow (by omega) _)
  have hm6 : 6 ≤ m := by omega
  obtain ⟨π', hπ'⟩ := overlay_ac0Frege_pullback (bsNumV m) (mgtGraph (bsNumV m)) (benSassonGraph m)
    rfl rfl (benSassonCharge m) (benSassonCharge m) (fun _ => rfl) 22 3
    (mgtGraph_degree_le _ (bsNumV_ge_64 m hm6)) (benSassonGraph_degree_le_three m) π
  have hlb := (ac0Frege_tseitin_exponential_lower_bound d' m hm π').2
  rw [routingBound_25_3] at hπ'
  exact hlb.trans hπ'

/-- `natRoot` is monotone in its argument. -/
theorem natRoot_mono (e : Nat) (he : 1 ≤ e) {a b : Nat} (hab : a ≤ b) : natRoot e a ≤ natRoot e b :=
  natRoot_ge_of_pow_le he ((natRoot_pow_le e a he).trans hab)

/-- **The lower bound in terms of the number of vertices.**  With `n = 2 m (m + 1)` vertices, the
bound `2 ^ natRoot E m` is at least `2 ^ natRoot (2 E) (n / 4)`, i.e. `2 ^ (n ^ (1 / (2 E)))` up
to constants. -/
theorem prst_ac0_frege_tseitin_lb_vertices (d : Nat) :
    let d' := max d 2
    let E₀ := 5 ^ (d' + 4)
    let E := 5 ^ (d' + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ m : Nat, N₀ ≤ m → ∀ π : AC0FregeRefutation (tseitinCNF (prstExpander m) (benSassonCharge m)) d,
      2 ^ natRoot (2 * E) (bsNumV m / 4) ≤ π.symbolSize * 15361 := by
  intro d' E₀ E N₀ m hm π
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hlb := prst_ac0_frege_tseitin_lb d m hm π
  refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hlb
  -- `r ^ (2 E) ≤ n / 4 ≤ m²` gives `r ^ E ≤ m`.
  have hr := natRoot_pow_le (2 * E) (bsNumV m / 4) (by omega)
  have hn4 : bsNumV m / 4 ≤ m * m := by
    unfold bsNumV
    have : 2 * ((m + 1) * m) / 4 ≤ (m + 1) * m / 2 := by omega
    have h2 : (m + 1) * m / 2 ≤ m * m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp
      · have : (m + 1) * m ≤ 2 * (m * m) := by nlinarith
        omega
    omega
  have hsq : (natRoot (2 * E) (bsNumV m / 4) ^ E) * (natRoot (2 * E) (bsNumV m / 4) ^ E) ≤ m * m := by
    rw [← Nat.pow_add, ← two_mul]
    exact hr.trans hn4
  have hle : natRoot (2 * E) (bsNumV m / 4) ^ E ≤ m := Nat.mul_self_le_mul_self_iff.mp hsq
  exact natRoot_ge_of_pow_le hE hle

/-! ### Section 5: Every odd charge -/

/-- **Walks carry parity.**  For a walk from `a` to `b` there is an edge set whose parity at every
vertex `u` is `[a = u] ⊕ [b = u]`: the edges used an odd number of times. -/
theorem walk_parity (G : TseitinGraph) {a b : Fin G.numV} (hw : Walk G a b) :
    ∃ F : Assignment G.numE, ∀ u, parityAt G u F = xor (decide (a = u)) (decide (b = u)) := by
  induction hw with
  | nil a =>
      refine ⟨fun _ => false, fun u => ?_⟩
      rw [parityAt, xorList_const_false]
      cases decide (a = u) <;> rfl
  | @step a m b e he _ ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨fun e' => xor (F e') (decide (e = e')), fun u => ?_⟩
      have h1 : parityAt G u (fun e' => xor (F e') (decide (e = e'))) =
          xor (parityAt G u F) (xorList (fun e' => decide (e = e')) (incEdges G u)) :=
        xorList_xor_eq _ _ _
      rw [h1, hF u, xorList_decide_eq_memBool e (incEdges G u) ((List.nodup_finRange _).filter _),
        memBool_incEdges_eq_xor]
      rcases he with h | h <;> rw [h] <;>
        cases decide (a = u) <;> cases decide (m = u) <;> cases decide (b = u) <;> rfl

/-- **Parity joins.**  On a connected graph, every vertex function `τ` with even total is the
parity profile of some edge set. -/
theorem exists_parity_join (G : TseitinGraph) (hconn : IsConnected G) (hV : 0 < G.numV)
    (τ : Fin G.numV → Bool) (hτ : totalCharge G τ = false) :
    ∃ F : Assignment G.numE, ∀ u, parityAt G u F = τ u := by
  let r : Fin G.numV := ⟨0, hV⟩
  have hw : ∀ v, ∃ F : Assignment G.numE, ∀ u,
      parityAt G u F = xor (decide (r = u)) (decide (v = u)) :=
    fun v => walk_parity G (hconn r v)
  choose Fv hFv using hw
  refine ⟨fun e => xorList (fun v => τ v && Fv v e) (List.finRange G.numV), fun u => ?_⟩
  unfold parityAt
  rw [xorList_comm_swap]
  have h1 : (fun v => xorList (fun e => τ v && Fv v e) (incEdges G u)) =
      fun v => xor (decide (r = u) && τ v) (τ v && decide (v = u)) := by
    funext v
    rw [xorList_and_left]
    have := hFv v u
    unfold parityAt at this
    rw [this]
    cases τ v <;> cases decide (r = u) <;> cases decide (v = u) <;> rfl
  rw [h1, xorList_xor_eq, xorList_and_left]
  have htot : xorList τ (List.finRange G.numV) = false := hτ
  rw [htot, Bool.and_false, Bool.false_xor]
  have h2 : (fun v => τ v && decide (v = u)) = fun v => if u = v then τ u else false := by
    funext v
    by_cases h : u = v
    · subst h; simp
    · have h' : ¬ v = u := fun hv => h hv.symm
      simp [h, h']
  rw [h2]
  exact xorList_point_mass (τ u) u _ (List.nodup_finRange _) (List.mem_finRange u)

section OverlayFix

variable (N : Nat) (H₁ H₂ : TseitinGraph) (h₁ : H₁.numV = N) (h₂ : H₂.numV = N)

/-- **The overlay routing with fixed first-layer values.**  If the first-layer edges are fixed to
an edge set `F`, the charge of the overlay must be the charge of the second layer plus the parity
of `F`. -/
theorem overlay_routing_spec_fix (F : Assignment H₁.numE) (χ : Fin H₂.numV → Bool)
    (χG : Fin N → Bool)
    (hχ : ∀ u, χG u = xor (parityAt H₁ (u.cast h₁.symm) F) (χ (u.cast h₂.symm))) :
    TseitinRoutingSpec (overlayGraph N H₁ H₂ h₁ h₂) H₂ χG χ (overlayRoute H₁ H₂)
      (Fin.addCases F (fun _ => false)) (fun u => some (u.cast h₂.symm)) where
  odd := (overlay_routing_spec N H₁ H₂ h₁ h₂ χ (fun u => χ (u.cast h₂.symm))
    (fun _ => rfl)).odd
  charge := by
    intro u
    rw [incEdges_overlay, xorList_append', xorList_map, xorList_map]
    have h1 : xorList (fun e => (overlayRoute H₁ H₂ (Fin.castAdd H₂.numE e)).isNone &&
        Fin.addCases F (fun _ => false) (Fin.castAdd H₂.numE e)) (incEdges H₁ (u.cast h₁.symm)) =
        parityAt H₁ (u.cast h₁.symm) F :=
      xorList_congr _ _ _ (fun e _ => by simp [overlayRoute])
    have h2 : xorList (fun f => (overlayRoute H₁ H₂ (Fin.natAdd H₁.numE f)).isNone &&
        Fin.addCases F (fun _ => false) (Fin.natAdd H₁.numE f)) (incEdges H₂ (u.cast h₂.symm)) =
        false :=
      xorList_eq_false_of_forall _ _ (fun f _ => by simp [overlayRoute])
    rw [h1, h2, Bool.xor_false]
    exact hχ u

/-- **Pullback with fixed first-layer values.** -/
noncomputable def overlay_ac0Frege_pullback_fix (F : Assignment H₁.numE) (χ : Fin H₂.numV → Bool)
    (χG : Fin N → Bool)
    (hχ : ∀ u, χG u = xor (parityAt H₁ (u.cast h₁.symm) F) (χ (u.cast h₂.symm))) (D₁ D₂ : Nat)
    (hd₁ : ∀ v, (incEdges H₁ v).length ≤ D₁) (hd₂ : ∀ v, (incEdges H₂ v).length ≤ D₂) {d : Nat}
    (π : AC0FregeRefutation (tseitinCNF (overlayGraph N H₁ H₂ h₁ h₂) χG) d) :
    { π' : AC0FregeRefutation (tseitinCNF H₂ χ) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * routingBound (D₁ + D₂) D₂ } :=
  routing_ac0Frege_pullback (overlayGraph N H₁ H₂ h₁ h₂) H₂ χG χ (overlayRoute H₁ H₂)
    (Fin.addCases F (fun _ => false)) (fun u => some (u.cast h₂.symm))
    (overlay_routing_spec_fix N H₁ H₂ h₁ h₂ F χ χG hχ) (D₁ + D₂) D₂
    (overlay_degree_le N H₁ H₂ h₁ h₂ D₁ D₂ hd₁ hd₂) hd₂ π

end OverlayFix

/-- **The lower bound for every odd charge (`prst_ac0_frege_tseitin_lb_anyCharge`).**  For every
depth `d`, every `m ≥ N₀` (as in `prst_ac0_frege_tseitin_lb`) and every charge `χ` of odd total on
`prstExpander m`, every depth-`d` `AC⁰`-Frege refutation of the Tseitin formula of
`prstExpander m` with charge `χ` has size at least `2 ^ natRoot (5 ^ (d' + 5)) m / 15361`.  The
charge is moved onto Ben-Sasson's charge by fixing the expander edges to a parity join. -/
theorem prst_ac0_frege_tseitin_lb_anyCharge (d : Nat) :
    let d' := max d 2
    let E₀ := 5 ^ (d' + 4)
    let E := 5 ^ (d' + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ m : Nat, N₀ ≤ m → ∀ χ : Fin (prstExpander m).numV → Bool,
      totalCharge (prstExpander m) χ = true →
      ∀ π : AC0FregeRefutation (tseitinCNF (prstExpander m) χ) d,
        2 ^ natRoot E m ≤ π.symbolSize * 15361 := by
  intro d' E₀ E N₀ m hm χ hodd π
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have h200 : 200 ≤ N₀ := by
    have h1 : 200 ≤ 200 * E₀ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (Nat.le_self_pow (by omega) _)
  have hm6 : 6 ≤ m := by omega
  have h64 := bsNumV_ge_64 m hm6
  let τ : Fin (mgtGraph (bsNumV m)).numV → Bool := fun u => xor (χ u) (benSassonCharge m u)
  have hτ : totalCharge (mgtGraph (bsNumV m)) τ = false := by
    have h1 : totalCharge (mgtGraph (bsNumV m)) τ =
        xorList (fun u : Fin (bsNumV m) => xor (χ u) (benSassonCharge m u))
          (List.finRange (bsNumV m)) := rfl
    have h2 : xorList χ (List.finRange (bsNumV m)) = true := hodd
    have h3 : xorList (benSassonCharge m) (List.finRange (bsNumV m)) = true :=
      benSassonCharge_total_true (by omega)
    rw [h1, xorList_xor_eq, h2, h3]
    rfl
  obtain ⟨F, hF⟩ := exists_parity_join (mgtGraph (bsNumV m))
    (mgtGraph_connected _ (by omega)) (by change 0 < bsNumV m; omega) τ hτ
  obtain ⟨π', hπ'⟩ := overlay_ac0Frege_pullback_fix (bsNumV m) (mgtGraph (bsNumV m))
    (benSassonGraph m) rfl rfl F (benSassonCharge m) χ
    (fun u => by
      have := hF u
      change parityAt (mgtGraph (bsNumV m)) u F = xor (χ u) (benSassonCharge m u) at this
      change χ u = xor (parityAt (mgtGraph (bsNumV m)) u F) (benSassonCharge m u)
      rw [this]
      cases χ u <;> cases benSassonCharge m u <;> rfl)
    22 3 (mgtGraph_degree_le _ h64) (benSassonGraph_degree_le_three m) π
  have hlb := (ac0Frege_tseitin_exponential_lower_bound d' m hm π').2
  rw [routingBound_25_3] at hπ'
  exact hlb.trans hπ'

/-! ### Section 6: Super-constant depth -/

/-- A crude bound: `5 d + 28 ≤ 5 ^ (d + 5)`. -/
theorem five_mul_add_le_pow (d : Nat) : 5 * d + 28 ≤ 5 ^ (d + 5) := by
  have h := Nat.lt_pow_self (n := d) (a := 5) (by omega)
  have h2 : 5 ^ (d + 5) = 3125 * 5 ^ d := by ring
  omega

/-- `200 · 25 ^ k ≤ 2 ^ (5 k + 8)`. -/
theorem two_hundred_mul_le (k : Nat) : 200 * (5 ^ k) ^ 2 ≤ 2 ^ (5 * k + 8) := by
  have h1 : (5 ^ k) ^ 2 = 25 ^ k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have h2 : 25 ^ k ≤ 32 ^ k := Nat.pow_le_pow_left (by omega) k
  have h3 : 32 ^ k = 2 ^ (5 * k) := by rw [Nat.pow_mul]
  have h4 : 2 ^ (5 * k + 8) = 2 ^ (5 * k) * 256 := by rw [Nat.pow_add]
  rw [h1, h4]
  rw [h3] at h2
  omega

/-- **Super-constant depth (`prst_superconstant_depth_lb`).**  Let `d' = max d 2`,
`E = 5 ^ (d' + 5)`, `A = E + 5 d' + 28` and `m = 2 ^ (E A)`.  Then `prstExpander m` has
`n ≤ 2 ^ (4 E² + 2)` vertices, and every depth-`d` `AC⁰`-Frege refutation of its Tseitin formula has
size at least `2 ^ (2 ^ E) / 15361`.  Since `log₂ n ≤ 4 E² + 2`, this is size
`2 ^ (2 ^ (√((log₂ n - 2) / 4)))` at depth `d` with `5 ^ (d' + 5) ≈ √(log₂ n) / 2`, i.e. at depth
`Θ(log log n)`: a super-polynomial lower bound for Frege proofs of super-constant depth. -/
theorem prst_superconstant_depth_lb (d : Nat) :
    let d' := max d 2
    let E := 5 ^ (d' + 5)
    let A := E + 5 * d' + 28
    let m := 2 ^ (E * A)
    bsNumV m ≤ 2 ^ (4 * E ^ 2 + 2) ∧
      ∀ π : AC0FregeRefutation (tseitinCNF (prstExpander m) (benSassonCharge m)) d,
        2 ^ (2 ^ E) ≤ π.symbolSize * 15361 := by
  intro d' E A m
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hAE : A ≤ 2 * E := by
    have := five_mul_add_le_pow d'
    omega
  refine ⟨?_, fun π => ?_⟩
  · -- `n = 2 (m + 1) m ≤ 4 m² = 2 ^ (2 E A + 2) ≤ 2 ^ (4 E² + 2)`.
    have hm1 : 1 ≤ m := Nat.one_le_two_pow
    have h1 : bsNumV m ≤ 4 * (m * m) := by unfold bsNumV; nlinarith
    have h2 : 4 * (m * m) = 2 ^ (2 * (E * A) + 2) := by
      rw [show 2 * (E * A) + 2 = (E * A + E * A) + 2 by ring, Nat.pow_add, Nat.pow_add]
      ring
    have h3 : 2 * (E * A) + 2 ≤ 4 * E ^ 2 + 2 := by
      have := Nat.mul_le_mul_left E hAE
      nlinarith
    exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by omega) h3)
  · have hN₀ : (200 * (5 ^ (d' + 4)) ^ 2) ^ E ≤ m := by
      have h1 := two_hundred_mul_le (d' + 4)
      have h2 : 2 ^ (5 * (d' + 4) + 8) ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 ^ A) ^ E = m := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [← h3]
      exact Nat.pow_le_pow_left (h1.trans h2) E
    have hlb := prst_ac0_frege_tseitin_lb d m hN₀ π
    have hroot : 2 ^ E ≤ natRoot E m := by
      apply natRoot_ge_of_pow_le hE
      have h3 : (2 ^ A) ^ E = m := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [← h3]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) E
    exact (Nat.pow_le_pow_right (by omega) hroot).trans hlb

/-! ### Section 7: Upper bounds in stronger systems -/

/-- **Linear `Res(⊕)` refutation** of the Tseitin formula of `prstExpander m`. -/
theorem prst_parity_refutation_linear (m : Nat) (hm : 1 ≤ m) :
    ∃ π : ParityExtendedResProof (tseitinCNF (prstExpander m) (benSassonCharge m)),
      π.size ≤ 2 * bsNumV m + 1 :=
  tseitin_parity_refutation_linear _ _ (prstExpander_charge_total m hm)

/-- Clauses of a Tseitin formula have at most degree-many literals. -/
theorem tseitin_clause_length_le (G : TseitinGraph) (χ : Fin G.numV → Bool) (D : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D) : ∀ c ∈ tseitinCNF G χ, c.length ≤ D := by
  intro c hc
  obtain ⟨v, hv⟩ := (mem_tseitinCNF_iff _ _ c).mp hc
  have := congrArg List.length (mem_parityClausesAux_spec _ _ c hv).1
  rw [List.length_map] at this
  rw [this]
  exact hdeg v

/-- Ben-Sasson's graph has at most `2 n` edges, `n = 2 m (m + 1)`. -/
theorem bsNumE_le (m : Nat) : bsNumE m ≤ 2 * bsNumV m := by
  unfold bsNumE bsNumV
  have h1 : (m + 1) * (m - 1) ≤ (m + 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
  have h2 : m * m ≤ (m + 1) * m := Nat.mul_le_mul_right _ (Nat.le_succ m)
  omega

/-- **Polynomial-size depth-`6` `AC⁰[2]`-Frege refutation** of the Tseitin formula of
`prstExpander m`, with at most `(2 n + 1) (2 ^ 25 · 6170 + 480 n + 33) + 6` lines,
`n = 2 m (m + 1)`. -/
theorem prst_ac02_poly_refutation (m : Nat) (hm : 6 ≤ m) :
    ∃ π : AC02BoundedProof (tseitinCNF (prstExpander m) (benSassonCharge m)) 6,
      π.proof.stepCount ≤ (2 * bsNumV m + 1) * (2 ^ 25 * 6170 + 480 * bsNumV m + 33) + 6 := by
  obtain ⟨π0, hπ0⟩ := prst_parity_refutation_linear m (by omega)
  obtain ⟨π, hst, -⟩ := ac02_p_simulates_resXor π0
  refine ⟨π, hst.trans ?_⟩
  have hw : maxCNFClauseLen (tseitinCNF (prstExpander m) (benSassonCharge m)) ≤ 25 :=
    maxCNFClauseLen_le_of_forall
      (tseitin_clause_length_le _ _ 25 (prstExpander_degree_le m hm))
  have hE : (prstExpander m).numE ≤ 24 * bsNumV m := by
    have := prstExpander_numE_le m hm
    have := bsNumE_le m
    omega
  generalize maxCNFClauseLen (tseitinCNF (prstExpander m) (benSassonCharge m)) = w at hw ⊢
  have h2w : 2 ^ w ≤ 2 ^ 25 := Nat.pow_le_pow_right (by omega) hw
  have hpoly : 8 * w ^ 2 + 46 * w + 20 ≤ 6170 := by nlinarith
  have hper : 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * (prstExpander m).numE + w + 8 ≤
      2 ^ 25 * 6170 + 480 * bsNumV m + 33 := by
    have := Nat.mul_le_mul h2w hpoly
    omega
  exact Nat.add_le_add_right (Nat.mul_le_mul hπ0 hper) 6

/-- **`AC⁰[2]`-Frege versus `AC⁰`-Frege on the explicit expanders.**  Depth-`6` `AC⁰[2]`-Frege
refutes the Tseitin formulas of `prstExpander m` in polynomial size, while for every depth `d`
all large enough instances need depth-`d` `AC⁰`-Frege size `2 ^ natRoot (5 ^ (d' + 5)) m / 15361`. -/
theorem prst_ac02_vs_ac0Frege_separation (d : Nat) :
    (∀ m : Nat, 6 ≤ m → ∃ π : AC02BoundedProof (tseitinCNF (prstExpander m) (benSassonCharge m)) 6,
      π.proof.stepCount ≤ (2 * bsNumV m + 1) * (2 ^ 25 * 6170 + 480 * bsNumV m + 33) + 6) ∧
    (let d' := max d 2
     let E₀ := 5 ^ (d' + 4)
     let E := 5 ^ (d' + 5)
     let N₀ := (200 * E₀ ^ 2) ^ E
     ∀ m : Nat, N₀ ≤ m →
       ∀ π : AC0FregeRefutation (tseitinCNF (prstExpander m) (benSassonCharge m)) d,
         2 ^ natRoot E m ≤ π.symbolSize * 15361) :=
  ⟨prst_ac02_poly_refutation, prst_ac0_frege_tseitin_lb d⟩

/-! ### Section 8: Resolution, decision trees, and restrictions on the explicit expanders -/

/-- **Resolution width.**  Every DAG-resolution refutation of the Tseitin formula of
`prstExpander m` (`m ≥ 6`) has width at least `n / 93`. -/
theorem prst_dagRes_width_lb (m : Nat) (hm : 6 ≤ m)
    (π : DAGResProof (tseitinCNF (prstExpander m) (benSassonCharge m))) :
    bsNumV m / 93 ≤ π.width :=
  tseitin_width_ge_expansion _ _ (prstExpander_connected m hm)
    (prstExpander_charge_total m (by omega)) (by have := bsNumV_ge_64 m hm; change 3 ≤ bsNumV m; omega)
    _ (prstExpander_cutExpansion m hm) π

/-- **Decision trees.**  Every decision tree solving the Tseitin search problem of
`prstExpander m` (`m ≥ 6`) has height at least `n / 93 - 25`. -/
theorem prst_shallow_tree_lb (m : Nat) (hm : 6 ≤ m)
    (T : DPLLRefutation (tseitinCNF (prstExpander m) (benSassonCharge m))) :
    bsNumV m / 93 - 25 ≤ dpllHeight T.tree :=
  shallow_tree_consistent_with_tseitin _ _ (prstExpander_connected m hm)
    (prstExpander_charge_total m (by omega))
    (by have := bsNumV_ge_64 m hm; change 3 ≤ bsNumV m; omega) 25 _
    (prstExpander_degree_le m hm) (prstExpander_cutExpansion m hm) T

/-- **Hardness under sparse restrictions.**  For every edge restriction `ρ` of `prstExpander m`
(`m ≥ 6`), the restricted formula is the Tseitin formula of the free subgraph with an odd charge
(so it is unsatisfiable), the free subgraph has cut expansion `n / 93 - numFixed ρ`, and if it is
connected, every decision tree solving its search problem has height at least
`n / 93 - numFixed ρ - 25`. -/
theorem prst_restriction_keeps_hardness (m : Nat) (hm : 6 ≤ m)
    (ρ : EdgeRestriction (prstExpander m).numE) :
    (tseitinCNF (restrictGraph (prstExpander m) ρ)
        (restrictCharge (prstExpander m) (benSassonCharge m) ρ)).Unsatisfiable ∧
      CutExpansion (restrictGraph (prstExpander m) ρ) (bsNumV m / 93 - numFixed ρ) ∧
      (IsConnected (restrictGraph (prstExpander m) ρ) →
        ∀ T : DPLLRefutation (tseitinCNF (restrictGraph (prstExpander m) ρ)
          (restrictCharge (prstExpander m) (benSassonCharge m) ρ)),
          bsNumV m / 93 - numFixed ρ - 25 ≤ dpllHeight T.tree) :=
  ⟨restricted_tseitin_unsat _ _ (prstExpander_charge_total m (by omega)) ρ,
    expansion_survives_restriction _ _ (prstExpander_cutExpansion m hm) ρ,
    fun hconn T => restricted_shallow_tree_lb _ _ (prstExpander_charge_total m (by omega))
      (by have := bsNumV_ge_64 m hm; change 3 ≤ bsNumV m; omega) 25 _
      (prstExpander_degree_le m hm) (prstExpander_cutExpansion m hm) ρ hconn T⟩

/-- **One round of random edge restrictions on the explicit expanders.**  For any family of `w`-DNFs
over the edge variables of `prstExpander m`, a uniformly random restriction with `ℓ` free edges
leaves some canonical decision tree of depth at least `s` with probability at most
`|Fs| · (8 w ℓ / (numE - ℓ + 1)) ^ s` (`prst_multi_switching_lemma`).  This is the first round of a
switching argument only: iterating it does not keep the Tseitin structure alive, which is what
PRST's expander switching lemma achieves and what is not formalized here. -/
theorem prst_expander_edge_switching (m : Nat)
    (Fs : List (PNP.PRSTExpanderSwitchingLemmaCore.SDNF (prstExpander m).numE)) (w s ℓ : Nat)
    (hw : 0 < w) (hFs : ∀ F ∈ Fs, PNP.PRSTExpanderSwitchingLemmaCore.IsWidthDNF w F)
    (hℓ : ℓ ≤ (prstExpander m).numE) :
    (PNP.PRSTExpanderSwitchingLemmaCore.multiBadSet Fs s ℓ).card *
        ((prstExpander m).numE - ℓ + 1) ^ s ≤
      Fs.length * ((PNP.PRSTExpanderSwitchingLemmaCore.RSpace (prstExpander m).numE ℓ).card *
        (8 * w * ℓ) ^ s) :=
  PNP.PRSTExpanderSwitchingLemmaCore.prst_multi_switching_lemma Fs w s ℓ hw hFs hℓ

end PNP.PRSTPolylogFregeTseitinLB
