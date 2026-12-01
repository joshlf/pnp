/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicPebblingSpaceCore
import PNP.PCRShadowLocalityAndMatching

/-!
# Nullstellensatz & Polynomial Calculus Space–Degree Separation over Every Field

This module establishes the 2-XOR shadow locality projection from Blackboard Polynomial Calculus
(`PCRSpaceProof F (pebXorCNF G)`) and Blackboard Nullstellensatz (`NSSpaceProof F (pebXorCNF G)`)
to black–white DAG pebbling (`BWPebTrace G`) over every `[Field F]`, proving an `Ω(h)` algebraic
monomial-space lower bound on constant-degree (`≤ 6`), linear-size `pebXorCNF (treePebDAG h)`.

## Main Results

1. `XORBlock`, `XORShadowState`, and `xor_shadow_compress`: Hall `2`-matching shadow compression
   on 2-XOR twin variables over any `[Field F]`, maintaining vertex support `≤ 4 * s` and
   disjoint 2-variable blocks `≤ 2 * s`.
2. `AlgXORTrace`, `algXORTrace_to_xorRefutation`, `pcrSpace_to_xorRefutation`, and
   `nsSpace_to_xorRefutation`: 1-step `AlgXORTrace` and 2-step `XORRefutation G` extraction of
   maximum support `≤ 4 * s + 3` from any `PCRSpaceProof` or `NSSpaceProof` over `[Field F]`.
3. `xorRefutation_to_bwPebTrace`: two-pass black–white pebbling extraction producing a valid
   `BWPebTrace G` of peak pebble count `≤ ref.maxSpace + 3`.
4. `pcr_monomialSpace_lb_treePebDAG`, `ns_monomialSpace_lb_treePebDAG`, and
   `pcr_monomialSpace_separates_from_degree_all_fields`: unconditional `Ω(h)` monomial-space vs.
   constant degree (`≤ 6`), linear-size separation on `pebXorCNF (treePebDAG h)` over every
   field `[Field F]`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NullstellensatzSpaceDegreeTradeoff

open PNP
open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.PCRShadowLocalityAndMatching
open PNP.AlgebraicPebblingSpaceCore

section Section1

/-- Vertex support of a DAG vertex's local pebbling axiom `pebVertAx G v`: `{v}` for a source,
or `{v, u, w}` for an internal vertex with parents `(u, w)`. -/
def pebVertScope (G : PebDAG) (v : Fin G.numVerts) : Finset (Fin G.numVerts) :=
  match G.parents v with
  | none => {v}
  | some (u, w) => {v, u, w}

/-- `pebVertScope G v` has cardinality at most `3`. -/
theorem pebVertScope_card_le (G : PebDAG) (v : Fin G.numVerts) :
    (pebVertScope G v).card ≤ 3 := by
  dsimp only [pebVertScope]
  cases G.parents v with
  | none => simp
  | some uw =>
      rcases uw with ⟨u, w⟩
      calc ({v, u, w} : Finset (Fin G.numVerts)).card
          ≤ ({u, w} : Finset (Fin G.numVerts)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({w} : Finset (Fin G.numVerts)).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp

/-- Every vertex belongs to its own `pebVertScope`. -/
@[simp] theorem mem_pebVertScope_self (G : PebDAG) (v : Fin G.numVerts) :
    v ∈ pebVertScope G v := by
  dsimp only [pebVertScope]
  cases G.parents v <;> simp

/-- `pebVertScope G v` contains both predecessors when `G.parents v = some (u, w)`. -/
theorem pebVertScope_parents_mem {G : PebDAG} {v u w : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) :
    u ∈ pebVertScope G v ∧ w ∈ pebVertScope G v := by
  dsimp only [pebVertScope]
  rw [hp]
  simp

/-- `pebVertAx G v` depends only on the vertex coordinates inside `pebVertScope G v`. -/
theorem pebVertAx_local {G : PebDAG} {v : Fin G.numVerts} {z₁ z₂ : Fin G.numVerts → Bool}
    (h : ∀ x ∈ pebVertScope G v, z₁ x = z₂ x) :
    pebVertAx G v z₁ → pebVertAx G v z₂ := by
  dsimp only [pebVertAx, pebVertScope] at *
  cases hp : G.parents v with
  | none =>
      rw [hp] at h
      intro hz
      rw [← h v (by simp), hz]
  | some uw =>
      rcases uw with ⟨u, w⟩
      rw [hp] at h
      intro hax huw
      have hu : z₁ u = z₂ u := h u (by simp)
      have hw : z₁ w = z₂ w := h w (by simp)
      have hv : z₁ v = z₂ v := h v (by simp)
      rw [← hv]
      apply hax
      rwa [hu, hw]

/-- Every clause `c ∈ pebXorCNF G` belongs either to `pebXorVertexClauses G v` for some vertex
`v` or to `pebXorFalseClauses G G.sink`. -/
theorem mem_pebXorCNF_cases {G : PebDAG} {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorCNF G) :
    (∃ v : Fin G.numVerts, c ∈ pebXorVertexClauses G v) ∨ c ∈ pebXorFalseClauses G G.sink := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨v, _, hcv⟩ | hsink
  · exact Or.inl ⟨v, hcv⟩
  · exact Or.inr hsink

/-- Any `α` with `xorVal α = z` and `pebVertAx G v z` satisfies every clause of
`pebXorVertexClauses G v`. -/
theorem eval_pebXorVertexClauses_of_pebVertAx {G : PebDAG} {v : Fin G.numVerts}
    {z : Fin G.numVerts → Bool} (hax : pebVertAx G v z) {α : Assignment (2 * G.numVerts)}
    (hx : xorVal α = z) {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorVertexClauses G v) :
    c.eval α = true := by
  unfold pebXorVertexClauses at hc
  unfold pebVertAx at hax
  cases hp : G.parents v with
  | none =>
      rw [hp] at hc hax
      exact (pebXorTrueClauses_eval_iff α v).mpr (by simpa [hx] using hax) c hc
  | some uw =>
      rcases uw with ⟨u, w⟩
      rw [hp] at hc hax
      exact (pebXorInternalClauses_eval_iff α u w v).mpr (by simpa [hx] using hax) c hc

/-- Any `α` with `xorVal α = z` and `z G.sink = false` satisfies every clause of
`pebXorFalseClauses G G.sink`. -/
theorem eval_pebXorFalseClauses_of_sink {G : PebDAG} {z : Fin G.numVerts → Bool}
    (hsink : z G.sink = false) {α : Assignment (2 * G.numVerts)} (hx : xorVal α = z)
    {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorFalseClauses G G.sink) :
    c.eval α = true :=
  (pebXorFalseClauses_eval_iff α G.sink).mpr (by simpa [hx] using hsink) c hc

/-- Map a twin-literal variable index `w : Fin (2 * (2 * G.numVerts))` back to its DAG vertex
`Fin G.numVerts`. -/
def twinVert (G : PebDAG) (w : Fin (2 * (2 * G.numVerts))) : Fin G.numVerts :=
  xorVertOf (twinVarBase w)

/-- Every monomial exponent `e` has an underlying `Finset` of touched DAG vertices. -/
noncomputable def monoVerts (G : PebDAG) (e : Fin (2 * (2 * G.numVerts)) →₀ Nat) :
    Finset (Fin G.numVerts) :=
  (monoBaseVars e).image (xorVertOf (G := G))

/-- Membership in `monoVerts G e` means some twin coordinate `w ∈ e.support` lies over `v`. -/
theorem mem_monoVerts_iff {G : PebDAG} {e : Fin (2 * (2 * G.numVerts)) →₀ Nat}
    {v : Fin G.numVerts} :
    v ∈ monoVerts G e ↔ ∃ w ∈ e.support, twinVert G w = v := by
  simp only [monoVerts, monoBaseVars, twinVert, Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨twinVarBase w, ⟨w, hw, rfl⟩, rfl⟩

/-- Two Boolean coordinates sharing the same DAG vertex `xorVertOf` are equal or XOR partners. -/
theorem eq_or_eq_xorPartner {G : PebDAG} {x u : Fin (2 * G.numVerts)}
    (h : xorVertOf x = xorVertOf u) :
    x = u ∨ x = xorPartner u := by
  have hv := congrArg Fin.val h
  dsimp only [xorVertOf] at hv
  unfold xorPartner
  split_ifs with hmod
  · simp only [Fin.ext_iff, xorVarY, xorVertOf]
    omega
  · simp only [Fin.ext_iff, xorVarX, xorVertOf]
    omega

/-- Two assignments that agree at every vertex `v ∈ monoVerts G e` agree on all twin-base
coordinates of `e`, so `e` evaluates identically under `pcrBoolAssign F`. -/
theorem eval_monomial_eq_of_agree_on_verts {F : Type} [CommRing F] {G : PebDAG}
    (e : Fin (2 * (2 * G.numVerts)) →₀ Nat) {a b : Assignment (2 * G.numVerts)}
    (h : ∀ v ∈ monoVerts G e, ∀ u : Fin (2 * G.numVerts), xorVertOf u = v → a u = b u) :
    (Finsupp.prod e fun v k => (pcrBoolAssign F a v) ^ k) =
      (Finsupp.prod e fun v k => (pcrBoolAssign F b v) ^ k) := by
  apply eval_monomial_eq_of_agree_on_baseVars e
  intro u hu
  exact h (xorVertOf u) (Finset.mem_image_of_mem _ hu) u rfl

/-- Overwrite the two coordinates of vertex `twinVert G w` in `a` so that `twinVarBase w` takes
value `b` and `xorVal` at `twinVert G w` takes `z_v`. -/
def patchTwinAt (G : PebDAG) (a : Assignment (2 * G.numVerts))
    (w : Fin (2 * (2 * G.numVerts))) (b z_v : Bool) : Assignment (2 * G.numVerts) :=
  fun x =>
    if x = twinVarBase w then b
    else if x = xorPartner (twinVarBase w) then Bool.xor b z_v
    else a x

/-- `patchTwinAt` does not alter coordinates belonging to any other DAG vertex `u'`. -/
theorem patchTwinAt_eq_of_ne_vert {G : PebDAG} (a : Assignment (2 * G.numVerts))
    (w : Fin (2 * (2 * G.numVerts))) (b z_v : Bool) {x : Fin (2 * G.numVerts)}
    (hx : xorVertOf x ≠ twinVert G w) :
    patchTwinAt G a w b z_v x = a x := by
  dsimp only [patchTwinAt, twinVert] at *
  have h1 : x ≠ twinVarBase w := fun heq => hx (heq ▸ rfl)
  have h2 : x ≠ xorPartner (twinVarBase w) := fun heq =>
    hx (by rw [heq, xorVertOf_xorPartner])
  simp [h1, h2]

/-- `patchTwinAt` sets `xorVal` at `twinVert G w` to `z_v` while preserving `xorVal` at all other
vertices. -/
theorem xorVal_patchTwinAt {G : PebDAG} (a : Assignment (2 * G.numVerts))
    (w : Fin (2 * (2 * G.numVerts))) (b z_v : Bool) :
    ∀ v : Fin G.numVerts, xorVal (patchTwinAt G a w b z_v) v =
      if v = twinVert G w then z_v else xorVal a v := by
  intro v
  by_cases hv : v = twinVert G w
  · subst hv
    simp only [↓reduceIte]
    have h1 : patchTwinAt G a w b z_v (twinVarBase w) = b := by simp [patchTwinAt]
    have hne : xorPartner (twinVarBase w) ≠ twinVarBase w := xorPartner_ne _
    have h2 : patchTwinAt G a w b z_v (xorPartner (twinVarBase w)) = Bool.xor b z_v := by
      simp [patchTwinAt, hne]
    exact xorVal_eq_of_partner _ (twinVarBase w) b z_v h1 h2
  · simp only [hv, ↓reduceIte, xorVal]
    rw [patchTwinAt_eq_of_ne_vert a w b z_v (by simp [hv]),
      patchTwinAt_eq_of_ne_vert a w b z_v (by simp [hv])]

/-- Setting `b = (litForTwinVar w).sign` in `patchTwinAt` kills coordinate `w` under
`pcrBoolAssign F`. -/
theorem pcrBoolAssign_patchTwinAt_kill {F : Type} [CommRing F] {G : PebDAG}
    (a : Assignment (2 * G.numVerts)) (w : Fin (2 * (2 * G.numVerts))) (z_v : Bool) :
    pcrBoolAssign F (patchTwinAt G a w (litForTwinVar w).sign z_v) w = 0 := by
  apply pcrBoolAssign_eq_zero_of_litForTwinVar
  dsimp only [Lit.eval]
  rw [litForTwinVar_var]
  simp [patchTwinAt]

/-- A 2-XOR shadow block pairs two twin literals `w₁, w₂` over distinct DAG vertices
`twinVert G w₁ ≠ twinVert G w₂`, requiring that at least one vanishes under `pcrBoolAssign`. -/
structure XORBlock (G : PebDAG) where
  -- First twin-literal coordinate.
  w₁ : Fin (2 * (2 * G.numVerts))
  -- Second twin-literal coordinate.
  w₂ : Fin (2 * (2 * G.numVerts))
  -- Underlying DAG vertices are distinct.
  hne : twinVert G w₁ ≠ twinVert G w₂

/-- Two-element vertex support `{twinVert G B.w₁, twinVert G B.w₂}` of an `XORBlock`. -/
def XORBlock.verts {G : PebDAG} (B : XORBlock G) : Finset (Fin G.numVerts) :=
  {twinVert G B.w₁, twinVert G B.w₂}

/-- An assignment `a` satisfies `B : XORBlock G` when at least one of `litForTwinVar B.w₁` or
`litForTwinVar B.w₂` holds under `a`. -/
def XORBlock.sat {G : PebDAG} (B : XORBlock G) (a : Assignment (2 * G.numVerts)) : Prop :=
  (litForTwinVar B.w₁).eval a = true ∨ (litForTwinVar B.w₂).eval a = true

/-- `B.verts` has cardinality `2` and equals `{twinVert G B.w₁, twinVert G B.w₂}`. -/
theorem XORBlock.card_verts {G : PebDAG} (B : XORBlock G) : B.verts.card = 2 := by
  dsimp only [XORBlock.verts]
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simpa [Finset.mem_singleton] using B.hne

/-- Total vertex set covered by a list of `XORBlock G`s. -/
def xorBlocksVerts {G : PebDAG} (D : List (XORBlock G)) : Finset (Fin G.numVerts) :=
  D.foldr (fun B acc => B.verts ∪ acc) ∅

/-- Membership characterization for `xorBlocksVerts`. -/
theorem mem_xorBlocksVerts_iff {G : PebDAG} {D : List (XORBlock G)} {v : Fin G.numVerts} :
    v ∈ xorBlocksVerts D ↔ ∃ B ∈ D, v ∈ B.verts := by
  dsimp only [xorBlocksVerts]
  induction D with
  | nil => simp
  | cons B Bs ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨B', hB', hv⟩)
        · exact ⟨B, Or.inl rfl, h⟩
        · exact ⟨B', Or.inr hB', hv⟩
      · rintro ⟨B', rfl | hB', hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨B', hB', hv⟩

/-- Any list of pairwise vertex-disjoint `XORBlock G`s can be satisfied compatibly with every
target vertex XOR vector `z : Fin G.numVerts → Bool`. -/
theorem xorBlocks_satisfiable {G : PebDAG} (D : List (XORBlock G))
    (hpw : D.Pairwise (fun B₁ B₂ => Disjoint B₁.verts B₂.verts))
    (z : Fin G.numVerts → Bool) :
    ∃ a : Assignment (2 * G.numVerts),
      (∀ v, xorVal a v = z v) ∧ ∀ B ∈ D, B.sat a := by
  classical
  let hdisj_idx : ∀ (i j : Fin D.length) v,
      v ∈ (D[i]).verts → v ∈ (D[j]).verts → i = j := by
    intro i j v hi hj
    by_contra hne
    have hdisj : Disjoint (D[i]).verts (D[j]).verts := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt).symm
    exact Finset.disjoint_left.mp hdisj hi hj
  let aBase : Assignment (2 * G.numVerts) := fun x =>
    let v := xorVertOf x
    if x = xorVarX v then z v else false
  have haBase : ∀ v, xorVal aBase v = z v := fun v => by
    have hx : aBase (xorVarX v) = z v := by simp [aBase]
    have hy : aBase (xorVarY v) = false := by
      have hne : xorVarY v ≠ xorVarX v := xorVarY_ne_xorVarX v v
      simp [aBase, hne]
    simp [xorVal, hx, hy]
  let a : Assignment (2 * G.numVerts) := fun x =>
    let v := xorVertOf x
    if hex : ∃ bi : Fin D.length, v = twinVert G (D[bi]).w₁ then
      let B := D[Classical.choose hex]
      patchTwinAt G aBase B.w₁ (litForTwinVar B.w₁).sign (z v) x
    else aBase x
  refine ⟨a, fun v => ?_, fun B hB => ?_⟩
  · by_cases hex : ∃ bi : Fin D.length, v = twinVert G (D[bi]).w₁
    · let bi := Classical.choose hex
      have hbi : v = twinVert G (D[bi]).w₁ := Classical.choose_spec hex
      have ha_loc : ∀ y, xorVertOf y = v →
          a y = patchTwinAt G aBase (D[bi]).w₁ (litForTwinVar (D[bi]).w₁).sign (z v) y := by
        intro y hy
        dsimp only [a]
        split_ifs with hex'
        · have hch' : Classical.choose hex' = bi := by
            apply hdisj_idx (Classical.choose hex') bi v
            · have heqv : v = twinVert G (D[Classical.choose hex']).w₁ :=
                hy ▸ Classical.choose_spec hex'
              rw [heqv]
              simp [XORBlock.verts]
            · rw [hbi]
              simp [XORBlock.verts]
          have hB_eq : D[Classical.choose hex'] = D[bi] := congrArg (fun k : Fin D.length => D[k]) hch'
          rw [hB_eq, hy]
        · exfalso
          exact hex' (by rwa [hy])
      have hxv : xorVal a v = xorVal (patchTwinAt G aBase (D[bi]).w₁
          (litForTwinVar (D[bi]).w₁).sign (z v)) v := by
        dsimp only [xorVal]
        rw [ha_loc (xorVarX v) (xorVertOf_xorVarX v),
          ha_loc (xorVarY v) (xorVertOf_xorVarY v)]
      rw [hxv, xorVal_patchTwinAt]
      simp [hbi]
    · have ha_loc : ∀ y, xorVertOf y = v → a y = aBase y := by
        intro y hy
        dsimp only [a]
        split_ifs with hex'
        · exfalso
          exact hex (by rwa [← hy])
        · rfl
      dsimp only [xorVal]
      rw [ha_loc (xorVarX v) (xorVertOf_xorVarX v),
        ha_loc (xorVarY v) (xorVertOf_xorVarY v)]
      exact haBase v
  · rw [List.mem_iff_getElem] at hB
    obtain ⟨idx, hlt, rfl⟩ := hB
    let bi : Fin D.length := ⟨idx, hlt⟩
    change (D[bi]).sat a
    dsimp only [XORBlock.sat]
    let B := D[bi]
    let v₁ := twinVert G B.w₁
    have hex : ∃ bj : Fin D.length, v₁ = twinVert G (D[bj]).w₁ := ⟨bi, rfl⟩
    left
    have hvar : twinVarBase B.w₁ = (litForTwinVar B.w₁).var := (litForTwinVar_var B.w₁).symm
    have hvert : xorVertOf (litForTwinVar B.w₁).var = v₁ := by
      rw [← hvar]; rfl
    have ha_var : a (litForTwinVar B.w₁).var = (litForTwinVar B.w₁).sign := by
      dsimp only [a]
      split_ifs with hex'
      · have hch' : Classical.choose hex' = bi := by
          apply hdisj_idx (Classical.choose hex') bi v₁
          · have heqv : v₁ = twinVert G (D[Classical.choose hex']).w₁ :=
              hvert ▸ Classical.choose_spec hex'
            rw [heqv]
            simp [XORBlock.verts]
          · simp [B, v₁, XORBlock.verts]
        have hB_eq : D[Classical.choose hex'] = D[bi] := congrArg (fun k : Fin D.length => D[k]) hch'
        rw [hB_eq, hvert]
        change patchTwinAt G aBase B.w₁ (litForTwinVar B.w₁).sign (z v₁) (litForTwinVar B.w₁).var = _
        rw [← hvar]
        simp [patchTwinAt]
      · exfalso
        exact hex' (by rw [hvert]; exact hex)
    rw [← hvar] at ha_var
    change (litForTwinVar B.w₁).eval a = true
    simp [Lit.eval, ha_var]

/-- A 2-XOR algebraic blackboard shadow state `(S, P, D)`: `P` depends only on vertex set `S`,
`D` is a pairwise vertex-disjoint list of `XORBlock`s, and `(P, D)` semantically implies all
polynomials in a `PCR` configuration over `[Field F]`. -/
structure XORShadowState (G : PebDAG) where
  -- Active vertex support for `P`.
  S : Finset (Fin G.numVerts)
  -- Set of vertex XOR truth vectors compatible with the proof prefix.
  P : Set (Fin G.numVerts → Bool)
  -- Pairwise disjoint 2-variable XOR shadow blocks.
  D : List (XORBlock G)
  -- `P` depends only on coordinates in `S`.
  P_local : ∀ z₁ z₂ : Fin G.numVerts → Bool,
    (∀ v ∈ S, z₂ v = z₁ v) → z₁ ∈ P → z₂ ∈ P
  -- Blocks in `D` cover pairwise disjoint DAG vertex pairs.
  D_pw : D.Pairwise (fun B₁ B₂ => Disjoint B₁.verts B₂.verts)

/-- `st : XORShadowState G` implies configuration `cfg` when every `z ∈ st.P` and every
assignment `a` extending `z` and satisfying `st.D` annihilates every polynomial in `cfg`. -/
def XORShadowState.implies {F : Type} [CommRing F] {G : PebDAG} (st : XORShadowState G)
    (cfg : List (SparsePoly F (2 * (2 * G.numVerts)))) : Prop :=
  ∀ z ∈ st.P, ∀ a : Assignment (2 * G.numVerts),
    xorVal a = z → (∀ B ∈ st.D, B.sat a) →
      ∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0

/-- Sum of cardinalities of left and right subsets of a disjoint sum finset equals its total
cardinality. -/
private theorem card_sum_filter {α β : Type} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (M : Finset (α ⊕ β)) :
    (Finset.univ.filter (fun x => Sum.inl x ∈ M)).card +
      (Finset.univ.filter (fun y => Sum.inr y ∈ M)).card = M.card := by
  let L : Finset (α ⊕ β) := (Finset.univ.filter (fun x => Sum.inl x ∈ M)).image Sum.inl
  let R : Finset (α ⊕ β) := (Finset.univ.filter (fun y => Sum.inr y ∈ M)).image Sum.inr
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro u huL huR
    simp only [L, R, Finset.mem_image] at huL huR
    rcases huL with ⟨x, _, rfl⟩
    rcases huR with ⟨y, _, h⟩
    cases h
  have hEq : L ∪ R = M := by
    ext u
    simp only [L, R, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases u with
    | inl x =>
        constructor
        · rintro (⟨w, hw, h⟩ | ⟨w, _, h⟩)
          · cases Sum.inl.inj h
            exact hw
          · cases h
        · exact fun hx => Or.inl ⟨x, hx, rfl⟩
    | inr y =>
        constructor
        · rintro (⟨w, _, h⟩ | ⟨w, hw, h⟩)
          · cases h
          · cases Sum.inr.inj h
            exact hw
        · exact fun hy => Or.inr ⟨y, hy, rfl⟩
  have h1 : L.card = (Finset.univ.filter (fun x => Sum.inl x ∈ M)).card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have h2 : R.card = (Finset.univ.filter (fun y => Sum.inr y ∈ M)).card :=
    Finset.card_image_of_injective _ Sum.inr_injective
  conv_rhs => rw [← hEq, Finset.card_union_of_disjoint hdisj]
  rw [h1, h2]

/-- **2-XOR Shadow Compression Lemma (`xor_shadow_compress`):**
Given `st : XORShadowState G` implying `cfg` over any `[Field F]`, Hall `2`-matching compresses
`(st.S, st.D)` to a new shadow state `st'` with `st.P ⊆ st'.P`, `st'.S.card ≤ 4 * s`,
`st'.D.length ≤ 2 * s`, and `st'.implies cfg` (`s = cfgPCRMonomialSpace cfg`). -/
theorem xor_shadow_compress {F : Type} [Field F] (G : PebDAG) (st : XORShadowState G)
    (cfg : List (SparsePoly F (2 * (2 * G.numVerts)))) (himp : st.implies cfg) :
    ∃ st' : XORShadowState G,
      st.P ⊆ st'.P ∧
      st'.S.card ≤ 4 * cfgPCRMonomialSpace cfg ∧
      st'.D.length ≤ 2 * cfgPCRMonomialSpace cfg ∧
      st'.implies cfg := by
  classical
  let U : Finset (Fin (2 * (2 * G.numVerts)) →₀ Nat) := cfgAllMonos cfg
  let S_only : Finset (Fin G.numVerts) := st.S \ xorBlocksVerts st.D
  let unitVerts : Fin G.numVerts ⊕ Fin st.D.length → Finset (Fin G.numVerts) := fun u =>
    match u with
    | Sum.inl v => {v}
    | Sum.inr bi => (st.D[bi]).verts
  let monoNb : (Fin (2 * (2 * G.numVerts)) →₀ Nat) →
      Finset (Fin G.numVerts ⊕ Fin st.D.length) := fun e =>
    ((monoVerts G e ∩ S_only).image Sum.inl) ∪
      ((Finset.univ.filter fun bi : Fin st.D.length =>
        ¬ Disjoint (st.D[bi]).verts (monoVerts G e)).image Sum.inr)
  let cands : Finset (Finset (Fin (2 * (2 * G.numVerts)) →₀ Nat)) :=
    U.powerset.filter fun A => (A.biUnion monoNb).card ≤ 2 * A.card
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁_mem).1
  have hU₁_deg : (U₁.biUnion monoNb).card ≤ 2 * U₁.card := (Finset.mem_filter.mp hU₁_mem).2
  let U₂ := U \ U₁
  let M₁ := U₁.biUnion monoNb
  let M₂ : Finset (Fin G.numVerts ⊕ Fin st.D.length) :=
    ((S_only.image Sum.inl) ∪ (Finset.univ.image Sum.inr)) \ M₁
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion monoNb) ∩ M₂).card := by
    intro A hAU₂
    by_cases hAne : A = ∅
    · subst hAne; simp
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
      have hdisj_U : Disjoint U₁ A := by
        rw [Finset.disjoint_right]
        intro x hxA hxU₁
        exact (Finset.mem_sdiff.mp (hAU₂ hxA)).2 hxU₁
      have hsub_union : U₁ ∪ A ⊆ U :=
        Finset.union_subset hU₁_sub (Finset.Subset.trans hAU₂ Finset.sdiff_subset)
      have hcard_lt : U₁.card < (U₁ ∪ A).card := by
        rw [Finset.card_union_of_disjoint hdisj_U]
        exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hA_ne)
      have hnin_cands : U₁ ∪ A ∉ cands := fun hin =>
        Nat.not_lt.mpr (hU₁_max (U₁ ∪ A) hin) hcard_lt
      have hgt : 2 * (U₁ ∪ A).card < ((U₁ ∪ A).biUnion monoNb).card := by
        by_contra hle
        apply hnin_cands
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_union, Nat.le_of_not_lt hle⟩
      have hnb_sub : ∀ e, monoNb e ⊆ (S_only.image Sum.inl) ∪ (Finset.univ.image Sum.inr) := by
        intro e u hu
        simp only [monoNb, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at hu ⊢
        rcases hu with ⟨v, ⟨_, hvS⟩, rfl⟩ | ⟨bi, _, rfl⟩
        · exact Or.inl ⟨v, hvS, rfl⟩
        · exact Or.inr ⟨bi, Finset.mem_univ bi, rfl⟩
      have hunion_bi : (U₁ ∪ A).biUnion monoNb ⊆ M₁ ∪ (A.biUnion monoNb ∩ M₂) := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨e, he, hu_e⟩
        rcases Finset.mem_union.mp he with he1 | heA
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he1, hu_e⟩)
        · by_cases huM1 : u ∈ M₁
          · exact Finset.mem_union_left _ huM1
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e, heA, hu_e⟩,
               Finset.mem_sdiff.mpr ⟨hnb_sub e hu_e, huM1⟩⟩)
      have hle_bi := le_trans (Finset.card_le_card hunion_bi) (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hdisj_U] at hgt
      have hM1_eq : M₁.card = (U₁.biUnion monoNb).card := rfl
      rw [hM1_eq] at hle_bi
      change 2 * (U₁.card + A.card) < ((U₁ ∪ A).biUnion monoNb).card at hgt
      change ((U₁ ∪ A).biUnion monoNb).card ≤ (U₁.biUnion monoNb).card + ((A.biUnion monoNb) ∩ M₂).card at hle_bi
      omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ :=
    exists_two_matching_on_finset U₂ M₂ monoNb hhall
  have hD_idx_disj : ∀ (i j : Fin st.D.length) v,
      v ∈ (st.D[i]).verts → v ∈ (st.D[j]).verts → i = j := by
    intro i j v hi hj
    by_contra hne
    have hdisj : Disjoint (st.D[i]).verts (st.D[j]).verts := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp st.D_pw i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp st.D_pw j.val i.val j.isLt i.isLt hgt).symm
    exact Finset.disjoint_left.mp hdisj hi hj
  have hunit_disj : ∀ u₁ u₂ : Fin G.numVerts ⊕ Fin st.D.length,
      u₁ ∈ ((S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
        (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length))) →
      u₂ ∈ ((S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
        (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length))) →
      u₁ ≠ u₂ → Disjoint (unitVerts u₁) (unitVerts u₂) := by
    intro u₁ u₂ hu₁ hu₂ hne
    rcases u₁ with v₁ | b₁ <;> rcases u₂ with v₂ | b₂
    · simp only [unitVerts, Finset.disjoint_singleton]
      exact fun heq => hne (congrArg Sum.inl heq)
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [unitVerts, Finset.mem_singleton] at hx1
      subst hx1
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu₁
      rcases hu₁ with ⟨v', hv'S, heq⟩ | ⟨_, hfalse⟩
      · have heq' : v' = x := Sum.inl.inj heq
        subst heq'
        exact (Finset.mem_sdiff.mp hv'S).2 (mem_xorBlocksVerts_iff.mpr ⟨st.D[b₂], List.getElem_mem b₂.isLt, hx2⟩)
      · cases hfalse
    · rw [Finset.disjoint_right]
      intro x hx1 hx2
      simp only [unitVerts, Finset.mem_singleton] at hx1
      subst hx1
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu₂
      rcases hu₂ with ⟨v', hv'S, heq⟩ | ⟨_, hfalse⟩
      · have heq' : v' = x := Sum.inl.inj heq
        subst heq'
        exact (Finset.mem_sdiff.mp hv'S).2 (mem_xorBlocksVerts_iff.mpr ⟨st.D[b₁], List.getElem_mem b₁.isLt, hx2⟩)
      · cases hfalse
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (congrArg Sum.inr (hD_idx_disj b₁ b₂ x hx1 hx2))
  let pickTwin : ∀ (e : { x // x ∈ U₂ }) (u : Fin G.numVerts ⊕ Fin st.D.length), u ∈ monoNb e.1 →
      { w : Fin (2 * (2 * G.numVerts)) // w ∈ e.1.support ∧ twinVert G w ∈ unitVerts u } :=
    fun e u hu => by
      have hex : ∃ w, w ∈ e.1.support ∧ twinVert G w ∈ unitVerts u := by
        simp only [monoNb, Finset.mem_union, Finset.mem_image, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨v, ⟨hvm, _⟩, rfl⟩ | ⟨bi, hbi, rfl⟩
        · obtain ⟨w, hw, hwv⟩ := mem_monoVerts_iff.mp hvm
          exact ⟨w, hw, by simp [unitVerts, hwv]⟩
        · obtain ⟨v, hvB, hvm⟩ := Finset.not_disjoint_iff.mp hbi
          obtain ⟨w, hw, hwv⟩ := mem_monoVerts_iff.mp hvm
          exact ⟨w, hw, hwv ▸ hvB⟩
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let w₁Of (e : { x // x ∈ U₂ }) := pickTwin e (f₁ e) (Finset.mem_inter.mp (hf_mem e).1).1
  let w₂Of (e : { x // x ∈ U₂ }) := pickTwin e (f₂ e) (Finset.mem_inter.mp (hf_mem e).2).1
  have hu_mem : ∀ e (i : Bool), (if i = true then f₁ e else f₂ e) ∈
      ((S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
        (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length))) := by
    intro e i
    cases i
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).1
  let newBlock (e : { x // x ∈ U₂ }) : XORBlock G :=
    { w₁ := (w₁Of e).1
      w₂ := (w₂Of e).1
      hne := fun heq => by
        have hdisj := hunit_disj (f₁ e) (f₂ e) (hu_mem e true) (hu_mem e false) (hf_disj e e)
        exact Finset.disjoint_left.mp hdisj (w₁Of e).2.2 (heq ▸ (w₂Of e).2.2) }
  let M₁_left : Finset (Fin G.numVerts) := Finset.univ.filter (fun v => Sum.inl v ∈ M₁)
  let M₁_right : Finset (Fin st.D.length) := Finset.univ.filter (fun bi => Sum.inr bi ∈ M₁)
  let S' : Finset (Fin G.numVerts) := M₁_left ∪ M₁_right.biUnion (fun bi => (st.D[bi]).verts ∩ st.S)
  have hS'_sub_S : S' ⊆ st.S := by
    intro v hv
    simp only [S', M₁_left, M₁_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_inter] at hv
    rcases hv with hvM1 | ⟨bi, _, _, hvS⟩
    · rcases Finset.mem_biUnion.mp hvM1 with ⟨e, _, he⟩
      simp only [monoNb, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at he
      rcases he with ⟨v', ⟨_, hv'S⟩, heq⟩ | ⟨_, _, hfalse⟩
      · have : v' = v := Sum.inl.inj heq
        subst this
        exact (Finset.mem_sdiff.mp hv'S).1
      · cases hfalse
    · exact hvS
  let D₁ : List (XORBlock G) := M₁_right.toList.map (fun bi => st.D[bi])
  let D₂ : List (XORBlock G) := U₂.attach.toList.map newBlock
  let D' : List (XORBlock G) := D₁ ++ D₂
  have hM₁_mem_univ : ∀ u ∈ M₁, u ∈
      ((S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
        (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length))) := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨e, _, he⟩
    simp only [monoNb, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at he
    rcases he with ⟨v, ⟨_, hvS⟩, rfl⟩ | ⟨bi, _, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvS)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hD'_pw : D'.Pairwise (fun B₁ B₂ => Disjoint B₁.verts B₂.verts) := by
    have h1 : D₁.Pairwise (fun B₁ B₂ => Disjoint B₁.verts B₂.verts) := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {i j} hne => hunit_disj _ _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem
          (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length) (Finset.mem_univ i)))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem
          (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length) (Finset.mem_univ j)))
        (fun h => hne (Sum.inr.inj h)))
        (Finset.nodup_toList M₁_right)
    have hnew_sub : ∀ e : { x // x ∈ U₂ }, (newBlock e).verts ⊆ unitVerts (f₁ e) ∪ unitVerts (f₂ e) := by
      intro e v hv
      simp only [newBlock, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ (w₁Of e).2.2
      · exact Finset.mem_union_right _ (w₂Of e).2.2
    have h2 : D₂.Pairwise (fun B₁ B₂ => Disjoint B₁.verts B₂.verts) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp (fun {e₁ e₂} hne => ?_) (Finset.nodup_toList U₂.attach)
      have hu11 := hu_mem e₁ true
      have hu12 := hu_mem e₁ false
      have hu21 := hu_mem e₂ true
      have hu22 := hu_mem e₂ false
      have hdisjU : Disjoint (unitVerts (f₁ e₁) ∪ unitVerts (f₂ e₁))
          (unitVerts (f₁ e₂) ∪ unitVerts (f₂ e₂)) := by
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hunit_disj _ _ hu11 hu21 (fun h => hne (hf₁_inj h)),
             hunit_disj _ _ hu11 hu22 (hf_disj e₁ e₂)⟩,
           Finset.disjoint_union_right.mpr
            ⟨hunit_disj _ _ hu12 hu21 (fun h => hf_disj e₂ e₁ h.symm),
             hunit_disj _ _ hu12 hu22 (fun h => hne (hf₂_inj h))⟩⟩
      exact hdisjU.mono (hnew_sub e₁) (hnew_sub e₂)
    rw [List.pairwise_append]
    refine ⟨h1, h2, fun B₁ hB₁ B₂ hB₂ => ?_⟩
    rw [List.mem_map] at hB₁ hB₂
    obtain ⟨bi, hbi, rfl⟩ := hB₁
    obtain ⟨e, _, rfl⟩ := hB₂
    have hbi_M1 : Sum.inr bi ∈ M₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hbi)).2
    have hne1 : Sum.inr bi ≠ f₁ e := fun heq =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (heq ▸ hbi_M1)
    have hne2 : Sum.inr bi ≠ f₂ e := fun heq =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (heq ▸ hbi_M1)
    have hbi_u : Sum.inr bi ∈
        (S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
          (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length)) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem
        (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length) (Finset.mem_univ bi))
    exact (Finset.disjoint_union_right.mpr
      ⟨hunit_disj _ _ hbi_u (hu_mem e true) hne1,
       hunit_disj _ _ hbi_u (hu_mem e false) hne2⟩).mono_right (hnew_sub e)
  let P' : Set (Fin G.numVerts → Bool) := { z' | ∃ z₀ ∈ st.P, ∀ v ∈ S', z' v = z₀ v }
  have hP'_local : ∀ z₁ z₂ : Fin G.numVerts → Bool,
      (∀ v ∈ S', z₂ v = z₁ v) → z₁ ∈ P' → z₂ ∈ P' := by
    rintro z₁ z₂ hag ⟨z₀, hz₀, h1⟩
    exact ⟨z₀, hz₀, fun v hv => (hag v hv).trans (h1 v hv)⟩
  let st' : XORShadowState G :=
    { S := S', P := P', D := D', P_local := hP'_local, D_pw := hD'_pw }
  refine ⟨st', fun z hz => ⟨z, hz, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · have hM₁_sum : M₁_left.card + M₁_right.card = M₁.card := card_sum_filter M₁
    have hM₁_eq : M₁.card = (U₁.biUnion monoNb).card := rfl
    have hbi_le : (M₁_right.biUnion (fun bi => (st.D[bi]).verts ∩ st.S)).card ≤ 2 * M₁_right.card := by
      refine le_trans Finset.card_biUnion_le ?_
      calc ∑ bi ∈ M₁_right, ((st.D[bi]).verts ∩ st.S).card
          ≤ ∑ _bi ∈ M₁_right, 2 := Finset.sum_le_sum fun bi _ => by
              have hle : ((st.D[bi]).verts ∩ st.S).card ≤ (st.D[bi]).verts.card :=
                Finset.card_le_card Finset.inter_subset_left
              rwa [XORBlock.card_verts] at hle
        _ = 2 * M₁_right.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hS'_le : S'.card ≤ 2 * M₁.card :=
      le_trans (Finset.card_union_le _ _) (by omega)
    have hU₁_le : U₁.card ≤ cfgPCRMonomialSpace cfg :=
      le_trans (Finset.card_le_card hU₁_sub) (card_cfgAllMonos_le_cfgPCRMonomialSpace cfg)
    change S'.card ≤ 4 * cfgPCRMonomialSpace cfg
    omega
  · have hD'_len : D'.length = M₁_right.card + U₂.card := by
      dsimp only [D', D₁, D₂]
      rw [List.length_append, List.length_map, List.length_map, Finset.length_toList,
        Finset.length_toList, Finset.card_attach]
    have hM₁_sum : M₁_left.card + M₁_right.card = M₁.card := card_sum_filter M₁
    have hM₁_eq : M₁.card = (U₁.biUnion monoNb).card := rfl
    have hcard_U : U₁.card + U₂.card = U.card := by
      dsimp only [U₂]; rw [← Finset.card_sdiff_add_card_inter U U₁, Finset.inter_eq_right.mpr hU₁_sub]; ring
    have hU_le : U.card ≤ cfgPCRMonomialSpace cfg := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
    change D'.length ≤ 2 * cfgPCRMonomialSpace cfg
    omega
  · intro z' hz' a' ha'z' hD'sat p hp
    obtain ⟨z₀, hz₀, hz'ag⟩ := hz'
    let z : Fin G.numVerts → Bool := fun v => if v ∈ st.S then z₀ v else z' v
    have hz_P : z ∈ st.P := st.P_local z₀ z (fun v hv => by simp [z, hv]) hz₀
    have hunit_extend : ∀ u : Fin G.numVerts ⊕ Fin st.D.length,
        u ∈ ((S_only.image (Sum.inl : Fin G.numVerts → Fin G.numVerts ⊕ Fin st.D.length)) ∪
          (Finset.univ.image (Sum.inr : Fin st.D.length → Fin G.numVerts ⊕ Fin st.D.length))) →
        ∃ loc : Assignment (2 * G.numVerts),
          (∀ v ∈ unitVerts u, xorVal loc v = z v) ∧
          (u ∈ M₁ → ∀ v ∈ unitVerts u, ∀ x, xorVertOf x = v → loc x = a' x) ∧
          (∀ bi : Fin st.D.length, u = Sum.inr bi → (st.D[bi]).sat loc) ∧
          (∀ e : { x // x ∈ U₂ }, f₁ e = u → (litForTwinVar (w₁Of e).1).eval a' = true →
            (litForTwinVar (w₁Of e).1).eval loc = true) ∧
          (∀ e : { x // x ∈ U₂ }, f₂ e = u → (litForTwinVar (w₂Of e).1).eval a' = true →
            (litForTwinVar (w₂Of e).1).eval loc = true) := by
      intro u hu
      by_cases huM1 : u ∈ M₁
      · have hzag_u : ∀ v ∈ unitVerts u, z v = z' v := fun v hv => by
          cases u with
          | inl v₀ =>
              simp only [unitVerts, Finset.mem_singleton] at hv
              subst hv
              have hvS' : v ∈ S' := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM1⟩)
              simpa [z, hS'_sub_S hvS'] using (hz'ag v hvS').symm
          | inr bi =>
              by_cases hvS : v ∈ st.S
              · have hvS' : v ∈ S' := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨bi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM1⟩, Finset.mem_inter.mpr ⟨hv, hvS⟩⟩)
                simpa [z, hvS] using (hz'ag v hvS').symm
              · simp [z, hvS]
        refine ⟨a', fun v hv => by rw [congrFun ha'z' v, hzag_u v hv],
          fun _ _ _ _ _ => rfl,
          fun bi heq => ?_,
          fun e heq _ => False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (heq ▸ huM1)),
          fun e heq _ => False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (heq ▸ huM1))⟩
        subst heq
        have hB_in : st.D[bi] ∈ D' := List.mem_append_left _
          (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM1⟩), rfl⟩)
        exact hD'sat _ hB_in
      · by_cases hf1 : ∃ e : { x // x ∈ U₂ }, f₁ e = u ∧ (litForTwinVar (w₁Of e).1).eval a' = true
        · obtain ⟨e, he, hlit1⟩ := hf1
          let w := (w₁Of e).1
          let loc1 := patchTwinAt G a' w (litForTwinVar w).sign (z (twinVert G w))
          cases u with
          | inl v =>
              have hwv : twinVert G w = v := by
                have hm : twinVert G w ∈ unitVerts (Sum.inl v) := he ▸ (w₁Of e).2.2
                simpa [unitVerts] using hm
              refine ⟨loc1, ?_, fun h => False.elim (huM1 h), ?_, ?_,
                fun e' he' _ => False.elim (hf_disj e e' (he.trans he'.symm))⟩
              · intro v' hv'
                simp only [unitVerts, Finset.mem_singleton] at hv'
                rcases hv' with rfl
                rw [xorVal_patchTwinAt]; simp [hwv]
              · intro _ h; cases h
              · intro e' he' _
                obtain rfl : e' = e := hf₁_inj (he'.trans he.symm)
                dsimp only [Lit.eval, loc1, w]
                rw [litForTwinVar_var]
                simp [patchTwinAt]
          | inr bi =>
              let B := st.D[bi]
              have hw_in : twinVert G w ∈ B.verts := by
                change twinVert G w ∈ unitVerts (Sum.inr bi)
                rw [← he]
                exact (w₁Of e).2.2
              simp only [XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hw_in
              rcases hw_in with hw_w1 | hw_w2
              · let loc := patchTwinAt G loc1 B.w₂ (litForTwinVar B.w₂).sign (z (twinVert G B.w₂))
                have hneB : twinVert G B.w₂ ≠ twinVert G w := by rw [hw_w1]; exact B.hne.symm
                refine ⟨loc, fun v' hv' => ?_, fun h => False.elim (huM1 h), fun bi' hbi' => ?_,
                  fun e' he' _ => ?_, fun e' he' _ => False.elim (hf_disj e e' (he.trans he'.symm))⟩
                · simp only [unitVerts, B, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · rw [xorVal_patchTwinAt]; simp only [B, B.hne, ↓reduceIte]
                    rw [xorVal_patchTwinAt]; simp only [B, hw_w1, ↓reduceIte]
                  · rw [xorVal_patchTwinAt]; simp only [B, ↓reduceIte]
                · obtain rfl := Sum.inr.inj hbi'
                  right
                  change (litForTwinVar B.w₂).eval loc = true
                  dsimp only [Lit.eval, loc]
                  rw [litForTwinVar_var]
                  simp [patchTwinAt, B]
                · have he_eq : e' = e := hf₁_inj (he'.trans he.symm)
                  rw [he_eq]
                  dsimp only [Lit.eval, loc, w]
                  rw [litForTwinVar_var, patchTwinAt_eq_of_ne_vert _ _ _ _ (by
                    rw [show xorVertOf (twinVarBase (w₁Of e).1) = twinVert G w from rfl]; exact hneB.symm)]
                  dsimp only [loc1, w]
                  simp [patchTwinAt]
              · let loc := patchTwinAt G loc1 B.w₁ (litForTwinVar B.w₁).sign (z (twinVert G B.w₁))
                have hneB : twinVert G B.w₁ ≠ twinVert G w := by rw [hw_w2]; exact B.hne
                refine ⟨loc, fun v' hv' => ?_, fun h => False.elim (huM1 h), fun bi' hbi' => ?_,
                  fun e' he' _ => ?_, fun e' he' _ => False.elim (hf_disj e e' (he.trans he'.symm))⟩
                · simp only [unitVerts, B, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · rw [xorVal_patchTwinAt]; simp only [B, ↓reduceIte]
                  · rw [xorVal_patchTwinAt]; simp only [B, B.hne.symm, ↓reduceIte]
                    rw [xorVal_patchTwinAt]; simp only [B, hw_w2, ↓reduceIte]
                · obtain rfl := Sum.inr.inj hbi'
                  left
                  change (litForTwinVar B.w₁).eval loc = true
                  dsimp only [Lit.eval, loc]
                  rw [litForTwinVar_var]
                  simp [patchTwinAt, B]
                · have he_eq : e' = e := hf₁_inj (he'.trans he.symm)
                  rw [he_eq]
                  dsimp only [Lit.eval, loc, w]
                  rw [litForTwinVar_var, patchTwinAt_eq_of_ne_vert _ _ _ _ (by
                    rw [show xorVertOf (twinVarBase (w₁Of e).1) = twinVert G w from rfl]; exact hneB.symm)]
                  dsimp only [loc1, w]
                  simp [patchTwinAt]
        · by_cases hf2 : ∃ e : { x // x ∈ U₂ }, f₂ e = u ∧ (litForTwinVar (w₂Of e).1).eval a' = true
          · obtain ⟨e, he, hlit2⟩ := hf2
            let w := (w₂Of e).1
            let loc1 := patchTwinAt G a' w (litForTwinVar w).sign (z (twinVert G w))
            cases u with
            | inl v =>
                have hwv : twinVert G w = v := by
                  have hm : twinVert G w ∈ unitVerts (Sum.inl v) := he ▸ (w₂Of e).2.2
                  simpa [unitVerts] using hm
                refine ⟨loc1, ?_, fun h => False.elim (huM1 h), ?_,
                  fun e' he' h1 => False.elim (hf1 ⟨e', he', h1⟩), ?_⟩
                · intro v' hv'
                  simp only [unitVerts, Finset.mem_singleton] at hv'
                  rcases hv' with rfl
                  rw [xorVal_patchTwinAt]; simp [hwv]
                · intro _ h; cases h
                · intro e' he' _
                  obtain rfl : e' = e := hf₂_inj (he'.trans he.symm)
                  dsimp only [Lit.eval, loc1, w]
                  rw [litForTwinVar_var]
                  simp [patchTwinAt]
            | inr bi =>
                let B := st.D[bi]
                have hw_in : twinVert G w ∈ B.verts := by
                  change twinVert G w ∈ unitVerts (Sum.inr bi)
                  rw [← he]
                  exact (w₂Of e).2.2
                simp only [XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hw_in
                rcases hw_in with hw_w1 | hw_w2
                · let loc := patchTwinAt G loc1 B.w₂ (litForTwinVar B.w₂).sign (z (twinVert G B.w₂))
                  have hneB : twinVert G B.w₂ ≠ twinVert G w := by rw [hw_w1]; exact B.hne.symm
                  refine ⟨loc, fun v' hv' => ?_, fun h => False.elim (huM1 h), fun bi' hbi' => ?_,
                    fun e' he' h1 => False.elim (hf1 ⟨e', he', h1⟩), fun e' he' _ => ?_⟩
                  · simp only [unitVerts, B, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv'
                    rcases hv' with rfl | rfl
                    · rw [xorVal_patchTwinAt]; simp only [B, B.hne, ↓reduceIte]
                      rw [xorVal_patchTwinAt]; simp only [B, hw_w1, ↓reduceIte]
                    · rw [xorVal_patchTwinAt]; simp only [B, ↓reduceIte]
                  · obtain rfl := Sum.inr.inj hbi'
                    right
                    change (litForTwinVar B.w₂).eval loc = true
                    dsimp only [Lit.eval, loc]
                    rw [litForTwinVar_var]
                    simp [patchTwinAt, B]
                  · have he_eq : e' = e := hf₂_inj (he'.trans he.symm)
                    rw [he_eq]
                    dsimp only [Lit.eval, loc, w]
                    rw [litForTwinVar_var, patchTwinAt_eq_of_ne_vert _ _ _ _ (by
                      rw [show xorVertOf (twinVarBase (w₂Of e).1) = twinVert G w from rfl]; exact hneB.symm)]
                    dsimp only [loc1, w]
                    simp [patchTwinAt]
                · let loc := patchTwinAt G loc1 B.w₁ (litForTwinVar B.w₁).sign (z (twinVert G B.w₁))
                  have hneB : twinVert G B.w₁ ≠ twinVert G w := by rw [hw_w2]; exact B.hne
                  refine ⟨loc, fun v' hv' => ?_, fun h => False.elim (huM1 h), fun bi' hbi' => ?_,
                    fun e' he' h1 => False.elim (hf1 ⟨e', he', h1⟩), fun e' he' _ => ?_⟩
                  · simp only [unitVerts, B, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv'
                    rcases hv' with rfl | rfl
                    · rw [xorVal_patchTwinAt]; simp only [B, ↓reduceIte]
                    · rw [xorVal_patchTwinAt]; simp only [B, B.hne.symm, ↓reduceIte]
                      rw [xorVal_patchTwinAt]; simp only [B, hw_w2, ↓reduceIte]
                  · obtain rfl := Sum.inr.inj hbi'
                    left
                    change (litForTwinVar B.w₁).eval loc = true
                    dsimp only [Lit.eval, loc]
                    rw [litForTwinVar_var]
                    simp [patchTwinAt, B]
                  · have he_eq : e' = e := hf₂_inj (he'.trans he.symm)
                    rw [he_eq]
                    dsimp only [Lit.eval, loc, w]
                    rw [litForTwinVar_var, patchTwinAt_eq_of_ne_vert _ _ _ _ (by
                      rw [show xorVertOf (twinVarBase (w₂Of e).1) = twinVert G w from rfl]; exact hneB.symm)]
                    dsimp only [loc1, w]
                    simp [patchTwinAt]
          · cases u with
            | inl v =>
                let loc : Assignment (2 * G.numVerts) := fun x =>
                  if x = xorVarX v then z v else if x = xorVarY v then false else a' x
                refine ⟨loc, ?_, fun h => False.elim (huM1 h), ?_,
                  fun e h1 h2 => False.elim (hf1 ⟨e, h1, h2⟩), fun e h1 h2 => False.elim (hf2 ⟨e, h1, h2⟩)⟩
                · intro v' hv'
                  have hv_eq : v' = v := by simpa [unitVerts] using hv'
                  rw [hv_eq]
                  have hne : xorVarY v ≠ xorVarX v := xorVarY_ne_xorVarX v v
                  simp [xorVal, loc, hne]
                · intro _ h; cases h
            | inr bi =>
                let B := st.D[bi]
                let loc1 := patchTwinAt G a' B.w₁ (litForTwinVar B.w₁).sign (z (twinVert G B.w₁))
                let loc : Assignment (2 * G.numVerts) := fun x =>
                  if xorVertOf x = twinVert G B.w₂ then
                    if x = xorVarX (twinVert G B.w₂) then z (twinVert G B.w₂) else false
                  else loc1 x
                refine ⟨loc, fun v' hv' => ?_, fun h => False.elim (huM1 h), fun bi' hbi' => ?_,
                  fun e h1 h2 => False.elim (hf1 ⟨e, h1, h2⟩), fun e h1 h2 => False.elim (hf2 ⟨e, h1, h2⟩)⟩
                · simp only [unitVerts, B, XORBlock.verts, Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · have hx : loc (xorVarX (twinVert G B.w₁)) = loc1 (xorVarX (twinVert G B.w₁)) := by
                      dsimp only [loc]; rw [xorVertOf_xorVarX]; simp only [B.hne, ↓reduceIte]
                    have hy : loc (xorVarY (twinVert G B.w₁)) = loc1 (xorVarY (twinVert G B.w₁)) := by
                      dsimp only [loc]; rw [xorVertOf_xorVarY]; simp only [B.hne, ↓reduceIte]
                    dsimp only [xorVal]; rw [hx, hy]
                    simpa [xorVal, loc1, B] using xorVal_patchTwinAt a' B.w₁ (litForTwinVar B.w₁).sign
                      (z (twinVert G B.w₁)) (twinVert G B.w₁)
                  · have hx : loc (xorVarX (twinVert G B.w₂)) = z (twinVert G B.w₂) := by
                      dsimp only [loc]; rw [xorVertOf_xorVarX]; simp
                    have hy : loc (xorVarY (twinVert G B.w₂)) = false := by
                      have hne : xorVarY (twinVert G B.w₂) ≠ xorVarX (twinVert G B.w₂) :=
                        xorVarY_ne_xorVarX _ _
                      dsimp only [loc]; rw [xorVertOf_xorVarY]; simp [hne]
                    dsimp only [xorVal]; rw [hx, hy]; simp [B]
                · obtain rfl := Sum.inr.inj hbi'
                  left
                  change (litForTwinVar B.w₁).eval loc = true
                  have hvar : (litForTwinVar B.w₁).var = twinVarBase B.w₁ := litForTwinVar_var B.w₁
                  have hne_w : xorVertOf (twinVarBase B.w₁) ≠ twinVert G B.w₂ := B.hne
                  dsimp only [Lit.eval, loc]
                  rw [hvar]
                  simp only [hne_w, ↓reduceIte, loc1, patchTwinAt, B, beq_self_eq_true]
    let allUnits : Finset (Fin G.numVerts ⊕ Fin st.D.length) :=
      (S_only.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
    let locMap (u : Fin G.numVerts ⊕ Fin st.D.length) :=
      if hu : u ∈ allUnits then Classical.choose (hunit_extend u hu) else a'
    have hloc_spec : ∀ u (hu : u ∈ allUnits),
        (∀ v ∈ unitVerts u, xorVal (locMap u) v = z v) ∧
        (u ∈ M₁ → ∀ v ∈ unitVerts u, ∀ x, xorVertOf x = v → locMap u x = a' x) ∧
        (∀ bi : Fin st.D.length, u = Sum.inr bi → (st.D[bi]).sat (locMap u)) ∧
        (∀ e : { x // x ∈ U₂ }, f₁ e = u → (litForTwinVar (w₁Of e).1).eval a' = true →
          (litForTwinVar (w₁Of e).1).eval (locMap u) = true) ∧
        (∀ e : { x // x ∈ U₂ }, f₂ e = u → (litForTwinVar (w₂Of e).1).eval a' = true →
          (litForTwinVar (w₂Of e).1).eval (locMap u) = true) := by
      intro u hu
      dsimp only [locMap]; simp only [hu, ↓reduceDIte]
      exact Classical.choose_spec (hunit_extend u hu)
    let a : Assignment (2 * G.numVerts) := fun x =>
      let v := xorVertOf x
      if hex : ∃ u ∈ allUnits, v ∈ unitVerts u then
        locMap (Classical.choose hex) x
      else a' x
    have ha_unit : ∀ u (hu : u ∈ allUnits),
        ∀ x, xorVertOf x ∈ unitVerts u → a x = locMap u x := by
      intro u hu x hx
      have hex : ∃ u' ∈ allUnits, xorVertOf x ∈ unitVerts u' := ⟨u, hu, hx⟩
      dsimp only [a]; simp only [hex, ↓reduceDIte]
      have hch_u : Classical.choose hex = u := by
        by_contra hne
        have hdisj := hunit_disj _ u (Classical.choose_spec hex).1 hu hne
        exact Finset.disjoint_left.mp hdisj (Classical.choose_spec hex).2 hx
      rw [hch_u]
    have ha_z : xorVal a = z := by
      funext v
      by_cases hex : ∃ u ∈ allUnits, v ∈ unitVerts u
      · obtain ⟨u, hu, hv⟩ := hex
        dsimp only [xorVal]
        rw [ha_unit u hu (xorVarX v) (by simpa using hv),
          ha_unit u hu (xorVarY v) (by simpa using hv)]
        exact (hloc_spec u hu).1 v hv
      · have ha_v : ∀ x, xorVertOf x = v → a x = a' x := fun x hx => by
          dsimp only [a]
          split_ifs with hex'
          · exfalso; exact hex (hx ▸ hex')
          · rfl
        have hv_nS : v ∉ st.S := fun hvS => by
          by_cases hvD : v ∈ xorBlocksVerts st.D
          · obtain ⟨B, hBD, hvB⟩ := mem_xorBlocksVerts_iff.mp hvD
            rw [List.mem_iff_getElem] at hBD
            obtain ⟨idx, hlt, rfl⟩ := hBD
            exact hex ⟨Sum.inr ⟨idx, hlt⟩, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hvB⟩
          · exact hex ⟨Sum.inl v, Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hvS, hvD⟩)),
              by simp [unitVerts]⟩
        have hz_eq : z v = z' v := by simp [z, hv_nS]
        dsimp only [xorVal]
        rw [ha_v (xorVarX v) (xorVertOf_xorVarX v), ha_v (xorVarY v) (xorVertOf_xorVarY v)]
        exact (congrFun ha'z' v).trans hz_eq.symm
    have hD_sat : ∀ B ∈ st.D, B.sat a := by
      intro B hB
      rw [List.mem_iff_getElem] at hB
      obtain ⟨idx, hlt, rfl⟩ := hB
      let bi : Fin st.D.length := ⟨idx, hlt⟩
      have hbi_u : Sum.inr bi ∈ allUnits :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hsat := (hloc_spec (Sum.inr bi) hbi_u).2.2.1 bi rfl
      rcases hsat with h1 | h2
      · left
        change (litForTwinVar (st.D[bi]).w₁).eval a = true
        have hv1 : xorVertOf (litForTwinVar (st.D[bi]).w₁).var ∈ unitVerts (Sum.inr bi) := by
          rw [litForTwinVar_var]; change twinVert G (st.D[bi]).w₁ ∈ (st.D[bi]).verts
          simp [XORBlock.verts]
        have heq := ha_unit (Sum.inr bi) hbi_u _ hv1
        dsimp only [Lit.eval] at h1 ⊢
        rwa [heq]
      · right
        change (litForTwinVar (st.D[bi]).w₂).eval a = true
        have hv2 : xorVertOf (litForTwinVar (st.D[bi]).w₂).var ∈ unitVerts (Sum.inr bi) := by
          rw [litForTwinVar_var]; change twinVert G (st.D[bi]).w₂ ∈ (st.D[bi]).verts
          simp [XORBlock.verts]
        have heq := ha_unit (Sum.inr bi) hbi_u _ hv2
        dsimp only [Lit.eval] at h2 ⊢
        rwa [heq]
    have hev_a := himp z hz_P a ha_z hD_sat p hp
    rw [eval_sparsePolyToMvPoly_eq_sum] at hev_a ⊢
    rw [← hev_a]
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
    by_cases heU1 : e ∈ U₁
    · apply eval_monomial_eq_of_agree_on_verts e
      intro v hv x hx
      by_cases hex : ∃ u ∈ allUnits, v ∈ unitVerts u
      · obtain ⟨u, hu, hvu⟩ := hex
        have hu_M1 : u ∈ M₁ := by
          refine Finset.mem_biUnion.mpr ⟨e, heU1, ?_⟩
          dsimp only [allUnits] at hu
          rw [Finset.mem_union] at hu
          rcases hu with huL | huR
          · obtain ⟨v', hv'S, rfl⟩ := Finset.mem_image.mp huL
            simp only [unitVerts, Finset.mem_singleton] at hvu
            rw [← hvu] at hv'S
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hv'S⟩, congrArg Sum.inl hvu⟩)
          · obtain ⟨bi, _, rfl⟩ := Finset.mem_image.mp huR
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨bi, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨v, hvu, hv⟩⟩, rfl⟩)
        rw [ha_unit u hu x (hx ▸ hvu)]
        exact ((hloc_spec u hu).2.1 hu_M1 v hvu x hx).symm
      · dsimp only [a]
        split_ifs with hex'
        · exfalso; exact hex (hx ▸ hex')
        · rfl
    · have heU2 : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨heU, heU1⟩
      let eSub : { x // x ∈ U₂ } := ⟨e, heU2⟩
      have hBe_in : newBlock eSub ∈ D' := List.mem_append_right _
        (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      rcases hD'sat _ hBe_in with hp1 | hp2
      · have hz_a' : pcrBoolAssign F a' (w₁Of eSub).1 = 0 :=
          pcrBoolAssign_eq_zero_of_litForTwinVar hp1
        have hloc_lit := (hloc_spec (f₁ eSub) (hu_mem eSub true)).2.2.2.1 eSub rfl hp1
        have ha_lit : (litForTwinVar (w₁Of eSub).1).eval a = true := by
          have hmem : xorVertOf (litForTwinVar (w₁Of eSub).1).var ∈ unitVerts (f₁ eSub) := by
            rw [litForTwinVar_var]; exact (w₁Of eSub).2.2
          have heq := ha_unit (f₁ eSub) (hu_mem eSub true) _ hmem
          dsimp only [Lit.eval] at hloc_lit ⊢
          rwa [heq]
        have hz_a : pcrBoolAssign F a (w₁Of eSub).1 = 0 :=
          pcrBoolAssign_eq_zero_of_litForTwinVar ha_lit
        rw [eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2.1 hz_a,
          eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2.1 hz_a']
      · have hz_a' : pcrBoolAssign F a' (w₂Of eSub).1 = 0 :=
          pcrBoolAssign_eq_zero_of_litForTwinVar hp2
        have hloc_lit := (hloc_spec (f₂ eSub) (hu_mem eSub false)).2.2.2.2 eSub rfl hp2
        have ha_lit : (litForTwinVar (w₂Of eSub).1).eval a = true := by
          have hmem : xorVertOf (litForTwinVar (w₂Of eSub).1).var ∈ unitVerts (f₂ eSub) := by
            rw [litForTwinVar_var]; exact (w₂Of eSub).2.2
          have heq := ha_unit (f₂ eSub) (hu_mem eSub false) _ hmem
          dsimp only [Lit.eval] at hloc_lit ⊢
          rwa [heq]
        have hz_a : pcrBoolAssign F a (w₂Of eSub).1 = 0 :=
          pcrBoolAssign_eq_zero_of_litForTwinVar ha_lit
        rw [eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2.1 hz_a,
          eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2.1 hz_a']

end Section1

section Section2

/-- A single-step semantic algebraic XOR refutation sequence `(sets t, supports t)` where each
transition either preserves/weakens `sets t`, intersects with `pebVertAx G v`, or intersects
with `z G.sink = false` without requiring reverse inclusion at the axiom step. -/
structure AlgXORTrace (G : PebDAG) where
  -- Number of trace transitions.
  len : Nat
  -- Maximum support cardinality across the trace.
  maxSpace : Nat
  -- Allowed vertex truth sets along the trace.
  sets : Nat → Set (Fin G.numVerts → Bool)
  -- Vertex dependency supports along the trace.
  supports : Nat → Finset (Fin G.numVerts)
  -- Initial set is unrestricted.
  start_univ : sets 0 = Set.univ
  -- Initial support is empty.
  start_support_empty : supports 0 = ∅
  -- Final set is empty.
  end_empty : sets len = ∅
  -- Final support is empty.
  end_support_empty : supports len = ∅
  -- Uniform support cardinality bound.
  support_card_le : ∀ t, t ≤ len → (supports t).card ≤ maxSpace
  -- Each `sets t` depends only on coordinates in `supports t`.
  local_sets : ∀ t, t ≤ len → ∀ z z' : Fin G.numVerts → Bool,
    (∀ v ∈ supports t, z' v = z v) → z ∈ sets t → z' ∈ sets t
  -- Each step weakens, adds a vertex pebbling axiom, or adds the sink falsification axiom.
  step_valid : ∀ t, t < len →
    (sets t ⊆ sets (t + 1)) ∨
    (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1)) ∨
    (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1))

/-- Convert a 1-step `AlgXORTrace G` into a standard 2-step `XORRefutation G` of length
`2 * tr.len` and support bound `≤ tr.maxSpace + 3`. -/
theorem algXORTrace_to_xorRefutation (G : PebDAG) (tr : AlgXORTrace G) :
    ∃ ref : XORRefutation G,
      ref.len = 2 * tr.len ∧ ref.maxSpace ≤ tr.maxSpace + 3 := by
  classical
  let midSets : Nat → Set (Fin G.numVerts → Bool) := fun t =>
    if h1 : tr.sets t ⊆ tr.sets (t + 1) then tr.sets t
    else if h2 : ∃ v, tr.sets t ∩ { z | pebVertAx G v z } ⊆ tr.sets (t + 1) then
      tr.sets t ∩ { z | pebVertAx G (Classical.choose h2) z }
    else tr.sets t ∩ { z | z G.sink = false }
  let midSupp : Nat → Finset (Fin G.numVerts) := fun t =>
    if h1 : tr.sets t ⊆ tr.sets (t + 1) then tr.supports t
    else if h2 : ∃ v, tr.sets t ∩ { z | pebVertAx G v z } ⊆ tr.sets (t + 1) then
      tr.supports t ∪ pebVertScope G (Classical.choose h2)
    else insert G.sink (tr.supports t)
  let sets2 : Nat → Set (Fin G.numVerts → Bool) := fun k =>
    if k % 2 = 0 then tr.sets (k / 2) else midSets (k / 2)
  let supp2 : Nat → Finset (Fin G.numVerts) := fun k =>
    if k % 2 = 0 then tr.supports (k / 2) else midSupp (k / 2)
  have hcard2 : ∀ k, k ≤ 2 * tr.len → (supp2 k).card ≤ tr.maxSpace + 3 := by
    intro k hk
    dsimp only [supp2]
    split_ifs with hmod
    · exact le_trans (tr.support_card_le (k / 2) (by omega)) (by omega)
    · have ht_le : k / 2 ≤ tr.len := by omega
      have hst := tr.support_card_le (k / 2) ht_le
      dsimp only [midSupp]
      split_ifs with h1 h2
      · omega
      · exact le_trans (Finset.card_union_le _ _) (by
          have := pebVertScope_card_le G (Classical.choose h2); omega)
      · exact le_trans (Finset.card_insert_le _ _) (by omega)
  have hloc2 : ∀ k, k ≤ 2 * tr.len → ∀ z z' : Fin G.numVerts → Bool,
      (∀ v ∈ supp2 k, z' v = z v) → z ∈ sets2 k → z' ∈ sets2 k := by
    intro k hk z z' hag hz
    dsimp only [sets2, supp2] at hag hz ⊢
    split_ifs at hag hz ⊢ with hmod
    · exact tr.local_sets (k / 2) (by omega) z z' hag hz
    · have ht_le : k / 2 ≤ tr.len := by omega
      dsimp only [midSets, midSupp] at hag hz ⊢
      split_ifs at hag hz ⊢ with h1 h2
      · exact tr.local_sets (k / 2) ht_le z z' hag hz
      · refine ⟨tr.local_sets (k / 2) ht_le z z' (fun v hv => hag v (Finset.mem_union_left _ hv)) hz.1, ?_⟩
        exact pebVertAx_local (fun x hx => (hag x (Finset.mem_union_right _ hx)).symm) hz.2
      · refine ⟨tr.local_sets (k / 2) ht_le z z' (fun v hv => hag v (Finset.mem_insert_of_mem hv)) hz.1, ?_⟩
        change z' G.sink = false
        rw [hag G.sink (Finset.mem_insert_self _ _), hz.2]
  have hstep2 : ∀ k, k < 2 * tr.len →
      (sets2 k ⊆ sets2 (k + 1)) ∨
      (∃ v : Fin G.numVerts, sets2 k ∩ { z | pebVertAx G v z } ⊆ sets2 (k + 1) ∧
        sets2 (k + 1) ⊆ sets2 k) ∨
      (sets2 k ∩ { z | z G.sink = false } ⊆ sets2 (k + 1) ∧ sets2 (k + 1) ⊆ sets2 k) := by
    intro k hk
    by_cases hmod : k % 2 = 0
    · have hmod1 : (k + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (k + 1) / 2 = k / 2 := by omega
      have ht : k / 2 < tr.len := by omega
      dsimp only [sets2]
      simp only [hmod, ↓reduceIte, hmod1, hdiv1, midSets]
      split_ifs with h1 h2
      · exact Or.inl (fun _ h => h)
      · exact Or.inr (Or.inl ⟨Classical.choose h2, fun _ h => h, fun _ h => h.1⟩)
      · exact Or.inr (Or.inr ⟨fun _ h => h, fun _ h => h.1⟩)
    · have hmod1 : (k + 1) % 2 = 0 := by omega
      have hdiv1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have ht : k / 2 < tr.len := by omega
      dsimp only [sets2]
      simp only [hmod, ↓reduceIte, hmod1, hdiv1, midSets]
      left
      split_ifs with h1 h2
      · exact h1
      · exact Classical.choose_spec h2
      · rcases tr.step_valid (k / 2) ht with ha | hb | hc
        · exact False.elim (h1 ha)
        · exact False.elim (h2 hb)
        · exact hc
  refine ⟨{ len := 2 * tr.len
            maxSpace := tr.maxSpace + 3
            sets := sets2
            supports := supp2
            start_univ := by simp [sets2, tr.start_univ]
            end_empty := by simp [sets2, tr.end_empty]
            support_card_le := hcard2
            local_sets := hloc2
            step_valid := hstep2 }, rfl, le_rfl⟩

/-- **Reduction from `PCRSpaceProof F (pebXorCNF G)` to `AlgXORTrace G`:**
over every field `[Field F]`, every blackboard `PCR` refutation of `pebXorCNF G` of monomial
space `s` yields a 1-step `AlgXORTrace G` with support bound `≤ 4 * s`. -/
theorem pcrSpace_to_algXORTrace {F : Type} [Field F] {G : PebDAG}
    (π : PCRSpaceProof F (pebXorCNF G)) :
    ∃ tr : AlgXORTrace G,
      tr.len = π.steps.length ∧ tr.maxSpace ≤ 4 * pcrMonomialSpace π := by
  classical
  let s := pcrMonomialSpace π
  have htrace_le : ∀ m ∈ pcrSpaceTrace [] π.steps, cfgPCRMonomialSpace m ≤ s :=
    fun m hm => cfgPCRMonomialSpace_le_pcrMonomialSpace π hm
  have stepInv : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      ∃ f : (i : Nat) → i ≤ k → XORShadowState G,
        (f 0 (Nat.zero_le k)).P = Set.univ ∧
        (f 0 (Nat.zero_le k)).S = ∅ ∧
        (∀ (i : Nat) (hi : i ≤ k), (f i hi).S.card ≤ 4 * s ∧
          (f i hi).implies (pcrSpaceRun [] (π.steps.take i))) ∧
        (∀ (i : Nat) (hi : i < k),
          ((f i (le_of_lt hi)).P ⊆ (f (i + 1) hi).P) ∨
          (∃ v : Fin G.numVerts, (f i (le_of_lt hi)).P ∩ { z | pebVertAx G v z } ⊆ (f (i + 1) hi).P) ∨
          ((f i (le_of_lt hi)).P ∩ { z | z G.sink = false } ⊆ (f (i + 1) hi).P)) := by
    intro k
    induction k with
    | zero =>
        intro _
        let st0 : XORShadowState G :=
          { S := ∅, P := Set.univ, D := [],
            P_local := fun _ _ _ _ => trivial, D_pw := List.Pairwise.nil }
        refine ⟨fun _ _ => st0, rfl, rfl, fun i hi => ?_, fun i hi => by cases hi⟩
        obtain rfl : i = 0 := by omega
        exact ⟨by simp [st0], fun _ _ _ _ _ _ h => by cases h⟩
    | succ k ih =>
        intro hk1
        obtain ⟨f, hP0, hS0, hbound, hstep⟩ := ih (Nat.le_of_succ_le hk1)
        let stK := f k (le_refl k)
        have hstK := hbound k (le_refl k)
        let cfgK := pcrSpaceRun [] (π.steps.take k)
        have hk_lt : k < π.steps.length := by omega
        have hstep_k : (π.steps[k]'hk_lt).Valid (pebXorCNF G) cfgK ∧
            pcrSpaceRun [] (π.steps.take (k + 1)) = (π.steps[k]'hk_lt).next cfgK := by
          clear hP0 hS0 hbound hstep ih
          suffices hgen : ∀ (cfg : List (SparsePoly F (2 * (2 * G.numVerts))))
              (ss : List (PCRSpaceStep F (2 * G.numVerts))) (t : Nat) (ht : t < ss.length),
              pcrSpaceValid (pebXorCNF G) cfg ss →
              (ss[t]'ht).Valid (pebXorCNF G) (pcrSpaceRun cfg (ss.take t)) ∧
              pcrSpaceRun cfg (ss.take (t + 1)) = (ss[t]'ht).next (pcrSpaceRun cfg (ss.take t)) from
            hgen [] π.steps k hk_lt π.valid
          intro cfg ss t ht hval
          induction ss generalizing cfg t with
          | nil => cases ht
          | cons s0 ss0 ihs =>
              cases t with
              | zero => exact ⟨hval.1, rfl⟩
              | succ t' =>
                  simp only [List.length_cons] at ht
                  exact ihs (s0.next cfg) t' (Nat.lt_of_succ_lt_succ ht) hval.2
        let cfgNext := pcrSpaceRun [] (π.steps.take (k + 1))
        have hcfgNext_mem : cfgNext ∈ pcrSpaceTrace [] π.steps := by
          clear hP0 hS0 hbound hstep hstep_k ih
          suffices htr : ∀ (cfg : List (SparsePoly F (2 * (2 * G.numVerts))))
              (ss : List (PCRSpaceStep F (2 * G.numVerts))) (t : Nat),
              pcrSpaceRun cfg (ss.take t) ∈ pcrSpaceTrace cfg ss from
            htr [] π.steps (k + 1)
          intro cfg ss t
          induction ss generalizing cfg t with
          | nil => simp [pcrSpaceRun, pcrSpaceTrace]
          | cons s0 ss0 ihs =>
              cases t with
              | zero => simp [pcrSpaceRun, pcrSpaceTrace]
              | succ t' => exact List.mem_cons_of_mem _ (ihs (s0.next cfg) t')
        have hsp_next : cfgPCRMonomialSpace cfgNext ≤ s := htrace_le cfgNext hcfgNext_mem
        have hnext_st : ∃ stN : XORShadowState G, stN.S.card ≤ 4 * s ∧ stN.implies cfgNext ∧
            ((stK.P ⊆ stN.P) ∨
             (∃ v : Fin G.numVerts, stK.P ∩ { z | pebVertAx G v z } ⊆ stN.P) ∨
             (stK.P ∩ { z | z G.sink = false } ⊆ stN.P)) := by
          have hvalK := hstep_k.1
          have hrunK : cfgNext = (π.steps[k]'hk_lt).next cfgK := hstep_k.2
          have compress_pres : ∀ (stM : XORShadowState G), stM.implies cfgNext →
              ∃ stN : XORShadowState G, stM.P ⊆ stN.P ∧ stN.S.card ≤ 4 * s ∧ stN.implies cfgNext := by
            intro stM hm
            obtain ⟨stN, hsub, hSc, _, hImpN⟩ := xor_shadow_compress G stM cfgNext hm
            exact ⟨stN, hsub, le_trans hSc (Nat.mul_le_mul_left 4 hsp_next), hImpN⟩
          have imp_append_zero : ∀ p_new,
              (∀ z ∈ stK.P, ∀ a, xorVal a = z → (∀ B ∈ stK.D, B.sat a) →
                SparsePoly.evalHom (RingHom.id F) p_new (pcrBoolAssign F a) = 0) →
              stK.implies (cfgK ++ [p_new]) := by
            intro p_new hnew z hz a ha hD q hq
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact hstK.2 z hz a ha hD q hq1
            · rw [List.mem_singleton] at hq2; subst hq2
              exact hnew z hz a ha hD
          cases hs_cur : π.steps[k]'hk_lt with
          | zeroStep =>
              rw [hs_cur] at hvalK hrunK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; exact imp_append_zero [] (fun _ _ _ _ _ => by simp [SparsePoly.evalHom])
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | boolStep v p =>
              rw [hs_cur] at hvalK hrunK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; apply imp_append_zero
                intro _ _ a _ _
                rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalK]
                simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
                exact pcrBoolAssign_sq_sub a v
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | twinStep v p =>
              rw [hs_cur] at hvalK hrunK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; apply imp_append_zero
                intro _ _ a _ _
                rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalK]
                simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
                exact pcrBoolAssign_twin a v
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | linCombStep c1 c2 i j p =>
              rw [hs_cur] at hvalK hrunK
              obtain ⟨hi, hj, hp_eq⟩ := hvalK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; apply imp_append_zero
                intro z hz a ha hD
                have hi0 := hstK.2 z hz a ha hD _ (List.getElem_mem hi)
                have hj0 := hstK.2 z hz a ha hD _ (List.getElem_mem hj)
                rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq]
                simp only [map_add, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
                  RingHom.id_apply, eval₂Hom_sparsePolyToMvPoly]
                rw [hi0, hj0, mul_zero, mul_zero, add_zero]
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | mulVarStep v i p =>
              rw [hs_cur] at hvalK hrunK
              obtain ⟨hi, hp_eq⟩ := hvalK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; apply imp_append_zero
                intro z hz a ha hD
                have hi0 := hstK.2 z hz a ha hD _ (List.getElem_mem hi)
                rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq]
                simp only [map_mul, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
                  eval₂Hom_sparsePolyToMvPoly]
                rw [hi0, mul_zero]
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | erase keep =>
              rw [hs_cur] at hvalK hrunK
              have himp : stK.implies cfgNext := by
                rw [hrunK]; intro z hz a ha hD q hq
                exact hstK.2 z hz a ha hD q (mem_map_getD_of_lt hvalK.2 hq)
              obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stK himp
              exact ⟨stN, hSc, hImpN, Or.inl hsub⟩
          | axiomClause c p =>
              rw [hs_cur] at hvalK hrunK
              obtain ⟨hc_cnf, hp_eq⟩ := hvalK
              rcases mem_pebXorCNF_cases hc_cnf with ⟨v, hcv⟩ | hsink
              · let stM : XORShadowState G :=
                  { S := stK.S ∪ pebVertScope G v
                    P := stK.P ∩ { z | pebVertAx G v z }
                    D := stK.D
                    P_local := fun z₁ z₂ hag hz =>
                      ⟨stK.P_local z₁ z₂ (fun x hx => hag x (Finset.mem_union_left _ hx)) hz.1,
                       pebVertAx_local (fun x hx => (hag x (Finset.mem_union_right _ hx)).symm) hz.2⟩
                    D_pw := stK.D_pw }
                have himpM : stM.implies cfgNext := by
                  rw [hrunK]; intro z hz a ha hD q hq
                  rcases List.mem_append.mp hq with hq1 | hq2
                  · exact hstK.2 z hz.1 a ha hD q hq1
                  · rw [List.mem_singleton] at hq2; subst hq2
                    rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                      eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly,
                      eval_pebXorVertexClauses_of_pebVertAx hz.2 ha hcv]
                    rfl
                obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stM himpM
                exact ⟨stN, hSc, hImpN, Or.inr (Or.inl ⟨v, hsub⟩)⟩
              · let stM : XORShadowState G :=
                  { S := insert G.sink stK.S
                    P := stK.P ∩ { z | z G.sink = false }
                    D := stK.D
                    P_local := fun z₁ z₂ hag hz =>
                      ⟨stK.P_local z₁ z₂ (fun x hx => hag x (Finset.mem_insert_of_mem hx)) hz.1,
                       by change z₂ G.sink = false; rw [hag G.sink (Finset.mem_insert_self _ _), hz.2]⟩
                    D_pw := stK.D_pw }
                have himpM : stM.implies cfgNext := by
                  rw [hrunK]; intro z hz a ha hD q hq
                  rcases List.mem_append.mp hq with hq1 | hq2
                  · exact hstK.2 z hz.1 a ha hD q hq1
                  · rw [List.mem_singleton] at hq2; subst hq2
                    rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                      eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly,
                      eval_pebXorFalseClauses_of_sink hz.2 ha hsink]
                    rfl
                obtain ⟨stN, hsub, hSc, hImpN⟩ := compress_pres stM himpM
                exact ⟨stN, hSc, hImpN, Or.inr (Or.inr hsub)⟩
        let stN := Classical.choose hnext_st
        have hstN := Classical.choose_spec hnext_st
        let f' : (i : Nat) → i ≤ k + 1 → XORShadowState G := fun i hi =>
          if hik : i ≤ k then f i hik else stN
        refine ⟨f', ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · simp [f', hP0]
        · simp [f', hS0]
        · by_cases hik : i ≤ k
          · simp only [f', hik, ↓reduceDIte]
            exact hbound i hik
          · have heq : i = k + 1 := by omega
            subst heq
            simp only [f', hik, ↓reduceDIte]
            exact ⟨hstN.1, hstN.2.1⟩
        · by_cases hik1 : i + 1 ≤ k
          · have hik0 : i ≤ k := by omega
            simp only [f', hik0, ↓reduceDIte, hik1]
            exact hstep i hik1
          · have heq : i = k := by omega
            subst heq
            simp only [f', Nat.le_refl, ↓reduceDIte, Nat.not_succ_le_self]
            exact hstN.2.2
  obtain ⟨f, hP0, hS0, hbound, hstep⟩ := stepInv π.steps.length (le_refl _)
  have hend_empty : (f π.steps.length (le_refl _)).P = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    let stE := f π.steps.length (le_refl _)
    obtain ⟨a, ha, hDsat⟩ := xorBlocks_satisfiable stE.D stE.D_pw z
    obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
    have hev := (hbound π.steps.length (le_refl _)).2 z hz a (funext ha) hDsat p_one
      (by simpa [List.take_length] using hp_mem)
    rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
    exact one_ne_zero hev
  let setsF : Nat → Set (Fin G.numVerts → Bool) := fun t =>
    if ht : t ≤ π.steps.length then (f t ht).P else ∅
  let suppF : Nat → Finset (Fin G.numVerts) := fun t =>
    if ht : t < π.steps.length then (f t (le_of_lt ht)).S else ∅
  refine ⟨{ len := π.steps.length
            maxSpace := 4 * s
            sets := setsF
            supports := suppF
            start_univ := by
              dsimp only [setsF]; split_ifs
              · exact hP0
              · omega
            start_support_empty := by
              dsimp only [suppF]; split_ifs with h0
              · exact hS0
              · rfl
            end_empty := by simp [setsF, hend_empty]
            end_support_empty := by simp [suppF]
            support_card_le := fun t ht => by
              dsimp only [suppF]; split_ifs with hlt
              · exact (hbound t (le_of_lt hlt)).1
              · simp
            local_sets := fun t ht z z' hag hz => by
              dsimp only [setsF, suppF] at hag hz ⊢
              by_cases hlt : t < π.steps.length
              · simp only [ht, ↓reduceDIte, hlt] at hag hz ⊢
                exact (f t ht).P_local z z' hag hz
              · have heq : t = π.steps.length := by omega
                subst heq
                simp only [Nat.le_refl, ↓reduceDIte, hend_empty, Set.mem_empty_iff_false] at hz
            step_valid := fun t ht => by
              have ht0 : t ≤ π.steps.length := le_of_lt ht
              have ht1 : t + 1 ≤ π.steps.length := ht
              dsimp only [setsF]
              simp only [ht0, ↓reduceDIte, ht1]
              exact hstep t ht }, rfl, le_rfl⟩

/-- **2-Step `XORRefutation G` Extraction from `PCRSpaceProof` over Every Field:**
every `PCRSpaceProof F (pebXorCNF G)` yields an `XORRefutation G` of length `2 * π.steps.length`
and support bound `≤ 4 * pcrMonomialSpace π + 3`. -/
theorem pcrSpace_to_xorRefutation {F : Type} [Field F] {G : PebDAG}
    (π : PCRSpaceProof F (pebXorCNF G)) :
    ∃ ref : XORRefutation G,
      ref.len = 2 * π.steps.length ∧ ref.maxSpace ≤ 4 * pcrMonomialSpace π + 3 := by
  obtain ⟨tr, hlen, hsp⟩ := pcrSpace_to_algXORTrace π
  obtain ⟨ref, hrlen, hrsp⟩ := algXORTrace_to_xorRefutation G tr
  exact ⟨ref, by rw [hrlen, hlen], by omega⟩

/-- **2-Step `XORRefutation G` Extraction from `NSSpaceProof` over Every Field:**
every `NSSpaceProof F (pebXorCNF G)` yields an `XORRefutation G` of support bound
`≤ 4 * (nsMonomialSpace π + 6) + 3`. -/
theorem nsSpace_to_xorRefutation {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) :
    ∃ ref : XORRefutation G,
      ref.maxSpace ≤ 4 * (nsMonomialSpace π + 6) + 3 := by
  obtain ⟨π', hm, _, _⟩ := PNP.AlgebraicPebblingSpaceCore.nsSpace_to_pcrSpace π
  obtain ⟨ref, _, hsp⟩ := pcrSpace_to_xorRefutation π'
  exact ⟨ref, by omega⟩

end Section2

section Section3

/-- Forgetting vertex `v` from `K` keeps assignments whose both `v`-extensions lie in `K`. -/
private def forgetVar {n : Nat} (v : Fin n) (K : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  { z | ∀ b : Bool, Function.update z v b ∈ K }

private theorem forgetVar_subset {n : Nat} {v : Fin n} {K : Set (Fin n → Bool)} :
    forgetVar v K ⊆ K := fun z hz => by
  have hz' := hz (z v)
  rwa [Function.update_eq_self] at hz'

private theorem forgetVar_local {n : Nat} {v : Fin n} {S : Finset (Fin n)} {K : Set (Fin n → Bool)}
    (hloc : ∀ z₁ z₂, (∀ x ∈ S, z₂ x = z₁ x) → z₁ ∈ K → z₂ ∈ K) :
    ∀ z₁ z₂, (∀ x ∈ S.erase v, z₂ x = z₁ x) → z₁ ∈ forgetVar v K → z₂ ∈ forgetVar v K := by
  intro z₁ z₂ hag hz b
  apply hloc (Function.update z₁ v b) (Function.update z₂ v b) _ (hz b)
  intro x hx
  by_cases hxv : x = v
  · subst hxv; simp
  · simp [Function.update_of_ne hxv, hag x (Finset.mem_erase.mpr ⟨hxv, hx⟩)]

private theorem pebVertAx_update_false {G : PebDAG} {w v : Fin G.numVerts}
    (hne : w ≠ v) {z : Fin G.numVerts → Bool} (hax : pebVertAx G w z) :
    pebVertAx G w (Function.update z v false) := by
  dsimp only [pebVertAx] at hax ⊢
  cases hp : G.parents w with
  | none =>
      rw [hp] at hax
      rw [Function.update_of_ne hne]
      exact hax
  | some uw =>
      rcases uw with ⟨u, r⟩
      rw [hp] at hax
      intro huw
      have hbf : (Function.update z v false u = true) ∧ (Function.update z v false r = true) :=
        Bool.and_eq_true_iff.mp huw
      have huv : u ≠ v := fun heq => by subst heq; simp at hbf
      have hrv : r ≠ v := fun heq => by subst heq; simp at hbf
      rw [Function.update_of_ne huv] at hbf
      rw [Function.update_of_ne hrv] at hbf
      rw [Function.update_of_ne hne]
      exact hax (Bool.and_eq_true_iff.mpr hbf)

private inductive CleanStepKind (G : PebDAG)
  | forget
  | axiomAndForget (v : Fin G.numVerts)
  | sinkAndForget
  deriving DecidableEq

private structure CleanNode (G : PebDAG) where
  S : Finset (Fin G.numVerts)
  K : Set (Fin G.numVerts → Bool)
  local_K : ∀ z₁ z₂, (∀ v ∈ S, z₂ v = z₁ v) → z₁ ∈ K → z₂ ∈ K

private structure CleanTrace (G : PebDAG) (bound : Nat) where
  len : Nat
  nodes : Fin (len + 1) → CleanNode G
  kinds : Fin len → CleanStepKind G
  start_S : (nodes ⟨0, Nat.zero_lt_succ len⟩).S = ∅
  start_K : (nodes ⟨0, Nat.zero_lt_succ len⟩).K = Set.univ
  end_S : (nodes ⟨len, Nat.lt_succ_self len⟩).S = ∅
  end_K : (nodes ⟨len, Nat.lt_succ_self len⟩).K = ∅
  card_le : ∀ i : Fin (len + 1), (nodes i).S.card ≤ bound
  step_valid : ∀ i : Fin len,
    match kinds i with
    | .forget => (nodes i.castSucc).K ⊆ (nodes i.succ).K
    | .axiomAndForget v => (nodes i.castSucc).K ∩ { z | pebVertAx G v z } ⊆ (nodes i.succ).K
    | .sinkAndForget => (nodes i.castSucc).K ∩ { z | z G.sink = false } ⊆ (nodes i.succ).K

private noncomputable def initCleanTrace {G : PebDAG} (ref : XORRefutation G) :
    CleanTrace G ref.maxSpace := by
  classical
  let nd : Fin (ref.len + 2 + 1) → CleanNode G := fun i =>
    if h0 : i.val = 0 then
      { S := ∅, K := Set.univ, local_K := fun _ _ _ _ => trivial }
    else if hle : i.val ≤ ref.len + 1 then
      { S := ref.supports (i.val - 1)
        K := ref.sets (i.val - 1)
        local_K := ref.local_sets (i.val - 1) (by omega) }
    else
      { S := ∅, K := ∅, local_K := fun _ _ _ h => h }
  let kd : Fin (ref.len + 2) → CleanStepKind G := fun i =>
    if h0 : i.val = 0 then .forget
    else if hlt : i.val ≤ ref.len then
      if ref.sets (i.val - 1) ⊆ ref.sets i.val then .forget
      else if hax : ∃ v, ref.sets (i.val - 1) ∩ { z | pebVertAx G v z } ⊆ ref.sets i.val ∧
          ref.sets i.val ⊆ ref.sets (i.val - 1) then
        .axiomAndForget (Classical.choose hax)
      else .sinkAndForget
    else .forget
  refine
    { len := ref.len + 2
      nodes := nd
      kinds := kd
      start_S := by simp [nd]
      start_K := by simp [nd]
      end_S := by simp [nd]
      end_K := by simp [nd]
      card_le := fun i => by
        dsimp only [nd]
        split_ifs with h0 hle
        · simp
        · exact ref.support_card_le (i.val - 1) (by omega)
        · simp
      step_valid := fun i => by
        dsimp only [kd]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          have hc : (nd i.castSucc).K = Set.univ := by
            dsimp only [nd]
            have hc0 : (i.castSucc).val = 0 := h0
            simp only [hc0, ↓reduceDIte]
          have hs : (nd i.succ).K = ref.sets 0 := by
            have hn0 : (i.succ).val ≠ 0 := by simp [Fin.succ]
            have hle : (i.succ).val ≤ ref.len + 1 := by simp [Fin.succ, h0]
            have hsub : (i.succ).val - 1 = 0 := by simp [Fin.succ, h0]
            dsimp only [nd]
            simp only [hn0, ↓reduceDIte, hle, hsub]
          rw [hc, hs, ref.start_univ]
        · simp only [h0, ↓reduceDIte]
          by_cases hlt : i.val ≤ ref.len
          · simp only [hlt, ↓reduceDIte]
            have hcast_0 : (i.castSucc).val ≠ 0 := h0
            have hcast_le : (i.castSucc).val ≤ ref.len + 1 := by simp [Fin.castSucc]; omega
            have hc : (nd i.castSucc).K = ref.sets (i.val - 1) := by
              dsimp only [nd]
              simp only [hcast_0, ↓reduceDIte, hcast_le]
              rfl
            have hs : (nd i.succ).K = ref.sets i.val := by
              dsimp only [nd]
              have hs0 : i.val + 1 ≠ 0 := by omega
              have hsle : i.val + 1 ≤ ref.len + 1 := by omega
              simp only [Fin.val_succ, hs0, ↓reduceDIte, hsle, Nat.add_sub_cancel]
            by_cases hs1 : ref.sets (i.val - 1) ⊆ ref.sets i.val
            · simp only [hs1, ↓reduceIte, hc, hs]
            · simp only [hs1, ↓reduceIte]
              by_cases hs2 : ∃ v, ref.sets (i.val - 1) ∩ { z | pebVertAx G v z } ⊆ ref.sets i.val ∧
                  ref.sets i.val ⊆ ref.sets (i.val - 1)
              · simp only [hs2, ↓reduceDIte, hc, hs]
                exact (Classical.choose_spec hs2).1
              · simp only [hs2, ↓reduceDIte, hc, hs]
                rcases ref.step_valid (i.val - 1) (by omega) with ha | hb | hc'
                · exfalso; exact hs1 (by simpa [show i.val - 1 + 1 = i.val by omega] using ha)
                · exfalso; exact hs2 (by simpa [show i.val - 1 + 1 = i.val by omega] using hb)
                · simpa [show i.val - 1 + 1 = i.val by omega] using hc'.1
          · simp only [hlt, ↓reduceDIte]
            have hi_eq : i.val = ref.len + 1 := by have := i.isLt; omega
            have hcast_0 : ref.len + 1 ≠ 0 := by omega
            have hcast_le : ref.len + 1 ≤ ref.len + 1 := le_rfl
            have hsucc_0 : ref.len + 1 + 1 ≠ 0 := by omega
            have hsucc_nle : ¬ (ref.len + 1 + 1 ≤ ref.len + 1) := by omega
            have hc : (nd i.castSucc).K = ref.sets ref.len := by
              dsimp only [nd]
              simp only [Fin.val_castSucc, hi_eq, hcast_0, ↓reduceDIte, hcast_le, Nat.add_sub_cancel]
            have hs : (nd i.succ).K = ∅ := by
              dsimp only [nd]
              simp only [Fin.val_succ, hi_eq, hsucc_0, ↓reduceDIte, hsucc_nle]
            rw [hc, hs, ref.end_empty] }

private def cleanBadSupport {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) (w : Fin G.numVerts) : Prop :=
  w ∈ (tr.nodes i.succ).S ∧
  match tr.kinds i with
  | .forget => w ∉ (tr.nodes i.castSucc).S
  | .axiomAndForget v => w ∉ (tr.nodes i.castSucc).S ∪ pebVertScope G v
  | .sinkAndForget => w ∉ insert G.sink (tr.nodes i.castSucc).S

private def cleanBadScope {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) : Prop :=
  match tr.kinds i with
  | .forget => False
  | .axiomAndForget v => ¬ pebVertScope G v ⊆ (tr.nodes i.castSucc).S ∪ (tr.nodes i.succ).S
  | .sinkAndForget => G.sink ∉ (tr.nodes i.castSucc).S ∪ (tr.nodes i.succ).S

private def cleanBadWhiteInterval {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (v : Fin G.numVerts) (i₁ i₂ : Nat) : Prop :=
  ∃ (h0 : 0 < i₁) (h12 : i₁ ≤ i₂) (h2len : i₂ < tr.len),
    (∀ t (ht : t < tr.len + 1), i₁ ≤ t → t ≤ i₂ → v ∈ (tr.nodes ⟨t, ht⟩).S) ∧
    v ∉ (tr.nodes ⟨i₁ - 1, by omega⟩).S ∧
    v ∉ (tr.nodes ⟨i₂ + 1, by omega⟩).S ∧
    ∀ t (ht : t < tr.len), i₁ - 1 ≤ t → t ≤ i₂ → tr.kinds ⟨t, ht⟩ ≠ .axiomAndForget v

private noncomputable def cleanSumS {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound) : Nat :=
  ∑ i : Fin (tr.len + 1), (tr.nodes i).S.card

private noncomputable def cleanNonForgetCount {G : PebDAG} {bound : Nat}
    (tr : CleanTrace G bound) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin tr.len)).filter (fun i => tr.kinds i ≠ .forget)).card

private noncomputable def cleanMeasure {G : PebDAG} {bound : Nat}
    (tr : CleanTrace G bound) : Nat :=
  cleanSumS tr * (tr.len + 1) + cleanNonForgetCount tr

private theorem cleanReduceStepS {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) (w : Fin G.numVerts) (hbad : cleanBadSupport tr i w) :
    ∃ tr' : CleanTrace G bound, tr'.len = tr.len ∧ cleanMeasure tr' < cleanMeasure tr := by
  classical
  have hne0 : i.succ ≠ ⟨0, Nat.zero_lt_succ tr.len⟩ := by
    intro h; have := congrArg Fin.val h; simp [Fin.succ] at this
  have hneLast : i.succ ≠ ⟨tr.len, Nat.lt_succ_self tr.len⟩ := by
    intro h
    have hw := hbad.1
    rw [h, tr.end_S] at hw
    simp at hw
  let newNode : CleanNode G :=
    { S := (tr.nodes i.succ).S.erase w
      K := forgetVar w (tr.nodes i.succ).K
      local_K := forgetVar_local (tr.nodes i.succ).local_K }
  let nd' : Fin (tr.len + 1) → CleanNode G := fun j =>
    if j = i.succ then newNode else tr.nodes j
  have hvalid' : ∀ j : Fin tr.len,
      match tr.kinds j with
      | .forget => (nd' j.castSucc).K ⊆ (nd' j.succ).K
      | .axiomAndForget v => (nd' j.castSucc).K ∩ { z | pebVertAx G v z } ⊆ (nd' j.succ).K
      | .sinkAndForget => (nd' j.castSucc).K ∩ { z | z G.sink = false } ⊆ (nd' j.succ).K := by
    intro j
    have hsucc_cases : j.succ = i.succ ↔ j = i :=
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; omega),
       fun h => h ▸ rfl⟩
    by_cases hj : j = i
    · rw [hj]
      have hcast_ne : i.castSucc ≠ i.succ := by
        intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.succ] at this
      dsimp only [nd']
      simp only [hcast_ne, ↓reduceIte]
      have hstep := tr.step_valid i
      rcases hbad with ⟨_, hnotin⟩
      cases hk : tr.kinds i with
      | forget =>
          rw [hk] at hstep hnotin
          intro z hz b
          have hz' : Function.update z w b ∈ (tr.nodes i.castSucc).K :=
            (tr.nodes i.castSucc).local_K z (Function.update z w b) (fun x hx => by
              have hxw : x ≠ w := fun heq => hnotin (heq ▸ hx)
              exact Function.update_of_ne hxw b z) hz
          exact hstep hz'
      | axiomAndForget v =>
          rw [hk] at hstep hnotin
          intro z hz b
          have hxw_S : w ∉ (tr.nodes i.castSucc).S := fun hm =>
            hnotin (Finset.mem_union_left _ hm)
          have hxw_P : w ∉ pebVertScope G v := fun hm =>
            hnotin (Finset.mem_union_right _ hm)
          have hzK : Function.update z w b ∈ (tr.nodes i.castSucc).K :=
            (tr.nodes i.castSucc).local_K z (Function.update z w b) (fun x hx => by
              have hxw : x ≠ w := fun heq => hxw_S (heq ▸ hx)
              exact Function.update_of_ne hxw b z) hz.1
          have hzAx : pebVertAx G v (Function.update z w b) :=
            pebVertAx_local (fun x hx => by
              have hxw : x ≠ w := fun heq => hxw_P (heq ▸ hx)
              exact (Function.update_of_ne hxw b z).symm) hz.2
          exact hstep ⟨hzK, hzAx⟩
      | sinkAndForget =>
          rw [hk] at hstep hnotin
          intro z hz b
          have hxw_S : w ∉ (tr.nodes i.castSucc).S := fun hm =>
            hnotin (Finset.mem_insert_of_mem hm)
          have hxw_sink : w ≠ G.sink := fun heq =>
            hnotin (heq ▸ Finset.mem_insert_self _ _)
          have hzK : Function.update z w b ∈ (tr.nodes i.castSucc).K :=
            (tr.nodes i.castSucc).local_K z (Function.update z w b) (fun x hx => by
              have hxw : x ≠ w := fun heq => hxw_S (heq ▸ hx)
              exact Function.update_of_ne hxw b z) hz.1
          have hzSink : Function.update z w b G.sink = false := by
            rw [Function.update_of_ne hxw_sink.symm]; exact hz.2
          exact hstep ⟨hzK, hzSink⟩
    · have hsucc_ne : j.succ ≠ i.succ := fun h => hj (hsucc_cases.mp h)
      have hstep := tr.step_valid j
      have hsub_cast : (nd' j.castSucc).K ⊆ (tr.nodes j.castSucc).K := by
        dsimp only [nd']
        split_ifs with hjc
        · rw [hjc]; exact forgetVar_subset
        · exact fun _ h => h
      dsimp only [nd']
      simp only [hsucc_ne, ↓reduceIte]
      cases hk : tr.kinds j with
      | forget => rw [hk] at hstep; exact Set.Subset.trans hsub_cast hstep
      | axiomAndForget v =>
          rw [hk] at hstep
          intro z hz; exact hstep ⟨hsub_cast hz.1, hz.2⟩
      | sinkAndForget =>
          rw [hk] at hstep
          intro z hz; exact hstep ⟨hsub_cast hz.1, hz.2⟩
  have hne0' : (⟨0, Nat.zero_lt_succ tr.len⟩ : Fin (tr.len + 1)) ≠ i.succ := hne0.symm
  have hneLast' : (⟨tr.len, Nat.lt_succ_self tr.len⟩ : Fin (tr.len + 1)) ≠ i.succ := hneLast.symm
  let tr' : CleanTrace G bound :=
    { len := tr.len
      nodes := nd'
      kinds := tr.kinds
      start_S := by dsimp only [nd']; simp only [hne0', ↓reduceIte, tr.start_S]
      start_K := by dsimp only [nd']; simp only [hne0', ↓reduceIte, tr.start_K]
      end_S := by dsimp only [nd']; simp only [hneLast', ↓reduceIte, tr.end_S]
      end_K := by dsimp only [nd']; simp only [hneLast', ↓reduceIte, tr.end_K]
      card_le := fun j => by
        dsimp only [nd']
        split_ifs
        · exact le_trans Finset.card_erase_le (tr.card_le i.succ)
        · exact tr.card_le j
      step_valid := hvalid' }
  have hsum_lt : cleanSumS tr' < cleanSumS tr := by
    dsimp only [cleanSumS, tr', nd']
    apply Finset.sum_lt_sum
    · intro j _
      split_ifs with hji
      · rw [hji]; exact Finset.card_erase_le
      · exact le_rfl
    · refine ⟨i.succ, Finset.mem_univ _, ?_⟩
      simp only [↓reduceIte, newNode]
      exact Finset.card_erase_lt_of_mem hbad.1
  have hnf_eq : cleanNonForgetCount tr' = cleanNonForgetCount tr := rfl
  refine ⟨tr', rfl, ?_⟩
  dsimp only [cleanMeasure]
  rw [hnf_eq]
  have hnf_le : cleanNonForgetCount tr ≤ tr.len := by
    dsimp only [cleanNonForgetCount]
    calc ((Finset.univ : Finset (Fin tr.len)).filter _).card
        ≤ (Finset.univ : Finset (Fin tr.len)).card := Finset.card_filter_le _ _
      _ = tr.len := Finset.card_fin tr.len
  nlinarith

private theorem cleanCollapseStep {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) (hbad : cleanBadScope tr i) :
    ∃ tr' : CleanTrace G bound, tr'.len = tr.len ∧ cleanMeasure tr' < cleanMeasure tr := by
  classical
  let kd' : Fin tr.len → CleanStepKind G := fun j =>
    if j = i then .forget else tr.kinds j
  have hsub : (tr.nodes i.castSucc).K ⊆ (tr.nodes i.succ).K := by
    have hstep := tr.step_valid i
    dsimp only [cleanBadScope] at hbad
    cases hk : tr.kinds i with
    | forget => rw [hk] at hbad; cases hbad
    | axiomAndForget v =>
        rw [hk] at hstep hbad
        obtain ⟨x, hxScope, hxNot0⟩ := Finset.not_subset.mp hbad
        have hxNot : x ∉ (tr.nodes i.castSucc).S ∧ x ∉ (tr.nodes i.succ).S := by
          simpa [Finset.mem_union] using hxNot0
        intro z hz
        by_cases hxv : x = v
        · subst hxv
          let z' := Function.update z x true
          have hz'K : z' ∈ (tr.nodes i.castSucc).K :=
            (tr.nodes i.castSucc).local_K z z' (fun y hy => by
              have hyx : y ≠ x := fun heq => hxNot.1 (heq ▸ hy)
              exact Function.update_of_ne hyx true z) hz
          have hz'Ax : pebVertAx G x z' := by
            dsimp only [pebVertAx]
            cases G.parents x with
            | none => simp [z']
            | some uw => intro _; simp [z']
          have hz'Nxt : z' ∈ (tr.nodes i.succ).K := hstep ⟨hz'K, hz'Ax⟩
          exact (tr.nodes i.succ).local_K z' z (fun y hy => by
            have hyx : y ≠ x := fun heq => hxNot.2 (heq ▸ hy)
            exact (Function.update_of_ne hyx true z).symm) hz'Nxt
        · let z' := Function.update z x false
          have hz'K : z' ∈ (tr.nodes i.castSucc).K :=
            (tr.nodes i.castSucc).local_K z z' (fun y hy => by
              have hyx : y ≠ x := fun heq => hxNot.1 (heq ▸ hy)
              exact Function.update_of_ne hyx false z) hz
          have hz'Ax : pebVertAx G v z' := by
            dsimp only [pebVertAx, pebVertScope] at hxScope ⊢
            cases hp : G.parents v with
            | none =>
                rw [hp, Finset.mem_singleton] at hxScope
                exact False.elim (hxv hxScope)
            | some uw =>
                rcases uw with ⟨u, r⟩
                rw [hp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxScope
                intro huw
                have hbf := Bool.and_eq_true_iff.mp huw
                rcases hxScope with hxv' | hxu | hxr
                · exact False.elim (hxv hxv')
                · rw [← hxu] at hbf; simp [z'] at hbf
                · rw [← hxr] at hbf; simp [z'] at hbf
          have hz'Nxt : z' ∈ (tr.nodes i.succ).K := hstep ⟨hz'K, hz'Ax⟩
          exact (tr.nodes i.succ).local_K z' z (fun y hy => by
            have hyx : y ≠ x := fun heq => hxNot.2 (heq ▸ hy)
            exact (Function.update_of_ne hyx false z).symm) hz'Nxt
    | sinkAndForget =>
        rw [hk] at hstep hbad
        rw [Finset.mem_union] at hbad
        push Not at hbad
        intro z hz
        let z' := Function.update z G.sink false
        have hz'K : z' ∈ (tr.nodes i.castSucc).K :=
          (tr.nodes i.castSucc).local_K z z' (fun y hy => by
            have hys : y ≠ G.sink := fun heq => hbad.1 (heq ▸ hy)
            exact Function.update_of_ne hys false z) hz
        have hz'S : z' G.sink = false := by simp [z']
        have hz'Nxt : z' ∈ (tr.nodes i.succ).K := hstep ⟨hz'K, hz'S⟩
        exact (tr.nodes i.succ).local_K z' z (fun y hy => by
          have hys : y ≠ G.sink := fun heq => hbad.2 (heq ▸ hy)
          exact (Function.update_of_ne hys false z).symm) hz'Nxt
  let tr' : CleanTrace G bound :=
    { len := tr.len
      nodes := tr.nodes
      kinds := kd'
      start_S := tr.start_S
      start_K := tr.start_K
      end_S := tr.end_S
      end_K := tr.end_K
      card_le := tr.card_le
      step_valid := fun j => by
        dsimp only [kd']
        split_ifs with hj
        · rw [hj]; exact hsub
        · exact tr.step_valid j }
  have hsum_eq : cleanSumS tr' = cleanSumS tr := rfl
  have hi_nf : i ∈ (Finset.univ : Finset (Fin tr.len)).filter (fun j => tr.kinds j ≠ .forget) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [cleanBadScope] at hbad
    cases hk : tr.kinds i
    · rw [hk] at hbad; cases hbad
    · simp
    · simp
  have hnf_lt : cleanNonForgetCount tr' < cleanNonForgetCount tr := by
    dsimp only [cleanNonForgetCount, tr', kd']
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, hi_nf, ?_⟩
      simp
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      split_ifs at hj with hji
      · exact False.elim (hj rfl)
      · exact hj
  refine ⟨tr', rfl, ?_⟩
  dsimp only [cleanMeasure]
  rw [hsum_eq]
  exact Nat.add_lt_add_left hnf_lt _

private theorem cleanElimWhiteInterval {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (v : Fin G.numVerts) (i₁ i₂ : Nat) (hbad : cleanBadWhiteInterval tr v i₁ i₂) :
    ∃ tr' : CleanTrace G bound, tr'.len = tr.len ∧ cleanMeasure tr' < cleanMeasure tr := by
  classical
  rcases hbad with ⟨h0, h12, h2len, hin, houtL, houtR, hnoax⟩
  let patchNode : CleanNode G → CleanNode G := fun nd =>
    { S := nd.S.erase v
      K := { z | Function.update z v false ∈ nd.K }
      local_K := fun z₁ z₂ hag hz => by
        apply nd.local_K (Function.update z₁ v false) (Function.update z₂ v false) _ hz
        intro x hx
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [Function.update_of_ne hxv, hag x (Finset.mem_erase.mpr ⟨hxv, hx⟩)] }
  let nd' : Fin (tr.len + 1) → CleanNode G := fun j =>
    if i₁ ≤ j.val ∧ j.val ≤ i₂ then patchNode (tr.nodes j) else tr.nodes j
  have h0_out : ¬ (i₁ ≤ 0 ∧ 0 ≤ i₂) := by omega
  have hlast_out : ¬ (i₁ ≤ tr.len ∧ tr.len ≤ i₂) := by omega
  have hvalid' : ∀ j : Fin tr.len,
      match tr.kinds j with
      | .forget => (nd' j.castSucc).K ⊆ (nd' j.succ).K
      | .axiomAndForget w => (nd' j.castSucc).K ∩ { z | pebVertAx G w z } ⊆ (nd' j.succ).K
      | .sinkAndForget => (nd' j.castSucc).K ∩ { z | z G.sink = false } ⊆ (nd' j.succ).K := by
    intro j
    have hstep := tr.step_valid j
    dsimp only [nd']
    by_cases hcast : i₁ ≤ j.val ∧ j.val ≤ i₂ <;> by_cases hsucc : i₁ ≤ j.val + 1 ∧ j.val + 1 ≤ i₂
    · simp only [Fin.val_castSucc, hcast, ↓reduceIte, Fin.val_succ, hsucc, patchNode]
      have hw_ne : ∀ w, tr.kinds j = .axiomAndForget w → w ≠ v := fun w hk heq =>
        hnoax j.val j.isLt (by omega) hcast.2 (heq ▸ hk)
      cases hk : tr.kinds j with
      | forget => rw [hk] at hstep; exact fun z hz => hstep hz
      | axiomAndForget w =>
          rw [hk] at hstep
          exact fun z hz => hstep ⟨hz.1, pebVertAx_update_false (hw_ne w hk) hz.2⟩
      | sinkAndForget =>
          rw [hk] at hstep
          intro z hz
          by_cases hvs : v = G.sink
          · exact hstep ⟨hz.1, by simp [hvs]⟩
          · exact hstep ⟨hz.1, by
              change Function.update z v false G.sink = false
              rw [Function.update_of_ne (Ne.symm hvs)]; exact hz.2⟩
    · have hj_eq : j.val = i₂ := by omega
      have hcast_in : i₁ ≤ (j.castSucc).val ∧ (j.castSucc).val ≤ i₂ := hcast
      have hsucc_out : ¬ (i₁ ≤ (j.succ).val ∧ (j.succ).val ≤ i₂) := by
        simpa [Fin.val_succ] using hsucc
      simp only [hcast_in, ↓reduceIte, hsucc_out, patchNode]
      have hv_out : v ∉ (tr.nodes j.succ).S := by
        have hfj : j.succ = ⟨i₂ + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ, hj_eq])
        rw [hfj]; exact houtR
      have loc_drop : ∀ z, Function.update z v false ∈ (tr.nodes j.succ).K →
          z ∈ (tr.nodes j.succ).K := fun z hz =>
        (tr.nodes j.succ).local_K (Function.update z v false) z (fun x hx => by
          have hxv : x ≠ v := fun heq => hv_out (by rw [← heq]; exact hx)
          exact (Function.update_of_ne hxv false z).symm) hz
      have hw_ne : ∀ w, tr.kinds j = .axiomAndForget w → w ≠ v := fun w hk heq =>
        hnoax j.val j.isLt (by omega) (by omega) (heq ▸ hk)
      cases hk : tr.kinds j with
      | forget => rw [hk] at hstep; exact fun z hz => loc_drop z (hstep hz)
      | axiomAndForget w =>
          rw [hk] at hstep
          exact fun z hz => loc_drop z (hstep ⟨hz.1, pebVertAx_update_false (hw_ne w hk) hz.2⟩)
      | sinkAndForget =>
          rw [hk] at hstep
          intro z hz
          apply loc_drop z
          by_cases hvs : v = G.sink
          · exact hstep ⟨hz.1, by simp [hvs]⟩
          · exact hstep ⟨hz.1, by
              change Function.update z v false G.sink = false
              rw [Function.update_of_ne (Ne.symm hvs)]; exact hz.2⟩
    · have hj_eq : j.val = i₁ - 1 := by omega
      have hcast_out : ¬ (i₁ ≤ (j.castSucc).val ∧ (j.castSucc).val ≤ i₂) := by
        simpa [Fin.val_castSucc] using hcast
      have hsucc_in : i₁ ≤ (j.succ).val ∧ (j.succ).val ≤ i₂ := by
        simpa [Fin.val_succ] using hsucc
      simp only [hcast_out, ↓reduceIte, hsucc_in, patchNode]
      have hv_out : v ∉ (tr.nodes j.castSucc).S := by
        have hfj : j.castSucc = ⟨i₁ - 1, by omega⟩ := Fin.ext (by simp [Fin.val_castSucc, hj_eq])
        rw [hfj]; exact houtL
      have loc_keep : ∀ z ∈ (tr.nodes j.castSucc).K,
          Function.update z v false ∈ (tr.nodes j.castSucc).K := fun z hz =>
        (tr.nodes j.castSucc).local_K z (Function.update z v false) (fun x hx => by
          have hxv : x ≠ v := fun heq => hv_out (by rw [← heq]; exact hx)
          exact Function.update_of_ne hxv false z) hz
      have hw_ne : ∀ w, tr.kinds j = .axiomAndForget w → w ≠ v := fun w hk heq =>
        hnoax j.val j.isLt (by omega) (by omega) (heq ▸ hk)
      cases hk : tr.kinds j with
      | forget => rw [hk] at hstep; exact fun z hz => hstep (loc_keep z hz)
      | axiomAndForget w =>
          rw [hk] at hstep
          exact fun z hz => hstep ⟨loc_keep z hz.1, pebVertAx_update_false (hw_ne w hk) hz.2⟩
      | sinkAndForget =>
          rw [hk] at hstep
          intro z hz
          by_cases hvs : v = G.sink
          · exact hstep ⟨loc_keep z hz.1, by simp [hvs]⟩
          · exact hstep ⟨loc_keep z hz.1, by
              change Function.update z v false G.sink = false
              rw [Function.update_of_ne (Ne.symm hvs)]; exact hz.2⟩
    · have hcast_out : ¬ (i₁ ≤ (j.castSucc).val ∧ (j.castSucc).val ≤ i₂) := by
        simpa [Fin.val_castSucc] using hcast
      have hsucc_out : ¬ (i₁ ≤ (j.succ).val ∧ (j.succ).val ≤ i₂) := by
        simpa [Fin.val_succ] using hsucc
      simp only [hcast_out, ↓reduceIte, hsucc_out]
      exact hstep
  have h0_out' : ¬ (i₁ ≤ 0 ∧ 0 ≤ i₂) := by omega
  have hlast_out' : ¬ (i₁ ≤ tr.len ∧ tr.len ≤ i₂) := by omega
  let tr' : CleanTrace G bound :=
    { len := tr.len
      nodes := nd'
      kinds := tr.kinds
      start_S := by dsimp only [nd']; simp only [Fin.val_zero, Fin.val_mk, h0_out', ↓reduceIte, tr.start_S]
      start_K := by dsimp only [nd']; simp only [Fin.val_zero, Fin.val_mk, h0_out', ↓reduceIte, tr.start_K]
      end_S := by dsimp only [nd']; simp only [Fin.val_mk, hlast_out', ↓reduceIte, tr.end_S]
      end_K := by dsimp only [nd']; simp only [Fin.val_mk, hlast_out', ↓reduceIte, tr.end_K]
      card_le := fun j => by
        dsimp only [nd']
        split_ifs
        · exact le_trans Finset.card_erase_le (tr.card_le j)
        · exact tr.card_le j
      step_valid := hvalid' }
  have hsum_lt : cleanSumS tr' < cleanSumS tr := by
    dsimp only [cleanSumS, tr', nd']
    apply Finset.sum_lt_sum
    · intro j _
      split_ifs
      · exact Finset.card_erase_le
      · exact le_rfl
    · refine ⟨⟨i₁, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [show i₁ ≤ i₁ ∧ i₁ ≤ i₂ from ⟨le_rfl, h12⟩, ↓reduceIte, patchNode]
      exact Finset.card_erase_lt_of_mem (hin i₁ (by omega) le_rfl h12)
  have hnf_eq : cleanNonForgetCount tr' = cleanNonForgetCount tr := rfl
  refine ⟨tr', rfl, ?_⟩
  dsimp only [cleanMeasure]
  rw [hnf_eq]
  have hnf_le : cleanNonForgetCount tr ≤ tr.len := by
    dsimp only [cleanNonForgetCount]
    calc ((Finset.univ : Finset (Fin tr.len)).filter _).card
        ≤ (Finset.univ : Finset (Fin tr.len)).card := Finset.card_filter_le _ _
      _ = tr.len := Finset.card_fin tr.len
  nlinarith

private theorem normalizeCleanTrace {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound) :
    ∃ tr' : CleanTrace G bound,
      (∀ i w, ¬ cleanBadSupport tr' i w) ∧
      (∀ i, ¬ cleanBadScope tr' i) ∧
      (∀ v i₁ i₂, ¬ cleanBadWhiteInterval tr' v i₁ i₂) := by
  classical
  suffices hwf : ∀ m (tr0 : CleanTrace G bound), cleanMeasure tr0 = m →
      ∃ tr' : CleanTrace G bound,
        (∀ i w, ¬ cleanBadSupport tr' i w) ∧
        (∀ i, ¬ cleanBadScope tr' i) ∧
        (∀ v i₁ i₂, ¬ cleanBadWhiteInterval tr' v i₁ i₂) from
    hwf (cleanMeasure tr) tr rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro tr0 hm
      by_cases h1 : ∃ i w, cleanBadSupport tr0 i w
      · obtain ⟨i, w, hw⟩ := h1
        obtain ⟨tr1, _, hlt⟩ := cleanReduceStepS tr0 i w hw
        exact ih (cleanMeasure tr1) (hm ▸ hlt) tr1 rfl
      · by_cases h2 : ∃ i, cleanBadScope tr0 i
        · obtain ⟨i, hi⟩ := h2
          obtain ⟨tr1, _, hlt⟩ := cleanCollapseStep tr0 i hi
          exact ih (cleanMeasure tr1) (hm ▸ hlt) tr1 rfl
        · by_cases h3 : ∃ v i₁ i₂, cleanBadWhiteInterval tr0 v i₁ i₂
          · obtain ⟨v, i₁, i₂, hwi⟩ := h3
            obtain ⟨tr1, _, hlt⟩ := cleanElimWhiteInterval tr0 v i₁ i₂ hwi
            exact ih (cleanMeasure tr1) (hm ▸ hlt) tr1 rfl
          · push Not at h1 h2 h3
            exact ⟨tr0, h1, h2, h3⟩

private theorem cleanTrace_has_sink {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound) :
    ∃ i : Fin tr.len, tr.kinds i = .sinkAndForget := by
  by_contra hnone
  push Not at hnone
  let zAll : Fin G.numVerts → Bool := fun _ => true
  have hzAll : ∀ t (ht : t ≤ tr.len), zAll ∈ (tr.nodes ⟨t, Nat.lt_succ_of_le ht⟩).K := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [tr.start_K]
        trivial
    | succ t ih =>
        intro ht
        have hstep := tr.step_valid ⟨t, by omega⟩
        have ih' := ih (Nat.le_of_succ_le ht)
        have hne := hnone ⟨t, by omega⟩
        cases hk : tr.kinds ⟨t, by omega⟩ with
        | forget => rw [hk] at hstep; exact hstep ih'
        | axiomAndForget v =>
            rw [hk] at hstep
            apply hstep
            refine ⟨ih', ?_⟩
            dsimp only [pebVertAx]
            cases G.parents v <;> simp [zAll]
        | sinkAndForget => exact False.elim (hne hk)
  have hlast := hzAll tr.len (le_refl _)
  rw [tr.end_K] at hlast
  exact hlast

private def cleanBlackAt {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (t : Fin (tr.len + 1)) : Finset (Fin G.numVerts) := by
  classical
  exact (tr.nodes t).S.filter fun v =>
    ∃ (j : Fin tr.len), j.val < t.val ∧ tr.kinds j = .axiomAndForget v ∧
      ∀ s : Fin (tr.len + 1), j.val < s.val → s.val ≤ t.val → v ∈ (tr.nodes s).S

private def cleanWhiteAt {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (t : Fin (tr.len + 1)) : Finset (Fin G.numVerts) :=
  (tr.nodes t).S \ cleanBlackAt tr t

private def cleanCfgAt {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (t : Fin (tr.len + 1)) : BWPebConfig G :=
  ⟨cleanBlackAt tr t, cleanWhiteAt tr t⟩

private theorem cleanCfgAt_pebbles {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (t : Fin (tr.len + 1)) : (cleanCfgAt tr t).pebbles = (tr.nodes t).S := by
  ext v
  simp only [cleanCfgAt, BWPebConfig.pebbles, cleanWhiteAt, cleanBlackAt, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_filter]
  tauto

private theorem cleanCfgAt_disj {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (t : Fin (tr.len + 1)) : Disjoint (cleanBlackAt tr t) (cleanWhiteAt tr t) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  exact (Finset.mem_sdiff.mp hw).2 hv

private theorem cleanCfgAt_zero {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound) :
    cleanCfgAt tr ⟨0, Nat.zero_lt_succ tr.len⟩ = ⟨∅, ∅⟩ := by
  have h0 : (tr.nodes 0).S = ∅ := tr.start_S
  ext v <;> simp [cleanCfgAt, cleanBlackAt, cleanWhiteAt, h0]

private theorem cleanCfgAt_end {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound) :
    cleanCfgAt tr ⟨tr.len, Nat.lt_succ_self tr.len⟩ = ⟨∅, ∅⟩ := by
  have hend : (tr.nodes ⟨tr.len, Nat.lt_succ_self tr.len⟩).S = ∅ := tr.end_S
  ext v <;> simp [cleanCfgAt, cleanBlackAt, cleanWhiteAt, hend]

private theorem cleanBlackAt_succ_ne {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) {v : Fin G.numVerts} (hne : tr.kinds i ≠ .axiomAndForget v) :
    v ∈ cleanBlackAt tr i.succ ↔ v ∈ (tr.nodes i.succ).S ∧ v ∈ cleanBlackAt tr i.castSucc := by
  classical
  simp only [cleanBlackAt, Finset.mem_filter, Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨hvS, j, hjl, hjk, hjs⟩
    refine ⟨hvS, ?_⟩
    have hjlt : j.val < i.val := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjl) with h | h
      · exact h
      · have hji : j = i := Fin.ext h
        rw [hji] at hjk
        exact False.elim (hne hjk)
    refine ⟨hjs ⟨i.val, Nat.lt_succ_of_le (le_of_lt i.isLt)⟩ hjlt (Nat.le_succ i.val), j, hjlt, hjk, ?_⟩
    intro s hs1 hs2
    exact hjs s hs1 (Nat.le_succ_of_le hs2)
  · rintro ⟨hvS, _, j, hjl, hjk, hjs⟩
    refine ⟨hvS, j, Nat.lt_succ_of_lt hjl, hjk, ?_⟩
    intro s hs1 hs2
    rcases Nat.lt_or_eq_of_le hs2 with hlt | heq
    · exact hjs s hs1 (Nat.lt_succ_iff.mp hlt)
    · have hs_eq : s = i.succ := Fin.ext (by simp [Fin.val_succ, heq])
      rw [hs_eq]; exact hvS

private theorem cleanBlackAt_succ_ax {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (i : Fin tr.len) {v : Fin G.numVerts} (hax : tr.kinds i = .axiomAndForget v) :
    v ∈ cleanBlackAt tr i.succ ↔ v ∈ (tr.nodes i.succ).S := by
  classical
  simp only [cleanBlackAt, Finset.mem_filter, Fin.val_succ]
  refine ⟨fun h => h.1, fun hvS => ⟨hvS, i, Nat.lt_succ_self _, hax, fun s hs1 hs2 => ?_⟩⟩
  have hseq : s = i.succ := Fin.ext (by simp [Fin.val_succ]; omega)
  rw [hseq]; exact hvS

private theorem clean_white_removal {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (hnoW : ∀ v i₁ i₂, ¬ cleanBadWhiteInterval tr v i₁ i₂)
    (i : Fin tr.len) {v : Fin G.numVerts}
    (hv_in : v ∈ (tr.nodes i.castSucc).S) (hv_out : v ∉ (tr.nodes i.succ).S)
    (hnotB : v ∉ cleanBlackAt tr i.castSucc) :
    tr.kinds i = .axiomAndForget v := by
  by_contra hne
  classical
  let good : Finset Nat := (Finset.range (i.val + 1)).filter fun i₁ =>
    ∀ t (ht : t < tr.len + 1), i₁ ≤ t → t ≤ i.val → v ∈ (tr.nodes ⟨t, ht⟩).S
  have hi_good : i.val ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), fun t ht ht1 ht2 => ?_⟩
    have hteq : t = i.val := by omega
    have hfeq : (⟨t, ht⟩ : Fin (tr.len + 1)) = i.castSucc := Fin.ext hteq
    rw [hfeq]; exact hv_in
  let i₁ := good.min' ⟨i.val, hi_good⟩
  have hi₁_mem : i₁ ∈ good := Finset.min'_mem good ⟨i.val, hi_good⟩
  have hi₁_le : i₁ ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁_mem).1)
  have hi₁_in : ∀ t (ht : t < tr.len + 1), i₁ ≤ t → t ≤ i.val → v ∈ (tr.nodes ⟨t, ht⟩).S :=
    (Finset.mem_filter.mp hi₁_mem).2
  have hi₁_pos : 0 < i₁ := by
    by_contra h0
    have h0eq : i₁ = 0 := by omega
    have hv0 := hi₁_in 0 (Nat.zero_lt_succ tr.len) (by omega) (Nat.zero_le _)
    rw [tr.start_S] at hv0
    simp at hv0
  have houtL : v ∉ (tr.nodes ⟨i₁ - 1, by omega⟩).S := by
    intro hmem
    have hmin_le : i₁ ≤ i₁ - 1 := by
      apply Finset.min'_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun t ht ht1 ht2 => ?_⟩
      by_cases hteq : t = i₁ - 1
      · have hfeq : (⟨t, ht⟩ : Fin (tr.len + 1)) = ⟨i₁ - 1, by omega⟩ := Fin.ext hteq
        rw [hfeq]; exact hmem
      · exact hi₁_in t ht (by omega) ht2
    omega
  have hnoax : ∀ t (ht : t < tr.len), i₁ - 1 ≤ t → t ≤ i.val → tr.kinds ⟨t, ht⟩ ≠ .axiomAndForget v := by
    intro t ht ht1 ht2 htax
    by_cases hti : t = i.val
    · have hfeq : (⟨t, ht⟩ : Fin tr.len) = i := Fin.ext hti
      rw [hfeq] at htax
      exact hne htax
    · apply hnotB
      classical
      simp only [cleanBlackAt, Finset.mem_filter, Fin.val_castSucc]
      refine ⟨hv_in, ⟨t, ht⟩, by simp only [Fin.val_mk] at *; omega, htax, fun s hs1 hs2 => ?_⟩
      exact hi₁_in s.val s.isLt (by simp only [Fin.val_mk] at hs1; omega) hs2
  exact hnoW v i₁ i.val ⟨hi₁_pos, hi₁_le, i.isLt, hi₁_in, houtL, hv_out, hnoax⟩

private inductive BWPebChain (G : PebDAG) (bound : Nat) : BWPebConfig G → BWPebConfig G → Type
  | refl (c : BWPebConfig G) (hc : c.card ≤ bound) : BWPebChain G bound c c
  | step {c₁ c₂ c₃ : BWPebConfig G} (hc : c₁.card ≤ bound) (hs : BWPebStep G c₁ c₂)
      (rest : BWPebChain G bound c₂ c₃) : BWPebChain G bound c₁ c₃

private def BWPebChain.trans {G : PebDAG} {bound : Nat} {c₁ c₂ c₃ : BWPebConfig G} :
    BWPebChain G bound c₁ c₂ → BWPebChain G bound c₂ c₃ → BWPebChain G bound c₁ c₃
  | .refl _ _, ch₂ => ch₂
  | .step hc hs rest, ch₂ => .step hc hs (rest.trans ch₂)

private def BWPebChain.toList {G : PebDAG} {bound : Nat} {c₁ c₂ : BWPebConfig G} :
    BWPebChain G bound c₁ c₂ → List (BWPebConfig G)
  | .refl c _ => [c]
  | .step (c₁ := c₁) _ _ rest => c₁ :: rest.toList

private theorem BWPebChain.toList_head {G : PebDAG} {bound : Nat} {c₁ c₂ : BWPebConfig G}
    (ch : BWPebChain G bound c₁ c₂) :
    ∃ hne : 0 < ch.toList.length, ch.toList[0]'hne = c₁ := by
  cases ch with
  | refl c _ => exact ⟨by simp [BWPebChain.toList], rfl⟩
  | step _ _ _ => exact ⟨by simp [BWPebChain.toList], rfl⟩

private theorem list_getLast_cons_eq {α : Type*} (a : α) :
    (l : List α) → (h1 : 0 < l.length) → (h2 : 0 < (a :: l).length) →
      GetElem.getElem (a :: l) ((a :: l).length - 1) (Nat.sub_lt h2 Nat.zero_lt_one) =
        GetElem.getElem l (l.length - 1) (Nat.sub_lt h1 Nat.zero_lt_one)
  | [], h1, _ => by simp at h1
  | _ :: _, _, _ => rfl

private theorem BWPebChain.toList_last {G : PebDAG} {bound : Nat} {c₁ c₂ : BWPebConfig G}
    (ch : BWPebChain G bound c₁ c₂) :
    ∃ hne : 0 < ch.toList.length, ch.toList[ch.toList.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = c₂ := by
  induction ch with
  | refl c _ => exact ⟨by simp [BWPebChain.toList], rfl⟩
  | step _ _ rest ih =>
      obtain ⟨hne, hlast⟩ := ih
      refine ⟨by simp [BWPebChain.toList], ?_⟩
      simp only [BWPebChain.toList]
      exact (list_getLast_cons_eq _ rest.toList hne (by simp)).trans hlast

private theorem BWPebChain.toList_steps {G : PebDAG} {bound : Nat} {c₁ c₂ : BWPebConfig G}
    (ch : BWPebChain G bound c₁ c₂) :
    ∀ k (hk : k + 1 < ch.toList.length),
      BWPebStep G (ch.toList[k]'(Nat.lt_of_succ_lt hk)) (ch.toList[k + 1]'hk) := by
  induction ch with
  | refl c _ => intro k hk; simp [BWPebChain.toList] at hk
  | step _ hs rest ih =>
      intro k hk
      cases k with
      | zero =>
          obtain ⟨hne, hhd⟩ := rest.toList_head
          simpa [BWPebChain.toList, hhd] using hs
      | succ k' =>
          exact ih k' (Nat.lt_of_succ_lt_succ hk)

private theorem BWPebChain.toList_card_le {G : PebDAG} {bound : Nat} {c₁ c₂ : BWPebConfig G}
    (ch : BWPebChain G bound c₁ c₂) :
    ∀ c ∈ ch.toList, c.card ≤ bound := by
  induction ch with
  | refl c hc =>
      intro x hx; rw [BWPebChain.toList, List.mem_singleton] at hx; subst hx; exact hc
  | step hc _ rest ih =>
      intro x hx
      rw [BWPebChain.toList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc
      · exact ih x hx

private theorem BWPebChain.mem_trans_left {G : PebDAG} {bound : Nat} {c₁ c₂ c₃ : BWPebConfig G}
    (ch₁ : BWPebChain G bound c₁ c₂) (ch₂ : BWPebChain G bound c₂ c₃)
    {c : BWPebConfig G} (hc : c ∈ ch₁.toList) :
    c ∈ (ch₁.trans ch₂).toList := by
  induction ch₁ with
  | refl c₀ hc₀ =>
      rw [BWPebChain.toList, List.mem_singleton] at hc
      change c ∈ ch₂.toList
      rw [hc]
      obtain ⟨hne, hhd⟩ := ch₂.toList_head
      exact (congrArg (· ∈ ch₂.toList) hhd).mp (List.getElem_mem hne)
  | step hc₀ hs rest ih =>
      simp only [BWPebChain.trans, BWPebChain.toList, List.mem_cons] at hc ⊢
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (ih ch₂ hc)

private theorem BWPebChain.mem_trans_right {G : PebDAG} {bound : Nat} {c₁ c₂ c₃ : BWPebConfig G}
    (ch₁ : BWPebChain G bound c₁ c₂) (ch₂ : BWPebChain G bound c₂ c₃)
    {c : BWPebConfig G} (hc : c ∈ ch₂.toList) :
    c ∈ (ch₁.trans ch₂).toList := by
  induction ch₁ with
  | refl _ _ => exact hc
  | step _ _ rest ih => exact List.mem_cons_of_mem _ (ih ch₂ hc)

private def placeWhiteList {G : PebDAG} {bound : Nat} :
    ∀ (xs : List (Fin G.numVerts)) (c : BWPebConfig G),
      c.card + xs.length ≤ bound →
      Σ' c' : BWPebConfig G,
        PProd (c'.black = c.black)
          (PProd (c'.white = c.white ∪ xs.toFinset) (BWPebChain G bound c c'))
  | [], c, hle =>
      ⟨c, ⟨rfl, ⟨by simp, .refl c (by simpa using hle)⟩⟩⟩
  | x :: xs, c, hle => by
      let c1 : BWPebConfig G := { black := c.black, white := insert x c.white }
      have hcard1 : c1.card + xs.length ≤ bound := by
        have hpeb : c1.pebbles = insert x c.pebbles := by
          ext y; simp [c1, BWPebConfig.pebbles]
        have hle1 : c1.card ≤ c.card + 1 := by
          dsimp only [BWPebConfig.card]; rw [hpeb]
          exact Finset.card_insert_le _ _
        simp only [List.length_cons] at hle
        omega
      let res := placeWhiteList xs c1 hcard1
      have hpeq : res.1.white = c.white ∪ (x :: xs).toFinset := by
        rw [res.2.2.1]
        ext y
        simp [c1, List.mem_cons]
      exact ⟨res.1, ⟨res.2.1, ⟨hpeq, .step (by simp only [List.length_cons] at hle; omega)
        (BWPebStep.placeWhite x) res.2.2.2⟩⟩⟩

private def removeBlackList {G : PebDAG} {bound : Nat} :
    ∀ (xs : List (Fin G.numVerts)) (c : BWPebConfig G),
      c.card ≤ bound →
      Σ' c' : BWPebConfig G,
        PProd (c'.black = c.black \ xs.toFinset)
          (PProd (c'.white = c.white) (BWPebChain G bound c c'))
  | [], c, hle =>
      ⟨c, ⟨by simp, ⟨rfl, .refl c hle⟩⟩⟩
  | x :: xs, c, hle => by
      let c1 : BWPebConfig G := { black := c.black.erase x, white := c.white }
      have hcard1 : c1.card ≤ bound := by
        have hsub : c1.pebbles ⊆ c.pebbles := by
          intro y hy
          simp only [c1, BWPebConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hy ⊢
          tauto
        exact le_trans (Finset.card_le_card hsub) hle
      let res := removeBlackList xs c1 hcard1
      have hbeq : res.1.black = c.black \ (x :: xs).toFinset := by
        rw [res.2.1]
        ext y
        simp only [c1, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        tauto
      exact ⟨res.1, ⟨hbeq, ⟨res.2.2.1, .step hle (BWPebStep.removeBlack x) res.2.2.2⟩⟩⟩

private theorem BWPebChain.cast_end_toList {G : PebDAG} {bound : Nat}
    {c₁ c₂ c₂' : BWPebConfig G} (h : c₂ = c₂') (ch : BWPebChain G bound c₁ c₂) :
    (h ▸ ch).toList = ch.toList := by
  subst h
  rfl

private theorem finset_toList_toFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    s.toList.toFinset = s := by
  ext a; simp

private noncomputable def cleanStepChain {G : PebDAG} {bound : Nat} (tr : CleanTrace G bound)
    (hnoS : ∀ i w, ¬ cleanBadSupport tr i w)
    (hnoP : ∀ i, ¬ cleanBadScope tr i)
    (hnoW : ∀ v i₁ i₂, ¬ cleanBadWhiteInterval tr v i₁ i₂)
    (i : Fin tr.len) :
    { ch : BWPebChain G (bound + 3) (cleanCfgAt tr i.castSucc) (cleanCfgAt tr i.succ) //
      tr.kinds i = .sinkAndForget → ∃ c ∈ ch.toList, G.sink ∈ c.pebbles } := by
  classical
  let c0 := cleanCfgAt tr i.castSucc
  have hc0_card : c0.card ≤ bound := by
    dsimp only [BWPebConfig.card, c0]
    rw [cleanCfgAt_pebbles]
    exact tr.card_le i.castSucc
  have hwr : ∀ x ∈ (tr.nodes i.castSucc).S \ (tr.nodes i.succ).S,
      x ∈ c0.black ∨ tr.kinds i = .axiomAndForget x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    by_cases hxb : x ∈ c0.black
    · exact Or.inl hxb
    · exact Or.inr (clean_white_removal tr hnoW i hx.1 hx.2 hxb)
  cases hk : tr.kinds i with
  | forget =>
      have hsub : (tr.nodes i.succ).S ⊆ (tr.nodes i.castSucc).S := by
        intro w hw
        by_contra hnin
        exact hnoS i w ⟨hw, by rw [hk]; exact hnin⟩
      let R := (tr.nodes i.castSucc).S \ (tr.nodes i.succ).S
      let resR := removeBlackList (bound := bound + 3) R.toList c0 (by omega)
      have hres_eq : resR.1 = cleanCfgAt tr i.succ := by
        ext x
        · rw [resR.2.1, finset_toList_toFinset]
          simp only [R, c0, cleanCfgAt]
          have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; simp)
          simp only [Finset.mem_sdiff] at hiff ⊢
          constructor
          · rintro ⟨hxB, hnot⟩
            have hxS : x ∈ (tr.nodes i.castSucc).S := (Finset.mem_filter.mp hxB).1
            exact hiff.mpr ⟨by tauto, hxB⟩
          · intro hxB
            have hx := hiff.mp hxB
            exact ⟨hx.2, fun h => h.2 hx.1⟩
        · rw [resR.2.2.1]
          simp only [c0, cleanCfgAt, cleanWhiteAt]
          have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; simp)
          simp only [Finset.mem_sdiff] at hiff ⊢
          constructor
          · rintro ⟨hxS, hxNB⟩
            have hxS' : x ∈ (tr.nodes i.succ).S := by
              by_contra hnin
              rcases hwr x (Finset.mem_sdiff.mpr ⟨hxS, hnin⟩) with hB | hax
              · exact hxNB hB
              · rw [hk] at hax; cases hax
            exact ⟨hxS', fun hxB => hxNB (hiff.mp hxB).2⟩
          · rintro ⟨hxS', hxNB⟩
            exact ⟨hsub hxS', fun hxB => hxNB (hiff.mpr ⟨hxS', hxB⟩)⟩
      exact ⟨hres_eq ▸ resR.2.2.2, fun h => by cases h⟩
  | sinkAndForget =>
      have hsub : (tr.nodes i.succ).S ⊆ insert G.sink (tr.nodes i.castSucc).S := by
        intro w hw
        by_contra hnin
        exact hnoS i w ⟨hw, by rw [hk]; exact hnin⟩
      have hsink_scope : G.sink ∈ (tr.nodes i.castSucc).S ∪ (tr.nodes i.succ).S := by
        by_contra hnin
        exact hnoP i (by dsimp only [cleanBadScope]; rw [hk]; exact hnin)
      let A : List (Fin G.numVerts) :=
        if G.sink ∈ (tr.nodes i.succ).S \ (tr.nodes i.castSucc).S then [G.sink] else []
      have hA_len : c0.card + A.length ≤ bound + 3 := by
        have : A.length ≤ 1 := by dsimp only [A]; split_ifs <;> simp
        omega
      let resW := placeWhiteList A c0 hA_len
      let R := (tr.nodes i.castSucc).S \ (tr.nodes i.succ).S
      have hc1_card : resW.1.card ≤ bound + 3 := by
        have hpeb : resW.1.pebbles = c0.pebbles ∪ A.toFinset := by
          ext y
          simp only [BWPebConfig.pebbles, Finset.mem_union]
          rw [resW.2.1, resW.2.2.1]
          simp only [Finset.mem_union]
          tauto
        have hle := Finset.card_le_card (by intro y hy; rw [hpeb] at hy; exact hy :
          resW.1.pebbles ⊆ c0.pebbles ∪ A.toFinset)
        have hA_card : A.toFinset.card ≤ 1 := by dsimp only [A]; split_ifs <;> simp
        calc resW.1.card ≤ (c0.pebbles ∪ A.toFinset).card := hle
          _ ≤ c0.card + A.toFinset.card := Finset.card_union_le _ _
          _ ≤ bound + 3 := by omega
      let resR := removeBlackList R.toList resW.1 hc1_card
      have hres_eq : resR.1 = cleanCfgAt tr i.succ := by
        ext x
        · rw [resR.2.1, resW.2.1, finset_toList_toFinset]
          simp only [R, c0, cleanCfgAt]
          have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; simp)
          simp only [Finset.mem_sdiff] at hiff ⊢
          constructor
          · rintro ⟨hxB, hnot⟩
            have hxS : x ∈ (tr.nodes i.castSucc).S := (Finset.mem_filter.mp hxB).1
            exact hiff.mpr ⟨by tauto, hxB⟩
          · intro hxB
            have hx := hiff.mp hxB
            exact ⟨hx.2, fun h => h.2 hx.1⟩
        · rw [resR.2.2.1, resW.2.2.1]
          simp only [c0, cleanCfgAt, cleanWhiteAt]
          have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; simp)
          simp only [Finset.mem_union, Finset.mem_sdiff] at hiff ⊢
          constructor
          · rintro (⟨hxS, hxNB⟩ | hxA)
            · have hxS' : x ∈ (tr.nodes i.succ).S := by
                by_contra hnin
                rcases hwr x (Finset.mem_sdiff.mpr ⟨hxS, hnin⟩) with hB | hax
                · exact hxNB hB
                · rw [hk] at hax; cases hax
              exact ⟨hxS', fun hxB => hxNB (hiff.mp hxB).2⟩
            · dsimp only [A] at hxA
              split_ifs at hxA with hs_in
              · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                  Finset.mem_singleton] at hxA
                subst hxA
                have hs' := Finset.mem_sdiff.mp hs_in
                refine ⟨hs'.1, fun hxB => hs'.2 ?_⟩
                exact (Finset.mem_filter.mp (hiff.mp hxB).2).1
              · simp at hxA
          · rintro ⟨hxS', hxNB⟩
            rcases Finset.mem_insert.mp (hsub hxS') with rfl | hxS
            · by_cases hxS0 : G.sink ∈ (tr.nodes i.castSucc).S
              · exact Or.inl ⟨hxS0, fun hxB => hxNB (hiff.mpr ⟨hxS', hxB⟩)⟩
              · right
                dsimp only [A]
                simp [Finset.mem_sdiff.mpr ⟨hxS', hxS0⟩]
            · exact Or.inl ⟨hxS, fun hxB => hxNB (hiff.mpr ⟨hxS', hxB⟩)⟩
      refine ⟨hres_eq ▸ resW.2.2.2.trans resR.2.2.2, fun _ => ?_⟩
      have hsink_peb : G.sink ∈ resW.1.pebbles := by
        have hpeb : resW.1.pebbles = (tr.nodes i.castSucc).S ∪ A.toFinset := by
          ext y
          simp only [BWPebConfig.pebbles, resW.2.1, resW.2.2.1, Finset.mem_union, c0]
          constructor
          · rintro (hyB | hyW | hyA)
            · exact Or.inl (Finset.mem_filter.mp hyB).1
            · exact Or.inl (Finset.mem_sdiff.mp hyW).1
            · exact Or.inr hyA
          · rintro (hy0 | hyA)
            · by_cases hyB : y ∈ cleanBlackAt tr i.castSucc
              · exact Or.inl hyB
              · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy0, hyB⟩))
            · exact Or.inr (Or.inr hyA)
        rw [hpeb, Finset.mem_union]
        rcases Finset.mem_union.mp hsink_scope with h0 | h1
        · exact Or.inl h0
        · by_cases h0 : G.sink ∈ (tr.nodes i.castSucc).S
          · exact Or.inl h0
          · right
            dsimp only [A]
            simp [Finset.mem_sdiff.mpr ⟨h1, h0⟩]
      obtain ⟨hne, hhd⟩ := resR.2.2.2.toList_head
      have hmem : resW.1 ∈ (resW.2.2.2.trans resR.2.2.2).toList :=
        BWPebChain.mem_trans_right resW.2.2.2 resR.2.2.2
          ((congrArg (· ∈ resR.2.2.2.toList) hhd).mp (List.getElem_mem hne))
      rw [BWPebChain.cast_end_toList hres_eq]
      exact ⟨resW.1, hmem, hsink_peb⟩
  | axiomAndForget v =>
      have hsub : (tr.nodes i.succ).S ⊆ (tr.nodes i.castSucc).S ∪ pebVertScope G v := by
        intro w hw
        by_contra hnin
        exact hnoS i w ⟨hw, by rw [hk]; exact hnin⟩
      have hscope : pebVertScope G v ⊆ (tr.nodes i.castSucc).S ∪ (tr.nodes i.succ).S := by
        by_contra hnin
        exact hnoP i (by dsimp only [cleanBadScope]; rw [hk]; exact hnin)
      let Aset : Finset (Fin G.numVerts) := ((tr.nodes i.succ).S \ (tr.nodes i.castSucc).S).erase v
      have hA_sub : Aset ⊆ (pebVertScope G v).erase v := by
        intro x hx
        rw [Finset.mem_erase] at hx ⊢
        rw [Finset.mem_sdiff] at hx
        refine ⟨hx.1, ?_⟩
        rcases Finset.mem_union.mp (hsub hx.2.1) with h0 | h1
        · exact False.elim (hx.2.2 h0)
        · exact h1
      have hA_card : Aset.card ≤ 2 := by
        have hle := Finset.card_le_card hA_sub
        have heq := Finset.card_erase_of_mem (mem_pebVertScope_self G v)
        have hsc := pebVertScope_card_le G v
        omega
      have hA_len : c0.card + Aset.toList.length ≤ bound + 3 := by
        rw [Finset.length_toList]; omega
      let resW := placeWhiteList Aset.toList c0 hA_len
      have hW_card : resW.1.card ≤ bound + 2 := by
        have hpeb : resW.1.pebbles = c0.pebbles ∪ Aset := by
          ext y
          simp only [BWPebConfig.pebbles, Finset.mem_union]
          rw [resW.2.1, resW.2.2.1, finset_toList_toFinset]
          simp only [Finset.mem_union]
          tauto
        calc resW.1.card = resW.1.pebbles.card := rfl
          _ = (c0.pebbles ∪ Aset).card := by rw [hpeb]
          _ ≤ c0.card + Aset.card := Finset.card_union_le _ _
          _ ≤ bound + 2 := by omega
      have hp_peb : resW.1.ParentsPebbled v := by
        intro u w hp
        have hac := G.acyclic v u w hp
        have huv : u ≠ v := fun heq => by omega
        have hwv : w ≠ v := fun heq => by omega
        obtain ⟨huS, hwS⟩ := pebVertScope_parents_mem hp
        have hin : ∀ x, x ≠ v → x ∈ pebVertScope G v → x ∈ resW.1.pebbles := by
          intro x hxv hxSc
          have hpeb : resW.1.pebbles = (tr.nodes i.castSucc).S ∪ Aset := by
            ext y
            simp only [BWPebConfig.pebbles, Finset.mem_union]
            rw [resW.2.1, resW.2.2.1, finset_toList_toFinset]
            simp only [Finset.mem_union, c0]
            constructor
            · rintro (hyB | hyW | hyA)
              · exact Or.inl (Finset.mem_filter.mp hyB).1
              · exact Or.inl (Finset.mem_sdiff.mp hyW).1
              · exact Or.inr hyA
            · rintro (hy0 | hyA)
              · by_cases hyB : y ∈ cleanBlackAt tr i.castSucc
                · exact Or.inl hyB
                · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy0, hyB⟩))
              · exact Or.inr (Or.inr hyA)
          rw [hpeb, Finset.mem_union]
          rcases Finset.mem_union.mp (hscope hxSc) with h0 | h1
          · exact Or.inl h0
          · by_cases h0 : x ∈ (tr.nodes i.castSucc).S
            · exact Or.inl h0
            · exact Or.inr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_sdiff.mpr ⟨h1, h0⟩⟩)
        exact ⟨hin u huv huS, hin w hwv hwS⟩
      let mid : Σ' c₂ : BWPebConfig G,
          PProd (c₂.card ≤ bound + 3)
            (PProd (∀ x, x ≠ v → (x ∈ c₂.black ↔ x ∈ resW.1.black))
              (PProd (v ∈ (tr.nodes i.succ).S → v ∈ c₂.black)
                (PProd (v ∉ (tr.nodes i.succ).S → (v ∈ c₂.black ↔ v ∈ resW.1.black))
                  (PProd (∀ x, x ∈ c₂.white ↔ x ≠ v ∧ x ∈ resW.1.white)
                    (BWPebChain G (bound + 3) resW.1 c₂))))) := by
        by_cases hvs : v ∈ (tr.nodes i.succ).S
        · by_cases hvw : v ∈ resW.1.white
          · let c2a : BWPebConfig G := { black := resW.1.black, white := resW.1.white.erase v }
            have hc2a_card : c2a.card ≤ bound + 2 := by
              have hsub2 : c2a.pebbles ⊆ resW.1.pebbles := by
                intro y hy; simp only [c2a, BWPebConfig.pebbles, Finset.mem_union,
                  Finset.mem_erase] at hy ⊢; tauto
              exact le_trans (Finset.card_le_card hsub2) hW_card
            have hp2a : c2a.ParentsPebbled v := by
              intro u w hp
              obtain ⟨hu, hw⟩ := hp_peb u w hp
              have hac := G.acyclic v u w hp
              have huv : u ≠ v := fun heq => by omega
              have hwv : w ≠ v := fun heq => by omega
              refine ⟨?_, ?_⟩
              · simp only [c2a, BWPebConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hu ⊢
                rcases hu with h | h <;> [exact Or.inl h; exact Or.inr ⟨huv, h⟩]
              · simp only [c2a, BWPebConfig.pebbles, Finset.mem_union, Finset.mem_erase] at hw ⊢
                rcases hw with h | h <;> [exact Or.inl h; exact Or.inr ⟨hwv, h⟩]
            let c2 : BWPebConfig G := { black := insert v c2a.black, white := c2a.white }
            have hc2_card : c2.card ≤ bound + 3 := by
              have hpeb : c2.pebbles = insert v c2a.pebbles := by
                ext y; simp [c2, BWPebConfig.pebbles]
              dsimp only [BWPebConfig.card] at hc2a_card ⊢
              rw [hpeb]
              exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hc2a_card 1)
            refine ⟨c2, ⟨hc2_card, ⟨fun x hxv => by simp [c2, c2a, hxv], ⟨fun _ => by simp [c2],
              ⟨fun h => False.elim (h hvs), ⟨fun x => by simp [c2, c2a, Finset.mem_erase],
              .step (by omega) (BWPebStep.removeWhite v hp_peb)
                (.step (Nat.le_trans hc2a_card (Nat.le_succ _))
                  (BWPebStep.placeBlack v hp2a) (.refl c2 hc2_card))⟩⟩⟩⟩⟩⟩
          · by_cases hvb : v ∈ resW.1.black
            · refine ⟨resW.1, ⟨by omega, ⟨fun _ _ => Iff.rfl, ⟨fun _ => hvb,
                ⟨fun _ => Iff.rfl,
                ⟨fun x => ⟨fun hx => ⟨fun heq => hvw (heq ▸ hx), hx⟩, fun hx => hx.2⟩,
                .refl resW.1 (by omega)⟩⟩⟩⟩⟩⟩
            · let c2 : BWPebConfig G := { black := insert v resW.1.black, white := resW.1.white }
              have hc2_card : c2.card ≤ bound + 3 := by
                have hpeb : c2.pebbles = insert v resW.1.pebbles := by
                  ext y; simp [c2, BWPebConfig.pebbles]
                dsimp only [BWPebConfig.card] at hW_card ⊢
                rw [hpeb]
                exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hW_card 1)
              refine ⟨c2, ⟨hc2_card, ⟨fun x hxv => by simp [c2, hxv], ⟨fun _ => by simp [c2],
                ⟨fun h => False.elim (h hvs),
                ⟨fun x => ⟨fun hx => ⟨fun heq => hvw (heq ▸ hx), hx⟩, fun hx => hx.2⟩,
                .step (by omega) (BWPebStep.placeBlack v hp_peb) (.refl c2 hc2_card)⟩⟩⟩⟩⟩⟩
        · by_cases hvw : v ∈ resW.1.white
          · let c2 : BWPebConfig G := { black := resW.1.black, white := resW.1.white.erase v }
            have hc2_card : c2.card ≤ bound + 3 := by
              have hsub2 : c2.pebbles ⊆ resW.1.pebbles := by
                intro y hy; simp only [c2, BWPebConfig.pebbles, Finset.mem_union,
                  Finset.mem_erase] at hy ⊢; tauto
              dsimp only [BWPebConfig.card] at hW_card ⊢
              exact le_trans (Finset.card_le_card hsub2) (Nat.le_trans hW_card (Nat.le_succ _))
            refine ⟨c2, ⟨hc2_card, ⟨fun _ _ => Iff.rfl, ⟨fun h => False.elim (hvs h),
              ⟨fun _ => Iff.rfl,
              ⟨fun x => by simp [c2, Finset.mem_erase],
              .step (by omega) (BWPebStep.removeWhite v hp_peb) (.refl c2 hc2_card)⟩⟩⟩⟩⟩⟩
          · refine ⟨resW.1, ⟨by omega, ⟨fun _ _ => Iff.rfl, ⟨fun h => False.elim (hvs h),
              ⟨fun _ => Iff.rfl,
              ⟨fun x => ⟨fun hx => ⟨fun heq => hvw (heq ▸ hx), hx⟩, fun hx => hx.2⟩,
              .refl resW.1 (by omega)⟩⟩⟩⟩⟩⟩
      let R := (tr.nodes i.castSucc).S \ (tr.nodes i.succ).S
      let resR := removeBlackList R.toList mid.1 mid.2.1
      have hres_eq : resR.1 = cleanCfgAt tr i.succ := by
        ext x
        · rw [resR.2.1, finset_toList_toFinset R]
          simp only [Finset.mem_sdiff, R, cleanCfgAt]
          by_cases hxv : x = v
          · subst hxv
            have hiff := cleanBlackAt_succ_ax tr i hk
            rw [hiff]
            constructor
            · rintro ⟨hxB, hnot⟩
              by_contra hnin
              have hx_res : x ∈ resW.1.black := (mid.2.2.2.2.1 hnin).mp hxB
              rw [resW.2.1] at hx_res
              have hxS0 : x ∈ (tr.nodes i.castSucc).S := (Finset.mem_filter.mp hx_res).1
              exact hnot ⟨hxS0, hnin⟩
            · intro hxS'
              exact ⟨mid.2.2.2.1 hxS', fun h => h.2 hxS'⟩
          · have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; intro h; cases h; exact hxv rfl)
            rw [mid.2.2.1 x hxv, resW.2.1, hiff]
            simp only [c0, cleanCfgAt]
            constructor
            · rintro ⟨hxB, hnot⟩
              have hxS : x ∈ (tr.nodes i.castSucc).S := (Finset.mem_filter.mp hxB).1
              exact ⟨by tauto, hxB⟩
            · rintro ⟨hxS', hxB⟩
              exact ⟨hxB, fun h => h.2 hxS'⟩
        · rw [resR.2.2.1, mid.2.2.2.2.2.1, resW.2.2.1, finset_toList_toFinset Aset]
          simp only [Aset, c0, cleanCfgAt, cleanWhiteAt, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_erase]
          by_cases hxv : x = v
          · subst hxv
            have hiff := cleanBlackAt_succ_ax tr i hk
            constructor
            · rintro ⟨hfalse, _⟩; exact False.elim (hfalse rfl)
            · intro hxW
              exact False.elim (hxW.2 (hiff.mpr hxW.1))
          · have hiff := cleanBlackAt_succ_ne tr i (v := x) (by rw [hk]; intro h; cases h; exact hxv rfl)
            simp only [hxv, ne_eq, not_false_eq_true, true_and]
            constructor
            · rintro (⟨hxS, hxNB⟩ | ⟨hxS', hxNS⟩)
              · have hxS' : x ∈ (tr.nodes i.succ).S := by
                  by_contra hnin
                  rcases hwr x (Finset.mem_sdiff.mpr ⟨hxS, hnin⟩) with hB | hax
                  · exact hxNB hB
                  · rw [hk] at hax; cases hax; exact hxv rfl
                exact ⟨hxS', fun hxB => hxNB (hiff.mp hxB).2⟩
              · refine ⟨hxS', fun hxB => hxNS ?_⟩
                exact (Finset.mem_filter.mp (hiff.mp hxB).2).1
            · rintro ⟨hxS', hxNB'⟩
              by_cases hxS0 : x ∈ (tr.nodes i.castSucc).S
              · exact Or.inl ⟨hxS0, fun hxB => hxNB' (hiff.mpr ⟨hxS', hxB⟩)⟩
              · exact Or.inr ⟨hxS', hxS0⟩
      exact ⟨hres_eq ▸ (resW.2.2.2.trans mid.2.2.2.2.2.2).trans resR.2.2.2,
        fun h => by cases h⟩

private theorem foldl_max_card_le_bound {G : PebDAG} (bound : Nat) :
    ∀ (cs : List (BWPebConfig G)) (acc : Nat),
      acc ≤ bound → (∀ c ∈ cs, c.card ≤ bound) →
      cs.foldl (fun a c => max a c.card) acc ≤ bound
  | [], acc, hacc, _ => hacc
  | c :: cs, acc, hacc, hall => by
      simp only [List.foldl_cons]
      apply foldl_max_card_le_bound bound cs (max acc c.card)
      · exact max_le hacc (hall c List.mem_cons_self)
      · exact fun x hx => hall x (List.mem_cons_of_mem _ hx)

private noncomputable def cleanTrace_to_bwPebChain {G : PebDAG} {bound : Nat}
    (tr : CleanTrace G bound)
    (hnoS : ∀ i w, ¬ cleanBadSupport tr i w)
    (hnoP : ∀ i, ¬ cleanBadScope tr i)
    (hnoW : ∀ v i₁ i₂, ¬ cleanBadWhiteInterval tr v i₁ i₂) :
    ∀ k (hk : k ≤ tr.len),
      { ch : BWPebChain G (bound + 3) (cleanCfgAt tr ⟨0, Nat.zero_lt_succ tr.len⟩)
          (cleanCfgAt tr ⟨k, Nat.lt_succ_of_le hk⟩) //
        ∀ i : Fin tr.len, i.val < k → tr.kinds i = .sinkAndForget →
          ∃ c ∈ ch.toList, G.sink ∈ c.pebbles }
  | 0, hk =>
      ⟨.refl _ (by
        have h0 : (cleanCfgAt tr ⟨0, Nat.zero_lt_succ tr.len⟩).card = 0 := by
          rw [cleanCfgAt_zero]; simp [BWPebConfig.card, BWPebConfig.pebbles]
        omega), fun i hi => by cases hi⟩
  | k + 1, hk => by
      have prev := cleanTrace_to_bwPebChain tr hnoS hnoP hnoW k (Nat.le_of_succ_le hk)
      let ik : Fin tr.len := ⟨k, hk⟩
      have step := cleanStepChain tr hnoS hnoP hnoW ik
      have hcast : ik.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsucc : ik.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      let step' : BWPebChain G (bound + 3)
          (cleanCfgAt tr ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
          (cleanCfgAt tr ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
        hcast ▸ hsucc ▸ step.1
      refine ⟨prev.1.trans step', fun i hi hsink => ?_⟩
      by_cases hik : i.val < k
      · obtain ⟨c, hc, hcs⟩ := prev.2 i hik hsink
        exact ⟨c, BWPebChain.mem_trans_left prev.1 step' hc, hcs⟩
      · have hieq : i = ik := Fin.ext (show i.val = k by omega)
        subst hieq
        obtain ⟨c, hc, hcs⟩ := step.2 hsink
        have hc' : c ∈ step'.toList := by
          cases hcast; cases hsucc; exact hc
        exact ⟨c, BWPebChain.mem_trans_right prev.1 step' hc', hcs⟩

/-- **Reduction from `XORRefutation G` to `BWPebTrace G`:**
every semantic 2-step `XORRefutation G` extracts a valid black–white pebbling trace
`tr : BWPebTrace G` with peak pebble count `tr.peak ≤ ref.maxSpace + 3`. -/
theorem xorRefutation_to_bwPebTrace (G : PebDAG) (ref : XORRefutation G) :
    ∃ tr : BWPebTrace G, tr.peak ≤ ref.maxSpace + 3 := by
  classical
  obtain ⟨ctr, hnoS, hnoP, hnoW⟩ := normalizeCleanTrace (initCleanTrace ref)
  obtain ⟨i₀, hi₀⟩ := cleanTrace_has_sink ctr
  obtain ⟨ch, hch⟩ := cleanTrace_to_bwPebChain ctr hnoS hnoP hnoW ctr.len (le_refl _)
  obtain ⟨hne, hhead⟩ := ch.toList_head
  obtain ⟨_, hlast⟩ := ch.toList_last
  obtain ⟨cSink, hcSink, hsinkPeb⟩ := hch i₀ i₀.isLt hi₀
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hcSink
  refine ⟨
    { cfgs := ch.toList
      hnonempty := hne
      hstart := hhead.trans (cleanCfgAt_zero ctr)
      hend := hlast.trans (cleanCfgAt_end ctr)
      hsteps := ch.toList_steps
      hsink := ⟨idx, hidx_lt, hsinkPeb⟩ }, ?_⟩
  exact foldl_max_card_le_bound (ref.maxSpace + 3) ch.toList 0 (Nat.zero_le _) ch.toList_card_le

end Section3

section Section4

/-- **Blackboard `PCR` to Black–White Pebbling Projection over Every Field:**
every `PCRSpaceProof F (pebXorCNF G)` yields a valid black–white pebbling trace of `G` with peak
pebble count at most `4 * pcrMonomialSpace π + 6`. -/
theorem pcrSpace_to_bwPebTrace {F : Type} [Field F] {G : PebDAG}
    (π : PCRSpaceProof F (pebXorCNF G)) :
    ∃ tr : BWPebTrace G, tr.peak ≤ 4 * pcrMonomialSpace π + 6 := by
  obtain ⟨ref, _, hsp⟩ := pcrSpace_to_xorRefutation π
  obtain ⟨tr, hpk⟩ := xorRefutation_to_bwPebTrace G ref
  exact ⟨tr, le_trans hpk (by omega)⟩

/-- **Blackboard Nullstellensatz to Black–White Pebbling Projection over Every Field:**
every `NSSpaceProof F (pebXorCNF G)` yields a valid black–white pebbling trace of `G` with peak
pebble count at most `4 * nsMonomialSpace π + 30`. -/
theorem nsSpace_to_bwPebTrace {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) :
    ∃ tr : BWPebTrace G, tr.peak ≤ 4 * nsMonomialSpace π + 30 := by
  obtain ⟨ref, hsp⟩ := nsSpace_to_xorRefutation π
  obtain ⟨tr, hpk⟩ := xorRefutation_to_bwPebTrace G ref
  exact ⟨tr, le_trans hpk (by omega)⟩

/-- **All-Field Blackboard `PCR` Monomial-Space Lower Bound on `pebXorCNF (treePebDAG h)`:**
for every field `[Field F]` and height `h ≥ 2`, every blackboard `PCRSpaceProof` of
`pebXorCNF (treePebDAG h hh)` uses monomial space at least `(h / 2 - 4) / 4`, i.e.,
`h / 2 ≤ 4 * pcrMonomialSpace π + 4`. -/
theorem pcr_monomialSpace_lb_treePebDAG {F : Type} [Field F] (h : Nat) (hh : 1 ≤ h)
    (hh2 : 2 ≤ h) (π : PCRSpaceProof F (pebXorCNF (treePebDAG h hh))) :
    h / 2 ≤ 4 * pcrMonomialSpace π + 4 := by
  obtain ⟨tr, hpk⟩ := pcrSpace_to_bwPebTrace π
  have hcost : bwPebCost (treePebDAG h hh) ≤ tr.peak := by
    dsimp only [bwPebCost]
    exact Nat.sInf_le ⟨tr, le_rfl⟩
  have hlb := bwPeb_tree_lower_bound h hh hh2
  omega

/-- **All-Field Blackboard Nullstellensatz Monomial-Space Lower Bound on `pebXorCNF (treePebDAG h)`:**
for every field `[Field F]` and height `h ≥ 2`, every blackboard `NSSpaceProof` of
`pebXorCNF (treePebDAG h hh)` uses monomial space satisfying `h / 2 ≤ 4 * nsMonomialSpace π + 28`. -/
theorem ns_monomialSpace_lb_treePebDAG {F : Type} [Field F] (h : Nat) (hh : 1 ≤ h)
    (hh2 : 2 ≤ h) (π : NSSpaceProof F (pebXorCNF (treePebDAG h hh))) :
    h / 2 ≤ 4 * nsMonomialSpace π + 28 := by
  obtain ⟨tr, hpk⟩ := nsSpace_to_bwPebTrace π
  have hcost : bwPebCost (treePebDAG h hh) ≤ tr.peak := by
    dsimp only [bwPebCost]
    exact Nat.sInf_le ⟨tr, le_rfl⟩
  have hlb := bwPeb_tree_lower_bound h hh hh2
  omega

/-- **All-Field Monomial-Space vs. Degree Separation on `pebXorCNF (treePebDAG h)`:**
over every `[Field F]` and for every height `h ≥ 2`, `pebXorCNF (treePebDAG h hh)` admits a
constant-degree (`≤ 6`), linear-size `PCRSpaceProof F`, while every `PCRSpaceProof F` requires
monomial space `h / 2 ≤ 4 * pcrMonomialSpace π + 4` and every `NSSpaceProof F` requires
monomial space `h / 2 ≤ 4 * nsMonomialSpace π + 28`. -/
theorem pcr_monomialSpace_separates_from_degree_all_fields (F : Type) [Field F]
    (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    (∃ π : PCRSpaceProof F (pebXorCNF (treePebDAG h hh)),
      π.steps.length ≤ 1000 * (treePebDAG h hh).numVerts + 200 ∧
      pcrSpaceMaxDegree π ≤ 6) ∧
    (∀ π : PCRSpaceProof F (pebXorCNF (treePebDAG h hh)),
      h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
    (∀ π : NSSpaceProof F (pebXorCNF (treePebDAG h hh)),
      h / 2 ≤ 4 * nsMonomialSpace π + 28) := by
  refine ⟨pcr_pebXorCNF_linear_size_const_degree F (treePebDAG h hh),
    fun π => pcr_monomialSpace_lb_treePebDAG h hh hh2 π,
    fun π => ns_monomialSpace_lb_treePebDAG h hh hh2 π⟩

end Section4

end PNP.NullstellensatzSpaceDegreeTradeoff
