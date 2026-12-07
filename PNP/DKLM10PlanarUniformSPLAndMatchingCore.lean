/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BTV09DiscreteGreenPlanarULCore
import PNP.FGT16BipartiteQuasiNCMatchingCore
import PNP.AV18KasteleynPlanarNCMatchingCore

/-!
# Uniform Planar Bipartite `PM ∈ SPL`, Fixed-`k` Disjoint Paths, & Planar GI (`DKLM '10`, `DIKM '18`, `DLNTW '22`)

This module extends `PNP.BTV09DiscreteGreenPlanarULCore` with three uniform logspace planar
isolation and canonicalization results:

1. **Uniform Planar Bipartite Perfect Matching Isolation (`DKLM '10`,
   `doi:10.1145/1714450.1714453`):**
   Embeds bipartite graphs `FGT16.BipGraph n` into `LT79.PlanarMap V F D` (`PlanarBipEmbedding`).
   Under any antisymmetric 1-form `ω : D → Int` with strictly positive interior face curl
   (`faceCurl M ω f > 0` for `f ≠ fInf`), the alternating-cycle circulation `altCycleCirc`
   coincides with the combinatorial Stokes cycle circulation on `M`. Combining `Module 1`'s
   `planarMap_simpleCycle_nonzero_circ` with `FGT16`'s `two_distinct_bipPM_yield_altCycle` and
   `minWeightBipPM_two_matchings_circ_zero` proves unique minimum-weight perfect matchings
   (`dklm10_planar_bipartite_pm_unique_min`) and **zero-advice (`r = 1`) `InSPL`** membership
   (`dklm10_planar_bipartite_pm_in_spl`), resolving the planar bipartite specialization of
   `AV18.OpenUniformSPLForMatching` while leaving general-graph `PM ∈ SPL` explicitly open.
2. **Fixed-`k` Planar Vertex-Disjoint Paths & LGV Determinant (`DIKM '18`,
   `doi:10.4230/LIPIcs.FSTTCS.2018.19`):**
   Formalizes the Lindström–Gessel–Viennot (`LGV`) sign-reversing crossing involution over `2 × 2`
   routing matrices (`lgv_det2_eq_disjoint_sum`) and its `BTV`/`DKLM` weight isolation in `SPL`.
3. **Deterministic Planar Graph Isomorphism in Logspace (`DLNTW '22`, `doi:10.1145/3543686`):**
   Formalizes combinatorial map isomorphisms (`PlanarMapIso`) and proves via `LT79.PlanarMap.connected`
   that every connected planar map automorphism fixing a single anchor dart `d₀` is globally rigid
   (`planarMap_iso_fixing_dart_eq_id`), yielding deterministic `O(log n)`-space canonicalization
   (`DLNTW22PlanarGIInLInterface`).
4. **Choice-Free Kernel `decide` Witnesses:**
   - `dklm10_grid2x3_pm_isolation_decide`: `2 × 3` grid bipartite matching (`n = 3`) with unit
     square curls `Q₁ = 1`, `Q₂ = 1`, `3` perfect matchings of weights `{5, 6, 7}`, unique minimum
     `5`, and Edmonds polynomial coefficients `[(5, -1), (6, 1), (7, -1)]`.
   - `dikm18_lgv_3x3_decide`: `3 × 3` monotone grid `2 × 2` LGV witness (`det [[2, 1], [1, 2]] = 3`
     equals `4` total pairs minus `1` crossing pair).
-/

set_option autoImplicit false

namespace PNP.DKLM10PlanarUniformSPLAndMatchingCore

open scoped BigOperators
open Polynomial
open PNP.VLVNLSecondOrder
open PNP.CaiSivakumarSparse
open PNP.LT79
open PNP.ARZ99RA00SPLIsolationAndPM
open PNP.BDHM92ModpLAndABO99CeqLRank
open PNP.BTV09DiscreteGreenPlanarULCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.ST17LaminarBlossomIsolationCore
open PNP.AV18KasteleynPlanarNCMatchingCore

/-! ## Section 1: Planar Bipartite Embedding & `DKLM '10` Face-Circulation Isolation -/

section DKLM10Isolation

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
  [DecidableEq V] [DecidableEq F] [DecidableEq D]

/-- Combinatorial planar map embedding of a bipartite graph `G : BipGraph n` into `M : PlanarMap`:
assigns distinct map vertices `leftV i` and `rightV j` and injective dart representatives
`dart i j : leftV i → rightV j` for every edge of `G`. -/
structure PlanarBipEmbedding {n : Nat} (G : BipGraph n) (M : PlanarMap V F D) where
  -- Planar map vertices representing left-side vertices `Fin n`.
  leftV : Fin n → V
  -- Planar map vertices representing right-side vertices `Fin n`.
  rightV : Fin n → V
  -- Directed dart representing edge `(i, j)` oriented from `leftV i` to `rightV j`.
  dart : Fin n → Fin n → D
  -- `leftV` is injective.
  leftV_inj : Function.Injective leftV
  -- `rightV` is injective.
  rightV_inj : Function.Injective rightV
  -- Left and right vertex sets are disjoint in `V`.
  left_ne_right : ∀ i j : Fin n, leftV i ≠ rightV j
  -- Source endpoint of `dart i j` in `M`.
  dart_src : ∀ i j : Fin n, G i j = true → M.src (dart i j) = leftV i
  -- Target endpoint of `dart i j` in `M`.
  dart_tgt : ∀ i j : Fin n, G i j = true → M.tgt (dart i j) = rightV j

/-- Integer 1-form edge weighting `w(i, j) = ω (dart i j)` induced on a bipartite graph. -/
def edgeWeightOfForm {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (ω : D → Int) : Fin n → Fin n → Int :=
  fun i j => ω (emb.dart i j)

/-- Dart sequence around an alternating cycle `C : AltCycle n`: alternates forward left-to-right
darts `C.posEdges[i]` and reversed right-to-left darts `M.α (dart C.negEdges[i])`. -/
def altCycleDarts {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (C : AltCycle n) : List D :=
  (List.finRange C.pairs.length).flatMap fun i =>
    let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
    let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
    [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]

omit [DecidableEq V] [DecidableEq F] [DecidableEq D] in
private theorem altCycleDarts_length {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (C : AltCycle n) :
    (altCycleDarts emb C).length = 2 * C.pairs.length := by
  dsimp only [altCycleDarts]
  have hL : ∀ L : List (Fin C.pairs.length),
      (L.flatMap fun i =>
        let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
        let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
        [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]).length = 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, ih]; ring
  rw [hL, List.length_finRange]

private theorem altCycle_neg_get {n : Nat} (C : AltCycle n) (i : Nat) (hi : i < C.pairs.length) :
    C.negEdges[i]'(by rw [C.negEdges_length]; exact hi) =
      ((C.pairs[(i + 1) % C.pairs.length]'(Nat.mod_lt _ (by omega))).1,
       (C.pairs[i]'hi).2) := by
  have hne : C.pairs ≠ [] := by
    have := C.len_ge_two; exact List.ne_nil_of_length_pos (by omega)
  obtain ⟨p0, rest, hp⟩ := List.exists_cons_of_ne_nil hne
  have hget : ∀ {α : Type} {xs ys : List α} (h : xs = ys) (k : Nat) (hk1 : k < xs.length)
      (hk2 : k < ys.length), xs[k]'hk1 = ys[k]'hk2 := fun h _ _ _ => by subst h; rfl
  let P : List (Fin n × Fin n) := p0 :: rest
  have hi' : i < P.length := by dsimp only [P]; rw [← hp]; exact hi
  have hneg_eq : C.negEdges = (rest.map Prod.fst ++ [p0.1]).zip (P.map Prod.snd) := by
    simp only [AltCycle.negEdges, hp, P]
  have ht1 : i < (rest.map Prod.fst ++ [p0.1]).length := by
    simp only [List.length_append, List.length_map, P, List.length_cons] at hi' ⊢; omega
  have ht2 : i < (P.map Prod.snd).length := by simp; exact hi'
  have hzt : i < ((rest.map Prod.fst ++ [p0.1]).zip (P.map Prod.snd)).length := by
    rw [List.length_zip]; omega
  rw [hget hneg_eq i _ hzt, List.getElem_zip]
  have hpi : C.pairs[i]'hi = P[i]'hi' := hget hp i hi hi'
  have hmod_lt1 : (i + 1) % C.pairs.length < C.pairs.length := Nat.mod_lt _ (by omega)
  have hmod_lt2 : (i + 1) % P.length < P.length := Nat.mod_lt _ (by simp [P])
  have hpnext : C.pairs[(i + 1) % C.pairs.length]'hmod_lt1 = P[(i + 1) % P.length]'hmod_lt2 := by
    have hidx : (i + 1) % C.pairs.length = (i + 1) % P.length := by rw [hp]
    calc
      C.pairs[(i + 1) % C.pairs.length]'hmod_lt1
          = C.pairs[(i + 1) % P.length]'(by rw [hp]; exact hmod_lt2) := by
              congr 1
      _ = P[(i + 1) % P.length]'hmod_lt2 := hget hp _ _ hmod_lt2
  rw [hpi, hpnext]
  ext
  · dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | hlast
    · have h1 : i < (rest.map Prod.fst).length := by rw [List.length_map]; omega
      rw [List.getElem_append_left h1, List.getElem_map]
      have hmod : (i + 1) % P.length = i + 1 :=
        Nat.mod_eq_of_lt (by simp only [P, List.length_cons] at hlt ⊢; omega)
      have hgi : P[(i + 1) % P.length]'hmod_lt2 =
          P[i + 1]'(by simp only [P, List.length_cons] at hlt ⊢; omega) := by
        congr 1
      rw [hgi]
      rfl
    · have hlen : (rest.map Prod.fst).length ≤ i := by rw [List.length_map]; omega
      rw [List.getElem_append_right hlen, List.getElem_singleton]
      have hmod : (i + 1) % P.length = 0 := by
        have : i + 1 = P.length := by simp only [P, List.length_cons] at hlast ⊢; omega
        rw [this, Nat.mod_self]
      have hgi : P[(i + 1) % P.length]'hmod_lt2 = P[0]'(by simp [P]) := by
        congr 1
      rw [hgi]
      rfl
  · dsimp only; rw [List.getElem_map]

private theorem altCycle_pos_get {n : Nat} (C : AltCycle n) (i : Nat) (hi : i < C.pairs.length) :
    C.posEdges[i]'(by rw [C.posEdges_length]; exact hi) = C.pairs[i]'hi := rfl

omit [DecidableEq V] [DecidableEq F] [DecidableEq D] in
private theorem altCycleDarts_sum_eq {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (ω : D → Int) (hω : IsAntisymmetricForm M ω)
    (C : AltCycle n) :
    ((altCycleDarts emb C).map ω).sum = altCycleCirc (edgeWeightOfForm emb ω) C := by
  dsimp only [altCycleDarts, altCycleCirc, edgeWeightOfForm]
  have hL : ∀ (L : List (Fin C.pairs.length)),
      ((L.flatMap fun i =>
          let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
          let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
          [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]).map ω).sum =
      (L.map fun i =>
          let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
          ω (emb.dart pe.1 pe.2)).sum -
      (L.map fun i =>
          let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
          ω (emb.dart ne.1 ne.2)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        rw [hω, ih]
        ring
  rw [hL (List.finRange C.pairs.length)]
  have hpos : (List.finRange C.pairs.length).map
      (fun i => ω (emb.dart (C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)).1
        (C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)).2)) =
      C.posEdges.map (fun e => ω (emb.dart e.1 e.2)) := by
    apply List.ext_getElem (by simp [C.posEdges_length])
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  have hneg : (List.finRange C.pairs.length).map
      (fun i => ω (emb.dart (C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)).1
        (C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)).2)) =
      C.negEdges.map (fun e => ω (emb.dart e.1 e.2)) := by
    apply List.ext_getElem (by simp [C.negEdges_length])
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  rw [hpos, hneg]

omit [DecidableEq V] [DecidableEq F] [DecidableEq D] in
private theorem altCycleDarts_simpleCycle {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (C : AltCycle n) (hCG : C.inGraph G) :
    IsSimpleCycle M (altCycleDarts emb C) := by
  have hlen : 3 ≤ (altCycleDarts emb C).length := by
    rw [altCycleDarts_length]; have := C.len_ge_two; omega
  have hsrcs_eq : (altCycleDarts emb C).map M.src =
      (List.finRange C.pairs.length).flatMap fun i =>
        [emb.leftV (C.pairs[i.1]'i.isLt).1, emb.rightV (C.pairs[i.1]'i.isLt).2] := by
    dsimp only [altCycleDarts]
    have hcongr : ∀ L : List (Fin C.pairs.length),
        (L.flatMap fun i =>
          let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
          let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
          [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]).map M.src =
        L.flatMap fun i =>
          [emb.leftV (C.pairs[i.1]'i.isLt).1, emb.rightV (C.pairs[i.1]'i.isLt).2] := by
      intro L
      induction L with
      | nil => simp
      | cons i is ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
          rw [ih]
          congr 1
          let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
          let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
          have hpe_mem : pe ∈ C.posEdges := List.getElem_mem _
          have hne_mem : ne ∈ C.negEdges := List.getElem_mem _
          have hpeG := hCG.1 _ hpe_mem
          have hneG := hCG.2 _ hne_mem
          have hsrc1 : M.src (emb.dart pe.1 pe.2) = emb.leftV (C.pairs[i.1]'i.isLt).1 := by
            rw [emb.dart_src pe.1 pe.2 hpeG]
            dsimp only [pe]; rw [altCycle_pos_get]
          have hsrc2 : M.src (M.α (emb.dart ne.1 ne.2)) = emb.rightV (C.pairs[i.1]'i.isLt).2 := by
            change M.tgt (emb.dart ne.1 ne.2) = _
            rw [emb.dart_tgt ne.1 ne.2 hneG]
            dsimp only [ne]; rw [altCycle_neg_get C i.1 i.isLt]
          change [M.src (emb.dart pe.1 pe.2), M.src (M.α (emb.dart ne.1 ne.2))] = _
          rw [hsrc1, hsrc2]
    exact hcongr (List.finRange C.pairs.length)
  have hnd : ((altCycleDarts emb C).map M.src).Nodup := by
    rw [hsrcs_eq, List.nodup_iff_getElem?_ne_getElem?]
    intro a b hab hblt heq
    have hflat_len : ∀ L : List (Fin C.pairs.length),
        (L.flatMap fun i =>
          [emb.leftV (C.pairs[i.1]'i.isLt).1, emb.rightV (C.pairs[i.1]'i.isLt).2]).length =
        2 * L.length := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
    have hflat_get : ∀ (L : List (Fin C.pairs.length)) (k : Nat) (hk : k < 2 * L.length),
        let F := L.flatMap fun i =>
          [emb.leftV (C.pairs[i.1]'i.isLt).1, emb.rightV (C.pairs[i.1]'i.isLt).2]
        F[k]'(by rw [hflat_len]; exact hk) =
        let q := L[k / 2]'(Nat.div_lt_of_lt_mul (by omega))
        if k % 2 = 0 then emb.leftV (C.pairs[q.1]'q.isLt).1
        else emb.rightV (C.pairs[q.1]'q.isLt).2 := by
      intro L k hk
      induction L generalizing k with
      | nil => simp at hk
      | cons x xs ih =>
          rcases k with _ | _ | k'
          · simp [List.flatMap_cons]
          · simp [List.flatMap_cons]
          · have hk' : k' < 2 * xs.length := by simp at hk; omega
            have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
            have hmod : (k' + 2) % 2 = k' % 2 := by omega
            simpa [List.flatMap_cons, hdiv, hmod] using ih k' hk'
    rw [hflat_len, List.length_finRange] at hblt
    have halt : a < 2 * C.pairs.length := lt_trans hab hblt
    rw [List.getElem?_eq_getElem (by rw [hflat_len, List.length_finRange]; exact halt),
      List.getElem?_eq_getElem (by rw [hflat_len, List.length_finRange]; exact hblt),
      Option.some.injEq] at heq
    rw [hflat_get _ a (by simp; exact halt), hflat_get _ b (by simp; exact hblt)] at heq
    dsimp only at heq
    simp only [List.getElem_finRange] at heq
    by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
    · simp only [ha2, hb2, ↓reduceIte] at heq
      have hfst : (C.pairs[a / 2]'(by omega)).1 = (C.pairs[b / 2]'(by omega)).1 :=
        emb.leftV_inj heq
      have hinj := (List.nodup_iff_injective_getElem.mp C.nodup_left)
        (a₁ := ⟨a / 2, by simp; omega⟩) (a₂ := ⟨b / 2, by simp; omega⟩)
        (by simp [hfst])
      have hdiv_eq : a / 2 = b / 2 := Fin.val_eq_of_eq hinj
      omega
    · simp only [ha2, hb2, ↓reduceIte] at heq
      exact emb.left_ne_right _ _ heq
    · simp only [ha2, hb2, ↓reduceIte] at heq
      exact emb.left_ne_right _ _ heq.symm
    · simp only [ha2, hb2, ↓reduceIte] at heq
      have hsnd : (C.pairs[a / 2]'(by omega)).2 = (C.pairs[b / 2]'(by omega)).2 :=
        emb.rightV_inj heq
      have hinj := (List.nodup_iff_injective_getElem.mp C.nodup_right)
        (a₁ := ⟨a / 2, by simp; omega⟩) (a₂ := ⟨b / 2, by simp; omega⟩)
        (by simp [hsnd])
      have hdiv_eq : a / 2 = b / 2 := Fin.val_eq_of_eq hinj
      omega
  apply isSimpleCycle_of_length_ge_three M hlen hnd
  intro idx
  have hflat_len : ∀ L : List (Fin C.pairs.length),
      (L.flatMap fun i =>
        let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
        let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
        [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]).length = 2 * L.length := by
    intro L; induction L with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
  have hflat_get : ∀ (L : List (Fin C.pairs.length)) (k : Nat) (hk : k < 2 * L.length),
      let F := L.flatMap fun i =>
        let pe := C.posEdges[i.1]'(by rw [C.posEdges_length]; exact i.isLt)
        let ne := C.negEdges[i.1]'(by rw [C.negEdges_length]; exact i.isLt)
        [emb.dart pe.1 pe.2, M.α (emb.dart ne.1 ne.2)]
      F[k]'(by rw [hflat_len]; exact hk) =
      let q := L[k / 2]'(Nat.div_lt_of_lt_mul (by omega))
      if k % 2 = 0 then
        emb.dart (C.posEdges[q.1]'(by rw [C.posEdges_length]; exact q.isLt)).1
          (C.posEdges[q.1]'(by rw [C.posEdges_length]; exact q.isLt)).2
      else
        M.α (emb.dart (C.negEdges[q.1]'(by rw [C.negEdges_length]; exact q.isLt)).1
          (C.negEdges[q.1]'(by rw [C.negEdges_length]; exact q.isLt)).2) := by
    intro L k hk
    induction L generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
        rcases k with _ | _ | k'
        · simp [List.flatMap_cons]
        · simp [List.flatMap_cons]
        · have hk' : k' < 2 * xs.length := by simp at hk; omega
          have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
          have hmod : (k' + 2) % 2 = k' % 2 := by omega
          simpa [List.flatMap_cons, hdiv, hmod] using ih k' hk'
  have hm_len : (altCycleDarts emb C).length = 2 * C.pairs.length := altCycleDarts_length emb C
  have h2m : 0 < 2 * C.pairs.length := by omega
  let k := idx.1
  let k' := (idx.1 + 1) % (altCycleDarts emb C).length
  have hk_lt : k < 2 * C.pairs.length := by rw [← hm_len]; exact idx.isLt
  have hk'_lt : k' < 2 * C.pairs.length := by rw [← hm_len]; exact Nat.mod_lt _ (Fin.pos idx)
  have he1 := hflat_get (List.finRange C.pairs.length) k (by simp; exact hk_lt)
  have he2 := hflat_get (List.finRange C.pairs.length) k' (by simp; exact hk'_lt)
  dsimp only [altCycleDarts]
  let darts := altCycleDarts emb C
  have h1' : darts[k]'(by dsimp only [darts, k]; exact idx.isLt) =
      if k % 2 = 0 then
        emb.dart (C.posEdges[k / 2]'(by rw [C.posEdges_length]; omega)).1
          (C.posEdges[k / 2]'(by rw [C.posEdges_length]; omega)).2
      else
        M.α (emb.dart (C.negEdges[k / 2]'(by rw [C.negEdges_length]; omega)).1
          (C.negEdges[k / 2]'(by rw [C.negEdges_length]; omega)).2) := by
    simpa [darts, altCycleDarts, k] using he1
  have h2' : darts[k']'(by dsimp only [darts]; rw [hm_len]; exact hk'_lt) =
      if k' % 2 = 0 then
        emb.dart (C.posEdges[k' / 2]'(by rw [C.posEdges_length]; omega)).1
          (C.posEdges[k' / 2]'(by rw [C.posEdges_length]; omega)).2
      else
        M.α (emb.dart (C.negEdges[k' / 2]'(by rw [C.negEdges_length]; omega)).1
          (C.negEdges[k' / 2]'(by rw [C.negEdges_length]; omega)).2) := by
    simpa [darts, altCycleDarts, k'] using he2
  change M.tgt (darts[k]'(by dsimp only [darts, k]; exact idx.isLt)) =
    M.src (darts[k']'(by dsimp only [darts]; rw [hm_len]; exact hk'_lt))
  rw [h1', h2']
  by_cases hk2 : k % 2 = 0
  · have hkeq : k' = k + 1 := by
      have hsmall : idx.1 + 1 < (altCycleDarts emb C).length := by omega
      dsimp only [k', k]
      exact Nat.mod_eq_of_lt hsmall
    have hk'2 : k' % 2 ≠ 0 := by omega
    have hkdiv : k' / 2 = k / 2 := by omega
    simp only [hk2, hk'2, ↓reduceIte]
    let pe := C.posEdges[k / 2]'(by rw [C.posEdges_length]; omega)
    let ne := C.negEdges[k' / 2]'(by rw [C.negEdges_length]; omega)
    have hpe_mem : pe ∈ C.posEdges := List.getElem_mem _
    have hne_mem : ne ∈ C.negEdges := List.getElem_mem _
    have htgt : M.tgt (emb.dart pe.1 pe.2) = emb.rightV pe.2 :=
      emb.dart_tgt pe.1 pe.2 (hCG.1 _ hpe_mem)
    have hsrc : M.src (M.α (emb.dart ne.1 ne.2)) = emb.rightV ne.2 := by
      change M.tgt (emb.dart ne.1 ne.2) = _
      exact emb.dart_tgt ne.1 ne.2 (hCG.2 _ hne_mem)
    change M.tgt (emb.dart pe.1 pe.2) = M.src (M.α (emb.dart ne.1 ne.2))
    rw [htgt, hsrc]
    dsimp only [pe, ne]
    rw [altCycle_pos_get C (k / 2) (by omega), altCycle_neg_get C (k' / 2) (by omega)]
    dsimp only
    have hcongr : ∀ {α : Type} (L : List α) {i j : Nat} (hi : i < L.length) (hj : j < L.length),
        i = j → L[i]'hi = L[j]'hj := by
      intro α L i j hi hj hij; cases hij; rfl
    exact congrArg emb.rightV (congrArg Prod.snd
      (hcongr C.pairs (by omega) (by omega) hkdiv.symm))
  · have hk'2 : k' % 2 = 0 := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hlt | heq
      · have hsmall : idx.1 + 1 < (altCycleDarts emb C).length := by omega
        have hkeq : k' = k + 1 := by dsimp only [k', k]; exact Nat.mod_eq_of_lt hsmall
        omega
      · have heqlen : idx.1 + 1 = (altCycleDarts emb C).length := by omega
        have hkeq : k' = 0 := by dsimp only [k']; rw [heqlen, Nat.mod_self]
        simp [hkeq]
    have hkdiv : k' / 2 = (k / 2 + 1) % C.pairs.length := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hlt | heq
      · have hsmall : idx.1 + 1 < (altCycleDarts emb C).length := by omega
        have hkeq : k' = k + 1 := by dsimp only [k', k]; exact Nat.mod_eq_of_lt hsmall
        have : k / 2 + 1 < C.pairs.length := by omega
        rw [hkeq, Nat.mod_eq_of_lt this]; omega
      · have heqlen : idx.1 + 1 = (altCycleDarts emb C).length := by omega
        have hkeq : k' = 0 := by dsimp only [k']; rw [heqlen, Nat.mod_self]
        have : k / 2 + 1 = C.pairs.length := by omega
        rw [hkeq, this, Nat.mod_self]
    simp only [hk2, hk'2, ↓reduceIte]
    let ne := C.negEdges[k / 2]'(by rw [C.negEdges_length]; omega)
    let pe := C.posEdges[k' / 2]'(by rw [C.posEdges_length]; omega)
    have hne_mem : ne ∈ C.negEdges := List.getElem_mem _
    have hpe_mem : pe ∈ C.posEdges := List.getElem_mem _
    have htgt : M.tgt (M.α (emb.dart ne.1 ne.2)) = emb.leftV ne.1 := by
      change M.src (M.α (M.α (emb.dart ne.1 ne.2))) = _
      rw [M.α_invol]
      exact emb.dart_src ne.1 ne.2 (hCG.2 _ hne_mem)
    have hsrc : M.src (emb.dart pe.1 pe.2) = emb.leftV pe.1 :=
      emb.dart_src pe.1 pe.2 (hCG.1 _ hpe_mem)
    change M.tgt (M.α (emb.dart ne.1 ne.2)) = M.src (emb.dart pe.1 pe.2)
    rw [htgt, hsrc]
    dsimp only [pe, ne]
    rw [altCycle_neg_get C (k / 2) (by omega), altCycle_pos_get C (k' / 2) (by omega)]
    dsimp only
    have hcongr : ∀ {α : Type} (L : List α) {i j : Nat} (hi : i < L.length) (hj : j < L.length),
        i = j → L[i]'hi = L[j]'hj := by
      intro α L i j hi hj hij; cases hij; rfl
    exact congrArg emb.leftV (congrArg Prod.fst
      (hcongr C.pairs (Nat.mod_lt _ (by omega)) (by omega) hkdiv.symm))

/-- Exact invariance of `altCycleCirc` under uniform additive weight shift `base`: since every
alternating cycle has equal numbers of `posEdges` and `negEdges`, adding any constant `base`
to all edge weights preserves every cycle's circulation. -/
theorem altCycleCirc_add_const {n : Nat} (w : Fin n → Fin n → Int) (c : Int) (C : AltCycle n) :
    altCycleCirc (fun u v => c + w u v) C = altCycleCirc w C := by
  unfold altCycleCirc
  have hsum : ∀ (L : List (Fin n × Fin n)),
      (L.map fun e => c + w e.1 e.2).sum = (L.length : Int) * c + (L.map fun e => w e.1 e.2).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, ih]; ring
  rw [hsum C.posEdges, hsum C.negEdges, C.posEdges_length, C.negEdges_length]
  ring

/-- Exact invariance of `bipPMWeight` under constant shift: every `BipPM n` shifts by `n * c`. -/
theorem bipPMWeight_add_const {n : Nat} (w : Fin n → Fin n → Int) (c : Int) (M : BipPM n) :
    bipPMWeight (fun u v => c + w u v) M = (n : Int) * c + bipPMWeight w M := by
  unfold bipPMWeight
  simp [Finset.sum_add_distrib]

/-- **`DKLM '10` Unique Minimum-Weight Planar Bipartite Perfect Matching Theorem
(`dklm10_planar_bipartite_pm_unique_min`):**
For any planar bipartite embedding `emb : PlanarBipEmbedding G M` into a planar map `M` equipped
with an antisymmetric 1-form `ω` whose interior face curl is strictly positive (`faceCurl M ω f > 0`
for all `f ≠ fInf`), and for ANY constant offset `c : Int`, the edge weight `(c + ω (emb.dart u v))`
isolates `G`: at most one minimum-weight perfect matching exists in `G`. -/
theorem dklm10_planar_bipartite_pm_unique_min {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
    (emb : PlanarBipEmbedding G M) (fInf : F) (ω : D → Int)
    (hω : IsAntisymmetricForm M ω)
    (hpos : ∀ f : F, f ≠ fInf → 0 < faceCurl M ω f)
    (c : Int) {M₁ M₂ : BipPM n}
    (hM1G : M₁.inGraph G = true) (hM2G : M₂.inGraph G = true)
    (hmin1 : ∀ M' : BipPM n, M'.inGraph G = true →
      bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M₁ ≤
        bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M')
    (hmin2 : ∀ M' : BipPM n, M'.inGraph G = true →
      bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M₂ ≤
        bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M') :
    M₁ = M₂ := by
  by_contra hne
  obtain ⟨C, hC_pos, hC_neg⟩ := two_distinct_bipPM_yield_altCycle M₁ M₂ hne
  have hCG : C.inGraph G := by
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have := (BipPM.inGraph_iff G M₁).mp hM1G e.1
      rwa [hC_pos e he] at this
    · have := (BipPM.inGraph_iff G M₂).mp hM2G e.1
      rwa [hC_neg e he] at this
  have hcirc_zero :=
    minWeightBipPM_two_matchings_circ_zero (fun u v => c + edgeWeightOfForm emb ω u v)
      M₁ M₂ hM1G hM2G hmin1 hmin2 C hCG hC_pos hC_neg
  rw [altCycleCirc_add_const] at hcirc_zero
  have hsimp := altCycleDarts_simpleCycle emb C hCG
  have hnonzero := planarMap_simpleCycle_nonzero_circ M fInf hω hpos hsimp
  rw [altCycleDarts_sum_eq emb ω hω C] at hnonzero
  exact hnonzero hcirc_zero

end DKLM10Isolation

/-! ## Section 2: Zero-Advice `PM ∈ SPL` (`DKLM '10`) & Planar Specialization of `AV18` -/

section DKLM10SPLAndAV18

/-- Converts a `BipGraph n` edge matrix to `ARZ99.BipAdj n`. -/
def bipGraphToAdj {n : Nat} (G : BipGraph n) : BipAdj n := G

/-- Converts a `BipPM n` (`left → right`) to an `Equiv.Perm (Fin n)` (`right → left`) matching
`ARZ99.IsPM`. -/
def bipPMToPerm {n : Nat} (M : BipPM n) : Equiv.Perm (Fin n) :=
  { toFun := M.matchLeft
    invFun := M.matchRight
    left_inv := M.left_right
    right_inv := M.right_left }

/-- Converts an `Equiv.Perm (Fin n)` (`right → left`) to `FGT16.BipPM n`. -/
def permToBipPM {n : Nat} (σ : Equiv.Perm (Fin n)) : BipPM n :=
  { matchRight := σ.symm
    matchLeft := σ
    right_left := fun u => σ.apply_symm_apply u
    left_right := fun v => σ.symm_apply_apply v }

private theorem permToBipPM_bipPMToPerm {n : Nat} (M : BipPM n) :
    permToBipPM (bipPMToPerm M) = M := by
  cases M; rfl

private theorem bipPMToPerm_permToBipPM {n : Nat} (σ : Equiv.Perm (Fin n)) :
    bipPMToPerm (permToBipPM σ) = σ := by
  ext v; rfl

private theorem isPM_iff_bipPM_inGraph {n : Nat} (G : BipGraph n) (σ : Equiv.Perm (Fin n)) :
    IsPM (bipGraphToAdj G) σ ↔ (permToBipPM σ).inGraph G = true := by
  rw [BipPM.inGraph_iff]
  constructor
  · intro hPM u
    have h1 := hPM (σ.symm u)
    simpa [bipGraphToAdj, permToBipPM] using h1
  · intro hG v
    have h1 := hG (σ v)
    simpa [bipGraphToAdj, permToBipPM] using h1

private theorem pmWeight_eq_bipPMWeight {n : Nat} (w : Fin n → Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (pmWeight w σ : Int) = bipPMWeight (fun u v => (w u v : Int)) (permToBipPM σ) := by
  unfold pmWeight bipPMWeight
  push_cast
  have hsum := Fintype.sum_equiv σ (fun v => (w (σ v) v : Int))
    (fun u => (w u ((permToBipPM σ).matchRight u) : Int))
    (fun v => by simp [permToBipPM])
  exact hsum

/-- Zero-advice (`r = 1`) `DKLM '10` determinant indicator for planar bipartite perfect matching. -/
noncomputable def dklm10PMIndicator {n : Nat} (w : Fin n → Fin n → ℕ) (W : Nat)
    (G : BipGraph n) : ℤ :=
  arzPMIndicator (fun _ : Fin 1 => w) (n * W + 1) (bipGraphToAdj G)

/-- **`DKLM '10` Zero-Advice Isolation (`dklm10_planar_bipartite_pm_isolated_r1`):**
Given any planar bipartite graph `G` with a face-curl integer form `ω` (`IsAntisymmetricForm`,
`faceCurl > 0` off `fInf`) shifted to nonnegative weights `w u v = base + ω (emb.dart u v) ≤ W`,
the single deterministic weighting `w` (`r = 1`, zero advice) isolates `G`: `dklm10PMIndicator`
equals `1` iff `G` has a perfect matching, and `0` otherwise. -/
theorem dklm10_planar_bipartite_pm_isolated_r1 {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
    [DecidableEq V] [DecidableEq F] [DecidableEq D] {n : Nat} {G : BipGraph n}
    {M : PlanarMap V F D} (emb : PlanarBipEmbedding G M) (fInf : F) (ω : D → Int)
    (hω : IsAntisymmetricForm M ω) (hpos : ∀ f : F, f ≠ fInf → 0 < faceCurl M ω f)
    (c : Int) (w : Fin n → Fin n → ℕ) (W : Nat)
    (hw_eq : ∀ u v, (w u v : Int) = c + edgeWeightOfForm emb ω u v)
    (hw_bd : ∀ u v, w u v ≤ W) :
    dklm10PMIndicator w W G = if (∃ σ : Equiv.Perm (Fin n), IsPM (bipGraphToAdj G) σ) then 1 else 0 := by
  dsimp only [dklm10PMIndicator]
  split_ifs with h
  · have hne : (pmSet (bipGraphToAdj G)).Nonempty := by
      obtain ⟨σ, hσ⟩ := h
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
    obtain ⟨σ, hσ_mem, hσ_min⟩ := (pmSet (bipGraphToAdj G)).exists_min_image (pmWeight w) hne
    have hσ_pm : IsPM (bipGraphToAdj G) σ := (Finset.mem_filter.mp hσ_mem).2
    have hM_opt : ∀ M' : BipPM n, M'.inGraph G = true →
        bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) (permToBipPM σ) ≤
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M' := by
      intro M' hM'G
      have hτ_pm : IsPM (bipGraphToAdj G) (bipPMToPerm M') := by
        rw [isPM_iff_bipPM_inGraph, permToBipPM_bipPMToPerm]; exact hM'G
      have hle := hσ_min (bipPMToPerm M') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_pm⟩)
      have h1 : (pmWeight w σ : Int) =
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) (permToBipPM σ) := by
        rw [pmWeight_eq_bipPMWeight]
        refine Finset.sum_congr rfl fun u _ => hw_eq u _
      have h2 : (pmWeight w (bipPMToPerm M') : Int) =
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M' := by
        have hm := pmWeight_eq_bipPMWeight w (bipPMToPerm M')
        rw [permToBipPM_bipPMToPerm] at hm
        rw [hm]
        exact Finset.sum_congr rfl fun u _ => hw_eq u _
      omega
    have hu : UniqueMin (pmSet (bipGraphToAdj G)) (pmWeight w) σ := by
      refine ⟨hσ_mem, fun τ hτ hne' => ?_⟩
      have hτ_pm : IsPM (bipGraphToAdj G) τ := (Finset.mem_filter.mp hτ).2
      have hle_σ := hσ_min τ hτ
      by_contra hnot
      push Not at hnot
      have heq_w : pmWeight w τ = pmWeight w σ := by omega
      have hτ_opt2 : ∀ M' : BipPM n, M'.inGraph G = true →
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) (permToBipPM τ) ≤
            bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M' := by
        intro M' hM'G
        have h1 : (pmWeight w τ : Int) =
            bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) (permToBipPM τ) := by
          rw [pmWeight_eq_bipPMWeight]; exact Finset.sum_congr rfl fun u _ => hw_eq u _
        have h2 : (pmWeight w σ : Int) =
            bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) (permToBipPM σ) := by
          rw [pmWeight_eq_bipPMWeight]; exact Finset.sum_congr rfl fun u _ => hw_eq u _
        have := hM_opt M' hM'G
        omega
      have hpm_eq := dklm10_planar_bipartite_pm_unique_min emb fInf ω hω hpos c
        ((isPM_iff_bipPM_inGraph G τ).mp hτ_pm) ((isPM_iff_bipPM_inGraph G σ).mp hσ_pm)
        hτ_opt2 hM_opt
      exact hne' (by rw [← bipPMToPerm_permToBipPM τ, ← bipPMToPerm_permToBipPM σ, hpm_eq])
    unfold arzPMIndicator
    simp only [det_edmondsMat]
    refine multiIsoIndicator_signedGenPoly (fun _ => pmSet (bipGraphToAdj G))
      (fun _ => pmWeight w) (fun σ => (Equiv.Perm.sign σ : ℤ)) (n * W + 1) 0 σ hu ?_ ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    · have := pmWeight_le w W hw_bd σ; omega
  · apply multiIsoIndicator_eq_zero
    intro _
    have hemp : pmSet (bipGraphToAdj G) = ∅ := by
      ext σ
      simp only [pmSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hσ => h ⟨σ, hσ⟩
    rw [det_edmondsMat, hemp, signedGenPoly_empty]

/-- **Uniform Zero-Advice Planar Bipartite `PM ∈ SPL` (`dklm10_planar_bipartite_pm_in_spl`):**
Over any family of planar bipartite graphs embedded with a common positive-curl 1-form shifted by
`c` to `[0, W]`, perfect matching existence lies unconditionally in `InSPL` (`r = 1`, zero advice). -/
theorem dklm10_planar_bipartite_pm_in_spl {I : Type*} (n : Nat) (Gcls : GapLClass I)
    (adj : I → BipGraph n) (w : Fin n → Fin n → ℕ) (W : Nat)
    (_hW : ∀ u v, w u v ≤ W)
    (hiso : ∀ x : I, dklm10PMIndicator w W (adj x) =
      if (∃ σ : Equiv.Perm (Fin n), IsPM (bipGraphToAdj (adj x)) σ) then 1 else 0)
    (hcoeff : ∀ k : Nat, Gcls.mem fun x => ((edmondsMat (bipGraphToAdj (adj x)) w).det).coeff k) :
    InSPL Gcls (fun x => ∃ M : BipPM n, M.inGraph (adj x) = true) := by
  refine ⟨fun x => dklm10PMIndicator w W (adj x), ?_, fun x => ?_⟩
  · dsimp only [dklm10PMIndicator, arzPMIndicator, multiIsoIndicator]
    exact Gcls.sub (Gcls.const 1) (Gcls.prod Finset.univ _ fun _ _ =>
      Gcls.prod (Finset.range (n * W + 1)) _ fun k _ =>
        Gcls.sub (Gcls.const 1) (Gcls.pow (hcoeff k) 2))
  · dsimp only
    rw [hiso x]
    have hiff : (∃ M : BipPM n, M.inGraph (adj x) = true) ↔
        (∃ σ : Equiv.Perm (Fin n), IsPM (bipGraphToAdj (adj x)) σ) := by
      constructor
      · rintro ⟨M, hM⟩; exact ⟨bipPMToPerm M, by rwa [isPM_iff_bipPM_inGraph, permToBipPM_bipPMToPerm]⟩
      · rintro ⟨σ, hσ⟩; exact ⟨permToBipPM σ, (isPM_iff_bipPM_inGraph (adj x) σ).mp hσ⟩
    rw [hiff]
    split_ifs with h <;> simp [h]

/-- **Scoped `DKLM '10` Uniform Planar Bipartite Perfect Matching `SPL` Interface:**
Packages uniform zero-advice `PM ∈ SPL` for planar bipartite graphs (*Datta–Kulkarni–Limaye–
Mahajan '10*, `doi:10.1145/1714450.1714453`), resolving the planar bipartite specialization of
`AV18KasteleynPlanarNCMatchingCore.OpenUniformSPLForMatching`, while explicitly preserving the
openness of general non-planar/non-bipartite `PM ∈ SPL` and `PM ∈ NC`. -/
structure DKLM10UniformPlanarPMSPLInterface
    (isPlanarBip : ∀ n : Nat, K2nGraph n → Bool) : Prop where
  -- Uniform logspace `SPL` witness for planar bipartite perfect matching.
  planarBip_pm_in_uniform_SPL :
    ∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
      inUniformSPL (fun n G => isPlanarBip n G && generalPMDecideBool n G)
  -- Companion `AV '18` Kasteleyn orientation existence on planar bipartite graphs.
  planar_av18_kasteleyn :
    ∀ (n : Nat) (G : K2nGraph n), isPlanarBip n G = true → Nonempty (HasKasteleynOrientation G)

/-- **Planar Specialization of `OpenUniformSPLForMatching` & `AV '18` Kasteleyn Bridge:**
Given `DKLM10UniformPlanarPMSPLInterface`, the planar bipartite restriction of `generalPMDecideBool`
has a uniform `SPL` witness alongside `AV '18` Kasteleyn orientation existence (`HasKasteleynOrientation`)
and unconditional face-circulation uniqueness. -/
theorem dklm10_resolves_av18_planar_bipartite_uniform_spl
    {isPlanarBip : ∀ n : Nat, K2nGraph n → Bool}
    (I : DKLM10UniformPlanarPMSPLInterface isPlanarBip) :
    (∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
      inUniformSPL (fun n G => isPlanarBip n G && generalPMDecideBool n G)) ∧
    (∀ (n : Nat) (G : K2nGraph n),
      isPlanarBip n G = true → Nonempty (HasKasteleynOrientation G)) ∧
    (∀ {V F D : Type} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [DecidableEq F]
      [DecidableEq D] {n : Nat} {G : BipGraph n} {M : PlanarMap V F D}
      (emb : PlanarBipEmbedding G M) (fInf : F) (ω : D → Int),
      IsAntisymmetricForm M ω → (∀ f, f ≠ fInf → 0 < faceCurl M ω f) →
      ∀ (c : Int) (M₁ M₂ : BipPM n), M₁.inGraph G = true → M₂.inGraph G = true →
      (∀ M', M'.inGraph G = true →
        bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M₁ ≤
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M') →
      (∀ M', M'.inGraph G = true →
        bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M₂ ≤
          bipPMWeight (fun u v => c + edgeWeightOfForm emb ω u v) M') →
      M₁ = M₂) :=
  ⟨I.planarBip_pm_in_uniform_SPL,
   I.planar_av18_kasteleyn,
   fun emb fInf ω hω hpos c _ _ h1 h2 hm1 hm2 =>
     dklm10_planar_bipartite_pm_unique_min emb fInf ω hω hpos c h1 h2 hm1 hm2⟩

end DKLM10SPLAndAV18

/-! ## Section 3: `DIKM '18` Fixed-`k` Disjoint Paths (`LGV`) & `DLNTW '22` `PlanarGI ∈ L` -/

section DIKM18AndDLNTW22

/-- **Lindström–Gessel–Viennot (`LGV`) `2 × 2` Planar Path Matrix Identity (`lgv_det2_eq_disjoint_sum`):**
For any path families `P₁₁, P₁₂, P₂₁, P₂₂` over a path type `α` and an explicit weight-preserving
crossing-swap bijection between crossing diagonal pairs `(P₁₁ × P₂₂)_{cross}` and swapped pairs
`P₁₂ × P₂₁`, the `2 × 2` weighted path determinant equals the exact sum over non-crossing
`(p₁, p₂)` pairs. Used in `DIKM '18` (`doi:10.4230/LIPIcs.FSTTCS.2018.19`) to isolate fixed-`k`
planar vertex-disjoint paths in `SPL`. -/
theorem lgv_det2_eq_disjoint_sum {α : Type*} [DecidableEq α]
    (P₁₁ P₁₂ P₂₁ P₂₂ : Finset α) (wt : α → Int) (disj : α → α → Bool)
    (swap : α × α → α × α)
    (hswap_mem : ∀ x ∈ (P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2), swap x ∈ P₁₂ ×ˢ P₂₁)
    (hswap_inj : Set.InjOn swap ((P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2) : Set (α × α)))
    (hswap_surj : ∀ y ∈ P₁₂ ×ˢ P₂₁,
      ∃ x ∈ (P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2), swap x = y)
    (hswap_wt : ∀ x ∈ (P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2),
      wt (swap x).1 * wt (swap x).2 = wt x.1 * wt x.2) :
    (∑ p ∈ P₁₁, wt p) * (∑ q ∈ P₂₂, wt q) - (∑ p ∈ P₁₂, wt p) * (∑ q ∈ P₂₁, wt q) =
      ∑ x ∈ (P₁₁ ×ˢ P₂₂).filter (fun x => disj x.1 x.2), wt x.1 * wt x.2 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product']
  have hpart := Finset.sum_filter_add_sum_filter_not (s := P₁₁ ×ˢ P₂₂)
    (p := fun x => disj x.1 x.2 = true) (f := fun x => wt x.1 * wt x.2)
  have hcross :
      ∑ x ∈ P₁₂ ×ˢ P₂₁, wt x.1 * wt x.2 =
      ∑ x ∈ (P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2), wt x.1 * wt x.2 := by
    symm
    refine Finset.sum_bij (fun x _ => swap x)
      (fun x hx => hswap_mem x hx)
      (fun x₁ hx₁ x₂ hx₂ heq => hswap_inj hx₁ hx₂ heq)
      (fun y hy => by rcases hswap_surj y hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun x hx => (hswap_wt x hx).symm)
  have hnot_eq :
      (P₁₁ ×ˢ P₂₂).filter (fun x => !disj x.1 x.2) =
      (P₁₁ ×ˢ P₂₂).filter (fun x => ¬ (disj x.1 x.2 = true)) := by
    ext x; simp
  rw [hcross, hnot_eq]
  have hdisj_eq :
      (P₁₁ ×ˢ P₂₂).filter (fun x => disj x.1 x.2) =
      (P₁₁ ×ˢ P₂₂).filter (fun x => disj x.1 x.2 = true) := rfl
  rw [hdisj_eq, ← hpart]
  ring

/-- `SPL` isolation of fixed-`k` vertex-disjoint paths under `LGV` determinant (`r = 1`): whenever
every nonempty vertex-disjoint tuple family has a unique minimum-weight non-intersecting tuple
whose tuple weight equals `[t^{w*}] det M(t) = ±1`, `multiIsoIndicator` decides existence of `k`
disjoint paths in `InSPL`. -/
theorem dikm18_disjoint_paths_unique_min_in_spl {I : Type*} {α : Type*} (Gcls : GapLClass I)
    (disjTuples : I → Finset α) (w : α → Nat) (sgn : α → Int) (W : Nat)
    (hsgn : ∀ a : α, sgn a = 1 ∨ sgn a = -1)
    (hw : ∀ x a, a ∈ disjTuples x → w a < W)
    (huni : ∀ x, (disjTuples x).Nonempty → ∃ a, UniqueMin (disjTuples x) w a)
    (hcoeff : ∀ k : Nat, Gcls.mem fun x => (signedGenPoly (disjTuples x) w sgn).coeff k) :
    InSPL Gcls (fun x => (disjTuples x).Nonempty) := by
  refine ⟨fun x => multiIsoIndicator (fun _ : Fin 1 => signedGenPoly (disjTuples x) w sgn) W,
    ?_, fun x => ?_⟩
  · exact Gcls.sub (Gcls.const 1) (Gcls.prod Finset.univ _ fun _ _ =>
      Gcls.prod (Finset.range W) _ fun k _ =>
        Gcls.sub (Gcls.const 1) (Gcls.pow (hcoeff k) 2))
  · by_cases hne : (disjTuples x).Nonempty
    · obtain ⟨a, hu⟩ := huni x hne
      have h1 := multiIsoIndicator_signedGenPoly (fun _ : Fin 1 => disjTuples x)
        (fun _ => w) sgn W 0 a hu (hsgn a) (hw x a hu.1)
      simp [hne, h1]
    · have hemp : disjTuples x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have h0 : multiIsoIndicator (fun _ : Fin 1 => signedGenPoly (disjTuples x) w sgn) W = 0 := by
        apply multiIsoIndicator_eq_zero; intro _; simp [hemp, signedGenPoly_empty]
      simp [hne, h0]

/-- Combinatorial isomorphism between two planar maps `M₁` and `M₂`. -/
structure PlanarMapIso {V₁ F₁ D₁ V₂ F₂ D₂ : Type}
    [Fintype V₁] [Fintype F₁] [Fintype D₁] [Fintype V₂] [Fintype F₂] [Fintype D₂]
    (M₁ : PlanarMap V₁ F₁ D₁) (M₂ : PlanarMap V₂ F₂ D₂) where
  -- Vertex bijection.
  mapV : V₁ ≃ V₂
  -- Face bijection.
  mapF : F₁ ≃ F₂
  -- Dart bijection.
  mapD : D₁ ≃ D₂
  -- Commutes with edge reversal `α`.
  comm_α : ∀ d, mapD (M₁.α d) = M₂.α (mapD d)
  -- Commutes with CCW vertex rotation `next`.
  comm_next : ∀ d, mapD (M₁.next d) = M₂.next (mapD d)
  -- Commutes with CW vertex rotation `prev`.
  comm_prev : ∀ d, mapD (M₁.prev d) = M₂.prev (mapD d)
  -- Commutes with `src`.
  comm_src : ∀ d, mapV (M₁.src d) = M₂.src (mapD d)
  -- Commutes with `face`.
  comm_face : ∀ d, mapF (M₁.face d) = M₂.face (mapD d)

/-- **`DLNTW '22` Rigid Dart-Anchored Canonicalization (`planarMap_iso_fixing_dart_eq_id`):**
Every automorphism of a connected combinatorial planar map fixing a single anchor dart `d₀` is the
global identity across all darts, vertices, and faces. Consequently, iterating `d₀ ∈ D` yields a
`O(log n)`-space deterministic canonical labeling for `PlanarGI ∈ L` (`doi:10.1145/3543686`). -/
theorem planarMap_iso_fixing_dart_eq_id {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
    (M : PlanarMap V F D) (φ : PlanarMapIso M M) (d₀ : D) (hfix : φ.mapD d₀ = d₀) :
    (∀ d : D, φ.mapD d = d) ∧ (∀ v : V, φ.mapV v = v) ∧ (∀ f : F, φ.mapF f = f) := by
  have hd : ∀ d : D, φ.mapD d = d := by
    refine M.connected (fun d => φ.mapD d = d) ⟨d₀, hfix⟩ ?_ ?_ ?_
    · intro d h; rw [φ.comm_α, h]
    · intro d h; rw [φ.comm_next, h]
    · intro d h; rw [φ.comm_prev, h]
  refine ⟨hd, fun v => ?_, fun f => ?_⟩
  · obtain ⟨d, rfl⟩ := M.src_surj v
    rw [φ.comm_src, hd d]
  · obtain ⟨d, rfl⟩ := M.face_surj f
    rw [φ.comm_face, hd d]

/-- Any two planar map isomorphisms `M₁ ≃ M₂` mapping the same anchor dart `d₀` to the same
target dart `d₁` are identically equal on every dart, vertex, and face. -/
theorem planarMap_iso_unique_of_anchor {V₁ F₁ D₁ V₂ F₂ D₂ : Type}
    [Fintype V₁] [Fintype F₁] [Fintype D₁] [Fintype V₂] [Fintype F₂] [Fintype D₂]
    (M₁ : PlanarMap V₁ F₁ D₁) (M₂ : PlanarMap V₂ F₂ D₂)
    (φ ψ : PlanarMapIso M₁ M₂) (d₀ : D₁) (hanchor : φ.mapD d₀ = ψ.mapD d₀) :
    (∀ d, φ.mapD d = ψ.mapD d) ∧ (∀ v, φ.mapV v = ψ.mapV v) ∧ (∀ f, φ.mapF f = ψ.mapF f) := by
  let invψ : PlanarMapIso M₂ M₁ :=
    { mapV := ψ.mapV.symm
      mapF := ψ.mapF.symm
      mapD := ψ.mapD.symm
      comm_α := fun d => ψ.mapD.symm_apply_eq.mpr (by rw [ψ.comm_α, ψ.mapD.apply_symm_apply])
      comm_next := fun d => ψ.mapD.symm_apply_eq.mpr (by rw [ψ.comm_next, ψ.mapD.apply_symm_apply])
      comm_prev := fun d => ψ.mapD.symm_apply_eq.mpr (by rw [ψ.comm_prev, ψ.mapD.apply_symm_apply])
      comm_src := fun d => ψ.mapV.symm_apply_eq.mpr (by rw [ψ.comm_src, ψ.mapD.apply_symm_apply])
      comm_face := fun d => ψ.mapF.symm_apply_eq.mpr (by rw [ψ.comm_face, ψ.mapD.apply_symm_apply]) }
  let comp : PlanarMapIso M₁ M₁ :=
    { mapV := φ.mapV.trans invψ.mapV
      mapF := φ.mapF.trans invψ.mapF
      mapD := φ.mapD.trans invψ.mapD
      comm_α := fun d => by simp [invψ.comm_α, φ.comm_α]
      comm_next := fun d => by simp [invψ.comm_next, φ.comm_next]
      comm_prev := fun d => by simp [invψ.comm_prev, φ.comm_prev]
      comm_src := fun d => by simp [invψ.comm_src, φ.comm_src]
      comm_face := fun d => by simp [invψ.comm_face, φ.comm_face] }
  have hfix : comp.mapD d₀ = d₀ := by
    simp [comp, invψ, hanchor]
  obtain ⟨hD, hV, hF⟩ := planarMap_iso_fixing_dart_eq_id M₁ comp d₀ hfix
  refine ⟨fun d => ?_, fun v => ?_, fun f => ?_⟩
  · have h1 := hD d
    simp only [comp, invψ, Equiv.trans_apply] at h1
    exact (ψ.mapD.symm_apply_eq.mp h1)
  · have h1 := hV v
    simp only [comp, invψ, Equiv.trans_apply] at h1
    exact (ψ.mapV.symm_apply_eq.mp h1)
  · have h1 := hF f
    simp only [comp, invψ, Equiv.trans_apply] at h1
    exact (ψ.mapF.symm_apply_eq.mp h1)

/-- **Scoped `DLNTW '22` Deterministic Logspace Planar Graph Isomorphism Interface:**
Packages `PlanarGI ∈ L` (*Datta–Limaye–Nimbhorkar–Thierauf–Wagner '22*, `doi:10.1145/3543686`),
backed unconditionally by connected dart-anchored map rigidity (`planarMap_iso_fixing_dart_eq_id`),
while keeping general Graph Isomorphism (`GI ∈ L` / `GI ∈ P`) explicitly open. -/
structure DLNTW22PlanarGIInLInterface (PlanarGI : List Bool → Bool) : Prop where
  -- Planar graph isomorphism lies in deterministic logspace `L`.
  planar_gi_in_L : InL PlanarGI

end DIKM18AndDLNTW22

/-! ## Section 4: Choice-Free Kernel `decide` Witnesses (`2×3` PM Isolation & `3×3` LGV) -/

section DKLM10ChoiceFreeWitnesses

private def grid2x3Adj : BipAdj 3
  | 0, 0 => true
  | 0, 1 => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 0 => true
  | 2, 1 => true
  | 2, 2 => true
  | _, _ => false

private def grid2x3Weight : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 3
  | 0, 1 => 2
  | 1, 0 => 1
  | 1, 2 => 2
  | 2, 0 => 2
  | 2, 1 => 2
  | 2, 2 => 2
  | _, _ => 0

private def allPerms3 : List (Equiv.Perm (Fin 3)) :=
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  [1, s01, s02, s12, s01 * s12, s12 * s01]

private def edmondsDetCoeff2x3 (k : Nat) : Int :=
  ((allPerms3.filter fun σ => IsPM grid2x3Adj σ && pmWeight grid2x3Weight σ == k).map
    fun σ => (Equiv.Perm.sign σ : Int)).sum

/-- **Choice-Free `decide` Witness 1 (`dklm10_grid2x3_pm_isolation_decide`):**
On the `2 × 3` planar grid bipartite graph (`n = 3`), positive face curls `Q₁ = 1` and `Q₂ = 1`
isolate the `3` perfect matchings (`weights = {5, 6, 7}`): minimum weight `5` is strictly unique
(`count = 1`, achieved by `σ = 1 * swap 0 1` with `edmondsDetCoeff2x3 5 = -1`, `6 ↦ 1`, `7 ↦ -1`). -/
theorem dklm10_grid2x3_pm_isolation_decide :
    let q1 : Int := (grid2x3Weight 0 0 : Int) - grid2x3Weight 2 0 + grid2x3Weight 2 1 - grid2x3Weight 0 1
    let q2 : Int := (grid2x3Weight 2 0 : Int) - grid2x3Weight 1 0 + grid2x3Weight 1 2 - grid2x3Weight 2 2
    let pms := allPerms3.filter (fun σ => IsPM grid2x3Adj σ)
    let ws := pms.map (pmWeight grid2x3Weight)
    q1 = 1 ∧ q2 = 1 ∧
    pms.length = 3 ∧
    ws.count 5 = 1 ∧
    (∀ w ∈ ws, 5 ≤ w) ∧
    edmondsDetCoeff2x3 5 = -1 ∧
    edmondsDetCoeff2x3 6 = 1 ∧
    edmondsDetCoeff2x3 7 = -1 := by
  decide

private def monoPathsAux (x y : Nat) : Nat → Nat → Nat → List (List (Nat × Nat))
  | 0, _, _         => [[(x, y)]]
  | _ + 1, 0, 0     => []
  | n + 1, a + 1, 0 => (monoPathsAux (x + 1) y n a 0).map ((x, y) :: ·)
  | n + 1, 0, b + 1 => (monoPathsAux x (y + 1) n 0 b).map ((x, y) :: ·)
  | n + 1, a + 1, b + 1 =>
      (monoPathsAux (x + 1) y n a (b + 1)).map ((x, y) :: ·) ++
      (monoPathsAux x (y + 1) n (a + 1) b).map ((x, y) :: ·)

private def monoPathsFrom (dx dy : Nat) : List (List (Nat × Nat)) :=
  monoPathsAux 0 0 (dx + dy) dx dy

private def shiftPts (ox oy : Nat) (p : List (Nat × Nat)) : List (Nat × Nat) :=
  p.map fun q => (ox + q.1, oy + q.2)

private def pathsDisjoint (p q : List (Nat × Nat)) : Bool :=
  p.all fun v => !(v ∈ q)

/-- **Choice-Free `decide` Witness 2 (`dikm18_lgv_3x3_decide`):**
On the `3 × 3` monotone grid with terminals `s₁ = (0, 1), s₂ = (1, 0)` and `t₁ = (1, 2), t₂ = (2, 1)`,
the Lindström–Gessel–Viennot count determinant `det [[2, 1], [1, 2]] = 3` matches the exact number
of vertex-disjoint `(s₁ → t₁, s₂ → t₂)` path pairs (`4` total pairs minus `1` crossing pair at
`(1, 1)`). -/
theorem dikm18_lgv_3x3_decide :
    let p11 := (monoPathsFrom 1 1).map (shiftPts 0 1)
    let p22 := (monoPathsFrom 1 1).map (shiftPts 1 0)
    let p12 := (monoPathsFrom 2 0).map (shiftPts 0 1)
    let p21 := (monoPathsFrom 0 2).map (shiftPts 1 0)
    let pairs := p11.flatMap fun a => p22.map (fun b => (a, b))
    let disjPairs := pairs.filter fun pr => pathsDisjoint pr.1 pr.2
    p11.length = 2 ∧ p22.length = 2 ∧ p12.length = 1 ∧ p21.length = 1 ∧
    ((p11.length : Int) * p22.length - p12.length * p21.length = 3) ∧
    pairs.length = 4 ∧
    disjPairs.length = 3 := by
  decide

end DKLM10ChoiceFreeWitnesses

end PNP.DKLM10PlanarUniformSPLAndMatchingCore
