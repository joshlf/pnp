/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HexPlanarGeometryCore

/-!
# Kasteleyn Matching-Sign Proof & `VBP = SPM(planar)` (`FKL '07/'10`, `AJMV '98`)

This module completes the `VBP ⊆ SPM(planar)` and `SPM(planar) = VBP` equivalence over every
commutative ring `[CommRing F]` (`FKL '07/'10`, *WG '07*, `doi:10.1007/978-3-540-77120-3_13`,
`arXiv:0705.3751`; *Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`; *AJMV '98*,
`doi:10.1016/S0304-3975(97)00227-2`; Malod & Portier '08, `doi:10.1016/j.jco.2006.09.006`):

1. **Cycle-Orbit Decomposition & Strict DAG Rank (`dagRank`):**
   - Decomposes every valid permutation matching `σ : Equiv.Perm (Fin m)` of
     `abpBipEdges A (normCrossings A)` into the forced back-bridge cycle `orbitList σ (.back)`,
     intra-`M_hex` permutations, and fixed self-loops.
   - Proves `dagRank e.v < dagRank e.u` along every non-loop, non-back, non-`M_hex` edge, forcing
     each `M_hex c` to be visited at most once along `orbitList σ (.back)`.
2. **Kasteleyn Sign Theorem (`abpBipEdges_kasteleyn` & `abpToPlanarBip`):**
   - Telescopes `sideState` parity across external edges and `Fin 3` `M_hex` exhaustively checked
     local orientations to prove `HasBipKasteleynSign (abpBipEdges A (normCrossings A)) 1` and
     construct `abpToPlanarBip A : PlanarBipInstance F n`.
3. **Exported Structural Lemmas:**
   - Exports `orbitList_props`, `dagRank`, `mainList_props`, `getHexVisit`, `hexLocalPerm`, and
     `hexLocalPerm_spec` for exact permanent evaluation in `PNP.HexPlanarABPEquivCore`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.HexPlanarKasteleynSignCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.PlanarBipartiteMatchingsCore
open PNP.HexCrossoverPlanarMatchingCore
open PNP.HexPlanarGeometryCore

/-! ## Section 1: Cycle-Permutation Algebra & Forced Back-Bridge -/

/-- Explicit cycle permutation `a₀ ↦ a₁ ↦ ... ↦ a_{k-1} ↦ a₀` constructed from transpositions. -/
def cyclePerm {m : Nat} : List (Fin m) → Equiv.Perm (Fin m)
  | [] => 1
  | [_] => 1
  | a :: b :: r => Equiv.swap a b * cyclePerm (b :: r)

/-- Elements absent from `l` are fixed by `cyclePerm l`. -/
theorem cyclePerm_apply_of_notMem {m : Nat} {x : Fin m} :
    ∀ {l : List (Fin m)}, x ∉ l → cyclePerm l x = x
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, hnx => by
      have hne_a : x ≠ a := fun h => hnx (h ▸ List.mem_cons_self)
      have hne_b : x ≠ b := fun h => hnx (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hnr : x ∉ b :: r := fun h => hnx (List.mem_cons_of_mem _ h)
      dsimp only [cyclePerm]
      rw [Equiv.Perm.mul_apply, cyclePerm_apply_of_notMem hnr,
        Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private theorem cyclePerm_mem_of_mem {m : Nat} {x : Fin m} :
    ∀ {l : List (Fin m)}, x ∈ l → cyclePerm l x ∈ l
  | [], hx => by cases hx
  | [a], hx => by simpa [cyclePerm] using hx
  | a :: b :: r, hx => by
      dsimp only [cyclePerm]
      rw [Equiv.Perm.mul_apply]
      by_cases hxr : x ∈ b :: r
      · have hm := cyclePerm_mem_of_mem hxr
        by_cases h1 : cyclePerm (b :: r) x = a
        · rw [h1, Equiv.swap_apply_left]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · by_cases h2 : cyclePerm (b :: r) x = b
          · rw [h2, Equiv.swap_apply_right]; exact List.mem_cons_self
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact List.mem_cons_of_mem _ hm
      · have hxa : x = a := by
          rcases List.mem_cons.mp hx with rfl | h
          · rfl
          · exact absurd h hxr
        subst hxa
        rw [cyclePerm_apply_of_notMem hxr, Equiv.swap_apply_left]
        exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem cyclePerm_apply_head {m : Nat} {a b : Fin m} {r : List (Fin m)}
    (hnd : (a :: b :: r).Nodup) : cyclePerm (a :: b :: r) a = b := by
  have han : a ∉ b :: r := (List.nodup_cons.mp hnd).1
  dsimp only [cyclePerm]
  rw [Equiv.Perm.mul_apply, cyclePerm_apply_of_notMem han, Equiv.swap_apply_left]

private theorem cyclePerm_apply_last {m : Nat} :
    ∀ (h : Fin m) (t : List (Fin m)),
      (h :: t).Nodup →
        let ht := h :: t
        cyclePerm ht (ht[t.length]'(by simp [ht])) = h
  | h, [], _ => rfl
  | h, b :: r, hnd => by
      have ih := cyclePerm_apply_last b r (List.nodup_cons.mp hnd).2
      dsimp only [cyclePerm]
      let br := b :: r
      change Equiv.swap h b (cyclePerm br (br[r.length]'(by simp [br]))) = h
      rw [ih, Equiv.swap_apply_right]

/-- `cyclePerm l` advances index `i` to `i + 1` on nodup lists. -/
theorem cyclePerm_apply_next {m : Nat} :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (i : Nat) (hi : i + 1 < l.length),
      cyclePerm l (l[i]'(Nat.lt_of_succ_lt hi)) = l[i + 1]'hi
  | [], _, _, hi => by cases hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: r, hnd, 0, _ => by simpa using cyclePerm_apply_head hnd
  | a :: b :: r, hnd, i + 1, hi => by
      have hcons := List.nodup_cons.mp hnd
      let br := b :: r
      have hi' : i + 1 < br.length := by simpa [br] using Nat.lt_of_succ_lt_succ hi
      have ih := cyclePerm_apply_next br hcons.2 i hi'
      dsimp only [cyclePerm]
      rw [List.getElem_cons_succ, Equiv.Perm.mul_apply]
      change Equiv.swap a b (cyclePerm br (br[i]'(Nat.lt_of_succ_lt hi'))) = _
      rw [ih, List.getElem_cons_succ]
      have hmem : br[i + 1]'hi' ∈ br := List.getElem_mem _
      have hne_a : br[i + 1]'hi' ≠ a := fun h => hcons.1 (h ▸ hmem)
      have hne_b : br[i + 1]'hi' ≠ b := by
        intro h
        have h0 := List.nodup_iff_injective_getElem.mp hcons.2
          (a₁ := ⟨i + 1, hi'⟩) (a₂ := ⟨0, by simp⟩) (by dsimp only [br] at h; exact h)
        have hval := congrArg Fin.val h0
        dsimp only at hval; omega
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b

private theorem cyclePerm_sign {m : Nat} (h : Fin m) (t : List (Fin m)) (hnd : (h :: t).Nodup) :
    (Equiv.Perm.sign (cyclePerm (h :: t)) : Int) = (-1 : Int) ^ t.length := by
  induction t generalizing h with
  | nil => simp [cyclePerm]
  | cons b r ih =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hne : h ≠ b := fun heq => hnd_cons.1 (heq ▸ List.mem_cons_self)
      dsimp only [cyclePerm]
      rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap hne, ih b hnd_cons.2,
        List.length_cons, pow_succ']
      norm_cast

private theorem orbit_exists_period {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ : Fin m) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ (σ ^ p) x₀ = x₀ := by
  let f : Fin (m + 1) → Fin m := fun k => (σ ^ k.val) x₀
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have hpow : (σ ^ a.val) ((σ ^ (b.val - a.val)) x₀) = (σ ^ b.val) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [show (σ ^ b.val) x₀ = (σ ^ a.val) x₀ from hab.symm] at hpow
    exact (σ ^ a.val).injective hpow
  · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
    have hpow : (σ ^ b.val) ((σ ^ (a.val - b.val)) x₀) = (σ ^ a.val) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [show (σ ^ a.val) x₀ = (σ ^ b.val) x₀ from hab] at hpow
    exact (σ ^ b.val).injective hpow

/-- Least positive period of `x₀` under permutation `σ`. -/
noncomputable def orbitPeriod {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ : Fin m) : Nat := by
  classical
  exact Nat.find (orbit_exists_period σ x₀)

/-- Distinct orbit cycle list `[x₀, σ x₀, ..., σ^{k-1} x₀]`. -/
noncomputable def orbitList {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ : Fin m) :
    List (Fin m) :=
  (List.range (orbitPeriod σ x₀)).map fun k => (σ ^ k) x₀

private theorem orbitPeriod_spec {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ : Fin m) :
    1 ≤ orbitPeriod σ x₀ ∧ orbitPeriod σ x₀ ≤ m ∧ (σ ^ (orbitPeriod σ x₀)) x₀ = x₀ ∧
    ∀ p : Nat, 1 ≤ p → p < orbitPeriod σ x₀ → (σ ^ p) x₀ ≠ x₀ := by
  classical
  dsimp only [orbitPeriod]
  have hspec := Nat.find_spec (orbit_exists_period σ x₀)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun p hp hlt heq => ?_⟩
  exact Nat.find_min (orbit_exists_period σ x₀) hlt ⟨hp, Nat.le_trans hlt.le hspec.2.1, heq⟩

/-- Structural nodup, length, closure, and cycle-agreement properties of `orbitList σ x₀`. -/
theorem orbitList_props {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ : Fin m) :
    (orbitList σ x₀).Nodup ∧
    (orbitList σ x₀).length = orbitPeriod σ x₀ ∧
    1 ≤ (orbitList σ x₀).length ∧
    x₀ ∈ orbitList σ x₀ ∧
    (orbitList σ x₀).head? = some x₀ ∧
    (∀ y ∈ orbitList σ x₀, cyclePerm (orbitList σ x₀) y = σ y) ∧
    (∀ y, y ∈ orbitList σ x₀ ↔ σ y ∈ orbitList σ x₀) := by
  obtain ⟨hP1, _, hPeq, hPmin⟩ := orbitPeriod_spec σ x₀
  let ol := orbitList σ x₀
  have hlen : ol.length = orbitPeriod σ x₀ := by
    dsimp only [ol, orbitList]
    rw [List.length_map, List.length_range]
  have hnd : ol.Nodup := by
    dsimp only [ol, orbitList]
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < orbitPeriod σ x₀ := by
      simpa [List.length_map, List.length_range] using i.isLt
    have hj : j.val < orbitPeriod σ x₀ := by
      simpa [List.length_map, List.length_range] using j.isLt
    simp only [List.getElem_map, List.getElem_range] at hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exfalso
      have hpow : (σ ^ i.val) ((σ ^ (j.val - i.val)) x₀) = (σ ^ j.val) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
      rw [← hij] at hpow
      exact hPmin (j.val - i.val) (by omega) (by omega) ((σ ^ i.val).injective hpow)
    · exact Fin.ext h
    · exfalso
      have hpow : (σ ^ j.val) ((σ ^ (i.val - j.val)) x₀) = (σ ^ i.val) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
      rw [hij] at hpow
      exact hPmin (i.val - j.val) (by omega) (by omega) ((σ ^ j.val).injective hpow)
  have hget : ∀ (k : Nat) (hk : k < ol.length), ol[k]'hk = (σ ^ k) x₀ := fun k hk => by
    simp only [ol, orbitList, List.getElem_map, List.getElem_range]
  have h0 : ∀ h0 : 0 < ol.length, ol[0]'h0 = x₀ := fun h0 => by
    rw [hget 0 h0]; rfl
  have hmem0 : x₀ ∈ ol := by
    have h0' := h0 (by rw [hlen]; exact hP1)
    exact h0' ▸ List.getElem_mem (by rw [hlen]; exact hP1)
  have hhead : ol.head? = some x₀ := by
    cases horb : ol with
    | nil =>
        exfalso
        have hlen0 : ol.length = 0 := by rw [horb]; rfl
        rw [hlen] at hlen0; omega
    | cons hd tl =>
        have h0' := h0 (by rw [hlen]; exact hP1)
        simp only [horb, List.getElem_cons_zero] at h0'
        simp [h0']
  have hagree : ∀ y ∈ ol, cyclePerm ol y = σ y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [hget k hk]
    by_cases hk1 : k + 1 < ol.length
    · have hnxt := cyclePerm_apply_next ol hnd k hk1
      rw [hget k hk, hget (k + 1) hk1] at hnxt
      rw [hnxt, pow_succ', Equiv.Perm.mul_apply]
    · have hkeq : k = orbitPeriod σ x₀ - 1 := by rw [hlen] at hk hk1; omega
      have hk1' : k + 1 = orbitPeriod σ x₀ := by omega
      cases horb : ol with
      | nil => rw [horb] at hk; simp at hk
      | cons hd tl =>
          have htl : tl.length = k := by
            have := congrArg List.length horb
            rw [List.length_cons, hlen] at this; omega
          let hdtl := hd :: tl
          have hlast := cyclePerm_apply_last hd tl (horb ▸ hnd)
          change cyclePerm hdtl (hdtl[tl.length]'(by simp [hdtl])) = hd at hlast
          have hhd_eq : hd = x₀ := by
            have h0' := h0 (by rw [hlen]; exact hP1)
            simp only [horb, List.getElem_cons_zero] at h0'
            exact h0'
          have hcur_eq : hdtl[tl.length]'(by simp [hdtl]) = (σ ^ k) x₀ := by
            rw [← hget k hk]; simp [hdtl, horb, htl]
          rw [hcur_eq, hhd_eq] at hlast
          have hx_step : x₀ = σ ((σ ^ k) x₀) := by
            conv_lhs => rw [← hPeq, ← hk1', pow_succ', Equiv.Perm.mul_apply]
          exact hlast.trans hx_step
  have hclosed : ∀ y, y ∈ ol ↔ σ y ∈ ol := by
    intro y
    constructor
    · intro hy
      rw [← hagree y hy]
      exact cyclePerm_mem_of_mem hy
    · intro hsy
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hsy
      rw [hget k hk] at heq
      cases k with
      | zero =>
          have hy' : σ y = (σ ^ orbitPeriod σ x₀) x₀ := by simpa [hPeq] using heq.symm
          rw [show orbitPeriod σ x₀ = (orbitPeriod σ x₀ - 1) + 1 by omega,
            pow_succ', Equiv.Perm.mul_apply] at hy'
          have hyeq := σ.injective hy'
          rw [hyeq]
          exact (hget (orbitPeriod σ x₀ - 1) (by rw [hlen]; omega)) ▸ List.getElem_mem _
      | succ k' =>
          rw [pow_succ', Equiv.Perm.mul_apply] at heq
          have hyeq := σ.injective heq.symm
          rw [hyeq]
          exact (hget k' (by rw [hlen] at hk; omega)) ▸ List.getElem_mem _
  exact ⟨hnd, hlen, by rw [hlen]; exact hP1, hmem0, hhead, hagree, hclosed⟩

private theorem nodup_pair_unique {F : Type} {n m : Nat}
    (xs : List (BipEdge F n m)) (hnd : (xs.map fun e => (e.u, e.v)).Nodup)
    {a₁ a₂ : BipEdge F n m} (ha1 : a₁ ∈ xs) (ha2 : a₂ ∈ xs)
    (hp : (a₁.u, a₁.v) = (a₂.u, a₂.v)) : a₁ = a₂ := by
  induction xs with
  | nil => cases ha1
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hx, hxs⟩ := hnd
      rcases List.mem_cons.mp ha1 with rfl | h1 <;>
      rcases List.mem_cons.mp ha2 with rfl | h2
      · rfl
      · exact False.elim (hx (hp ▸ List.mem_map.mpr ⟨a₂, h2, rfl⟩))
      · exact False.elim (hx (hp.symm ▸ List.mem_map.mpr ⟨a₁, h1, rfl⟩))
      · exact ih hxs h1 h2

private theorem bipEdgeSgn_eq_of_mem {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) (he : e ∈ abpRawEdges A cs) :
    bipEdgeSgn (abpBipEdges A cs) (sideToFin e.u) (sideToFin e.v) = e.sgn := by
  have hsimp := abpBipEdges_simple A cs
  dsimp only [bipEdgeSgn]
  let eb : BipEdge F n (sideCard A.V A.edges.length cs.length) :=
    ⟨sideToFin e.u, sideToFin e.v, e.sgn, e.hsgn, e.label⟩
  have he_bip : eb ∈ abpBipEdges A cs := List.mem_map.mpr ⟨e, he, rfl⟩
  let p : BipEdge F n (sideCard A.V A.edges.length cs.length) → Bool :=
    fun e' => decide (e'.u = sideToFin e.u ∧ e'.v = sideToFin e.v)
  cases hf : (abpBipEdges A cs).find? p with
  | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf eb he_bip
      simp [p, eb] at hno
  | some e' =>
      have he'_mem := List.mem_of_find?_eq_some hf
      have he'_eq := of_decide_eq_true (List.find?_some (p := p) hf)
      have hsame := nodup_pair_unique (abpBipEdges A cs) hsimp he'_mem he_bip
        (Prod.ext he'_eq.1 he'_eq.2)
      rw [hsame]

/-- Unique matching edge label along any bipartite edge `(sideToFin e.u, sideToFin e.v)` in `abpBipEdges`. -/
theorem bipEdgeLabel_eq_of_mem {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) (he : e ∈ abpRawEdges A cs) :
    bipEdgeLabel (abpBipEdges A cs) (sideToFin e.u) (sideToFin e.v) = e.label := by
  have hsimp := abpBipEdges_simple A cs
  dsimp only [bipEdgeLabel]
  let eb : BipEdge F n (sideCard A.V A.edges.length cs.length) :=
    ⟨sideToFin e.u, sideToFin e.v, e.sgn, e.hsgn, e.label⟩
  have he_bip : eb ∈ abpBipEdges A cs := List.mem_map.mpr ⟨e, he, rfl⟩
  let pat : BipEdge F n (sideCard A.V A.edges.length cs.length) → Bool :=
    fun e' => decide (e'.u = sideToFin e.u ∧ e'.v = sideToFin e.v)
  cases hf : (abpBipEdges A cs).find? pat with
  | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf eb he_bip
      simp [pat, eb] at hno
  | some e' =>
      have he'_mem := List.mem_of_find?_eq_some hf
      have he'_eq := of_decide_eq_true (List.find?_some (p := pat) hf)
      have hsame := nodup_pair_unique (abpBipEdges A cs) hsimp he'_mem he_bip
        (Prod.ext he'_eq.1 he'_eq.2)
      rw [hsame]

/-- Every non-edge `(i, j)` in `abpBipEdges` evaluates `bipEdgeLabel` to `.const 0`. -/
theorem bipEdgeLabel_eq_zero_of_not_mem {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {i j : Fin (sideCard A.V A.edges.length cs.length)}
    (hno : ¬ ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = j) :
    bipEdgeLabel (abpBipEdges A cs) i j = .const 0 := by
  dsimp only [bipEdgeLabel]
  let pat : BipEdge F n (sideCard A.V A.edges.length cs.length) → Bool :=
    fun e => decide (e.u = i ∧ e.v = j)
  cases hf : (abpBipEdges A cs).find? pat with
  | none => rfl
  | some e =>
      exfalso
      have he_eq := of_decide_eq_true (List.find?_some (p := pat) hf)
      exact hno ⟨e, List.mem_of_find?_eq_some hf, he_eq.1, he_eq.2⟩

/-- Extracts the unique raw bipartite edge matched at slot `u` by valid permutation `σ`. -/
def rawEdgeOfPerm {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (u : SideSlot A.V A.edges.length cs.length) :
    { e : RawBipEdge F n A.V A.edges.length cs.length //
      e ∈ abpRawEdges A cs ∧ e.u = u ∧ e.v = finToSide (σ (sideToFin u)) } := by
  let h := hpres (sideToFin u)
  let p : RawBipEdge F n A.V A.edges.length cs.length → Bool :=
    fun e => decide (e.u = u ∧ e.v = finToSide (σ (sideToFin u)))
  have hsome : ∃ e, (abpRawEdges A cs).find? p = some e := by
    rcases h with ⟨eb, heb, heu, hev⟩
    rcases List.mem_map.mp heb with ⟨er, her, rfl⟩
    have hueq : er.u = u := (sideEquiv A.V A.edges.length cs.length).injective heu
    have hveq : er.v = finToSide (σ (sideToFin u)) := by
      dsimp only at hev; rw [← hev]; exact ((sideEquiv A.V A.edges.length cs.length).left_inv _).symm
    cases hf : (abpRawEdges A cs).find? p with
    | none =>
        exfalso
        have hn := List.find?_eq_none.mp hf er her
        simp [p, hueq, hveq] at hn
    | some e => exact ⟨e, rfl⟩
  cases hf : (abpRawEdges A cs).find? p with
  | none => exact False.elim (by rcases hsome with ⟨e, he⟩; rw [hf] at he; cases he)
  | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have hs := of_decide_eq_true (List.find?_some (p := p) hf)
      exact ⟨e, hm, hs.1, hs.2⟩

/-- Any valid matching forces `.back ↦ .v (V - 1)` and `.v 0 ↦ .back`. -/
theorem back_bridge_forced {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i) :
    σ (sideToFin .back) = sideToFin (.v ⟨A.V - 1, by have := A.hV; omega⟩) ∧
    σ (sideToFin (.v ⟨0, by have := A.hV; omega⟩)) = sideToFin .back := by
  have hV := A.hV
  let eqv := sideEquiv A.V A.edges.length cs.length
  let vLast : Fin A.V := ⟨A.V - 1, by omega⟩
  let vZero : Fin A.V := ⟨0, by omega⟩
  let uLast := finToSide (σ.symm (sideToFin (.v vLast)))
  obtain ⟨e1, he1, hu1, hv1⟩ := rawEdgeOfPerm A cs σ hpres uLast
  have hside_uLast : sideToFin uLast = σ.symm (sideToFin (.v vLast)) := eqv.right_inv _
  have hv1_eq : e1.v = .v vLast := by
    rw [hv1, hside_uLast, Equiv.apply_symm_apply]
    exact eqv.left_inv (.v vLast)
  have hu1_back : e1.u = .back := by
    cases rawEdgeGeom_of_mem A hcs he1 with
    | vloop v _ hv2 he =>
        rw [he.2] at hv1_eq
        have hvv := congrArg Fin.val (SideSlot.v.inj hv1_eq)
        dsimp only [vLast] at hvv; omega
    | back0 he => exact he.1
    | back1 he => rw [he.2] at hv1_eq; cases hv1_eq
    | back2 he => rw [he.2] at hv1_eq; cases hv1_eq
    | hex _ _ _ _ he => rw [he.2] at hv1_eq; cases hv1_eq
    | fanOut k u hu he =>
        rw [he.2] at hv1_eq
        have hek := A.wf _ (List.getElem_mem k.isLt)
        have hvv := congrArg Fin.val (SideSlot.v.inj hv1_eq)
        dsimp only [vLast] at hvv; omega
    | seg0Self _ he => rw [he.2] at hv1_eq; cases hv1_eq
    | vertSeg d k _ _ hvs =>
        have hy := hvs.2.2.2.2.2.1; have h12 := hvs.1; have hy4 := hvs.2.1
        rw [hv1_eq] at hy
        cases d <;> simp [slotPos] at hy <;> omega
    | seg1Self _ he => rw [he.2] at hv1_eq; cases hv1_eq
    | horizTrack k _ _ htr =>
        have hy := htr.2.2.2.2.1; have hy40 : 40 ≤ (edgeY k.val : Int) := by dsimp [edgeY]; omega
        rw [hv1_eq] at hy; simp [slotPos] at hy; omega
    | seg2Self _ he => rw [he.2] at hv1_eq; cases hv1_eq
    | seg3Self _ he => rw [he.2] at hv1_eq; cases hv1_eq
    | fanIn _ _ _ he => rw [he.2] at hv1_eq; cases hv1_eq
  have hback : σ (sideToFin .back) = sideToFin (.v vLast) := by
    have hfin := congrArg sideToFin (hu1.symm.trans hu1_back)
    rw [hside_uLast] at hfin
    calc σ (sideToFin .back) = σ (σ.symm (sideToFin (.v vLast))) := by rw [← hfin]
      _ = sideToFin (.v vLast) := Equiv.apply_symm_apply _ _
  let uBack := finToSide (σ.symm (sideToFin .back))
  obtain ⟨e2, he2, hu2, hv2⟩ := rawEdgeOfPerm A cs σ hpres uBack
  have hside_uBack : sideToFin uBack = σ.symm (sideToFin .back) := eqv.right_inv _
  have hv2_eq : e2.v = .back := by
    rw [hv2, hside_uBack, Equiv.apply_symm_apply]
    exact eqv.left_inv .back
  have hu2_v0 : e2.u = .v vZero := by
    cases rawEdgeGeom_of_mem A hcs he2 with
    | vloop _ _ _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | back0 he => rw [he.2] at hv2_eq; cases hv2_eq
    | back1 he =>
        exfalso
        have hfin := congrArg sideToFin (hu2.symm.trans he.1)
        rw [hside_uBack] at hfin
        have hsb : σ (sideToFin .back) = sideToFin .back :=
          (congrArg σ hfin.symm).trans (Equiv.apply_symm_apply _ _)
        have hcontra : SideSlot.v vLast = SideSlot.back := eqv.injective (hback.symm.trans hsb)
        cases hcontra
    | back2 he => exact he.1
    | hex _ _ _ _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | fanOut _ _ _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | seg0Self _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | vertSeg d k _ _ hvs =>
        have hy := hvs.2.2.2.2.2.1; have h12 := hvs.1; have hy4 := hvs.2.1
        rw [hv2_eq] at hy
        cases d <;> simp [slotPos] at hy <;> omega
    | seg1Self _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | horizTrack k _ _ htr =>
        have hy := htr.2.2.2.2.1; have hy40 : 40 ≤ (edgeY k.val : Int) := by dsimp [edgeY]; omega
        rw [hv2_eq] at hy; simp [slotPos] at hy
    | seg2Self _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | seg3Self _ he => rw [he.2] at hv2_eq; cases hv2_eq
    | fanIn _ _ _ he => rw [he.2] at hv2_eq; cases hv2_eq
  refine ⟨hback, ?_⟩
  have hfin := congrArg sideToFin (hu2.symm.trans hu2_v0)
  rw [hside_uBack] at hfin
  calc σ (sideToFin (.v vZero)) = σ (σ.symm (sideToFin .back)) := by rw [← hfin]
    _ = sideToFin .back := Equiv.apply_symm_apply _ _

/-! ## Section 2: Strict DAG Rank (`dagRank`) Along Non-Loop Non-Hex Edges -/

private def xBase {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    SideSlot A.V A.edges.length cs.length → Nat
  | .v idx => idx.val * vertStride A.edges.length
  | .back => 0
  | .hex c _ => crossX A (cs[c.val]'(c.isLt))
  | .seg k s => if s.val < 2 then edgeXp A k else edgeXq A k

private def subRank {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    SideSlot A.V A.edges.length cs.length → Nat
  | .v _ => 0
  | .back => 0
  | .hex c _ =>
      let cr := cs[c.val]'(c.isLt)
      if cr.isDrop then A.edges.length + 1 - cr.i.val else cr.i.val + 1
  | .seg _ s => if s.val = 1 ∨ s.val = 3 then A.edges.length + 2 else 0

/-- Strict topological rank decreasing along non-back, non-loop, external bipartite edges. -/
def dagRank {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length))
    (s : SideSlot A.V A.edges.length cs.length) : Nat :=
  xBase A cs s * (A.edges.length + 4) + subRank A cs s

private theorem subRank_le_add_two {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (s : SideSlot A.V A.edges.length cs.length) :
    subRank A cs s ≤ A.edges.length + 2 := by
  cases s with
  | v _ => simp [subRank]
  | back => simp [subRank]
  | hex c p =>
      dsimp only [subRank]
      have hlt : cs[c.val].i.val < A.edges.length := cs[c.val].i.isLt
      split_ifs <;> omega
  | seg k s' =>
      dsimp only [subRank]
      split_ifs <;> omega

private theorem dagRank_lt_of_xBase_lt {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length))
    {s₁ s₂ : SideSlot A.V A.edges.length cs.length}
    (hx : xBase A cs s₁ < xBase A cs s₂) :
    dagRank A cs s₁ < dagRank A cs s₂ := by
  dsimp only [dagRank]
  have h1 := subRank_le_add_two A cs s₁
  have hm : (xBase A cs s₁ + 1) * (A.edges.length + 4) ≤
      xBase A cs s₂ * (A.edges.length + 4) := Nat.mul_le_mul_right _ hx
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

private theorem dagRank_lt_of_xBase_eq {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length))
    {s₁ s₂ : SideSlot A.V A.edges.length cs.length}
    (hx : xBase A cs s₁ = xBase A cs s₂) (hs : subRank A cs s₁ < subRank A cs s₂) :
    dagRank A cs s₁ < dagRank A cs s₂ := by
  dsimp only [dagRank]; rw [hx]; omega

private theorem dagRank_hex_const {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (a b : Fin 3) :
    dagRank A cs (.hex c a) = dagRank A cs (.hex c b) := rfl

private theorem crossDesc_inj_of_k_drop_i_local {E : Nat} {cs' : List (CrossDesc E)}
    (hnd : cs'.Nodup) {c₁ c₂ : Fin cs'.length}
    (hi : cs'[c₁.val].i = cs'[c₂.val].i)
    (hk : cs'[c₁.val].k = cs'[c₂.val].k) (hd : cs'[c₁.val].isDrop = cs'[c₂.val].isDrop) :
    c₁ = c₂ := by
  refine (List.nodup_iff_injective_getElem.mp hnd) ?_
  dsimp only
  cases h1 : cs'[c₁.val] with | mk i₁ k₁ d₁ hi₁ =>
  cases h2 : cs'[c₂.val] with | mk i₂ k₂ d₂ hi₂ =>
  rw [h1] at hi hk hd
  rw [h2] at hi hk hd
  dsimp only at hi hk hd
  subst hi; subst hk; subst hd
  rfl

private theorem hex_eq_of_dagRank_eq {F : Type} {n : Nat} (A : NormABP F n)
    {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {c₁ c₂ : Fin cs.length} {a b : Fin 3}
    (hr : dagRank A cs (.hex c₁ a) = dagRank A cs (.hex c₂ b)) : c₁ = c₂ := by
  have hs1 := subRank_le_add_two A cs (.hex c₁ a)
  have hs2 := subRank_le_add_two A cs (.hex c₂ b)
  have hdiv : dagRank A cs (.hex c₁ a) / (A.edges.length + 4) = xBase A cs (.hex c₁ a) := by
    dsimp only [dagRank]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < A.edges.length + 4),
      Nat.div_eq_of_lt (by omega)]
    omega
  have hdiv2 : dagRank A cs (.hex c₂ b) / (A.edges.length + 4) = xBase A cs (.hex c₂ b) := by
    dsimp only [dagRank]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < A.edges.length + 4),
      Nat.div_eq_of_lt (by omega)]
    omega
  have hx : xBase A cs (.hex c₁ a) = xBase A cs (.hex c₂ b) := by
    rw [← hdiv, hr, hdiv2]
  have hs : subRank A cs (.hex c₁ a) = subRank A cs (.hex c₂ b) := by
    dsimp only [dagRank] at hr; rw [hx] at hr; omega
  dsimp only [xBase] at hx
  rw [crossX_eq_portX, crossX_eq_portX] at hx
  have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) = (cs[c₂.val].isDrop, cs[c₂.val].k) := by
    by_contra hne
    have hsep := portX_sep A _ _ _ _ hne
    omega
  obtain ⟨hd, hk⟩ := Prod.mk.inj hport
  have hi : cs[c₁.val].i = cs[c₂.val].i := by
    dsimp only [subRank] at hs
    rw [hd] at hs
    have hi1 : cs[c₁.val].i.val < A.edges.length := cs[c₁.val].i.isLt
    have hi2 : cs[c₂.val].i.val < A.edges.length := cs[c₂.val].i.isLt
    cases hdr : cs[c₂.val].isDrop <;> simp [hdr] at hs <;> exact Fin.ext (by omega)
  exact crossDesc_inj_of_k_drop_i_local (hcs ▸ normCrossings_nodup A) hi hk hd

private theorem vertSeg_slot_spec {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {d : Bool} {k : Fin A.edges.length} {yLo yHi : Int}
    (hvs : VertSegInfo A cs e d k yLo yHi) (isW : Bool)
    (sw : SideSlot A.V A.edges.length cs.length)
    (hsw : (isW = false ∧ sw = e.u) ∨ (isW = true ∧ sw = e.v)) :
    xBase A cs sw = portX A d k ∧
    12 ≤ (slotPos A cs isW sw).y ∧
    (slotPos A cs isW sw).y ≤ (edgeY k.val : Int) - 1 ∧
    ((sw = (if d then .seg k 3 else .seg k 0) ∧
        subRank A cs sw = (if d then A.edges.length + 2 else 0) ∧
        (slotPos A cs isW sw).y = 12) ∨
     (sw = (if d then .seg k 2 else .seg k 1) ∧
        subRank A cs sw = (if d then 0 else A.edges.length + 2) ∧
        (slotPos A cs isW sw).y = (edgeY k.val : Int) - 1) ∨
     (∃ c : Fin cs.length, sw = .hex c 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = d ∧
        subRank A cs sw = (if d then A.edges.length + 1 - cs[c.val].i.val else cs[c.val].i.val + 1) ∧
        (crossY A cs[c.val] : Int) - 3 ≤ (slotPos A cs isW sw).y ∧
        (slotPos A cs isW sw).y ≤ (crossY A cs[c.val] : Int) + 3)) := by
  have h1 := hvs.1; have h4 := hvs.2.1; have h3 := hvs.2.2.1
  have hxu := hvs.2.2.2.1; have hxv := hvs.2.2.2.2.1; have hy := hvs.2.2.2.2.2.1
  have hy_bounds : 12 ≤ (slotPos A cs isW sw).y ∧ (slotPos A cs isW sw).y ≤ (edgeY k.val : Int) - 1 ∧
      (slotPos A cs isW sw).x = portX A d k := by
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;> simp at hy <;> refine ⟨?_, ?_, ?_⟩ <;>
      first | exact hxu | exact hxv | omega
  refine ⟨?_, hy_bounds.1, hy_bounds.2.1, ?_⟩
  · have hx := hy_bounds.2.2
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k', s', rfl, hs03, _⟩ |
      ⟨_, ⟨k', s', rfl, hs12, _⟩ | ⟨c, p, rfl⟩⟩
    · omega
    · omega
    · have hport : (decide (s'.val ≥ 2), k') = (d, k) := by
        by_contra hne
        have hsep := portX_sep A _ _ _ _ hne
        rcases hs03 with h0 | h3
        · have hs0 : s' = 0 := Fin.ext h0; subst hs0
          have hxs : ∀ w, (slotPos A cs w (.seg k' 0)).x = edgeXp A k' := fun w => by cases w <;> rfl
          have hp : portX A (decide ((0 : Fin 4).val ≥ 2)) k' = edgeXp A k' := rfl
          have := hxs isW; rw [this] at hx; rw [hp] at hsep; omega
        · have hs3 : s' = 3 := Fin.ext h3; subst hs3
          have hxs : ∀ w, (slotPos A cs w (.seg k' 3)).x = edgeXq A k' := fun w => by cases w <;> rfl
          have hp : portX A (decide ((3 : Fin 4).val ≥ 2)) k' = edgeXq A k' := rfl
          have := hxs isW; rw [this] at hx; rw [hp] at hsep; omega
      obtain ⟨hd, rfl⟩ := Prod.mk.inj hport
      rcases hs03 with h0 | h3
      · have hs0 : s' = 0 := Fin.ext h0; subst hs0
        have hdec : decide ((0 : Fin 4).val ≥ 2) = false := rfl
        rw [hdec] at hd
        have hdf : d = false := hd.symm
        subst hdf; simp [xBase, portX]
      · have hs3 : s' = 3 := Fin.ext h3; subst hs3
        have hdec : decide ((3 : Fin 4).val ≥ 2) = true := rfl
        rw [hdec] at hd
        have hdt : d = true := hd.symm
        subst hdt; simp [xBase, portX]
    · have hx_eq : (slotPos A cs isW (.seg k' s')).x = portX A d k := hx
      rcases hs12 with h1' | h2'
      · have hs1 : s' = 1 := Fin.ext h1'; subst hs1
        have hport : (false, k') = (d, k) := by
          by_contra hne
          have hsep := portX_sep A _ _ _ _ hne
          cases isW
          · have hxs : (slotPos A cs false (.seg k' 1)).x = edgeXp A k' := rfl
            have hp : portX A false k' = edgeXp A k' := rfl
            omega
          · have hxs : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
            have hp : portX A false k' = edgeXp A k' := rfl
            omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        simp [xBase, portX]
      · have hs2 : s' = 2 := Fin.ext h2'; subst hs2
        have hport : (true, k') = (d, k) := by
          by_contra hne
          have hsep := portX_sep A _ _ _ _ hne
          cases isW
          · have hxs : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
            have hp : portX A true k' = edgeXq A k' := rfl
            omega
          · have hxs : (slotPos A cs true (.seg k' 2)).x = edgeXq A k' := rfl
            have hp : portX A true k' = edgeXq A k' := rfl
            omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        simp [xBase, portX]
    · obtain ⟨_, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p isW d k hx
      dsimp only [xBase]
      rw [crossX_eq_portX, hck, hcd]
  · have hx := hy_bounds.2.2
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k', s', rfl, hs03, h10 | h12⟩ |
      ⟨_, ⟨k', s', rfl, hs12, _⟩ | ⟨c, p, rfl⟩⟩
    · omega
    · omega
    · exfalso; omega
    · have hport : (decide (s'.val ≥ 2), k') = (d, k) := by
        by_contra hne
        have hsep := portX_sep A _ _ _ _ hne
        rcases hs03 with h0 | h3
        · have hs0 : s' = 0 := Fin.ext h0; subst hs0
          have hxs : ∀ w, (slotPos A cs w (.seg k' 0)).x = edgeXp A k' := fun w => by cases w <;> rfl
          have hp : portX A (decide ((0 : Fin 4).val ≥ 2)) k' = edgeXp A k' := rfl
          have := hxs isW; rw [this] at hx; rw [hp] at hsep; omega
        · have hs3 : s' = 3 := Fin.ext h3; subst hs3
          have hxs : ∀ w, (slotPos A cs w (.seg k' 3)).x = edgeXq A k' := fun w => by cases w <;> rfl
          have hp : portX A (decide ((3 : Fin 4).val ≥ 2)) k' = edgeXq A k' := rfl
          have := hxs isW; rw [this] at hx; rw [hp] at hsep; omega
      obtain ⟨hd, rfl⟩ := Prod.mk.inj hport
      left
      rcases hs03 with h0 | h3
      · have hs0 : s' = 0 := Fin.ext h0; subst hs0
        have hdec : decide ((0 : Fin 4).val ≥ 2) = false := rfl
        rw [hdec] at hd
        have hdf : d = false := hd.symm
        subst hdf; exact ⟨rfl, rfl, h12⟩
      · have hs3 : s' = 3 := Fin.ext h3; subst hs3
        have hdec : decide ((3 : Fin 4).val ≥ 2) = true := rfl
        rw [hdec] at hd
        have hdt : d = true := hd.symm
        subst hdt; exact ⟨rfl, rfl, h12⟩
    · right; left
      rcases hs12 with h1' | h2'
      · have hs1 : s' = 1 := Fin.ext h1'; subst hs1
        have hport : (false, k') = (d, k) := by
          by_contra hne
          have hsep := portX_sep A _ _ _ _ hne
          cases isW
          · have hxs : (slotPos A cs false (.seg k' 1)).x = edgeXp A k' := rfl
            have hp : portX A false k' = edgeXp A k' := rfl
            omega
          · have hxs : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
            have hp : portX A false k' = edgeXp A k' := rfl
            omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hy_eq : (slotPos A cs isW (.seg k' 1)).y = (edgeY k'.val : Int) - 1 := by
          cases isW
          · rfl
          · exfalso
            have hxs : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
            have hp : portX A false k' = edgeXp A k' := rfl
            omega
        exact ⟨rfl, rfl, hy_eq⟩
      · have hs2 : s' = 2 := Fin.ext h2'; subst hs2
        have hport : (true, k') = (d, k) := by
          by_contra hne
          have hsep := portX_sep A _ _ _ _ hne
          cases isW
          · have hxs : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
            have hp : portX A true k' = edgeXq A k' := rfl
            omega
          · have hxs : (slotPos A cs true (.seg k' 2)).x = edgeXq A k' := rfl
            have hp : portX A true k' = edgeXq A k' := rfl
            omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hy_eq : (slotPos A cs isW (.seg k' 2)).y = (edgeY k'.val : Int) - 1 := by
          cases isW
          · exfalso
            have hxs : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
            have hp : portX A true k' = edgeXq A k' := rfl
            omega
          · rfl
        exact ⟨rfl, rfl, hy_eq⟩
    · right; right
      obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p isW d k hx
      have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
      have hbox := slotPos_hex_box A cs isW c 1
      dsimp only at hbox
      exact ⟨c, rfl, hck, hcd, by dsimp [subRank]; rw [hcd], hbox.2.2.1, hbox.2.2.2.1⟩

private theorem horizTrack_slot_xBase {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {k : Fin A.edges.length} {xLo xHi : Int}
    (htr : HorizTrackInfo A cs e k xLo xHi) :
    (xBase A cs e.v : Int) + 2 ≤ xLo ∧ xHi + 2 ≤ (xBase A cs e.u : Int) := by
  have hyu := htr.2.2.2.1; have hyv := htr.2.2.2.2.1
  have hxv := htr.2.2.2.2.2.1; have hxu := htr.2.2.2.2.2.2.1
  have hy40 : 40 ≤ (edgeY k.val : Int) := by dsimp [edgeY]; omega
  constructor
  · rcases slotPos_y_trichotomy A cs true e.v with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h10 | h12⟩ |
      ⟨_, ⟨k', s', hv, hs12, _⟩ | ⟨c, p, hv⟩⟩
    · omega
    · omega
    · omega
    · omega
    · rcases hs12 with h1' | h2'
      · have hs1 : s' = 1 := Fin.ext h1'; subst hs1
        rw [hv] at hxv ⊢
        have hpx : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
        have hxb : xBase A cs (.seg k' 1) = edgeXp A k' := rfl
        omega
      · have hs2 : s' = 2 := Fin.ext h2'; subst hs2
        exfalso; rw [hv] at hyv
        have hpy : (slotPos A cs true (.seg k' 2)).y = (edgeY k'.val : Int) - 1 := rfl
        rw [hpy] at hyv
        by_cases hk : k' = k
        · subst hk; omega
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt <;>
            have := edgeY_lt_add_20 _ _ ‹_› <;> omega
    · rw [hv] at hxv ⊢
      obtain ⟨hp0, _⟩ := hex_y_zero_of_eq_edgeY A cs c p true k (hv ▸ hyv)
      have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
      rw [slotPos_hex_eq_add] at hxv
      have hlp : (hexLocalPt cs[c.val].isDrop true 0).1 = 3 := rfl
      dsimp only [xBase] at *; rw [hlp] at hxv; omega
  · rcases slotPos_y_trichotomy A cs false e.u with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h10 | h12⟩ |
      ⟨_, ⟨k', s', hu, hs12, _⟩ | ⟨c, p, hu⟩⟩
    · omega
    · omega
    · omega
    · omega
    · rcases hs12 with h1' | h2'
      · have hs1 : s' = 1 := Fin.ext h1'; subst hs1
        exfalso; rw [hu] at hyu
        have hpy : (slotPos A cs false (.seg k' 1)).y = (edgeY k'.val : Int) - 1 := rfl
        rw [hpy] at hyu
        by_cases hk : k' = k
        · subst hk; omega
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt <;>
            have := edgeY_lt_add_20 _ _ ‹_› <;> omega
      · have hs2 : s' = 2 := Fin.ext h2'; subst hs2
        rw [hu] at hxu ⊢
        have hpx : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
        have hxb : xBase A cs (.seg k' 2) = edgeXq A k' := rfl
        omega
    · rw [hu] at hxu ⊢
      obtain ⟨hp0, _⟩ := hex_y_zero_of_eq_edgeY A cs c p false k (hu ▸ hyu)
      have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
      rw [slotPos_hex_eq_add] at hxu
      have hlp : (hexLocalPt cs[c.val].isDrop false 0).1 = -3 := rfl
      dsimp only [xBase] at *; rw [hlp] at hxu; omega

private theorem rawEdge_dagRank_lt {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e : RawBipEdge F n A.V A.edges.length cs.length} (he : e ∈ abpRawEdges A cs)
    (hnb : e.u ≠ .back ∧ e.v ≠ .back) (hns : e.u ≠ e.v)
    (hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b)) :
    dagRank A cs e.v < dagRank A cs e.u := by
  cases rawEdgeGeom_of_mem A hcs he with
  | vloop _ _ _ h => exact absurd (h.1.trans h.2.symm) hns
  | back0 h => exact absurd h.1 hnb.1
  | back1 h => exact absurd h.1 hnb.1
  | back2 h => exact absurd h.2 hnb.2
  | hex c a b _ h => exact absurd h (hnh c a b)
  | seg0Self _ h => exact absurd (h.1.trans h.2.symm) hns
  | seg1Self _ h => exact absurd (h.1.trans h.2.symm) hns
  | seg2Self _ h => exact absurd (h.1.trans h.2.symm) hns
  | seg3Self _ h => exact absurd (h.1.trans h.2.symm) hns
  | fanOut k u hu h =>
      rw [h.1, h.2]
      refine dagRank_lt_of_xBase_lt A cs ?_
      have hx0 : xBase A cs (.seg k 0) = edgeXp A k := rfl
      have hxv : xBase A cs (.v u) = u.val * vertStride A.edges.length := rfl
      rw [hx0, hxv, hu]
      dsimp only [edgeXp, vertStride]; omega
  | fanIn k v hv h =>
      have hek := A.wf _ (List.getElem_mem k.isLt)
      have hv1 : 1 ≤ A.edges[k.val].v := by omega
      have hmul : A.edges[k.val].v * vertStride A.edges.length =
          (A.edges[k.val].v - 1) * vertStride A.edges.length + vertStride A.edges.length := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv1]
      have hk_lt : k.val < A.edges.length := k.isLt
      rw [h.1, h.2]
      refine dagRank_lt_of_xBase_lt A cs ?_
      have hx3 : xBase A cs (.seg k 3) = edgeXq A k := rfl
      have hxv : xBase A cs (.v v) = v.val * vertStride A.edges.length := rfl
      rw [hx3, hxv, hv]
      dsimp only [edgeXq, vertStride] at hmul ⊢
      omega
  | horizTrack k xLo xHi htr =>
      have hx := horizTrack_slot_xBase htr
      have hxlt := htr.2.1
      exact dagRank_lt_of_xBase_lt A cs (by omega)
  | vertSeg d k yLo yHi hvs =>
      have hnod_cs : cs.Nodup := hcs ▸ normCrossings_nodup A
      obtain ⟨hxu, hyu1, hyu2, hcu⟩ := vertSeg_slot_spec hvs false e.u (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨hxv, hyv1, hyv2, hcv⟩ := vertSeg_slot_spec hvs true e.v (Or.inr ⟨rfl, rfl⟩)
      have hyuv := hvs.2.2.2.2.2.1
      have hylt := hvs.2.1
      refine dagRank_lt_of_xBase_eq A cs (hxv.trans hxu.symm) ?_
      cases d with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hyuv hcu hcv
          have hy_lt : (slotPos A cs true e.v).y + 4 ≤ (slotPos A cs false e.u).y := by omega
          rcases hcv with ⟨_, hsv, hyv⟩ | ⟨_, hsv, hyv⟩ | ⟨c₂, hv2, hk2, hd2, hsv, hyv1', hyv2'⟩ <;>
          rcases hcu with ⟨_, hsu, hyu⟩ | ⟨_, hsu, hyu⟩ | ⟨c₁, hu1, hk1, hd1, hsu, hyu1', hyu2'⟩
          · omega
          · rw [hsv, hsu]; omega
          · rw [hsv, hsu]; have := cs[c₁.val].i.isLt; omega
          · omega
          · omega
          · have hci := cs[c₁.val].hik; rw [hk1] at hci
            have hgap := edgeY_lt_add_20 _ _ hci
            dsimp only [crossY] at hyu2'; omega
          · have hy40 : 40 ≤ (crossY A cs[c₂.val] : Int) := by dsimp [crossY, edgeY]; omega
            omega
          · rw [hsv, hsu]; omega
          · by_cases hceq : c₁ = c₂
            · subst hceq; exact absurd ⟨hu1, hv2⟩ (hnh c₁ 1 1)
            · have hne_i : cs[c₂.val].i.val ≠ cs[c₁.val].i.val := fun heq => hceq
                (crossDesc_inj_of_k_drop_i_local hnod_cs (Fin.ext heq.symm)
                  (hk1.trans hk2.symm) (hd1.trans hd2.symm))
              have hy_order : cs[c₂.val].i.val < cs[c₁.val].i.val := by
                by_contra hnot
                have hgt : cs[c₁.val].i.val < cs[c₂.val].i.val := by omega
                have hgap := edgeY_lt_add_20 _ _ hgt
                dsimp only [crossY] at hyv1' hyu2'; omega
              rw [hsv, hsu]; omega
      | true =>
          simp only [↓reduceIte] at hyuv hcu hcv
          have hy_lt : (slotPos A cs false e.u).y + 4 ≤ (slotPos A cs true e.v).y := by omega
          rcases hcv with ⟨_, hsv, hyv⟩ | ⟨_, hsv, hyv⟩ | ⟨c₂, hv2, hk2, hd2, hsv, hyv1', hyv2'⟩ <;>
          rcases hcu with ⟨_, hsu, hyu⟩ | ⟨_, hsu, hyu⟩ | ⟨c₁, hu1, hk1, hd1, hsu, hyu1', hyu2'⟩
          · omega
          · omega
          · have hy40 : 40 ≤ (crossY A cs[c₁.val] : Int) := by dsimp [crossY, edgeY]; omega
            omega
          · rw [hsv, hsu]; omega
          · omega
          · rw [hsv, hsu]; have := cs[c₁.val].i.isLt; omega
          · rw [hsv, hsu]; have := cs[c₂.val].i.isLt; omega
          · have hci := cs[c₂.val].hik; rw [hk2] at hci
            have hgap := edgeY_lt_add_20 _ _ hci
            dsimp only [crossY] at hyv2'; omega
          · by_cases hceq : c₁ = c₂
            · subst hceq; exact absurd ⟨hu1, hv2⟩ (hnh c₁ 1 1)
            · have hne_i : cs[c₁.val].i.val ≠ cs[c₂.val].i.val := fun heq => hceq
                (crossDesc_inj_of_k_drop_i_local hnod_cs (Fin.ext heq)
                  (hk1.trans hk2.symm) (hd1.trans hd2.symm))
              have hy_order : cs[c₁.val].i.val < cs[c₂.val].i.val := by
                by_contra hnot
                have hgt : cs[c₂.val].i.val < cs[c₁.val].i.val := by omega
                have hgap := edgeY_lt_add_20 _ _ hgt
                dsimp only [crossY] at hyv2' hyu1'; omega
              rw [hsv, hsu]; omega

/-! ## Section 3: Orbit Decomposition & Kasteleyn Sign Consistency (`abpBipEdges_kasteleyn`) -/

private theorem mem_orbitList_iff_pow {m : Nat} (σ : Equiv.Perm (Fin m)) (x₀ y : Fin m) :
    y ∈ orbitList σ x₀ ↔ ∃ k : Nat, (σ ^ k) x₀ = y := by
  constructor
  · intro hy
    rw [orbitList, List.mem_map] at hy
    rcases hy with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    have ⟨hP1, _, hPeq, _⟩ := orbitPeriod_spec σ x₀
    have hq : ∀ q : Nat, (σ ^ (q * orbitPeriod σ x₀)) x₀ = x₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
          rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hPeq, ih]
    have hmod : (σ ^ k) x₀ = (σ ^ (k % orbitPeriod σ x₀)) x₀ := by
      conv_lhs => rw [← Nat.mod_add_div k (orbitPeriod σ x₀)]
      rw [pow_add, Equiv.Perm.mul_apply, mul_comm (orbitPeriod σ x₀) _, hq]
    rw [hmod, orbitList, List.mem_map]
    exact ⟨k % orbitPeriod σ x₀, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩

private theorem orbitList_mem_symm {m : Nat} (σ : Equiv.Perm (Fin m)) {a b : Fin m}
    (h : a ∈ orbitList σ b) : b ∈ orbitList σ a := by
  obtain ⟨k, hk⟩ := (mem_orbitList_iff_pow σ b a).mp h
  have ⟨hP1, _, hPeq, _⟩ := orbitPeriod_spec σ b
  have hq : ∀ q : Nat, (σ ^ (q * orbitPeriod σ b)) b = b := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hPeq, ih]
  have hmul : k ≤ (k + 1) * orbitPeriod σ b := by
    have : k ≤ (k + 1) * 1 := by omega
    exact le_trans this (Nat.mul_le_mul_left (k + 1) hP1)
  rw [mem_orbitList_iff_pow]
  refine ⟨(k + 1) * orbitPeriod σ b - k, ?_⟩
  rw [← hk, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmul, hq]

private theorem local_chainCrossings_mem_u {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 : SideSlot V E C) (ls : List (Fin C))
    {e : RawBipEdge F n V E C} (he : e ∈ (chainCrossings pPort w0 ls).1) :
    ∃ c ∈ ls, e.u = .hex c pPort ∧
      ((∃ c' ∈ ls, e.v = .hex c' pPort) ∨ e.v = w0) ∧
      e.sgn = 1 ∧ e.label = .const 1 := by
  induction ls generalizing w0 with
  | nil => simp [chainCrossings] at he
  | cons c cs ih =>
      dsimp only [chainCrossings] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact ⟨c, List.mem_cons_self, rfl, Or.inr rfl, rfl, rfl⟩
      · obtain ⟨c', hc', hu, hv, hs, hl⟩ := ih (.hex c pPort) hrest
        refine ⟨c', List.mem_cons_of_mem c hc', hu, ?_, hs, hl⟩
        rcases hv with ⟨c'', hc'', hv'⟩ | hv'
        · exact Or.inl ⟨c'', List.mem_cons_of_mem c hc'', hv'⟩
        · exact Or.inl ⟨c, List.mem_cons_self, hv'⟩

private theorem local_chainCrossings_end_mem {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 : SideSlot V E C) (ls : List (Fin C)) :
    (chainCrossings (F := F) (n := n) pPort w0 ls).2 = w0 ∨
    ∃ c ∈ ls, (chainCrossings (F := F) (n := n) pPort w0 ls).2 = .hex c pPort := by
  induction ls generalizing w0 with
  | nil => left; rfl
  | cons a as ih =>
      dsimp only [chainCrossings]
      rcases ih (.hex a pPort) with h | ⟨c, hc, h⟩
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem a hc, h⟩

private theorem chainCrossings_hex_ne_same {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) :
    ∀ (wStart : SideSlot V E C) (ls : List (Fin C)),
      ls.Nodup → (∀ c ∈ ls, ∀ p', wStart ≠ .hex c p') →
      ∀ e ∈ (chainCrossings (F := F) (n := n) pPort wStart ls).1,
        ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b)
  | _, [], _, _, _, he, _, _, _ => by simp [chainCrossings] at he
  | wStart, c₀ :: cs', hnd, hw, e, he, c, a, b => by
      obtain ⟨hc0, hcs'⟩ := List.nodup_cons.mp hnd
      dsimp only [chainCrossings] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · rintro ⟨hu, hv⟩
        have hc_eq : c₀ = c := (SideSlot.hex.inj hu).1
        subst hc_eq
        exact hw c₀ List.mem_cons_self b hv
      · exact chainCrossings_hex_ne_same pPort (.hex c₀ pPort) cs' hcs'
          (fun c' hc' p' heq => hc0 ((SideSlot.hex.inj heq).1 ▸ hc')) e hrest c a b

/-- Left inverse `finToSide (sideToFin s) = s`. -/
theorem finToSide_sideToFin {V E C : Nat} (s : SideSlot V E C) :
    finToSide (sideToFin s) = s :=
  (sideEquiv V E C).left_inv s

/-- Right inverse `sideToFin (finToSide x) = x`. -/
theorem sideToFin_finToSide {V E C : Nat} (x : Fin (sideCard V E C)) :
    sideToFin (finToSide x) = x :=
  (sideEquiv V E C).right_inv x

/-- Injectivity of `sideToFin`. -/
theorem sideToFin_inj {V E C : Nat} {a b : SideSlot V E C}
    (h : sideToFin a = sideToFin b) : a = b :=
  (sideEquiv V E C).injective h

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split_ifs; rfl

/-- Decides whether two `SideSlot` values belong to the same crossing hexagon `c`. -/
def sameHex {V E C : Nat} : SideSlot V E C → SideSlot V E C → Bool
  | .hex c₁ _, .hex c₂ _ => c₁ == c₂
  | _, _ => false

/-- Equivalence between `sameHex s₁ s₂ = true` and sharing the same crossing index `c`. -/
theorem sameHex_iff {V E C : Nat} (s₁ s₂ : SideSlot V E C) :
    sameHex s₁ s₂ = true ↔ ∃ c a b, s₁ = .hex c a ∧ s₂ = .hex c b := by
  cases s₁ <;> cases s₂ <;> simp [sameHex]
  exact eq_comm

private def sideState {V E C : Nat} : SideSlot V E C → Bool
  | .v _ => false
  | .back => false
  | .seg _ s => decide (s.val = 1 ∨ s.val = 3)
  | .hex _ p => decide (p.val = 1)

private def phiSgn {V E C : Nat} (s : SideSlot V E C) : Int :=
  if sideState s then -1 else 1

private def isHexSlot {V E C : Nat} : SideSlot V E C → Bool
  | .hex _ _ => true
  | _ => false

private def edgeTerm {V E C : Nat} (u v : SideSlot V E C) : Int :=
  if isHexSlot v then phiSgn u * phiSgn v else - (phiSgn u * phiSgn v)

private def isVOrBack {V E C : Nat} : SideSlot V E C → Bool
  | .v _ => true
  | .back => true
  | _ => false

/-- Crossing-port restriction, label, and sign characterization for edges of `abpRawEdges`. -/
theorem rawEdge_hex_and_sgn {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length} (he : e ∈ abpRawEdges A cs) :
    ((∃ c a, e.u = .hex c a ∧ ∀ b, e.v ≠ .hex c b) →
      ∃ c a, e.u = .hex c a ∧ a.val < 2 ∧ e.sgn = 1 ∧ e.label = .const 1) ∧
    ((∃ c b, e.v = .hex c b ∧ ∀ a, e.u ≠ .hex c a) →
      ∃ c b, e.v = .hex c b ∧ b.val < 2 ∧ e.sgn = 1 ∧ e.label = .const 1) ∧
    ((∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b)) → e.u ≠ e.v →
      edgeTerm e.u e.v = (if isVOrBack e.v then -1 else 1)) ∧
    (e.sgn =
      if (∃ v : Fin A.V, 1 ≤ v.val ∧ v.val ≤ A.V - 2 ∧ e.u = .v v ∧ e.v = .v v) then -1
      else if (e.u = .back ∧ e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩) then (-1 : Int) ^ A.V
      else if (∃ c : Fin cs.length, e.u = .hex c 2 ∧ e.v = .hex c 2) then -1
      else 1) := by
  have hneg : ∀ V : Nat, (if V % 2 = 0 then (1 : Int) else -1) = (-1 : Int) ^ V := by
    intro V
    rcases Nat.even_or_odd V with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm : (k + k) % 2 = 0 := by omega
      rw [hm, ite_t rfl, ← two_mul, pow_mul]
      norm_num
    · have hm : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [ite_f hm, pow_add, pow_mul]
      norm_num
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k, hk⟩)
  · split_ifs at hv with h12
    · cases Option.some.inj hv
      refine ⟨(fun ⟨c, a, hu, _⟩ => by cases hu), (fun ⟨c, b, hv', _⟩ => by cases hv'),
        (fun _ hne => absurd rfl hne), ?_⟩
      rw [ite_t ⟨v, h12.1, h12.2, rfl, rfl⟩]
  · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
      (fun _ _ => rfl), ?_⟩
    dsimp only
    conv_rhs =>
      rw [ite_f (by rintro ⟨_, _, _, h, _⟩; cases h), ite_t (And.intro rfl rfl)]
    exact hneg A.V
  · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
      (fun _ hne => absurd rfl hne), ?_⟩
    dsimp only
    conv_rhs =>
      rw [ite_f (by rintro ⟨_, _, _, h, _⟩; cases h),
        ite_f (by rintro ⟨_, h⟩; cases h),
        ite_f (by rintro ⟨_, h, _⟩; cases h)]
  · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
      (fun _ _ => rfl), ?_⟩
    dsimp only
    conv_rhs =>
      rw [ite_f (by rintro ⟨_, _, _, _, h⟩; cases h),
        ite_f (by rintro ⟨h, _⟩; cases h),
        ite_f (by rintro ⟨_, h, _⟩; cases h)]
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨(fun ⟨c', a, hu, hv⟩ => False.elim (hv _ (by rw [(SideSlot.hex.inj hu).1]))),
        (fun ⟨c', b, hv, hu⟩ => False.elim (hu _ (by rw [(SideSlot.hex.inj hv).1]))),
        (fun hnh _ => False.elim (hnh c _ _ ⟨rfl, rfl⟩)), ?_⟩
      simp [SideSlot.hex.injEq]
  · have hr_nd : (riserCrossIdxs A cs k).Nodup := (List.nodup_finRange _).filter _
    have ht_nd : (trackCrossIdxs A cs k).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
    have hd_nd : (dropCrossIdxs A cs k).Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
    dsimp only [wireEdgesOfEdge] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ _ => rfl), ?_⟩
      simp
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ hne => absurd rfl hne), ?_⟩
      simp
    · obtain ⟨c, _, hu, hv, hs, hl⟩ := local_chainCrossings_mem_u 1 (.seg k 0) _ h_r
      have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) :=
        chainCrossings_hex_ne_same 1 (.seg k 0) (riserCrossIdxs A cs k) hr_nd
          (fun _ _ _ h => by cases h) e h_r
      refine ⟨(fun ⟨c', a, hu', _⟩ => ?_), (fun ⟨c', b, hv', _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rw [hu] at hu'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hu'
        exact ⟨c, 1, hu, by omega, hs, hl⟩
      · rcases hv with ⟨c'', _, hv''⟩ | hv''
        · rw [hv''] at hv'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hv'
          exact ⟨c'', 1, hv'', by omega, hs, hl⟩
        · rw [hv''] at hv'; cases hv'
      · rcases hv with ⟨c', _, hv''⟩ | hv'' <;> rw [hu, hv''] <;> rfl
      · rw [ite_f (by rintro ⟨_, _, _, h, _⟩; rw [hu] at h; cases h),
          ite_f (by rintro ⟨h, _⟩; rw [hu] at h; cases h),
          ite_f (by
            rintro ⟨c', hu', hv'⟩; rw [hu] at hu'
            obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu'
            exact hnh c 1 2 ⟨hu, hv'⟩)]
        exact hs
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨c, b, hv, _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 0)
            (riserCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · dsimp only at hv; rw [hend] at hv; cases hv
        · dsimp only at hv; rw [hend] at hv; obtain ⟨hc', rfl⟩ := SideSlot.hex.inj hv; subst hc'
          exact ⟨c', 1, hend, by omega, rfl, rfl⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 0)
            (riserCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · change edgeTerm (.seg k 1) _ = _; rw [hend]; rfl
        · change edgeTerm (.seg k 1) _ = _; rw [hend]; rfl
      · simp
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ hne => absurd rfl hne), ?_⟩
      simp
    · obtain ⟨c, _, hu, hv, hs, hl⟩ := local_chainCrossings_mem_u 0 (.seg k 1) _ h_t
      have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) :=
        chainCrossings_hex_ne_same 0 (.seg k 1) (trackCrossIdxs A cs k) ht_nd
          (fun _ _ _ h => by cases h) e h_t
      refine ⟨(fun ⟨c', a, hu', _⟩ => ?_), (fun ⟨c', b, hv', _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rw [hu] at hu'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hu'
        exact ⟨c, 0, hu, by omega, hs, hl⟩
      · rcases hv with ⟨c'', _, hv''⟩ | hv''
        · rw [hv''] at hv'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hv'
          exact ⟨c'', 0, hv'', by omega, hs, hl⟩
        · rw [hv''] at hv'; cases hv'
      · rcases hv with ⟨c', _, hv''⟩ | hv'' <;> rw [hu, hv''] <;> rfl
      · rw [ite_f (by rintro ⟨_, _, _, h, _⟩; rw [hu] at h; cases h),
          ite_f (by rintro ⟨h, _⟩; rw [hu] at h; cases h),
          ite_f (by
            rintro ⟨c', hu', hv'⟩; rw [hu] at hu'
            obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu'
            exact hnh c 0 2 ⟨hu, hv'⟩)]
        exact hs
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨c, b, hv, _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 0 (.seg k 1)
            (trackCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · dsimp only at hv; rw [hend] at hv; cases hv
        · dsimp only at hv; rw [hend] at hv; obtain ⟨hc', rfl⟩ := SideSlot.hex.inj hv; subst hc'
          exact ⟨c', 0, hend, by omega, rfl, rfl⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 0 (.seg k 1)
            (trackCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · change edgeTerm (.seg k 2) _ = _; rw [hend]; rfl
        · change edgeTerm (.seg k 2) _ = _; rw [hend]; rfl
      · simp
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ hne => absurd rfl hne), ?_⟩
      simp
    · obtain ⟨c, _, hu, hv, hs, hl⟩ := local_chainCrossings_mem_u 1 (.seg k 2) _ h_d
      have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) :=
        chainCrossings_hex_ne_same 1 (.seg k 2) (dropCrossIdxs A cs k) hd_nd
          (fun _ _ _ h => by cases h) e h_d
      refine ⟨(fun ⟨c', a, hu', _⟩ => ?_), (fun ⟨c', b, hv', _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rw [hu] at hu'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hu'
        exact ⟨c, 1, hu, by omega, hs, hl⟩
      · rcases hv with ⟨c'', _, hv''⟩ | hv''
        · rw [hv''] at hv'; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hv'
          exact ⟨c'', 1, hv'', by omega, hs, hl⟩
        · rw [hv''] at hv'; cases hv'
      · rcases hv with ⟨c', _, hv''⟩ | hv'' <;> rw [hu, hv''] <;> rfl
      · rw [ite_f (by rintro ⟨_, _, _, h, _⟩; rw [hu] at h; cases h),
          ite_f (by rintro ⟨h, _⟩; rw [hu] at h; cases h),
          ite_f (by
            rintro ⟨c', hu', hv'⟩; rw [hu] at hu'
            obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu'
            exact hnh c 1 2 ⟨hu, hv'⟩)]
        exact hs
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨c, b, hv, _⟩ => ?_), (fun _ _ => ?_), ?_⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 2)
            (dropCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · dsimp only at hv; rw [hend] at hv; cases hv
        · dsimp only at hv; rw [hend] at hv; obtain ⟨hc', rfl⟩ := SideSlot.hex.inj hv; subst hc'
          exact ⟨c', 1, hend, by omega, rfl, rfl⟩
      · rcases local_chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 2)
            (dropCrossIdxs A cs k) with hend | ⟨c', _, hend⟩
        · change edgeTerm (.seg k 3) _ = _; rw [hend]; rfl
        · change edgeTerm (.seg k 3) _ = _; rw [hend]; rfl
      · simp
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ hne => absurd rfl hne), ?_⟩
      simp
    · refine ⟨(fun ⟨_, _, h, _⟩ => by cases h), (fun ⟨_, _, h, _⟩ => by cases h),
        (fun _ _ => rfl), ?_⟩
      simp

private theorem hex_two_stays_internal {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    sameHex (.hex c (2 : Fin 3)) (finToSide (σ (sideToFin (.hex c (2 : Fin 3))))) = true := by
  obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (.hex c 2)
  rw [← hv]
  by_cases hsh : sameHex (.hex c 2) e.v = true
  · exact hsh
  · exfalso
    have hnb : ∀ b, e.v ≠ .hex c b := fun b hev => hsh (by rw [hev]; simp [sameHex])
    obtain ⟨c', a, hua, ha2, _⟩ := (rawEdge_hex_and_sgn A cs he).1 ⟨c, 2, hu, hnb⟩
    rw [hu] at hua
    obtain ⟨_, rfl⟩ := SideSlot.hex.inj hua
    omega

/-- Slots outside the `.back` orbit are fixed points or intra-crossing permutation steps. -/
theorem non_main_stays_same_or_hex {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (x : Fin (sideCard A.V A.edges.length cs.length))
    (hx : x ∉ orbitList σ (sideToFin .back)) :
    finToSide (σ x) = finToSide x ∨ sameHex (finToSide x) (finToSide (σ x)) = true := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hne, hns⟩ := hnot
  have hnb : ∀ y ∈ orbitList σ x, y ≠ sideToFin .back := fun y hy heq => by
    rw [heq] at hy
    exact hx (orbitList_mem_symm σ hy)
  have hstep : ∀ y ∈ orbitList σ x,
      dagRank A cs (finToSide (σ y)) ≤ dagRank A cs (finToSide y) := by
    intro y hy
    obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide y)
    have hr : sideToFin (finToSide y) = y := sideToFin_finToSide y
    rw [hr] at hv
    by_cases heq : e.u = e.v
    · rw [hu, hv] at heq; rw [heq]
    · by_cases hsh : sameHex e.u e.v = true
      · obtain ⟨c, a, b, hua, hvb⟩ := (sameHex_iff _ _).mp hsh
        rw [hu] at hua; rw [hv] at hvb
        rw [hua, hvb, dagRank_hex_const]
      · have hne_b : e.u ≠ .back ∧ e.v ≠ .back := by
          have hy1 : y ≠ sideToFin .back := hnb y hy
          have hsy_mem := ((orbitList_props σ x).2.2.2.2.2.2 y).mp hy
          have hy2 : σ y ≠ sideToFin .back := hnb (σ y) hsy_mem
          constructor <;> intro h <;> [apply hy1; apply hy2]
          · rw [← hr, ← hu, h]
          · rw [← sideToFin_finToSide (σ y), ← hv, h]
        have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) := fun c a b h =>
          hsh ((sameHex_iff _ _).mpr ⟨c, a, b, h⟩)
        have hlt := rawEdge_dagRank_lt A hcs he hne_b heq hnh
        rw [hu, hv] at hlt; exact le_of_lt hlt
  have hstrict : dagRank A cs (finToSide (σ x)) < dagRank A cs (finToSide x) := by
    obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide x)
    have hr : sideToFin (finToSide x) = x := sideToFin_finToSide x
    rw [hr] at hv
    have hx_mem : x ∈ orbitList σ x := (orbitList_props σ x).2.2.2.1
    have hne_b : e.u ≠ .back ∧ e.v ≠ .back := by
      have hy1 : x ≠ sideToFin .back := hnb x hx_mem
      have hsy_mem := ((orbitList_props σ x).2.2.2.2.2.2 x).mp hx_mem
      have hy2 : σ x ≠ sideToFin .back := hnb (σ x) hsy_mem
      constructor <;> intro h <;> [apply hy1; apply hy2]
      · rw [← hr, ← hu, h]
      · rw [← sideToFin_finToSide (σ x), ← hv, h]
    have hne' : e.u ≠ e.v := fun h => hne (by rw [hu, hv] at h; exact h.symm)
    have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) := fun c a b h => by
      rw [hu, hv] at h
      exact hns ((sameHex_iff _ _).mpr ⟨c, a, b, h⟩)
    have hlt := rawEdge_dagRank_lt A hcs he hne_b hne' hnh
    rw [hu, hv] at hlt; exact hlt
  have hmono : ∀ k : Nat, 1 ≤ k →
      dagRank A cs (finToSide ((σ ^ k) x)) ≤ dagRank A cs (finToSide (σ x)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => simp
        | succ k =>
            have ih' := ih (by omega)
            have hmem : (σ ^ (k + 1)) x ∈ orbitList σ x :=
              (mem_orbitList_iff_pow σ x _).mpr ⟨k + 1, rfl⟩
            have hs := hstep _ hmem
            rw [pow_succ', Equiv.Perm.mul_apply]
            omega
  obtain ⟨hP1, _, hPeq, _⟩ := orbitPeriod_spec σ x
  have hfinal := hmono (orbitPeriod σ x) hP1
  rw [hPeq] at hfinal
  omega

/-- Endpoints and `dagRank` monotonicity along the `.back` orbit list. -/
theorem mainList_props {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i) :
    let ml := orbitList σ (sideToFin .back)
    3 ≤ ml.length ∧
    (∀ h0 : 0 < ml.length, ml[0]'h0 = sideToFin .back) ∧
    (∀ h1 : 1 < ml.length, ml[1]'h1 = sideToFin (.v ⟨A.V - 1, by have := A.hV; omega⟩)) ∧
    (∀ hl : 0 < ml.length, ml[ml.length - 1]'(Nat.sub_lt hl Nat.one_pos) =
      sideToFin (.v ⟨0, by have := A.hV; omega⟩)) ∧
    (∀ (i j : Nat) (_hi : 1 ≤ i) (hij : i ≤ j) (hj : j < ml.length),
      dagRank A cs (finToSide (ml[j]'hj)) ≤
        dagRank A cs (finToSide (ml[i]'(by omega)))) ∧
    (∀ (i j : Nat) (_hi : 1 ≤ i) (hij : i < j) (hj : j < ml.length),
      (∃ (t : Nat) (_ht1 : i ≤ t) (ht2 : t < j),
        sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'(by omega))) = false) →
      dagRank A cs (finToSide (ml[j]'hj)) <
        dagRank A cs (finToSide (ml[i]'(by omega)))) := by
  intro ml
  have hV := A.hV
  let vLast : Fin A.V := ⟨A.V - 1, by omega⟩
  let vZero : Fin A.V := ⟨0, by omega⟩
  obtain ⟨hback0, hback2⟩ := back_bridge_forced A hcs σ hpres
  obtain ⟨hnd, hlen, h1, hmem0, hhead, _, hclosed⟩ := orbitList_props σ (sideToFin .back)
  have hget : ∀ (k : Nat) (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) :=
    fun k hk => by simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  have hvLast_mem : sideToFin (.v vLast) ∈ ml := by
    rw [← hback0]; exact (hclosed _).mp hmem0
  have hvZero_mem : sideToFin (.v vZero) ∈ ml := by
    exact (hclosed _).mpr (by rw [hback2]; exact hmem0)
  have h3 : 3 ≤ ml.length := by
    have hsub : ([sideToFin .back, sideToFin (.v vLast), sideToFin (.v vZero)] :
        List (Fin (sideCard A.V A.edges.length cs.length))).length ≤ ml.length := by
      refine List.Subperm.length_le (List.Nodup.subperm ?_ ?_)
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          constructor
          · intro h; have h' := sideToFin_inj h; cases h'
          · intro h; have h' := sideToFin_inj h; cases h'
        · simp only [List.mem_singleton]
          intro h; have := congrArg Fin.val (SideSlot.v.inj (sideToFin_inj h))
          dsimp only [vLast, vZero] at this; omega
      · intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    exact le_trans (by simp) hsub
  have hm0 : ∀ h0 : 0 < ml.length, ml[0]'h0 = sideToFin .back := fun h0 => by
    rw [hget 0 h0]; rfl
  have hm1 : ∀ h1' : 1 < ml.length, ml[1]'h1' = sideToFin (.v vLast) := fun h1' => by
    rw [hget 1 h1', pow_one, hback0]
  have hml : ∀ hl : 0 < ml.length,
      ml[ml.length - 1]'(Nat.sub_lt hl Nat.one_pos) = sideToFin (.v vZero) := fun hl => by
    rw [hget _ (Nat.sub_lt hl Nat.one_pos)]
    obtain ⟨_, _, hPeq, _⟩ := orbitPeriod_spec σ (sideToFin .back)
    have hP_pos : 1 ≤ orbitPeriod σ (sideToFin .back) := by omega
    have heq : σ ((σ ^ (ml.length - 1)) (sideToFin .back)) = sideToFin .back := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ',
        show ml.length - 1 + 1 = orbitPeriod σ (sideToFin .back) by rw [hlen]; omega]
      exact hPeq
    exact σ.injective (heq.trans hback2.symm)
  have hstep : ∀ t (ht : 1 ≤ t) (ht1 : t + 1 < ml.length),
      (sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'ht1)) = true ∧
        dagRank A cs (finToSide (ml[t + 1]'ht1)) = dagRank A cs (finToSide (ml[t]'(by omega)))) ∨
      (sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'ht1)) = false ∧
        dagRank A cs (finToSide (ml[t + 1]'ht1)) < dagRank A cs (finToSide (ml[t]'(by omega)))) := by
    intro t ht ht1
    have ht_lt : t < ml.length := by omega
    have hnxt : ml[t + 1]'ht1 = σ (ml[t]'ht_lt) := by
      rw [hget (t + 1) ht1, hget t ht_lt, pow_succ', Equiv.Perm.mul_apply]
    have hnb1 : ml[t]'ht_lt ≠ sideToFin .back := by
      intro heq
      have h0eq : (⟨t, ht_lt⟩ : Fin ml.length) = ⟨0, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (heq.trans (hm0 (by omega)).symm)
      have hval := congrArg Fin.val h0eq; dsimp only at hval; omega
    have hnb2 : ml[t + 1]'ht1 ≠ sideToFin .back := by
      intro heq
      have h0eq : (⟨t + 1, ht1⟩ : Fin ml.length) = ⟨0, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (heq.trans (hm0 (by omega)).symm)
      have hval := congrArg Fin.val h0eq; dsimp only at hval; omega
    have hne : ml[t]'ht_lt ≠ ml[t + 1]'ht1 := by
      intro heq
      have hteq : (⟨t, ht_lt⟩ : Fin ml.length) = ⟨t + 1, ht1⟩ :=
        List.nodup_iff_injective_getElem.mp hnd heq
      have hval := congrArg Fin.val hteq; dsimp only at hval; omega
    by_cases hsh : sameHex (finToSide (ml[t]'ht_lt)) (finToSide (ml[t + 1]'ht1)) = true
    · left
      obtain ⟨c, a, b, ha, hb⟩ := (sameHex_iff _ _).mp hsh
      exact ⟨hsh, by rw [ha, hb, dagRank_hex_const]⟩
    · right
      have hshf : sameHex (finToSide (ml[t]'ht_lt)) (finToSide (ml[t + 1]'ht1)) = false := by
        cases h' : sameHex (finToSide (ml[t]'ht_lt)) (finToSide (ml[t + 1]'ht1)) with
        | false => rfl
        | true => exact absurd h' hsh
      refine ⟨hshf, ?_⟩
      obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide (ml[t]'ht_lt))
      have hhr : sideToFin (finToSide (ml[t]'ht_lt)) = ml[t]'ht_lt := sideToFin_finToSide _
      rw [hhr, ← hnxt] at hv
      have he_nb : e.u ≠ .back ∧ e.v ≠ .back := ⟨(fun h => hnb1 (by rw [← hhr, ← hu, h])),
        (fun h => hnb2 (by rw [← sideToFin_finToSide (ml[t + 1]'ht1), ← hv, h]))⟩
      have he_ne : e.u ≠ e.v := fun h => hne (by
        have h1 := congrArg sideToFin (hu.symm.trans (h.trans hv))
        rw [hhr, sideToFin_finToSide] at h1; exact h1)
      have he_nh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) := fun c a b ⟨h1, h2⟩ =>
        hsh ((sameHex_iff _ _).mpr ⟨c, a, b, hu ▸ h1, hv ▸ h2⟩)
      have hlt := rawEdge_dagRank_lt A hcs he he_nb he_ne he_nh
      rw [hu, hv] at hlt; exact hlt
  have hle_diff : ∀ d i (hi : 1 ≤ i) (hid : i + d < ml.length),
      dagRank A cs (finToSide (ml[i + d]'hid)) ≤ dagRank A cs (finToSide (ml[i]'(by omega))) := by
    intro d; induction d with
    | zero => intro _ _ _; exact le_rfl
    | succ d ih =>
        intro i hi hid
        have h1 := ih i hi (by omega)
        rcases hstep (i + d) (by omega) hid with ⟨_, heq⟩ | ⟨_, hlt⟩
        · exact (le_of_eq heq).trans h1
        · exact (le_of_lt hlt).trans h1
  refine ⟨h3, hm0, hm1, hml, (fun i j hi hij hj => ?_), (fun i j hi hij hj ⟨t, ht1, ht2, hsh⟩ => ?_)⟩
  · have heq := hle_diff (j - i) i hi (by omega)
    simpa [Nat.add_sub_cancel' hij] using heq
  · have h1 := hle_diff (t - i) i hi (by omega)
    have h2 : dagRank A cs (finToSide (ml[t + 1]'(by omega))) <
        dagRank A cs (finToSide (ml[t]'(by omega))) := by
      rcases hstep t (by omega) (by omega) with ⟨ht, _⟩ | ⟨_, hlt⟩
      · rw [ht] at hsh; cases hsh
      · exact hlt
    have h3' := hle_diff (j - (t + 1)) (t + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel' ht1, Nat.add_sub_cancel' (show t + 1 ≤ j by omega)] at h1 h3'
    exact lt_of_le_of_lt h3' (lt_of_lt_of_le h2 h1)

private theorem mainList_hex_contiguous {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    let ml := orbitList σ (sideToFin .back)
    ∀ {i j : Nat} (hi : i < ml.length) (hj : j < ml.length) (_hij : i ≤ j) {a b : Fin 3},
      finToSide (ml[i]'hi) = .hex c a →
      finToSide (ml[j]'hj) = .hex c b →
      ∀ t (ht : i ≤ t ∧ t ≤ j), ∃ p : Fin 3, finToSide (ml[t]'(by omega)) = .hex c p := by
  intro ml i j hi hj hij a b ha hb
  obtain ⟨_, hm0, _, _, _, hstrict⟩ := mainList_props A hcs σ hpres
  have hi1 : 1 ≤ i := by
    by_contra hlt
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hm0 (by omega), finToSide_sideToFin] at ha
    cases ha
  have hall_sh : ∀ t (ht1 : i ≤ t) (ht2 : t < j),
      sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'(by omega))) = true := by
    intro t ht1 ht2
    by_contra hf
    have hf' : sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'(by omega))) = false := by
      cases h : sameHex (finToSide (ml[t]'(by omega))) (finToSide (ml[t + 1]'(by omega))) with
      | false => rfl
      | true => exact absurd h hf
    have hlt := hstrict i j hi1 (by omega) hj ⟨t, ht1, ht2, hf'⟩
    rw [ha, hb, dagRank_hex_const A cs c b a] at hlt
    omega
  intro t ⟨ht1, ht2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  induction d with
  | zero => exact ⟨a, by simpa using ha⟩
  | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega) (by omega)
      have hsh := hall_sh (i + d) (by omega) (by omega)
      rw [hp] at hsh
      rcases (sameHex_iff _ _).mp hsh with ⟨c', a', b', h1, h2⟩
      obtain ⟨rfl, _⟩ := SideSlot.hex.inj h1
      exact ⟨b', by simpa [Nat.add_assoc] using h2⟩

private theorem hex_visit_window {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    let ml := orbitList σ (sideToFin .back)
    (∀ p : Fin 3, sideToFin (.hex c p) ∉ ml) ∨
    ∃ (iMin iMax : Nat) (qIn pOut : Fin 3),
      ∃ (hiMin : iMin < ml.length) (hiMax : iMax < ml.length),
      1 < iMin ∧ iMin ≤ iMax ∧ iMax + 1 < ml.length ∧
      qIn.val < 2 ∧ pOut.val < 2 ∧
      finToSide (ml[iMin]'hiMin) = .hex c qIn ∧
      finToSide (ml[iMax]'hiMax) = .hex c pOut ∧
      (∀ t (ht : t < ml.length), (∃ p, finToSide (ml[t]'ht) = .hex c p) ↔ iMin ≤ t ∧ t ≤ iMax) ∧
      sameHex (.hex c pOut) (finToSide (σ (sideToFin (.hex c pOut)))) = false ∧
      sameHex (finToSide (ml[iMin - 1]'(by omega))) (.hex c qIn) = false := by
  classical
  intro ml
  have hml_get_eq : ∀ {a b : Nat} (ha : a < ml.length) (hb : b < ml.length),
      a = b → ml[a]'ha = ml[b]'hb := fun _ _ h => by subst h; rfl
  obtain ⟨h3, hm0, hm1, hml, _, _⟩ := mainList_props A hcs σ hpres
  have hget : ∀ (k : Nat) (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) :=
    fun k hk => by simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  by_cases hvis : ∃ p : Fin 3, sideToFin (.hex c p) ∈ ml
  · right
    let P : Nat → Prop := fun t => ∃ ht : t < ml.length, ∃ p, finToSide (ml[t]'ht) = .hex c p
    have hex_P : ∃ t, P t := by
      rcases hvis with ⟨p, hp⟩
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hp
      exact ⟨t, ht, p, by rw [hteq, finToSide_sideToFin]⟩
    let iMin := Nat.find hex_P
    obtain ⟨hiMin_lt, qIn, hqIn⟩ := Nat.find_spec hex_P
    have hiMin_gt1 : 1 < iMin := by
      by_contra hle
      have h01 : iMin = 0 ∨ iMin = 1 := by omega
      rcases h01 with h0 | h1
      · have h0v := hml_get_eq hiMin_lt (by omega) h0
        have h' := hqIn; rw [h0v, hm0 (by omega), finToSide_sideToFin] at h'; cases h'
      · have h1v := hml_get_eq hiMin_lt (by omega) h1
        have h' := hqIn; rw [h1v, hm1 (by omega), finToSide_sideToFin] at h'; cases h'
    let Q : Nat → Prop := fun d => d < ml.length ∧
      let t := ml.length - 1 - d
      ∃ ht : t < ml.length, ∃ p, finToSide (ml[t]'ht) = .hex c p
    have hex_Q : ∃ d, Q d := ⟨ml.length - 1 - iMin, by omega, by omega, qIn, by
      simpa [show ml.length - 1 - (ml.length - 1 - iMin) = iMin by omega] using hqIn⟩
    let dMin := Nat.find hex_Q
    obtain ⟨hdMin_lt, hiMax_lt, pOut, hpOut⟩ := Nat.find_spec hex_Q
    let iMax := ml.length - 1 - dMin
    have hiMax_lt_last : iMax + 1 < ml.length := by
      by_contra hge
      have heq : iMax = ml.length - 1 := by omega
      have hmaxv := hml_get_eq hiMax_lt (by omega) heq
      have h' := hpOut
      rw [hmaxv, hml (by omega), finToSide_sideToFin] at h'
      cases h'
    have hiMin_le_iMax : iMin ≤ iMax :=
      Nat.find_min' hex_P ⟨hiMax_lt, pOut, hpOut⟩
    have hiff : ∀ t (ht : t < ml.length), (∃ p, finToSide (ml[t]'ht) = .hex c p) ↔ iMin ≤ t ∧ t ≤ iMax := by
      intro t ht
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨Nat.find_min' hex_P ⟨ht, p, hp⟩, ?_⟩
        have hd : dMin ≤ ml.length - 1 - t := Nat.find_min' hex_Q ⟨by omega, by
          have hrev := hml_get_eq (show ml.length - 1 - (ml.length - 1 - t) < ml.length by omega) ht
            (by omega)
          exact ⟨by omega, p, hrev ▸ hp⟩⟩
        change t ≤ ml.length - 1 - dMin
        omega
      · rintro ⟨ht1, ht2⟩
        exact mainList_hex_contiguous A hcs σ hpres c hiMin_lt hiMax_lt hiMin_le_iMax hqIn hpOut t ⟨ht1, ht2⟩
    have hprev_out : ¬ ∃ p, finToSide (ml[iMin - 1]'(by omega)) = .hex c p := by
      intro hcon
      have hle := (hiff (iMin - 1) (by omega)).mp hcon
      omega
    have hnext_out : ¬ ∃ p, finToSide (ml[iMax + 1]'hiMax_lt_last) = .hex c p := by
      intro hcon
      have hle := (hiff (iMax + 1) hiMax_lt_last).mp hcon
      omega
    have hstep_prev : σ (ml[iMin - 1]'(by omega)) = ml[iMin]'hiMin_lt := by
      have hpow_eq : iMin = (iMin - 1) + 1 := by omega
      conv_rhs => rw [hget iMin hiMin_lt, hpow_eq, pow_succ', Equiv.Perm.mul_apply]
      rw [← hget (iMin - 1) (by omega)]
    have hstep_next : σ (ml[iMax]'hiMax_lt) = ml[iMax + 1]'hiMax_lt_last := by
      rw [hget iMax hiMax_lt, hget (iMax + 1) hiMax_lt_last, pow_succ', Equiv.Perm.mul_apply]
    have hsh_in : sameHex (finToSide (ml[iMin - 1]'(by omega))) (.hex c qIn) = false := by
      cases hsh : sameHex (finToSide (ml[iMin - 1]'(by omega))) (.hex c qIn)
      · rfl
      · exfalso
        rcases (sameHex_iff _ _).mp hsh with ⟨c', a', b', h1, h2⟩
        obtain ⟨rfl, _⟩ := SideSlot.hex.inj h2
        exact hprev_out ⟨a', h1⟩
    have hsh_out : sameHex (.hex c pOut) (finToSide (σ (sideToFin (.hex c pOut)))) = false := by
      have hsin : sideToFin (.hex c pOut) = ml[iMax]'hiMax_lt := by
        rw [← hpOut, sideToFin_finToSide]
      rw [hsin, hstep_next]
      cases hsh : sameHex (.hex c pOut) (finToSide (ml[iMax + 1]'hiMax_lt_last))
      · rfl
      · exfalso
        rcases (sameHex_iff _ _).mp hsh with ⟨c', a', b', h1, h2⟩
        obtain ⟨rfl, _⟩ := SideSlot.hex.inj h1
        exact hnext_out ⟨b', h2⟩
    have hqIn2 : qIn.val < 2 := by
      obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide (ml[iMin - 1]'(by omega)))
      have hhr : sideToFin (finToSide (ml[iMin - 1]'(by omega))) = ml[iMin - 1]'(by omega) :=
        sideToFin_finToSide _
      rw [hhr, hstep_prev, hqIn] at hv
      have hno : ∀ a, e.u ≠ .hex c a := fun a hua => by
        rw [hu] at hua; exact hprev_out ⟨a, hua⟩
      obtain ⟨c', b, hvb, hb2, _⟩ := (rawEdge_hex_and_sgn A cs he).2.1 ⟨c, qIn, hv, hno⟩
      rw [hv] at hvb; obtain ⟨_, rfl⟩ := SideSlot.hex.inj hvb; exact hb2
    have hpOut2 : pOut.val < 2 := by
      obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (.hex c pOut)
      have hno : ∀ b, e.v ≠ .hex c b := fun b hvb => by
        rw [hv] at hvb
        have : sameHex (.hex c pOut) (finToSide (σ (sideToFin (.hex c pOut)))) = true :=
          (sameHex_iff _ _).mpr ⟨c, pOut, b, rfl, hvb⟩
        rw [hsh_out] at this; cases this
      obtain ⟨c', a, hua, ha2, _⟩ := (rawEdge_hex_and_sgn A cs he).1 ⟨c, pOut, hu, hno⟩
      rw [hu] at hua; obtain ⟨_, rfl⟩ := SideSlot.hex.inj hua; exact ha2
    exact ⟨iMin, iMax, qIn, pOut, hiMin_lt, hiMax_lt, hiMin_gt1, hiMin_le_iMax, hiMax_lt_last,
      hqIn2, hpOut2, hqIn, hpOut, hiff, hsh_out, hsh_in⟩
  · left
    push Not at hvis
    exact hvis

private theorem hex_non_exit_stays {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) (p : Fin 3)
    (hne : sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back) ∨
      sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = true) :
    ∃ b : Fin 3, finToSide (σ (sideToFin (.hex c p))) = .hex c b := by
  rcases hne with hnot | hsh
  · rcases non_main_stays_same_or_hex A hcs σ hpres (sideToFin (.hex c p)) hnot with heq | hsh
    · rw [finToSide_sideToFin] at heq; exact ⟨p, heq⟩
    · rw [finToSide_sideToFin] at hsh
      rcases (sameHex_iff _ _).mp hsh with ⟨c', a', b', h1, h2⟩
      obtain ⟨rfl, _⟩ := SideSlot.hex.inj h1
      exact ⟨b', h2⟩
  · rcases (sameHex_iff _ _).mp hsh with ⟨c', a', b', h1, h2⟩
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj h1
    exact ⟨b', h2⟩

private theorem permFin3_cases (f : Equiv.Perm (Fin 3)) :
    f = 1 ∨ f = Equiv.swap 0 1 ∨ f = Equiv.swap 0 2 ∨ f = Equiv.swap 1 2 ∨
    f = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ f = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have fin3_ext : ∀ g : Equiv.Perm (Fin 3), f 0 = g 0 → f 1 = g 1 → f 2 = g 2 → f = g := by
    intro g h0 h1 h2
    ext x
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  rcases (show f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 by omega) with h0 | h0 | h0 <;>
  rcases (show f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 by omega) with h1 | h1 | h1 <;>
  rcases (show f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 by omega) with h2 | h2 | h2
  all_goals first
    | exact absurd (f.injective (h0.trans h1.symm)) (by decide)
    | exact absurd (f.injective (h0.trans h2.symm)) (by decide)
    | exact absurd (f.injective (h1.trans h2.symm)) (by decide)
    | (left; exact fin3_ext 1 h0 h1 h2)
    | (right; left; exact fin3_ext (Equiv.swap 0 1) h0 h1 h2)
    | (right; right; left; exact fin3_ext (Equiv.swap 0 2) h0 h1 h2)
    | (right; right; right; left; exact fin3_ext (Equiv.swap 1 2) h0 h1 h2)
    | (right; right; right; right; left; exact fin3_ext (Equiv.swap 0 1 * Equiv.swap 1 2) h0 h1 h2)
    | (right; right; right; right; right; exact fin3_ext (Equiv.swap 1 2 * Equiv.swap 0 1) h0 h1 h2)

/-- Port sign convention (`-1` on port `1`, `+1` on ports `0, 2`) for crossing `Fin 3`. -/
def hexSgn (p : Fin 3) : Int :=
  if p.val = 1 then -1 else 1

private theorem hexFin3_kasteleyn (f : Equiv.Perm (Fin 3)) :
    ((∀ p : Fin 3, p ≠ 2 → f p ≠ p) →
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) = 1) ∧
    (∀ qIn pOut : Fin 3, qIn.val < 2 → pOut.val < 2 → f pOut = qIn →
      (∀ p : Fin 3, p ≠ pOut → p ≠ 2 → f p ≠ p) →
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) =
        - (hexSgn qIn * hexSgn pOut)) := by
  have hs01 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : Int) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have hs02 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : Int) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have hs12 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : Int) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have hcase : ∀ p : Fin 3, p.val < 2 → p = 0 ∨ p = 1 := fun p hp => by omega
  rcases permFin3_cases f with rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro h; exact absurd rfl (h 0 (by decide))
    · intro qIn pOut _ hp _ hoth
      rcases hcase pOut hp with rfl | rfl
      · exact absurd rfl (hoth 1 (by decide) (by decide))
      · exact absurd rfl (hoth 0 (by decide) (by decide))
  · constructor
    · intro _
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      rw [hs01, h2]; norm_num
    · intro qIn pOut hq hp hfp hoth
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have h01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
      have h01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      rcases hcase pOut hp with rfl | rfl <;> rcases hcase qIn hq with rfl | rfl
      · exact absurd hfp (by decide)
      · rw [hs01, h2]; simp [hexSgn]
      · rw [hs01, h2]; simp [hexSgn]
      · exact absurd hfp (by decide)
  · constructor
    · intro h; exact absurd rfl (h 1 (by decide))
    · intro qIn pOut hq hp hfp hoth
      rcases hcase pOut hp with rfl | rfl <;> rcases hcase qIn hq with rfl | rfl
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
      · have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
        rw [hs02, h2]; simp [hexSgn]
  · constructor
    · intro h; exact absurd rfl (h 0 (by decide))
    · intro qIn pOut hq hp hfp hoth
      rcases hcase pOut hp with rfl | rfl <;> rcases hcase qIn hq with rfl | rfl
      · have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        rw [hs12, h2]; simp [hexSgn]
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
  · constructor
    · intro _
      have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
      rw [map_mul, Units.val_mul, hs01, hs12, h2]
      simp
    · intro qIn pOut hq hp hfp hoth
      have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
      rcases hcase pOut hp with rfl | rfl <;> rcases hcase qIn hq with rfl | rfl
      · exact absurd hfp (by decide)
      · rw [map_mul, Units.val_mul, hs01, hs12, h2]
        simp [hexSgn]
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
  · constructor
    · intro _
      have h2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
      rw [map_mul, Units.val_mul, hs01, hs12, h2]
      simp
    · intro qIn pOut hq hp hfp hoth
      have h2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
      rcases hcase pOut hp with rfl | rfl <;> rcases hcase qIn hq with rfl | rfl
      · exact absurd hfp (by decide)
      · exact absurd hfp (by decide)
      · rw [map_mul, Units.val_mul, hs01, hs12, h2]
        simp [hexSgn]
      · exact absurd hfp (by decide)

/-- Lifts a `Fin 3` crossing permutation on hexagon `c` to the full vertex set. -/
def liftHex {V E C : Nat} (c : Fin C) (f : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin (sideCard V E C)) where
  toFun x :=
    match finToSide x with
    | .hex c' p => if _ : c' = c then sideToFin (.hex c (f p)) else x
    | _ => x
  invFun x :=
    match finToSide x with
    | .hex c' p => if _ : c' = c then sideToFin (.hex c (f.symm p)) else x
    | _ => x
  left_inv x := by
    cases hx : finToSide x with
    | v _ | back | seg _ _ =>
        dsimp only; rw [hx]; dsimp only; rw [hx]
    | hex c' p =>
        by_cases hc : c' = c
        · subst hc
          have hstep : (match finToSide x with
              | .hex c'' p' => if _ : c'' = c' then sideToFin (.hex c' (f p')) else x
              | _ => x) = sideToFin (.hex c' (f p)) := by
            rw [hx]; exact dite_eq_left rfl
          dsimp only; rw [hstep, finToSide_sideToFin]; dsimp only
          rw [dite_eq_left rfl, Equiv.symm_apply_apply, ← hx, sideToFin_finToSide]
        · have hstep : (match finToSide x with
              | .hex c'' p' => if _ : c'' = c then sideToFin (.hex c (f p')) else x
              | _ => x) = x := by
            rw [hx]; exact dite_eq_right hc
          dsimp only; rw [hstep, hx]; exact dite_eq_right hc
  right_inv x := by
    cases hx : finToSide x with
    | v _ | back | seg _ _ =>
        dsimp only; rw [hx]; dsimp only; rw [hx]
    | hex c' p =>
        by_cases hc : c' = c
        · subst hc
          have hstep : (match finToSide x with
              | .hex c'' p' => if _ : c'' = c' then sideToFin (.hex c' (f.symm p')) else x
              | _ => x) = sideToFin (.hex c' (f.symm p)) := by
            rw [hx]; exact dite_eq_left rfl
          dsimp only; rw [hstep, finToSide_sideToFin]; dsimp only
          rw [dite_eq_left rfl, Equiv.apply_symm_apply, ← hx, sideToFin_finToSide]
        · have hstep : (match finToSide x with
              | .hex c'' p' => if _ : c'' = c then sideToFin (.hex c (f.symm p')) else x
              | _ => x) = x := by
            rw [hx]; exact dite_eq_right hc
          dsimp only; rw [hstep, hx]; exact dite_eq_right hc

/-- Action of `liftHex c f` on vertices belonging to crossing hexagon `c`. -/
theorem liftHex_apply_hex {V E C : Nat} (c : Fin C) (f : Equiv.Perm (Fin 3)) (p : Fin 3) :
    liftHex (V := V) (E := E) c f (sideToFin (.hex c p)) = sideToFin (.hex c (f p)) := by
  dsimp only [liftHex, Equiv.coe_fn_mk]
  rw [finToSide_sideToFin]
  exact dite_eq_left rfl

/-- `liftHex c f` fixes every vertex outside crossing hexagon `c`. -/
theorem liftHex_apply_of_ne {V E C : Nat} (c : Fin C) (f : Equiv.Perm (Fin 3))
    {x : Fin (sideCard V E C)} (hx : ∀ p, x ≠ sideToFin (.hex c p)) :
    liftHex c f x = x := by
  let eqv := sideEquiv V E C
  change (match finToSide x with
    | .hex c' p' => if _ : c' = c then sideToFin (.hex c (f p')) else x
    | _ => x) = x
  cases h : finToSide x with
  | v _ | back | seg _ _ => rfl
  | hex c' p' =>
      dsimp only
      by_cases hc : c' = c
      · subst hc
        exfalso; apply hx p'
        have hr : sideToFin (finToSide x) = x := eqv.right_inv x
        rw [← h, hr]
      · exact dite_eq_right hc

private theorem liftHex_one {V E C : Nat} (c : Fin C) :
    liftHex (V := V) (E := E) c 1 = 1 := by
  refine Equiv.Perm.ext fun x => ?_
  by_cases h : ∃ p, x = sideToFin (.hex c p)
  · rcases h with ⟨p, rfl⟩; rw [liftHex_apply_hex]; rfl
  · push Not at h; exact liftHex_apply_of_ne c 1 h

private theorem liftHex_mul {V E C : Nat} (c : Fin C) (f g : Equiv.Perm (Fin 3)) :
    liftHex (V := V) (E := E) c (f * g) = liftHex c f * liftHex c g := by
  refine Equiv.Perm.ext fun x => ?_
  rw [Equiv.Perm.mul_apply]
  by_cases h : ∃ p, x = sideToFin (.hex c p)
  · rcases h with ⟨p, rfl⟩
    rw [liftHex_apply_hex, liftHex_apply_hex, liftHex_apply_hex]; rfl
  · push Not at h
    rw [liftHex_apply_of_ne c (f * g) h, liftHex_apply_of_ne c g h, liftHex_apply_of_ne c f h]

private theorem liftHex_swap {V E C : Nat} (c : Fin C) (a b : Fin 3) :
    liftHex (V := V) (E := E) c (Equiv.swap a b) =
      Equiv.swap (sideToFin (.hex c a)) (sideToFin (.hex c b)) := by
  refine Equiv.Perm.ext fun x => ?_
  by_cases ha : x = sideToFin (.hex c a)
  · subst ha; rw [liftHex_apply_hex, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hb : x = sideToFin (.hex c b)
    · subst hb; rw [liftHex_apply_hex, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      by_cases h : ∃ p, x = sideToFin (.hex c p)
      · rcases h with ⟨p, rfl⟩
        rw [liftHex_apply_hex]
        have hpa : p ≠ a := fun h' => ha (by subst h'; rfl)
        have hpb : p ≠ b := fun h' => hb (by subst h'; rfl)
        rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
      · push Not at h; exact liftHex_apply_of_ne c _ h

private theorem liftHex_sign {V E C : Nat} (c : Fin C) (f : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (liftHex (V := V) (E := E) c f) = Equiv.Perm.sign f := by
  have hinj : ∀ a b : Fin 3, a ≠ b →
      sideToFin (V := V) (E := E) (C := C) (.hex c a) ≠ sideToFin (.hex c b) := fun a b hab h =>
    hab (SideSlot.hex.inj ((sideEquiv V E C).injective h)).2
  rcases permFin3_cases f with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [liftHex_one, map_one]
  · rw [liftHex_swap, Equiv.Perm.sign_swap (hinj 0 1 (by decide)), Equiv.Perm.sign_swap (by decide)]
  · rw [liftHex_swap, Equiv.Perm.sign_swap (hinj 0 2 (by decide)), Equiv.Perm.sign_swap (by decide)]
  · rw [liftHex_swap, Equiv.Perm.sign_swap (hinj 1 2 (by decide)), Equiv.Perm.sign_swap (by decide)]
  · rw [liftHex_mul, liftHex_swap, liftHex_swap, map_mul, map_mul,
      Equiv.Perm.sign_swap (hinj 0 1 (by decide)), Equiv.Perm.sign_swap (hinj 1 2 (by decide)),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  · rw [liftHex_mul, liftHex_swap, liftHex_swap, map_mul, map_mul,
      Equiv.Perm.sign_swap (hinj 1 2 (by decide)), Equiv.Perm.sign_swap (hinj 0 1 (by decide)),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]

private theorem rawEdge_hex_ne_self_01 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length} (he : e ∈ abpRawEdges A cs)
    (c : Fin cs.length) (p : Fin 3) (hp2 : p ≠ 2) :
    ¬ (e.u = .hex c p ∧ e.v = .hex c p) := by
  rintro ⟨hu, hv⟩
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv'⟩ | (rfl | rfl | rfl)) | ⟨c', hc'⟩) | ⟨k, hk⟩)
  · split_ifs at hv'; cases Option.some.inj hv'; cases hu
  · cases hu
  · cases hu
  · cases hu
  · rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · exact hp2 (SideSlot.hex.inj hu).2.symm
  · have hr_nd : (riserCrossIdxs A cs k).Nodup := (List.nodup_finRange _).filter _
    have ht_nd : (trackCrossIdxs A cs k).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
    have hd_nd : (dropCrossIdxs A cs k).Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
    dsimp only [wireEdgesOfEdge] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · cases hu
    · cases hu
    · exact chainCrossings_hex_ne_same 1 (.seg k 0) _ hr_nd (fun _ _ _ h => by cases h) e h_r c p p ⟨hu, hv⟩
    · cases hu
    · cases hu
    · exact chainCrossings_hex_ne_same 0 (.seg k 1) _ ht_nd (fun _ _ _ h => by cases h) e h_t c p p ⟨hu, hv⟩
    · cases hu
    · cases hu
    · exact chainCrossings_hex_ne_same 1 (.seg k 2) _ hd_nd (fun _ _ _ h => by cases h) e h_d c p p ⟨hu, hv⟩
    · cases hu
    · cases hu
    · cases hu

/-- Uniqueness of the crossing entry/exit ports `(qIn, pOut)` along `orbitList σ (.back)`. -/
theorem hexVisit_window_unique {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length)
    (iMin iMax : Nat) (qIn pOut : Fin 3) :
    let ml := orbitList σ (sideToFin .back)
    1 < iMin → iMin ≤ iMax → iMax + 1 < ml.length →
    qIn.val < 2 → pOut.val < 2 →
    ∀ (hiMin : iMin < ml.length) (hiMax : iMax < ml.length),
    finToSide (ml[iMin]'hiMin) = .hex c qIn →
    finToSide (ml[iMax]'hiMax) = .hex c pOut →
    (∀ t (ht : t < ml.length), (∃ p, finToSide (ml[t]'ht) = .hex c p) ↔ iMin ≤ t ∧ t ≤ iMax) →
    sameHex (.hex c pOut) (finToSide (σ (sideToFin (.hex c pOut)))) = false →
    (∀ p : Fin 3, sideToFin (.hex c p) ∈ ml →
      (sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = false ↔ p = pOut)) ∧
    (∀ p : Fin 3, p ≠ pOut →
      ∃ b : Fin 3, finToSide (σ (sideToFin (.hex c p))) = .hex c b ∧ b ≠ qIn) := by
  intro ml hiMin1 _ hiMax_lt _ _ hiMin_lt hiMax_lt' hqIn hpOut hiff hsh_out
  have hget : ∀ k (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) := fun k _ => by
    simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  have h1 : ∀ p : Fin 3, sideToFin (.hex c p) ∈ ml →
      (sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = false ↔ p = pOut) := by
    intro p hpm
    constructor
    · intro hsh
      obtain ⟨t, ht, htp⟩ := List.mem_iff_getElem.mp hpm
      have hfp : finToSide (ml[t]'ht) = .hex c p := by rw [htp, finToSide_sideToFin]
      have ⟨_, ht2⟩ := (hiff t ht).mp ⟨p, hfp⟩
      rcases Nat.lt_or_eq_of_le ht2 with _ | rfl
      · have hnxt : σ (sideToFin (.hex c p)) = ml[t + 1]'(by omega) := by
          rw [← htp, hget t ht, hget (t + 1) (by omega), pow_succ', Equiv.Perm.mul_apply]
        obtain ⟨p', hp'⟩ := (hiff (t + 1) (by omega)).mpr ⟨by omega, by omega⟩
        rw [hnxt, hp'] at hsh
        simp [sameHex] at hsh
      · exact (SideSlot.hex.inj (hfp.symm.trans hpOut)).2
    · intro rfl; exact hsh_out
  refine ⟨h1, fun p hne => ?_⟩
  have hstay : sideToFin (.hex c p) ∉ ml ∨
      sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = true := by
    by_cases hpm : sideToFin (.hex c p) ∈ ml
    · right
      have hnf : sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) ≠ false := fun h =>
        hne ((h1 p hpm).mp h)
      cases hsh : sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) with
      | false => exact absurd hsh hnf
      | true => rfl
    · left; exact hpm
  obtain ⟨b, hb⟩ := hex_non_exit_stays A hcs σ hpres c p hstay
  refine ⟨b, hb, fun heq => ?_⟩
  subst heq
  have hstep_in : σ (ml[iMin - 1]'(by omega)) = sideToFin (.hex c b) := by
    rw [hget (iMin - 1) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
      show iMin - 1 + 1 = iMin by omega, ← hget iMin hiMin_lt, ← hqIn, sideToFin_finToSide]
  have hsin := congrArg sideToFin hb
  rw [sideToFin_finToSide] at hsin
  have hpre := σ.injective (hsin.trans hstep_in.symm)
  have hmem_pre : ∃ p', finToSide (ml[iMin - 1]'(by omega)) = .hex c p' :=
    ⟨p, by rw [← hpre, finToSide_sideToFin]⟩
  have hm := (hiff (iMin - 1) (by omega)).mp hmem_pre
  omega

/-- Witness record for whether crossing `c` is unvisited (`none`) or visited with `(qIn, pOut)`. -/
def HexVisitRec {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (c : Fin cs.length) :=
  let ml := orbitList σ (sideToFin .back)
  Option { qp : Fin 3 × Fin 3 //
    ∃ (iMin iMax : Nat) (hiMin : iMin < ml.length) (hiMax : iMax < ml.length),
      1 < iMin ∧ iMin ≤ iMax ∧ iMax + 1 < ml.length ∧
      qp.1.val < 2 ∧ qp.2.val < 2 ∧
      finToSide (ml[iMin]'hiMin) = .hex c qp.1 ∧
      finToSide (ml[iMax]'hiMax) = .hex c qp.2 ∧
      (∀ t (ht : t < ml.length), (∃ p, finToSide (ml[t]'ht) = .hex c p) ↔ iMin ≤ t ∧ t ≤ iMax) ∧
      sameHex (.hex c qp.2) (finToSide (σ (sideToFin (.hex c qp.2)))) = false ∧
      sameHex (finToSide (ml[iMin - 1]'(by omega))) (.hex c qp.1) = false }

/-- Extracts the visit record `HexVisitRec` for crossing `c` along `orbitList σ (.back)`. -/
noncomputable def getHexVisit {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    { opt : HexVisitRec A cs σ c //
      opt = none → ∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back) } := by
  classical
  by_cases h : ∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back)
  · exact ⟨none, fun _ => h⟩
  · have hex := (hex_visit_window A hcs σ hpres c).resolve_left h
    let iMin := Classical.choose hex
    have h1 := Classical.choose_spec hex
    let iMax := Classical.choose h1
    have h2 := Classical.choose_spec h1
    let qIn := Classical.choose h2
    have h3 := Classical.choose_spec h2
    let pOut := Classical.choose h3
    have h4 := Classical.choose_spec h3
    exact ⟨some ⟨(qIn, pOut), iMin, iMax, h4⟩, fun heq => by cases heq⟩

private noncomputable def hexLocalPermAux {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    (hv : HexVisitRec A cs σ c) →
    (hv = none → ∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back)) →
    Equiv.Perm (Fin 3)
  | none, hno => by
      classical
      let φ : Fin 3 → Fin 3 := fun p =>
        Classical.choose (hex_non_exit_stays A hcs σ hpres c p (Or.inl (hno rfl p)))
      have hinj : Function.Injective φ := fun p₁ p₂ heq => by
        have hs1 := Classical.choose_spec (hex_non_exit_stays A hcs σ hpres c p₁ (Or.inl (hno rfl p₁)))
        have hs2 := Classical.choose_spec (hex_non_exit_stays A hcs σ hpres c p₂ (Or.inl (hno rfl p₂)))
        change finToSide (σ (sideToFin (.hex c p₁))) = .hex c (φ p₁) at hs1
        change finToSide (σ (sideToFin (.hex c p₂))) = .hex c (φ p₂) at hs2
        rw [heq] at hs1
        have hsin := congrArg sideToFin (hs1.trans hs2.symm)
        rw [sideToFin_finToSide, sideToFin_finToSide] at hsin
        exact (SideSlot.hex.inj (sideToFin_inj (σ.injective hsin))).2
      exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩)
  | some ⟨(qIn, pOut), hex⟩, _ => by
      classical
      have hunq :
          (∀ p : Fin 3, sideToFin (.hex c p) ∈ orbitList σ (sideToFin .back) →
            (sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = false ↔ p = pOut)) ∧
          (∀ p : Fin 3, p ≠ pOut →
            ∃ b : Fin 3, finToSide (σ (sideToFin (.hex c p))) = .hex c b ∧ b ≠ qIn) := by
        obtain ⟨iMin, iMax, hiMin, hiMax, hspec⟩ := hex
        exact hexVisit_window_unique A hcs σ hpres c iMin iMax qIn pOut
          hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
          hiMin hiMax hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
          hspec.2.2.2.2.2.2.2.2.1
      let φ : Fin 3 → Fin 3 := fun p =>
        if hp : p = pOut then qIn
        else Classical.choose (hunq.2 p hp)
      have hinj : Function.Injective φ := fun p₁ p₂ heq => by
        dsimp only [φ] at heq
        by_cases h1 : p₁ = pOut <;> by_cases h2 : p₂ = pOut
        · exact h1.trans h2.symm
        · exfalso
          simp only [dite_eq_left h1, dite_eq_right h2] at heq
          have hs2 := Classical.choose_spec (hunq.2 p₂ h2)
          exact hs2.2 heq.symm
        · exfalso
          simp only [dite_eq_right h1, dite_eq_left h2] at heq
          have hs1 := Classical.choose_spec (hunq.2 p₁ h1)
          exact hs1.2 heq
        · simp only [dite_eq_right h1, dite_eq_right h2] at heq
          have hs1 := Classical.choose_spec (hunq.2 p₁ h1)
          have hs2 := Classical.choose_spec (hunq.2 p₂ h2)
          have hsin := congrArg sideToFin ((hs1.1.trans (congrArg (SideSlot.hex c) heq)).trans hs2.1.symm)
          rw [sideToFin_finToSide, sideToFin_finToSide] at hsin
          exact (SideSlot.hex.inj (sideToFin_inj (σ.injective hsin))).2
      exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩)

/-- Local `Fin 3` crossing permutation induced by valid matching `σ` at hexagon `c`. -/
noncomputable def hexLocalPerm {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) : Equiv.Perm (Fin 3) :=
  let hv := getHexVisit A hcs σ hpres c
  hexLocalPermAux A hcs σ hpres c hv.1 hv.2

private theorem hexLocalPermAux_spec {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) (hv1 : HexVisitRec A cs σ c)
    (hv2 : hv1 = none → ∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back)) :
    let f := hexLocalPermAux A hcs σ hpres c hv1 hv2
    (∀ p : Fin 3,
      (sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back) ∨
        sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = true) →
      finToSide (σ (sideToFin (.hex c p))) = .hex c (f p)) ∧
    (hv1 = none →
      (∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back)) ∧
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) = 1) ∧
    (∀ qIn pOut hhex,
      hv1 = some ⟨(qIn, pOut), hhex⟩ →
      qIn.val < 2 ∧ pOut.val < 2 ∧
      f pOut = qIn ∧
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) =
        - (hexSgn qIn * hexSgn pOut)) := by
  have hvalid : ∀ p : Fin 3, p ≠ 2 →
      finToSide (σ (sideToFin (.hex c p))) ≠ .hex c p := fun p hp2 heq => by
    obtain ⟨e, he, hu, hv'⟩ := rawEdgeOfPerm A cs σ hpres (.hex c p)
    have hveq : e.v = .hex c p := by rw [hv', heq]
    exact rawEdge_hex_ne_self_01 A cs he c p hp2 ⟨hu, hveq⟩
  cases hv1 with
  | none =>
      have hno := hv2 rfl
      have hspec : ∀ p, finToSide (σ (sideToFin (.hex c p))) =
          .hex c (hexLocalPermAux A hcs σ hpres c none hv2 p) := fun p =>
        Classical.choose_spec (hex_non_exit_stays A hcs σ hpres c p (Or.inl (hno p)))
      have hne : ∀ p : Fin 3, p ≠ 2 →
          hexLocalPermAux A hcs σ hpres c none hv2 p ≠ p := fun p hp2 heqp =>
        hvalid p hp2 (by rw [hspec p, heqp])
      exact ⟨(fun p _ => hspec p), (fun _ => ⟨hno, (hexFin3_kasteleyn _).1 hne⟩),
        (fun _ _ _ heq => by cases heq)⟩
  | some s =>
      rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hspec⟩
      have hunq := hexVisit_window_unique A hcs σ hpres c iMin iMax qIn pOut
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
        hiMin hiMax hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
        hspec.2.2.2.2.2.2.2.2.1
      have hstay_eq : ∀ p, p ≠ pOut → finToSide (σ (sideToFin (.hex c p))) =
          .hex c (hexLocalPermAux A hcs σ hpres c (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2 p) :=
        fun p hnp => by
          dsimp only [hexLocalPermAux]
          change finToSide (σ (sideToFin (.hex c p))) =
            .hex c (if hp : p = pOut then qIn else Classical.choose (hunq.2 p hp))
          rw [dite_eq_right hnp]
          exact (Classical.choose_spec (hunq.2 p hnp)).1
      have hne : ∀ p : Fin 3, p ≠ pOut → p ≠ 2 →
          hexLocalPermAux A hcs σ hpres c
            (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2 p ≠ p :=
        fun p hnp hp2 heqp => hvalid p hp2 (by rw [hstay_eq p hnp, heqp])
      have hpOut_eq :
          hexLocalPermAux A hcs σ hpres c
            (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2 pOut = qIn := by
        dsimp only [hexLocalPermAux]
        change (if hp : pOut = pOut then qIn else Classical.choose (hunq.2 pOut hp)) = qIn
        rw [dite_eq_left rfl]
      have hcore : qIn.val < 2 ∧ pOut.val < 2 ∧
          hexLocalPermAux A hcs σ hpres c
            (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2 pOut = qIn ∧
          (Equiv.Perm.sign (hexLocalPermAux A hcs σ hpres c
            (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2) : Int) *
            (if hexLocalPermAux A hcs σ hpres c
              (some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩) hv2 2 = 2
              then (-1 : Int) else 1) =
            - (hexSgn qIn * hexSgn pOut) :=
        ⟨hspec.2.2.2.1, hspec.2.2.2.2.1, hpOut_eq,
          (hexFin3_kasteleyn _).2 qIn pOut hspec.2.2.2.1 hspec.2.2.2.2.1 hpOut_eq hne⟩
      refine ⟨(fun p hst => ?_), (fun heq => by cases heq), (fun qIn' pOut' _ heq => ?_)⟩
      · have hnp : p ≠ pOut := by
          intro rfl
          rcases hst with hnot | hsh
          · exact hnot (by rw [← hspec.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _)
          · rw [hspec.2.2.2.2.2.2.2.2.1] at hsh; cases hsh
        exact hstay_eq p hnp
      · have hqp : (qIn, pOut) = (qIn', pOut') := congrArg Subtype.val (Option.some.inj heq)
        rcases Prod.mk.inj hqp with ⟨rfl, rfl⟩
        exact hcore

/-- Behavior and Kasteleyn parity of `hexLocalPerm` at crossing `c`. -/
theorem hexLocalPerm_spec {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i)
    (c : Fin cs.length) :
    let f := hexLocalPerm A hcs σ hpres c
    (∀ p : Fin 3,
      (sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back) ∨
        sameHex (.hex c p) (finToSide (σ (sideToFin (.hex c p)))) = true) →
      finToSide (σ (sideToFin (.hex c p))) = .hex c (f p)) ∧
    ((getHexVisit A hcs σ hpres c).1 = none →
      (∀ p : Fin 3, sideToFin (.hex c p) ∉ orbitList σ (sideToFin .back)) ∧
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) = 1) ∧
    (∀ qIn pOut hhex,
      (getHexVisit A hcs σ hpres c).1 = some ⟨(qIn, pOut), hhex⟩ →
      qIn.val < 2 ∧ pOut.val < 2 ∧
      f pOut = qIn ∧
      (Equiv.Perm.sign f : Int) * (if f 2 = 2 then (-1 : Int) else 1) =
        - (hexSgn qIn * hexSgn pOut)) :=
  hexLocalPermAux_spec A hcs σ hpres c _ _

private theorem foldr_liftHex_apply {V E C : Nat} (f : Fin C → Equiv.Perm (Fin 3)) :
    ∀ (l : List (Fin C)), l.Nodup → ∀ (x : Fin (sideCard V E C)),
      (l.foldr (fun c acc => liftHex c (f c) * acc) 1) x =
        match finToSide x with
        | .hex c p => if c ∈ l then sideToFin (.hex c (f c p)) else x
        | _ => x
  | [], _, x => by cases h : finToSide x <;> simp
  | c₀ :: cs', hnd, x => by
      obtain ⟨hc0, hcs'⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldr_cons]
      rw [Equiv.Perm.mul_apply, foldr_liftHex_apply f cs' hcs' x]
      cases hx : finToSide x with
      | v _ | back | seg _ _ =>
          refine liftHex_apply_of_ne c₀ (f c₀) fun p heq => ?_
          have hfx := congrArg finToSide heq
          rw [hx, finToSide_sideToFin] at hfx; cases hfx
      | hex c p =>
          dsimp only
          by_cases hc : c = c₀
          · subst hc
            rw [ite_f hc0, ite_t List.mem_cons_self]
            have hx' : x = sideToFin (.hex c p) := by rw [← hx, sideToFin_finToSide]
            rw [hx', liftHex_apply_hex]
          · by_cases hcs_mem : c ∈ cs'
            · rw [ite_t hcs_mem, ite_t (List.mem_cons_of_mem c₀ hcs_mem)]
              exact liftHex_apply_of_ne c₀ (f c₀) fun p' heq =>
                hc (SideSlot.hex.inj (sideToFin_inj heq)).1
            · rw [ite_f hcs_mem, ite_f (by simp [List.mem_cons, hc, hcs_mem])]
              exact liftHex_apply_of_ne c₀ (f c₀) fun p' heq => by
                have hfx := congrArg finToSide heq
                rw [hx, finToSide_sideToFin] at hfx
                exact hc (SideSlot.hex.inj hfx).1

private theorem foldr_liftHex_sign {V E C : Nat} (f : Fin C → Equiv.Perm (Fin 3)) :
    ∀ l : List (Fin C),
      (Equiv.Perm.sign (l.foldr (fun c acc => liftHex (V := V) (E := E) c (f c) * acc) 1) : Int) =
        (l.map fun c => (Equiv.Perm.sign (f c) : Int)).prod
  | [] => by simp
  | c :: cs' => by
      dsimp only [List.foldr_cons]
      rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, liftHex_sign, foldr_liftHex_sign f cs']

private theorem cyclePerm_append_pair {m : Nat} (xs ys : List (Fin m)) (a b : Fin m)
    (hnd : (xs ++ a :: b :: ys).Nodup) :
    cyclePerm (xs ++ a :: b :: ys) a = b := by
  let l := xs ++ a :: b :: ys
  have h1 : xs.length + 1 < l.length := by simp [l]
  have hnxt := cyclePerm_apply_next l hnd xs.length h1
  have ha : l[xs.length]'(Nat.lt_of_succ_lt h1) = a := by
    simp [l, List.getElem_append_right]
  have hb : l[xs.length + 1]'h1 = b := by
    simp [l, List.getElem_append_right]
  rw [ha, hb] at hnxt
  exact hnxt

private theorem cyclePerm_apply_end {m : Nat} :
    ∀ (l : List (Fin m)) (hne : 0 < l.length), l.Nodup →
      cyclePerm l (l[l.length - 1]'(Nat.sub_lt hne Nat.one_pos)) = l[0]'hne
  | [], hne, _ => by cases hne
  | h :: t, _, hnd => cyclePerm_apply_last h t hnd

private theorem list_filter_split_pair {α : Type} (P : α → Bool) (a b : α) :
    ∀ (xs mid ys : List α), P a = true → P b = true → (∀ z ∈ mid, P z = false) →
      (xs ++ a :: (mid ++ b :: ys)).filter P =
        xs.filter P ++ a :: b :: ys.filter P := by
  intro xs mid ys ha hb hmid
  have hmid' : mid.filter P = [] :=
    List.filter_eq_nil_iff.mpr fun z hz => by simp [hmid z hz]
  rw [List.filter_append, List.filter_cons, ite_t ha, List.filter_append,
    hmid', List.nil_append, List.filter_cons, ite_t hb]

/-- Predicate retaining `.back`, `.v`, `.seg`, and crossing exit ports for the short cycle. -/
noncomputable def keepInShort {V E C : Nat} (σ : Equiv.Perm (Fin (sideCard V E C)))
    (x : Fin (sideCard V E C)) : Bool :=
  match finToSide x with
  | .hex _ _ => ! sameHex (finToSide x) (finToSide (σ x))
  | _ => true

/-- Factorizes `σ` as local crossing permutations times `cyclePerm` on the shortened `.back` cycle. -/
theorem mainShort_props {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length cs.length)))
    (hpres : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
      ∃ e ∈ abpBipEdges A cs, e.u = i ∧ e.v = σ i) :
    let ml := orbitList σ (sideToFin .back)
    let ms := ml.filter (keepInShort σ)
    let L := (List.finRange cs.length).foldr
      (fun c acc => liftHex c (hexLocalPerm A hcs σ hpres c) * acc) 1
    ms.Nodup ∧ 3 ≤ ms.length ∧
    ms.head? = some (sideToFin .back) ∧
    L * cyclePerm ms = σ ∧
    (∀ x, x ∈ ms ↔ x ∈ ml ∧ keepInShort σ x = true) := by
  intro ml ms L
  let vLast : Fin A.V := ⟨A.V - 1, by have := A.hV; omega⟩
  let vZero : Fin A.V := ⟨0, by have := A.hV; omega⟩
  obtain ⟨hnd_ml, _, _, hmem0, hhead, _, hclosed⟩ := orbitList_props σ (sideToFin .back)
  obtain ⟨h3, hm0, hm1, hml, _, _⟩ := mainList_props A hcs σ hpres
  have hget : ∀ k (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) := fun k _ => by
    simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  have hk_back : keepInShort σ (sideToFin .back) = true := by
    dsimp only [keepInShort]; rw [finToSide_sideToFin]
  have hk_vLast : keepInShort σ (sideToFin (.v vLast)) = true := by
    dsimp only [keepInShort]; rw [finToSide_sideToFin]
  have hk_vZero : keepInShort σ (sideToFin (.v vZero)) = true := by
    dsimp only [keepInShort]; rw [finToSide_sideToFin]
  have hnd_ms : ms.Nodup := hnd_ml.filter _
  have hmem_ms : ∀ x, x ∈ ms ↔ x ∈ ml ∧ keepInShort σ x = true := fun x => List.mem_filter
  have h3_ms : 3 ≤ ms.length := by
    have hsub : ([sideToFin .back, sideToFin (.v vLast), sideToFin (.v vZero)] :
        List (Fin (sideCard A.V A.edges.length cs.length))).length ≤ ms.length := by
      refine List.Subperm.length_le (List.Nodup.subperm ?_ ?_)
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
        · intro h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases sideToFin_inj h
        · intro h
          simp only [List.mem_singleton] at h
          have hV := A.hV
          have := congrArg Fin.val (SideSlot.v.inj (sideToFin_inj h))
          dsimp only [vLast, vZero] at this
          omega
      · intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact (hmem_ms _).mpr ⟨hm0 (by omega) ▸ List.getElem_mem _, hk_back⟩
        · exact (hmem_ms _).mpr ⟨hm1 (by omega) ▸ List.getElem_mem _, hk_vLast⟩
        · exact (hmem_ms _).mpr ⟨hml (by omega) ▸ List.getElem_mem _, hk_vZero⟩
    exact le_trans (by simp) hsub
  have hhead_ms : ms.head? = some (sideToFin .back) := by
    cases horb : ml with
    | nil => have h3' : 3 ≤ ml.length := h3; rw [horb] at h3'; simp at h3'
    | cons hd tl =>
        have hhd : hd = sideToFin .back := by
          have := hhead
          change ml.head? = some (sideToFin .back) at this
          rw [horb, List.head?_cons, Option.some.injEq] at this
          exact this
        subst hhd
        dsimp only [ms]; rw [horb, List.filter_cons, ite_t hk_back]; rfl
  have hL_apply : ∀ x : Fin (sideCard A.V A.edges.length cs.length),
      L x = match finToSide x with
        | .hex c p => sideToFin (.hex c (hexLocalPerm A hcs σ hpres c p))
        | _ => x := fun x => by
    rw [foldr_liftHex_apply (hexLocalPerm A hcs σ hpres) _ (List.nodup_finRange _)]
    cases finToSide x <;> simp
  have hfactor : L * cyclePerm ms = σ := by
    refine Equiv.Perm.ext fun x => ?_
    rw [Equiv.Perm.mul_apply]
    by_cases hxms : x ∈ ms
    · obtain ⟨hxml, hkx⟩ := (hmem_ms x).mp hxms
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxml
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi_last
      · have hnxt : σ (ml[i]'hi) = ml[i + 1]'hi1 := by
          rw [hget i hi, hget (i + 1) hi1, pow_succ', Equiv.Perm.mul_apply]
        by_cases hkn : keepInShort σ (ml[i + 1]'hi1) = true
        · have hsplit : ml = ml.take i ++ ml[i]'hi :: ([] ++ ml[i + 1]'hi1 :: ml.drop (i + 2)) := by
            have h1' : ml = ml.take i ++ ml.drop i := (List.take_append_drop i ml).symm
            have h2' : ml.drop i = ml[i]'hi :: ml.drop (i + 1) := List.drop_eq_getElem_cons hi
            have h3' : ml.drop (i + 1) = ml[i + 1]'hi1 :: ml.drop (i + 2) :=
              List.drop_eq_getElem_cons hi1
            conv_lhs => rw [h1']
            rw [h2', h3', List.nil_append]
          have hms_split : ms = (ml.take i).filter (keepInShort σ) ++
              ml[i]'hi :: ml[i + 1]'hi1 :: (ml.drop (i + 2)).filter (keepInShort σ) := by
            dsimp only [ms]
            conv_lhs => rw [hsplit]
            exact list_filter_split_pair (keepInShort σ) _ _ _ _ _ hkx hkn (fun _ hz => by cases hz)
          have hcyc : cyclePerm ms (ml[i]'hi) = ml[i + 1]'hi1 := by
            rw [hms_split]
            exact cyclePerm_append_pair _ _ _ _ (hms_split ▸ hnd_ms)
          rw [hcyc, hL_apply, hnxt]
          cases hy : finToSide (ml[i + 1]'hi1) with
          | v _ | back | seg _ _ => rfl
          | hex c q =>
              dsimp only
              have hkeep := hkn
              dsimp only [keepInShort] at hkeep
              rw [hy, Bool.not_eq_true'] at hkeep
              have hsp := hexLocalPerm_spec A hcs σ hpres c
              cases hopt : (getHexVisit A hcs σ hpres c).1 with
              | none =>
                  exfalso
                  exact (getHexVisit A hcs σ hpres c).2 hopt q
                    (by rw [← hy, sideToFin_finToSide]; exact List.getElem_mem _)
              | some s =>
                  rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hs⟩
                  have hiMax1 : iMax + 1 < ml.length := hs.2.2.1
                  have hi_mem : ∃ p, finToSide (ml[i + 1]'hi1) = .hex c p := ⟨q, hy⟩
                  have hbd := (hs.2.2.2.2.2.2.2.1 (i + 1) hi1).mp hi_mem
                  have hlt_iMax : ¬ i + 1 < iMax := by
                    intro hlt
                    have hnxt2 : σ (ml[i + 1]'hi1) = ml[i + 2]'(by omega) := by
                      rw [hget (i + 1) hi1, hget (i + 2) (by omega)]
                      conv_rhs => rw [pow_succ', Equiv.Perm.mul_apply]
                    obtain ⟨p', hp'⟩ := (hs.2.2.2.2.2.2.2.1 (i + 2) (by omega)).mpr ⟨by omega, by omega⟩
                    rw [hnxt2, hp'] at hkeep; simp [sameHex] at hkeep
                  have heq_max : i + 1 = iMax := by omega
                  have hqp_out : q = pOut := by
                    have h1' : (⟨i + 1, hi1⟩ : Fin ml.length) = ⟨iMax, hiMax⟩ := Fin.ext heq_max
                    have h2' := hs.2.2.2.2.2.2.1
                    have h3' : ml[i + 1]'hi1 = ml[iMax]'hiMax :=
                      congrArg (fun (k : Fin ml.length) => ml[k.val]'k.isLt) h1'
                    exact (SideSlot.hex.inj (hy.symm.trans (h3' ▸ h2'))).2
                  have hmin_le : iMin ≤ i + 1 := hbd.1
                  have hnot_lt : ¬ iMin < i + 1 := by
                    intro hlt
                    obtain ⟨p', hp'⟩ := (hs.2.2.2.2.2.2.2.1 i hi).mpr ⟨by omega, by omega⟩
                    have hk_i := hkx
                    dsimp only [keepInShort] at hk_i
                    rw [hp'] at hk_i
                    dsimp only at hk_i
                    rw [hnxt, hy] at hk_i
                    simp [sameHex] at hk_i
                  have heq_min : i + 1 = iMin := by omega
                  have hqp_in : q = qIn := by
                    have h1' : (⟨i + 1, hi1⟩ : Fin ml.length) = ⟨iMin, hiMin⟩ := Fin.ext heq_min
                    have h2' := hs.2.2.2.2.2.1
                    have h3' : ml[i + 1]'hi1 = ml[iMin]'hiMin :=
                      congrArg (fun (k : Fin ml.length) => ml[k.val]'k.isLt) h1'
                    exact (SideSlot.hex.inj (hy.symm.trans (h3' ▸ h2'))).2
                  have hfp := hsp.2.2 qIn pOut _ hopt
                  have hfp' : hexLocalPerm A hcs σ hpres c pOut = qIn := hfp.2.2.1
                  rw [hqp_out, hfp', ← hqp_in, ← hy, sideToFin_finToSide]
        · have hknf : keepInShort σ (ml[i + 1]'hi1) = false := by
            cases h' : keepInShort σ (ml[i + 1]'hi1) with
            | false => rfl
            | true => exact absurd h' hkn
          have hex_y : ∃ c q, finToSide (ml[i + 1]'hi1) = .hex c q := by
            dsimp only [keepInShort] at hknf
            cases h' : finToSide (ml[i + 1]'hi1) with
            | hex c q => exact ⟨c, q, rfl⟩
            | _ => rw [h'] at hknf; cases hknf
          rcases hex_y with ⟨c, q, hy⟩
          have hsp := hexLocalPerm_spec A hcs σ hpres c
          have hopt_some : ∃ qIn pOut iMin iMax hiMin hiMax hspec,
              (getHexVisit A hcs σ hpres c).1 =
                some ⟨(qIn, pOut), iMin, iMax, hiMin, hiMax, hspec⟩ := by
            cases hopt : (getHexVisit A hcs σ hpres c).1 with
            | none =>
                exfalso
                have hno := (getHexVisit A hcs σ hpres c).2 hopt
                exact hno q (by rw [← hy, sideToFin_finToSide]; exact List.getElem_mem _)
            | some s =>
                rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hspec⟩
                exact ⟨qIn, pOut, iMin, iMax, hiMin, hiMax, hspec, rfl⟩
          rcases hopt_some with ⟨qIn, pOut, iMin, iMax, hiMin, hiMax, hs, hopt⟩
          have hiMax1 : iMax + 1 < ml.length := hs.2.2.1
          have hbd := (hs.2.2.2.2.2.2.2.1 (i + 1) hi1).mp ⟨q, hy⟩
          have heq_min : i + 1 = iMin := by
            by_contra hne
            have hlt : iMin < i + 1 := by omega
            obtain ⟨p', hp'⟩ := (hs.2.2.2.2.2.2.2.1 i hi).mpr ⟨by omega, by omega⟩
            have hki := hkx
            dsimp only [keepInShort] at hki
            rw [hp'] at hki
            dsimp only at hki
            rw [hnxt, hy] at hki; simp [sameHex] at hki
          have hqp_in : q = qIn := by
            have h1' : (⟨i + 1, hi1⟩ : Fin ml.length) = ⟨iMin, hiMin⟩ := Fin.ext heq_min
            have h2' := hs.2.2.2.2.2.1
            have h3' : ml[i + 1]'hi1 = ml[iMin]'hiMin :=
              congrArg (fun (k : Fin ml.length) => ml[k.val]'k.isLt) h1'
            exact (SideSlot.hex.inj (hy.symm.trans (h3' ▸ h2'))).2
          have hlt_max : i + 1 < iMax := by
            by_contra hge
            have heqm : i + 1 = iMax := by omega
            have hkp := hknf
            dsimp only [keepInShort] at hkp
            have h1' : (⟨i + 1, hi1⟩ : Fin ml.length) = ⟨iMax, hiMax⟩ := Fin.ext heqm
            have h3' : ml[i + 1]'hi1 = ml[iMax]'hiMax :=
              congrArg (fun (k : Fin ml.length) => ml[k.val]'k.isLt) h1'
            have hqp_eq : q = pOut := (SideSlot.hex.inj (hy.symm.trans (h3' ▸ hs.2.2.2.2.2.2.1))).2
            have hmi1 : ml[i + 1]'hi1 = sideToFin (.hex c pOut) := by
              rw [← sideToFin_finToSide (ml[i + 1]'hi1), hy, hqp_eq]
            rw [hy, hqp_eq, hmi1, hs.2.2.2.2.2.2.2.2.1] at hkp
            cases hkp
          have hkeep_max : keepInShort σ (ml[iMax]'hiMax) = true := by
            dsimp only [keepInShort]
            have hmimax : ml[iMax]'hiMax = sideToFin (.hex c pOut) := by
              rw [← sideToFin_finToSide (ml[iMax]'hiMax), hs.2.2.2.2.2.2.1]
            rw [hs.2.2.2.2.2.2.1, hmimax, hs.2.2.2.2.2.2.2.2.1]
            rfl
          have hmid_false : ∀ z ∈ (ml.drop (i + 1)).take (iMax - (i + 1)),
              keepInShort σ z = false := by
            intro z hz
            obtain ⟨r, hr, hzr⟩ := List.mem_iff_getElem.mp hz
            have hrl : r < iMax - (i + 1) := by
              have := List.length_take_le (iMax - (i + 1)) (ml.drop (i + 1))
              omega
            have hzeq : z = ml[i + 1 + r]'(by omega) := by
              rw [← hzr, List.getElem_take, List.getElem_drop]
            have hmemr := (hs.2.2.2.2.2.2.2.1 (i + 1 + r) (by omega)).mpr ⟨by omega, by omega⟩
            rcases hmemr with ⟨p', hp'⟩
            have hnxtr : σ z = ml[i + 1 + r + 1]'(by omega) := by
              rw [hzeq, hget _ (by omega), hget _ (by omega), pow_succ', Equiv.Perm.mul_apply]
            have hmemr1 := (hs.2.2.2.2.2.2.2.1 (i + 1 + r + 1) (by omega)).mpr ⟨by omega, by omega⟩
            rcases hmemr1 with ⟨p'', hp''⟩
            dsimp only [keepInShort]
            rw [hzeq] at hnxtr
            rw [hzeq, hp', hnxtr, hp'']; simp [sameHex]
          have hsplit : ml = ml.take i ++ ml[i]'hi ::
              ((ml.drop (i + 1)).take (iMax - (i + 1)) ++
                ml[iMax]'hiMax :: ml.drop (iMax + 1)) := by
            conv_lhs => rw [← List.take_append_drop i ml, List.drop_eq_getElem_cons hi]
            congr 2
            conv_lhs =>
              rw [← List.take_append_drop (iMax - (i + 1)) (ml.drop (i + 1)),
                List.drop_drop, Nat.add_sub_cancel' (by omega), List.drop_eq_getElem_cons hiMax]
          have hms_split : ms = (ml.take i).filter (keepInShort σ) ++
              ml[i]'hi :: ml[iMax]'hiMax :: (ml.drop (iMax + 1)).filter (keepInShort σ) := by
            dsimp only [ms]
            conv_lhs => rw [hsplit]
            exact list_filter_split_pair (keepInShort σ) _ _ _ _ _ hkx hkeep_max hmid_false
          have hcyc : cyclePerm ms (ml[i]'hi) = ml[iMax]'hiMax := by
            rw [hms_split]
            exact cyclePerm_append_pair _ _ _ _ (hms_split ▸ hnd_ms)
          rw [hcyc, hL_apply, hs.2.2.2.2.2.2.1]
          dsimp only
          have hfp := hsp.2.2 qIn pOut _ hopt
          rw [hfp.2.2.1, ← hqp_in, ← hy, sideToFin_finToSide, ← hnxt]
      · have hi_eq : i = ml.length - 1 := by omega
        have hiv0 : ml[ml.length - 1]'(by omega) = sideToFin (.v vZero) := hml (by omega)
        have hmi : ml[i]'hi = sideToFin (.v vZero) := by
          have hmi' : ml[i]'hi = ml[ml.length - 1]'(by omega) :=
            congrArg (fun (k : Fin ml.length) => ml[k.val]'k.isLt)
              (show (⟨i, hi⟩ : Fin ml.length) = ⟨ml.length - 1, by omega⟩ from Fin.ext hi_eq)
          exact hmi'.trans hiv0
        have hlast_ms : ∃ pref : List (Fin (sideCard A.V A.edges.length cs.length)),
            ms = pref ++ [sideToFin (.v vZero)] := by
          have hsplit : ml = ml.take (ml.length - 1) ++ [sideToFin (.v vZero)] := by
            conv_lhs => rw [← List.take_append_drop (ml.length - 1) ml]
            rw [List.drop_eq_getElem_cons (by omega), hiv0,
              List.drop_eq_nil_of_le (by omega)]
          refine ⟨(ml.take (ml.length - 1)).filter (keepInShort σ), ?_⟩
          dsimp only [ms]
          conv_lhs => rw [hsplit]
          rw [List.filter_append, List.filter_cons, ite_t hk_vZero, List.filter_nil]
        rcases hlast_ms with ⟨pref, hpref⟩
        cases hpref_eq : pref with
        | nil =>
            exfalso
            rw [hpref_eq, List.nil_append] at hpref
            rw [hpref] at h3_ms; simp at h3_ms
        | cons hd tl =>
            have hhd_back : hd = sideToFin .back := by
              have hh := hhead_ms; rw [hpref, hpref_eq, List.cons_append, List.head?_cons] at hh
              exact Option.some.inj hh
            subst hhd_back
            have hms_eq : ms = sideToFin .back :: (tl ++ [sideToFin (.v vZero)]) := by
              rw [hpref, hpref_eq]; simp
            have hcyc : cyclePerm ms (sideToFin (.v vZero)) = sideToFin .back := by
              let tlv := tl ++ [sideToFin (.v vZero)]
              let btlv := sideToFin .back :: tlv
              have hlast_app : btlv[tlv.length]'(by simp [btlv]) = sideToFin (.v vZero) := by
                simp [btlv, tlv, List.getElem_append_right]
              have hcl := cyclePerm_apply_last (sideToFin .back) tlv (hms_eq ▸ hnd_ms)
              change cyclePerm btlv (btlv[tlv.length]'(by simp [btlv])) = sideToFin .back at hcl
              rw [hlast_app, show btlv = ms from hms_eq.symm] at hcl
              exact hcl
            rw [hmi, hcyc, hL_apply, finToSide_sideToFin]
            exact (back_bridge_forced A hcs σ hpres).2.symm
    · rw [cyclePerm_apply_of_notMem hxms, hL_apply]
      by_cases hxml : x ∈ ml
      · have hkx : keepInShort σ x = false := by
          cases h' : keepInShort σ x with
          | false => rfl
          | true => exact False.elim (hxms ((hmem_ms x).mpr ⟨hxml, h'⟩))
        dsimp only [keepInShort] at hkx
        cases hx : finToSide x with
        | v _ | back | seg _ _ => rw [hx] at hkx; cases hkx
        | hex c p =>
            dsimp only
            rw [hx] at hkx; dsimp only at hkx
            have hsh : sameHex (.hex c p) (finToSide (σ x)) = true := by
              simpa [Bool.not_eq_false'] using hkx
            have hx_eq : x = sideToFin (.hex c p) := by rw [← hx, sideToFin_finToSide]
            rw [hx_eq] at hsh ⊢
            have hsp := (hexLocalPerm_spec A hcs σ hpres c).1 p (Or.inr hsh)
            rw [← hsp, sideToFin_finToSide]
      · rcases non_main_stays_same_or_hex A hcs σ hpres x hxml with heq | hsh
        · cases hx : finToSide x with
          | v _ | back | seg _ _ =>
              dsimp only
              exact Eq.symm (by rw [← sideToFin_finToSide (σ x), heq, sideToFin_finToSide])
          | hex c p =>
              dsimp only
              have hx_eq : x = sideToFin (.hex c p) := by rw [← hx, sideToFin_finToSide]
              have hno : sideToFin (.hex c p) ∉ ml := fun h => hxml (hx_eq ▸ h)
              have hsp := (hexLocalPerm_spec A hcs σ hpres c).1 p (Or.inl hno)
              rw [hx_eq]
              rw [← hsp, sideToFin_finToSide]
        · cases hx : finToSide x with
          | v _ | back | seg _ _ => rw [hx] at hsh; cases hsh
          | hex c p =>
              dsimp only
              have hx_eq : x = sideToFin (.hex c p) := by rw [← hx, sideToFin_finToSide]
              have hno : sideToFin (.hex c p) ∉ ml := fun h => hxml (hx_eq ▸ h)
              have hsp := (hexLocalPerm_spec A hcs σ hpres c).1 p (Or.inl hno)
              rw [hx_eq]
              rw [← hsp, sideToFin_finToSide]
  exact ⟨hnd_ms, h3_ms, hhead_ms, hfactor, hmem_ms⟩

private theorem prod_neg_one_pow_count {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (∏ a : α, if P a then (-1 : Int) else 1) = (-1 : Int) ^ (Finset.univ.filter P).card := by
  have h1 : ∀ a : α, (if P a then (-1 : Int) else 1) =
      (if a ∈ Finset.univ.filter P then (-1 : Int) else 1) := fun a => by
    simp
  rw [Finset.prod_congr rfl fun a _ => h1 a, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  congr 2
  ext x
  simp

/-- **Bipartite Kasteleyn Sign Theorem (`abpBipEdges_kasteleyn`):**
For every normalized DAG ABP `A : NormABP F n`, every perfect matching `σ` of
`abpBipEdges A (normCrossings A)` satisfies `σ.sign * ∏ i, bipEdgeSgn i (σ i) = 1`. -/
theorem abpBipEdges_kasteleyn {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    HasBipKasteleynSign (abpBipEdges A (normCrossings A)) 1 := by
  classical
  refine ⟨Or.inl rfl, fun σ hpres => ?_⟩
  let cs := normCrossings A
  have hcs : cs = normCrossings A := rfl
  let ml := orbitList σ (sideToFin .back)
  let ms := ml.filter (keepInShort σ)
  let L := (List.finRange cs.length).foldr
    (fun c acc => liftHex (V := A.V) (E := A.edges.length) c (hexLocalPerm A hcs σ hpres c) * acc) 1
  obtain ⟨hnd_ms, h3_ms, _, hfactor, hmem_ms⟩ := mainShort_props A hcs σ hpres
  obtain ⟨_, _, _, hmem0, _, _, hclosed⟩ := orbitList_props σ (sideToFin .back)
  obtain ⟨_, _, _, hml, _, _⟩ := mainList_props A hcs σ hpres
  have hback0 := (back_bridge_forced A hcs σ hpres).1
  have hback2 := (back_bridge_forced A hcs σ hpres).2
  have hcyc_sign : (Equiv.Perm.sign (cyclePerm ms) : Int) = (-1 : Int) ^ (ms.length - 1) := by
    have h3' : 3 ≤ ms.length := h3_ms
    cases hms : ms with
    | nil => rw [hms] at h3'; simp at h3'
    | cons hd tl =>
        simpa [hms] using cyclePerm_sign hd tl (hms ▸ hnd_ms)
  have hL_sign : (Equiv.Perm.sign L : Int) =
      ∏ c : Fin cs.length, (Equiv.Perm.sign (hexLocalPerm A hcs σ hpres c) : Int) := by
    dsimp only [L]
    rw [foldr_liftHex_sign (hexLocalPerm A hcs σ hpres), ← Fin.prod_univ_def]
  have hσ_sign : (Equiv.Perm.sign σ : Int) =
      (-1 : Int) ^ (ms.length - 1) *
        ∏ c : Fin cs.length, (Equiv.Perm.sign (hexLocalPerm A hcs σ hpres c) : Int) := by
    conv_lhs => rw [← hfactor]
    rw [map_mul, Units.val_mul, hL_sign, hcyc_sign, mul_comm]
  let kv : Nat := (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∈ ml).card
  have hkv_le : kv ≤ A.V := by
    simpa [kv] using Finset.card_le_univ (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∈ ml)
  have hbip_prod :
      (∏ i : Fin (sideCard A.V A.edges.length cs.length),
        bipEdgeSgn (abpBipEdges A cs) i (σ i)) =
      (-1 : Int) ^ A.V * (-1 : Int) ^ (A.V - kv) *
        ∏ c : Fin cs.length, (if hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1) := by
    have hterm : ∀ i : Fin (sideCard A.V A.edges.length cs.length),
        bipEdgeSgn (abpBipEdges A cs) i (σ i) =
          (if i = sideToFin .back then (-1 : Int) ^ A.V else 1) *
          (if ∃ v : Fin A.V, i = sideToFin (.v v) ∧ sideToFin (.v v) ∉ ml then (-1 : Int) else 1) *
          (if ∃ c : Fin cs.length, i = sideToFin (.hex c 2) ∧
              hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1) := by
      intro i
      obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide i)
      have hri : sideToFin (finToSide i) = i := sideToFin_finToSide i
      have hv' : e.v = finToSide (σ i) := by rwa [hri] at hv
      have hi_eq : i = sideToFin e.u := by rw [hu, hri]
      have hσ_eq : σ i = sideToFin e.v := by rw [hv', sideToFin_finToSide]
      have hb : bipEdgeSgn (abpBipEdges A cs) i (σ i) = e.sgn := by
        rw [hσ_eq, hi_eq]
        exact bipEdgeSgn_eq_of_mem A cs e he
      rw [hb, (rawEdge_hex_and_sgn A cs he).2.2.2]
      have hvi_eq : ∀ v : Fin A.V,
          (e.u = .v v ∧ e.v = .v v) → i = sideToFin (.v v) ∧ sideToFin (.v v) ∉ ml := by
        intro v ⟨huv, hvv⟩
        have hiv : i = sideToFin (.v v) := by rw [← hri, ← huv, hu]
        refine ⟨hiv, fun hm => ?_⟩
        have hsv : σ (sideToFin (.v v)) = sideToFin (.v v) :=
          (congrArg σ hiv.symm).trans (hσ_eq.trans (congrArg sideToFin hvv))
        obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp hm
        have hget : ∀ r (hr : r < ml.length), ml[r]'hr = (σ ^ r) (sideToFin .back) := fun r _ => by
          simp only [ml, orbitList, List.getElem_map, List.getElem_range]
        have hnd_ml : ml.Nodup := (orbitList_props σ (sideToFin .back)).1
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hk1 | hkl
        · have hk1' : k + 1 < ml.length := by omega
          have hk1_eq : ml[k + 1]'hk1' = ml[k]'hk := by
            rw [hget (k + 1) hk1', pow_succ', Equiv.Perm.mul_apply, ← hget k hk, hkm, hsv]
          have hidx := List.nodup_iff_injective_getElem.mp hnd_ml
            (a₁ := ⟨k + 1, hk1'⟩) (a₂ := ⟨k, hk⟩) hk1_eq
          have hval := congrArg Fin.val hidx; dsimp only at hval; omega
        · have hkm' : ml[k]'hk = ml[ml.length - 1]'(by omega) :=
            congrArg (fun (r : Fin ml.length) => ml[r.val]'r.isLt)
              (show (⟨k, hk⟩ : Fin ml.length) = ⟨ml.length - 1, by omega⟩ from Fin.ext hkl)
          have hlast_v0 : ml[ml.length - 1]'(by omega) =
              sideToFin (.v ⟨0, by have := A.hV; omega⟩) := hml (by omega)
          have hback_eq : (sideToFin (.v v) : Fin (sideCard A.V A.edges.length cs.length)) =
              sideToFin (.v ⟨0, by have := A.hV; omega⟩) := by
            rw [← hkm, hkm', hlast_v0]
          have hv0 : v = ⟨0, by have := A.hV; omega⟩ := SideSlot.v.inj (sideToFin_inj hback_eq)
          have hσ0 : σ (sideToFin (.v ⟨0, by have := A.hV; omega⟩)) = sideToFin .back := hback2
          rw [hv0, hσ0] at hsv
          cases sideToFin_inj hsv
      by_cases hib : i = sideToFin .back
      · subst hib
        have hback_u : e.u = .back := by rw [hu, finToSide_sideToFin]
        have hback_v : e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩ := by
          rw [hv', hback0, finToSide_sideToFin]
        rw [ite_f (by rintro ⟨_, _, _, h, _⟩; rw [hback_u] at h; cases h),
          ite_t ⟨hback_u, hback_v⟩, ite_t rfl,
          ite_f (by rintro ⟨v, h, _⟩; cases sideToFin_inj h),
          ite_f (by rintro ⟨c, h, _⟩; cases sideToFin_inj h),
          mul_one, mul_one]
      · have he_nb : ¬ (e.u = .back ∧ e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩) := fun ⟨h, _⟩ => by
          apply hib; rw [hi_eq, h]
        rw [ite_f he_nb, ite_f hib, one_mul]
        by_cases hvv : ∃ v : Fin A.V, 1 ≤ v.val ∧ v.val ≤ A.V - 2 ∧ e.u = .v v ∧ e.v = .v v
        · rcases hvv with ⟨v, hv1, hv2, huv, hvv'⟩
          have hmem_v := hvi_eq v ⟨huv, hvv'⟩
          rw [ite_t ⟨v, hv1, hv2, huv, hvv'⟩, ite_t ⟨v, hmem_v⟩,
            ite_f (by rintro ⟨c, hc, _⟩; rw [hmem_v.1] at hc; cases sideToFin_inj hc), mul_one]
        · rw [ite_f hvv]
          have hnot_v : ¬ ∃ v : Fin A.V, i = sideToFin (.v v) ∧ sideToFin (.v v) ∉ ml := by
            rintro ⟨v, rfl, hnotm⟩
            rw [finToSide_sideToFin] at hu
            rcases non_main_stays_same_or_hex A hcs σ hpres (sideToFin (.v v)) hnotm with heq | hsh
            · rw [finToSide_sideToFin] at heq
              have hv0 : v.val ≠ 0 := by
                intro hz
                have hv'0 : v = ⟨0, by have := A.hV; omega⟩ := Fin.ext hz
                have hm0' : sideToFin (.v ⟨0, by have := A.hV; omega⟩) ∈ ml :=
                  (hclosed (sideToFin (.v ⟨0, by have := A.hV; omega⟩))).mpr
                    (by rw [hback2]; exact hmem0)
                exact hnotm (by simpa [hv'0] using hm0')
              have hvLast : v.val ≠ A.V - 1 := by
                intro hz
                have hv'L : v = ⟨A.V - 1, by have := A.hV; omega⟩ := Fin.ext hz
                have hmL' : sideToFin (.v ⟨A.V - 1, by have := A.hV; omega⟩) ∈ ml := by
                  rw [← hback0]; exact (hclosed (sideToFin .back)).mp hmem0
                exact hnotm (by simpa [hv'L] using hmL')
              have hev : e.v = .v v := by rw [hv', heq]
              have heu : e.u = .v v := hu
              exact hvv ⟨v, by omega, by omega, heu, hev⟩
            · rw [finToSide_sideToFin] at hsh; cases hsh
          rw [ite_f hnot_v, one_mul]
          by_cases hhex22 : ∃ c : Fin cs.length, e.u = .hex c 2 ∧ e.v = .hex c 2
          · rcases hhex22 with ⟨c, huc, hvc⟩
            have hic : i = sideToFin (.hex c 2) := by rw [← hri, ← hu, huc]
            have hf2 : hexLocalPerm A hcs σ hpres c 2 = 2 := by
              have hstay := hex_two_stays_internal A cs σ hpres c
              have hsp := (hexLocalPerm_spec A hcs σ hpres c).1 2 (Or.inr hstay)
              have hsv : finToSide (σ (sideToFin (.hex c 2))) = .hex c 2 := by
                rw [← hic, ← hv', hvc]
              exact (SideSlot.hex.inj (hsp.symm.trans hsv)).2
            rw [ite_t ⟨c, huc, hvc⟩, ite_t ⟨c, hic, hf2⟩]
          · rw [ite_f hhex22, ite_f (by
              rintro ⟨c, rfl, hf2⟩
              rw [finToSide_sideToFin] at hu
              have hstay := hex_two_stays_internal A cs σ hpres c
              have hsp := (hexLocalPerm_spec A hcs σ hpres c).1 2 (Or.inr hstay)
              rw [hf2] at hsp
              have heu : e.u = .hex c 2 := hu
              have hev : e.v = .hex c 2 := by rw [hv', hsp]
              exact hhex22 ⟨c, heu, hev⟩)]
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have p1 : (∏ i : Fin (sideCard A.V A.edges.length cs.length),
        if i = sideToFin .back then (-1 : Int) ^ A.V else 1) = (-1 : Int) ^ A.V := by
      simp [Finset.prod_ite_eq']
    have p2 : (∏ i : Fin (sideCard A.V A.edges.length cs.length),
        if ∃ v : Fin A.V, i = sideToFin (.v v) ∧ sideToFin (.v v) ∉ ml then (-1 : Int) else 1) =
        (-1 : Int) ^ (A.V - kv) := by
      rw [prod_neg_one_pow_count]
      congr 1
      have hcard_bij :
          (Finset.univ.filter fun i : Fin (sideCard A.V A.edges.length cs.length) =>
            ∃ v : Fin A.V, i = sideToFin (.v v) ∧ sideToFin (.v v) ∉ ml).card =
          (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∉ ml).card := by
        refine Finset.card_bij
          (fun i _ => match finToSide i with | .v v => v | _ => ⟨0, by have := A.hV; omega⟩)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with ⟨v, rfl, hv⟩
            rw [finToSide_sideToFin]; dsimp only; exact hv)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            rcases hi₁ with ⟨v₁, rfl, _⟩; rcases hi₂ with ⟨v₂, rfl, _⟩
            rw [finToSide_sideToFin, finToSide_sideToFin] at heq
            dsimp only at heq
            exact congrArg (fun v => sideToFin (.v v)) heq)
          (fun v hv => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨sideToFin (.v v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl, hv⟩⟩,
              by rw [finToSide_sideToFin]⟩)
      rw [hcard_bij]
      have hpart : (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∈ ml).card +
          (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∉ ml).card =
          (Finset.univ : Finset (Fin A.V)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp; exact em _
        · rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hkv_def : kv = (Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∈ ml).card := rfl
      rw [← hkv_def] at hpart
      omega
    have p3 : (∏ i : Fin (sideCard A.V A.edges.length cs.length),
        if ∃ c : Fin cs.length, i = sideToFin (.hex c 2) ∧
            hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1) =
        ∏ c : Fin cs.length, (if hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1) := by
      by_cases hC0 : cs.length = 0
      · have : IsEmpty (Fin cs.length) := ⟨fun c => by have hlt := c.isLt; omega⟩
        simp only [Fintype.prod_empty]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [ite_f (by rintro ⟨c, _⟩; exact IsEmpty.false c)]
      · have hC_pos : 0 < cs.length := Nat.pos_of_ne_zero hC0
        rw [prod_neg_one_pow_count, prod_neg_one_pow_count]
        congr 1
        refine Finset.card_bij
          (fun i _ => match finToSide i with | .hex c _ => c | _ => ⟨0, hC_pos⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with ⟨c, rfl, hc⟩
          rw [finToSide_sideToFin]; dsimp only; exact hc
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          rcases hi₁ with ⟨c₁, rfl, _⟩; rcases hi₂ with ⟨c₂, rfl, _⟩
          rw [finToSide_sideToFin, finToSide_sideToFin] at heq
          dsimp only at heq
          exact congrArg (fun c => sideToFin (.hex c 2)) heq
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          refine ⟨sideToFin (.hex c 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl, hc⟩⟩,
            by rw [finToSide_sideToFin]⟩
    rw [p1, p2, p3]
  let hexC : Fin cs.length → Int := fun c =>
    (Equiv.Perm.sign (hexLocalPerm A hcs σ hpres c) : Int) *
      (if hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1)
  let nextIdx : Fin ms.length → Fin ms.length := fun t =>
    ⟨if t.val + 1 < ms.length then t.val + 1 else 0, by split_ifs <;> omega⟩
  have hnext_bij : Function.Bijective nextIdx := by
    refine (Fintype.bijective_iff_injective_and_card nextIdx).mpr ⟨fun t₁ t₂ h => ?_, rfl⟩
    have hv := congrArg Fin.val h
    dsimp only [nextIdx] at hv
    split_ifs at hv <;> ext <;> omega
  let nextEquiv := Equiv.ofBijective nextIdx hnext_bij
  have hcyc_ms : ∀ t : Fin ms.length,
      cyclePerm ms (ms[t.val]'t.isLt) = ms[(nextIdx t).val]'(nextIdx t).isLt := by
    intro t
    dsimp only [nextIdx]
    split_ifs with h1
    · exact cyclePerm_apply_next ms hnd_ms t.val h1
    · have htl_last : t.val = ms.length - 1 := by omega
      have hne0 : 0 < ms.length := by omega
      have h1' : ms[t.val]'t.isLt = ms[ms.length - 1]'(Nat.sub_lt hne0 Nat.one_pos) :=
        congrArg (fun (k : Fin ms.length) => ms[k.val]'k.isLt)
          (show (⟨t.val, t.isLt⟩ : Fin ms.length) = ⟨ms.length - 1, Nat.sub_lt hne0 Nat.one_pos⟩
            from Fin.ext htl_last)
      rw [h1']
      exact cyclePerm_apply_end ms hne0 hnd_ms
  have hphi_sq : ∀ s : SideSlot A.V A.edges.length cs.length, phiSgn s * phiSgn s = 1 := fun s => by
    dsimp only [phiSgn]; split_ifs <;> simp
  have hphi_cancel :
      (∏ t : Fin ms.length,
        phiSgn (finToSide (ms[t.val]'t.isLt)) * phiSgn (finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt))) = 1 := by
    rw [Finset.prod_mul_distrib]
    have hshift : (∏ t : Fin ms.length, phiSgn (finToSide (ms[(nextEquiv t).val]'(nextEquiv t).isLt))) =
        ∏ t : Fin ms.length, phiSgn (finToSide (ms[t.val]'t.isLt)) :=
      Equiv.prod_comp nextEquiv fun t => phiSgn (finToSide (ms[t.val]'t.isLt))
    change (∏ t : Fin ms.length, phiSgn (finToSide (ms[t.val]'t.isLt))) *
        (∏ t : Fin ms.length, phiSgn (finToSide (ms[(nextEquiv t).val]'(nextEquiv t).isLt))) = 1
    rw [hshift, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun t _ => hphi_sq _
  have hstep_eq : ∀ t : Fin ms.length,
      edgeTerm (finToSide (ms[t.val]'t.isLt)) (finToSide (σ (ms[t.val]'t.isLt))) *
        (match finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
          | .hex c _ => hexC c | _ => 1) * (-1 : Int) =
      phiSgn (finToSide (ms[t.val]'t.isLt)) *
        phiSgn (finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt)) := by
    intro t
    have hL_step : L (ms[(nextIdx t).val]'(nextIdx t).isLt) = σ (ms[t.val]'t.isLt) := by
      rw [← hcyc_ms t, ← Equiv.Perm.mul_apply, hfactor]
    have hLa : ∀ x, L x = match finToSide x with
        | .hex c p => sideToFin (.hex c (hexLocalPerm A hcs σ hpres c p))
        | _ => x := fun x => by
      dsimp only [L]
      rw [foldr_liftHex_apply (hexLocalPerm A hcs σ hpres) _ (List.nodup_finRange _)]
      cases finToSide x <;> simp
    rw [hLa] at hL_step
    cases hnx : finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
    | v _ | back | seg _ _ =>
        rw [hnx] at hL_step
        dsimp only at hL_step
        rw [← hL_step, hnx]
        simp [edgeTerm, isHexSlot]
    | hex c p =>
        rw [hnx] at hL_step
        dsimp only at hL_step
        rw [← hL_step, finToSide_sideToFin]
        dsimp only
        have hmem_next : ms[(nextIdx t).val]'(nextIdx t).isLt ∈ ms := List.getElem_mem _
        have hk_next : keepInShort σ (ms[(nextIdx t).val]'(nextIdx t).isLt) = true :=
          ((hmem_ms _).mp hmem_next).2
        dsimp only [keepInShort] at hk_next
        rw [hnx] at hk_next; dsimp only at hk_next
        rw [Bool.not_eq_true'] at hk_next
        have hsp := (hexLocalPerm_spec A hcs σ hpres c).2
        cases hopt : (getHexVisit A hcs σ hpres c).1 with
        | none =>
            exfalso
            exact (hsp.1 hopt).1 p
              (by rw [← hnx, sideToFin_finToSide]; exact ((hmem_ms _).mp hmem_next).1)
        | some s =>
            rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hs⟩
            have hsp' := hsp.2 qIn pOut _ hopt
            have hunq := hexVisit_window_unique A hcs σ hpres c iMin iMax qIn pOut
              hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
              hiMin hiMax hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
              hs.2.2.2.2.2.2.2.2.1
            have hp_eq : p = pOut := by
              refine (hunq.1 p (by
                rw [← hnx, sideToFin_finToSide]; exact ((hmem_ms _).mp hmem_next).1)).mp ?_
              simpa [← hnx, sideToFin_finToSide] using hk_next
            rw [← hp_eq] at hsp'
            have hf_eq : hexLocalPerm A hcs σ hpres c p = qIn := hsp'.2.2.1
            have hhc : hexC c = - (hexSgn qIn * hexSgn p) := hsp'.2.2.2
            rw [hf_eq, hhc]
            simp [edgeTerm, isHexSlot, phiSgn, sideState, hexSgn]
            split_ifs <;> ring
  have htele :
      (∏ t : Fin ms.length, edgeTerm (finToSide (ms[t.val]'t.isLt)) (finToSide (σ (ms[t.val]'t.isLt)))) *
        (∏ t : Fin ms.length, match finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
          | .hex c _ => hexC c | _ => 1) * (-1 : Int) ^ ms.length = 1 := by
    have hp : (∏ t : Fin ms.length,
        (edgeTerm (finToSide (ms[t.val]'t.isLt)) (finToSide (σ (ms[t.val]'t.isLt))) *
          (match finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
            | .hex c _ => hexC c | _ => 1) * (-1 : Int))) = 1 := by
      rw [Finset.prod_congr rfl fun t _ => hstep_eq t, hphi_cancel]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at hp
    exact hp
  have hhex_prod_eq :
      (∏ t : Fin ms.length, match finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
        | .hex c _ => hexC c | _ => 1) = ∏ c : Fin cs.length, hexC c := by
    have hshift : (∏ t : Fin ms.length, match finToSide (ms[(nextIdx t).val]'(nextIdx t).isLt) with
        | .hex c _ => hexC c | _ => 1) =
        ∏ t : Fin ms.length, match finToSide (ms[t.val]'t.isLt) with
          | .hex c _ => hexC c | _ => 1 :=
      Equiv.prod_comp nextEquiv fun t => match finToSide (ms[t.val]'t.isLt) with
        | .hex c _ => hexC c | _ => 1
    rw [hshift]
    let vis := Finset.univ.filter fun c : Fin cs.length =>
      ∃ p : Fin 3, sideToFin (.hex c p) ∈ ml
    have hsplit_c : (∏ c : Fin cs.length, hexC c) =
        (∏ c ∈ vis, hexC c) * ∏ c ∈ Finset.univ \ vis, hexC c :=
      (Finset.prod_sdiff (Finset.subset_univ vis)).symm.trans (mul_comm _ _)
    have hunvis : (∏ c ∈ Finset.univ \ vis, hexC c) = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      simp only [vis, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_exists] at hc
      have hsp := (hexLocalPerm_spec A hcs σ hpres c).2
      cases hopt : (getHexVisit A hcs σ hpres c).1 with
      | none => exact (hsp.1 hopt).2
      | some s =>
          rcases s with ⟨⟨qIn, _⟩, iMin, hiMin, _, _, hs⟩
          exfalso; exact hc qIn (by rw [← hs.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _)
    rw [hsplit_c, hunvis, mul_one]
    have hms_eq_vis :
        (∏ t : Fin ms.length, match finToSide (ms[t.val]'t.isLt) with
          | .hex c _ => hexC c | _ => 1) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin ms.length => isHexSlot (finToSide (ms[t.val]'t.isLt)) = true),
          match finToSide (ms[t.val]'t.isLt) with | .hex c _ => hexC c | _ => 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun t : Fin ms.length => isHexSlot (finToSide (ms[t.val]'t.isLt)) = true)]
      have hrest : (∏ t ∈ Finset.univ.filter (fun t : Fin ms.length =>
          ¬ isHexSlot (finToSide (ms[t.val]'t.isLt)) = true),
          match finToSide (ms[t.val]'t.isLt) with | .hex c _ => hexC c | _ => 1) = 1 :=
        Finset.prod_eq_one fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          cases h : finToSide (ms[t.val]'t.isLt) with
          | v _ | back | seg _ _ => rfl
          | hex _ _ => rw [h] at ht; exact absurd rfl ht
      rw [hrest, mul_one]
    rw [hms_eq_vis]
    symm
    refine Finset.prod_bij
      (fun c hc =>
        let hne : ∃ t : Fin ms.length, ∃ p, finToSide (ms[t.val]'t.isLt) = .hex c p := by
          simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          cases hopt : (getHexVisit A hcs σ hpres c).1 with
          | none =>
              exfalso; rcases hc with ⟨p, hp⟩
              exact (getHexVisit A hcs σ hpres c).2 hopt p hp
          | some s =>
              rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hs⟩
              have hmem_out : sideToFin (.hex c pOut) ∈ ms := by
                refine (hmem_ms _).mpr ⟨?_, ?_⟩
                · rw [← hs.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _
                · dsimp only [keepInShort]; rw [finToSide_sideToFin, hs.2.2.2.2.2.2.2.2.1]; rfl
              obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem_out
              exact ⟨⟨t, ht⟩, pOut, by rw [hteq, finToSide_sideToFin]⟩
        Classical.choose hne)
      (fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsp := Classical.choose_spec (show ∃ t : Fin ms.length, ∃ p,
            finToSide (ms[t.val]'t.isLt) = .hex c p by
          simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          cases hopt : (getHexVisit A hcs σ hpres c).1 with
          | none => exfalso; rcases hc with ⟨p, hp⟩; exact (getHexVisit A hcs σ hpres c).2 hopt p hp
          | some s =>
              rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hs⟩
              have hmem_out : sideToFin (.hex c pOut) ∈ ms := by
                refine (hmem_ms _).mpr ⟨?_, ?_⟩
                · rw [← hs.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _
                · dsimp only [keepInShort]; rw [finToSide_sideToFin, hs.2.2.2.2.2.2.2.2.1]; rfl
              obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem_out
              exact ⟨⟨t, ht⟩, pOut, by rw [hteq, finToSide_sideToFin]⟩)
        rcases hsp with ⟨p, hp⟩; rw [hp]; rfl)
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have hsp1 := Classical.choose_spec (show ∃ t : Fin ms.length, ∃ p,
            finToSide (ms[t.val]'t.isLt) = .hex c₁ p by
          simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁
          cases hopt : (getHexVisit A hcs σ hpres c₁).1 with
          | none => exfalso; rcases hc₁ with ⟨p, hp⟩; exact (getHexVisit A hcs σ hpres c₁).2 hopt p hp
          | some s =>
              rcases s with ⟨⟨_, pOut⟩, _, _, _, _, hs⟩
              have hmem_out : sideToFin (.hex c₁ pOut) ∈ ms := by
                refine (hmem_ms _).mpr
                  ⟨by rw [← hs.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _, ?_⟩
                dsimp only [keepInShort]; rw [finToSide_sideToFin, hs.2.2.2.2.2.2.2.2.1]; rfl
              obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem_out
              exact ⟨⟨t, ht⟩, pOut, by rw [hteq, finToSide_sideToFin]⟩)
        have hsp2 := Classical.choose_spec (show ∃ t : Fin ms.length, ∃ p,
            finToSide (ms[t.val]'t.isLt) = .hex c₂ p by
          simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hc₂
          cases hopt : (getHexVisit A hcs σ hpres c₂).1 with
          | none => exfalso; rcases hc₂ with ⟨p, hp⟩; exact (getHexVisit A hcs σ hpres c₂).2 hopt p hp
          | some s =>
              rcases s with ⟨⟨_, pOut⟩, _, _, _, _, hs⟩
              have hmem_out : sideToFin (.hex c₂ pOut) ∈ ms := by
                refine (hmem_ms _).mpr
                  ⟨by rw [← hs.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _, ?_⟩
                dsimp only [keepInShort]; rw [finToSide_sideToFin, hs.2.2.2.2.2.2.2.2.1]; rfl
              obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem_out
              exact ⟨⟨t, ht⟩, pOut, by rw [hteq, finToSide_sideToFin]⟩)
        rw [heq] at hsp1
        rcases hsp1 with ⟨p₁, hp1⟩; rcases hsp2 with ⟨p₂, hp2⟩
        exact (SideSlot.hex.inj (hp1.symm.trans hp2)).1)
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        cases hft : finToSide (ms[t.val]'t.isLt) with
        | v _ | back | seg _ _ => rw [hft] at ht; cases ht
        | hex c p =>
            have hc_vis : c ∈ vis := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨p, by rw [← hft, sideToFin_finToSide]; exact ((hmem_ms _).mp (List.getElem_mem _)).1⟩⟩
            refine ⟨c, hc_vis, ?_⟩
            have hsp := Classical.choose_spec (show ∃ t' : Fin ms.length, ∃ p',
                finToSide (ms[t'.val]'t'.isLt) = .hex c p' by exact ⟨t, p, hft⟩)
            rcases hsp with ⟨p', hp'⟩
            have hsame : ∀ t₁ t₂ : Fin ms.length, ∀ p₁ p₂,
                finToSide (ms[t₁.val]'t₁.isLt) = .hex c p₁ →
                finToSide (ms[t₂.val]'t₂.isLt) = .hex c p₂ → t₁ = t₂ := by
              intro t₁ t₂ p₁ p₂ h₁ h₂
              have hm1 := (hmem_ms _).mp (List.getElem_mem t₁.isLt)
              have hm2 := (hmem_ms _).mp (List.getElem_mem t₂.isLt)
              dsimp only [keepInShort] at hm1 hm2
              rw [h₁] at hm1; dsimp only at hm1; rw [Bool.not_eq_true'] at hm1
              rw [h₂] at hm2; dsimp only at hm2; rw [Bool.not_eq_true'] at hm2
              cases hopt : (getHexVisit A hcs σ hpres c).1 with
              | none => exact False.elim ((getHexVisit A hcs σ hpres c).2 hopt p₁
                  (by rw [← h₁, sideToFin_finToSide]; exact hm1.1))
              | some s =>
                  rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hs⟩
                  have hunq := hexVisit_window_unique A hcs σ hpres c iMin iMax qIn pOut
                    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
                    hiMin hiMax hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
                    hs.2.2.2.2.2.2.2.2.1
                  have hp1_out : p₁ = pOut := (hunq.1 p₁ (by
                    rw [← h₁, sideToFin_finToSide]; exact hm1.1)).mp
                    (by simpa [← h₁, sideToFin_finToSide] using hm1.2)
                  have hp2_out : p₂ = pOut := (hunq.1 p₂ (by
                    rw [← h₂, sideToFin_finToSide]; exact hm2.1)).mp
                    (by simpa [← h₂, sideToFin_finToSide] using hm2.2)
                  subst hp1_out; subst hp2_out
                  have hfeq : ms[t₁.val]'t₁.isLt = ms[t₂.val]'t₂.isLt := by
                    have hcon := congrArg sideToFin (h₁.trans h₂.symm)
                    rwa [sideToFin_finToSide, sideToFin_finToSide] at hcon
                  have hinj := List.nodup_iff_injective_getElem.mp hnd_ms hfeq
                  exact Fin.ext (congrArg Fin.val hinj)
            exact (hsame t _ p p' hft hp').symm)
      (fun c hc => by
        have hsp := Classical.choose_spec (show ∃ t' : Fin ms.length, ∃ p',
            finToSide (ms[t'.val]'t'.isLt) = .hex c p' by
          simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          cases hopt : (getHexVisit A hcs σ hpres c).1 with
          | none => exfalso; rcases hc with ⟨p, hp⟩; exact (getHexVisit A hcs σ hpres c).2 hopt p hp
          | some s =>
              rcases s with ⟨⟨_, pOut⟩, _, _, _, _, hs⟩
              have hmem_out : sideToFin (.hex c pOut) ∈ ms := by
                refine (hmem_ms _).mpr
                  ⟨by rw [← hs.2.2.2.2.2.2.1, sideToFin_finToSide]; exact List.getElem_mem _, ?_⟩
                dsimp only [keepInShort]; rw [finToSide_sideToFin, hs.2.2.2.2.2.2.2.2.1]; rfl
              obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem_out
              exact ⟨⟨t, ht⟩, pOut, by rw [hteq, finToSide_sideToFin]⟩)
        rcases hsp with ⟨p', hp'⟩
        rw [hp'])
  have hedge_prod_eq :
      (∏ t : Fin ms.length, edgeTerm (finToSide (ms[t.val]'t.isLt)) (finToSide (σ (ms[t.val]'t.isLt)))) =
      (-1 : Int) ^ (1 + kv) := by
    have ht_eq : ∀ t : Fin ms.length,
        edgeTerm (finToSide (ms[t.val]'t.isLt)) (finToSide (σ (ms[t.val]'t.isLt))) =
          (if isVOrBack (finToSide (σ (ms[t.val]'t.isLt))) then (-1 : Int) else 1) := by
      intro t
      obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A cs σ hpres (finToSide (ms[t.val]'t.isLt))
      have hrm : sideToFin (finToSide (ms[t.val]'t.isLt)) = ms[t.val]'t.isLt := sideToFin_finToSide _
      rw [hrm] at hv
      have hne_uv : e.u ≠ e.v := fun heq => by
        rw [hu, hv] at heq
        have hfix : σ (ms[t.val]'t.isLt) = ms[t.val]'t.isLt := by
          have hcon := congrArg sideToFin heq
          rw [sideToFin_finToSide, sideToFin_finToSide] at hcon
          exact hcon.symm
        have hm_ml := ((hmem_ms _).mp (List.getElem_mem t.isLt)).1
        obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp hm_ml
        have hml_len : ml.length = (orbitList σ (sideToFin .back)).length := rfl
        have hget : ∀ r (hr : r < ml.length), ml[r]'hr = (σ ^ r) (sideToFin .back) := fun r _ => by
          simp only [ml, orbitList, List.getElem_map, List.getElem_range]
        have hnd_ml : ml.Nodup := (orbitList_props σ (sideToFin .back)).1
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hk1 | hkl
        · have hk1' : k + 1 < ml.length := by omega
          have hk1_eq : ml[k + 1]'hk1' = ml[k]'hk := by
            rw [hget (k + 1) hk1', pow_succ', Equiv.Perm.mul_apply, ← hget k hk, hkm, hfix]
          have hidx := List.nodup_iff_injective_getElem.mp hnd_ml
            (a₁ := ⟨k + 1, hk1'⟩) (a₂ := ⟨k, hk⟩) hk1_eq
          have hval := congrArg Fin.val hidx; dsimp only at hval; omega
        · have hne0 : 0 < ml.length := by omega
          have hkm' : ml[k]'hk = ml[ml.length - 1]'(Nat.sub_lt hne0 Nat.one_pos) :=
            congrArg (fun (r : Fin ml.length) => ml[r.val]'r.isLt)
              (show (⟨k, hk⟩ : Fin ml.length) = ⟨ml.length - 1, Nat.sub_lt hne0 Nat.one_pos⟩
                from Fin.ext hkl)
          have hback_eq : ms[t.val]'t.isLt = sideToFin (.v ⟨0, by have := A.hV; omega⟩) := by
            rw [← hkm, hkm', hml (hml_len ▸ hne0)]
          rw [hback_eq, hback2] at hfix
          cases sideToFin_inj hfix
      have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) := fun c a b ⟨h1, h2⟩ => by
        have hk := ((hmem_ms _).mp (List.getElem_mem t.isLt)).2
        dsimp only [keepInShort] at hk
        rw [hu] at h1; rw [hv] at h2
        rw [h1] at hk; dsimp only at hk; rw [h2] at hk; simp [sameHex] at hk
      have het := (rawEdge_hex_and_sgn A cs he).2.2.1 hnh hne_uv
      rwa [hu, hv] at het
    rw [Finset.prod_congr rfl fun t _ => ht_eq t, prod_neg_one_pow_count]
    congr 1
    let S_V := Finset.univ.filter fun x : Fin (sideCard A.V A.edges.length cs.length) =>
      x ∈ ml ∧ isVOrBack (finToSide x) = true
    have hcard_ms : (Finset.univ.filter fun t : Fin ms.length =>
        isVOrBack (finToSide (σ (ms[t.val]'t.isLt))) = true).card = S_V.card := by
      refine Finset.card_bij (fun t _ => σ (ms[t.val]'t.isLt)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_V] at ht ⊢
        exact ⟨(hclosed _).mp ((hmem_ms _).mp (List.getElem_mem t.isLt)).1, ht⟩
      · intro t₁ _ t₂ _ heq
        have hinj := List.nodup_iff_injective_getElem.mp hnd_ms (σ.injective heq)
        exact Fin.ext (congrArg Fin.val hinj)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_V] at hy
        obtain ⟨hy_ml, hy_vb⟩ := hy
        let x := σ.symm y
        have hxml : x ∈ ml := (hclosed x).mpr (by simpa [x] using hy_ml)
        have hkx : keepInShort σ x = true := by
          dsimp only [keepInShort]
          cases hfx : finToSide x with
          | v _ | back | seg _ _ => rfl
          | hex c p =>
              have hsy : σ x = y := Equiv.apply_symm_apply σ y
              rw [hsy]
              cases hfy : finToSide y with
              | hex _ _ => rw [hfy] at hy_vb; cases hy_vb
              | v _ | back | seg _ _ => simp [sameHex]
        obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp ((hmem_ms x).mpr ⟨hxml, hkx⟩)
        refine ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change isVOrBack (finToSide (σ (ms[t]'ht))) = true
          rw [htx]; simpa [x] using hy_vb⟩, by
            change σ (ms[t]'ht) = y; rw [htx]; exact Equiv.apply_symm_apply σ y⟩
    have hcard_sv : S_V.card = 1 + kv := by
      have hsplit_sv : S_V = insert (sideToFin .back)
          ((Finset.univ.filter fun v : Fin A.V => sideToFin (.v v) ∈ ml).image
            fun v => sideToFin (.v v)) := by
        ext y
        simp only [S_V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · rintro ⟨hy_ml, hy_vb⟩
          cases hfy : finToSide y with
          | back => left; rw [← hfy, sideToFin_finToSide]
          | v v => right; exact ⟨v, by rwa [← hfy, sideToFin_finToSide], by rw [← hfy, sideToFin_finToSide]⟩
          | hex _ _ | seg _ _ => rw [hfy] at hy_vb; cases hy_vb
        · rintro (rfl | ⟨v, hv_ml, rfl⟩)
          · exact ⟨hmem0, by simp [isVOrBack, finToSide_sideToFin]⟩
          · exact ⟨hv_ml, by simp [isVOrBack, finToSide_sideToFin]⟩
      rw [hsplit_sv, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun a b h =>
          SideSlot.v.inj (sideToFin_inj h)), add_comm]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, _, hcon⟩
      cases sideToFin_inj hcon
    exact hcard_ms.trans hcard_sv
  rw [hhex_prod_eq, hedge_prod_eq] at htele
  have hpow_neg1 : ∀ a : Nat, (-1 : Int) ^ a * (-1 : Int) ^ a = 1 := fun a => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h3m : 3 ≤ ms.length := h3_ms
  have hms_split : (-1 : Int) ^ ms.length = (-1 : Int) ^ (ms.length - 1) * (-1 : Int) := by
    conv_lhs => rw [show ms.length = (ms.length - 1) + 1 by omega, pow_succ]
  have heq_hex : (-1 : Int) ^ (ms.length - 1) * ∏ c : Fin cs.length, hexC c = (-1 : Int) ^ kv := by
    have hstep1 := congrArg (· * ((-1 : Int) ^ (1 + kv) * (-1 : Int))) htele
    have hlhs : (-1 : Int) ^ (1 + kv) * (∏ c : Fin cs.length, hexC c) * (-1 : Int) ^ ms.length *
        ((-1 : Int) ^ (1 + kv) * (-1 : Int)) =
        (-1 : Int) ^ (ms.length - 1) * (∏ c : Fin cs.length, hexC c) *
          ((-1 : Int) ^ (1 + kv) * (-1 : Int) ^ (1 + kv)) * ((-1 : Int) * (-1 : Int)) := by
      rw [hms_split]; ring
    have hrhs : 1 * ((-1 : Int) ^ (1 + kv) * (-1 : Int)) = (-1 : Int) ^ kv := by
      rw [one_mul, pow_add, pow_one]; ring
    rw [hlhs, hrhs, hpow_neg1 (1 + kv), mul_one, show (-1 : Int) * (-1 : Int) = 1 by norm_num, mul_one] at hstep1
    exact hstep1
  rw [hσ_sign, hbip_prod]
  have hcomb :
      (-1 : Int) ^ (ms.length - 1) *
          (∏ c : Fin cs.length, (Equiv.Perm.sign (hexLocalPerm A hcs σ hpres c) : Int)) *
          ((-1 : Int) ^ A.V * (-1 : Int) ^ (A.V - kv) *
            ∏ c : Fin cs.length, (if hexLocalPerm A hcs σ hpres c 2 = 2 then (-1 : Int) else 1)) =
      ((-1 : Int) ^ (ms.length - 1) * ∏ c : Fin cs.length, hexC c) *
        (-1 : Int) ^ A.V * (-1 : Int) ^ (A.V - kv) := by
    conv_rhs =>
      simp only [hexC]
      rw [Finset.prod_mul_distrib]
    ring
  rw [hcomb, heq_hex, mul_assoc, ← pow_add, ← pow_add,
    show kv + (A.V + (A.V - kv)) = 2 * A.V by omega, pow_mul]
  norm_num

/-- **Constructed Planar Signed Bipartite Matching Instance `abpToPlanarBip A`:**
compiles every normalized `NormABP F n` into a verified zero-crossing planar bipartite graph
with Kasteleyn sign constant `1`. -/
def abpToPlanarBip {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    PlanarBipInstance F n where
  m := sideCard A.V A.edges.length (normCrossings A).length
  edges := abpBipEdges A (normCrossings A)
  simple := abpBipEdges_simple A (normCrossings A)
  pos := abpPos A (normCrossings A)
  planar := abpBipEdges_planar A
  eps := 1
  kasteleyn := abpBipEdges_kasteleyn A

/-- Polynomial upper bound `(abpToPlanarBip A).size ≤ 16 * (A.V + A.edges.length + 2)^4`. -/
theorem abpToPlanarBip_size_le {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    (abpToPlanarBip A).size ≤ 16 * (A.V + A.edges.length + 2) ^ 4 := by
  dsimp only [PlanarBipInstance.size, abpToPlanarBip, sideCard]
  have hC := normCrossings_length_le A
  have he := abpBipEdges_length_le A
  set E := A.edges.length
  set C := (normCrossings A).length
  set S := A.V + E + 2
  have hS2 : 2 ≤ S := by omega
  have hC_le : C ≤ 2 * E ^ 2 := by
    calc C ≤ 2 * E * E := hC
      _ = 2 * E ^ 2 := by ring
  have hmul : A.V + 3 + 7 * C + E * (10 + 3 * C) =
      A.V + 3 + 7 * C + 10 * E + 3 * E * C := by ring
  have he' : (abpBipEdges A (normCrossings A)).length ≤
      A.V + 3 + 7 * C + 10 * E + 3 * E * C := by
    rw [← hmul]
    exact he
  have h1 : A.V + 1 + 3 * C + 4 * E + (abpBipEdges A (normCrossings A)).length + 1 ≤
      (2 * A.V + 5) + 10 * C + 14 * E + 3 * E * C := by
    omega
  have hV_le : A.V ≤ S := by omega
  have hE_le : E ≤ S := by omega
  have hS2_sq : 4 ≤ S * S := Nat.mul_le_mul hS2 hS2
  have hS3 : 8 ≤ S * (S * S) := Nat.mul_le_mul hS2 hS2_sq
  have hE2 : E ^ 2 ≤ S * S := by rw [sq]; exact Nat.mul_le_mul hE_le hE_le
  have hE3 : E ^ 3 ≤ S * (S * S) := by
    rw [show E ^ 3 = E * (E * E) by ring]
    exact Nat.mul_le_mul hE_le (Nat.mul_le_mul hE_le hE_le)
  have hpow4 : S ^ 4 = S * (S * (S * S)) := by ring
  have hC_mul : 3 * E * C ≤ 6 * E ^ 3 := by
    calc 3 * E * C ≤ 3 * E * (2 * E ^ 2) := Nat.mul_le_mul_left (3 * E) hC_le
      _ = 6 * E ^ 3 := by ring
  have hA : 2 * A.V + 5 ≤ 3 * S ^ 4 := by
    have h5S : 2 * A.V + 5 ≤ 5 * S := by omega
    have h5S3 : 5 * S ≤ S * (S * (S * S)) := by
      have : 5 * S ≤ S * 8 := by omega
      exact this.trans (Nat.mul_le_mul_left S hS3)
    rw [hpow4]; omega
  have hB : 10 * C ≤ 5 * S ^ 4 := by
    calc 10 * C ≤ 20 * E ^ 2 := by omega
      _ = 5 * (4 * E ^ 2) := by ring
      _ ≤ 5 * ((S * S) * (S * S)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hS2_sq hE2)
      _ = 5 * S ^ 4 := by ring
  have hD : 14 * E ≤ 2 * S ^ 4 := by
    calc 14 * E ≤ 2 * (8 * E) := by omega
      _ ≤ 2 * ((S * (S * S)) * S) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hS3 hE_le)
      _ = 2 * S ^ 4 := by ring
  have hF : 3 * E * C ≤ 3 * S ^ 4 := by
    calc 3 * E * C ≤ 6 * E ^ 3 := hC_mul
      _ = 3 * (2 * E ^ 3) := by ring
      _ ≤ 3 * (S * (S * (S * S))) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hS2 hE3)
      _ = 3 * S ^ 4 := by ring
  calc A.V + 1 + 3 * C + 4 * E + (abpBipEdges A (normCrossings A)).length + 1
      ≤ (2 * A.V + 5) + 10 * C + 14 * E + 3 * E * C := h1
    _ ≤ 3 * S ^ 4 + 5 * S ^ 4 + 2 * S ^ 4 + 3 * S ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hD) hF
    _ ≤ 16 * S ^ 4 := by
        set S4 := S ^ 4
        omega

end PNP.HexPlanarKasteleynSignCore
