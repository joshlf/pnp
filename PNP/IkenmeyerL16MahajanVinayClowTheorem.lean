/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IkenmeyerL16DetComplexityCore

/-!
# Mahajan-Vinay Clow Involution and Determinantal-ABP Model-Comparison Bounds

This module formalizes the Mahajan-Vinay layered algebraic branching program, inline
self-contained clow-sequence sign-reversing involution, and quantitative determinantal/ABP
model-comparison bounds from Christian Ikenmeyer and J. M. Landsberg, *"On the complexity of
the permanent in various computational models"* (*J. Pure Appl. Algebra* 221(12):2911-2927,
2017; `arXiv:1610.00159v1`), Sections 3 (Propositions 2.3 and 3.2, Lemma 3.3) and 4
(Theorem 4.1(2)-(3)), anchored on `PNP.IkenmeyerL16DetComplexityCore`.

## Main Results

1. **Repaired Mahajan-Vinay Layered ABP and Layer Counts (Section 1, Prop. 3.2 & Lemma 3.3):**
   - Constructs `mvHomogIMM R m hm` of exact size `(m^3 - m) / 3 + 1` and `mvDegLayeredABP R m hm`
     of exact size `(m^3 - m) / 3 + 2` with repaired layer width `i * (i + 1) / 2 + i * (m - i)`
     and repaired closing-head upper bound `h' <= min(m, i + 2)` in 1-indexed coordinates, plus
     explicit witnesses refuting the unpatched formulas at `m = 3`.
2. **Inline Self-Contained Mahajan-Vinay Clow-Sequence Involution (Section 2):**
   - Enumerates valid clow sequences matching the repaired prefix-head invariant via
     `mvPartialClows`, constructs the right-to-left split/merge involution `clowInvolution`
     preserving all invariants while negating polynomial weight on non-cycle-covers, and bijects
     fixed points with `Equiv.Perm (Fin m)` preserving monomial weight and permutation sign.
   - Proves `(mvHomogIMM R m hm).eval = detPoly R m` over every commutative ring `R`.
3. **Proposition 2.3 and Theorem 4.1(2)-(3) (Section 3):**
   - Deduces `rdc F (detPoly F m) <= (m^3 - m) / 3 + 1` for every `1 <= m` and field `F`.
   - Composes any `AffineDetRep` into a `LayeredABP` via affine-form edge substitution
     (`layeredABPSubstDetRep`), proving `labpc R P <= ((dc R P)^3 - dc R P) / 3 + 2` and
     `rdc F P <= ((dc F P)^3 - dc F P) / 3 + 1` whenever `eval 0 P = 0`.
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16MahajanVinayClowTheorem

open PNP.CaiChenLiCharNe2HessianCore
open PNP.IkenmeyerL16DetComplexityCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_left {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_eq_right {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : Not P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

private theorem field_mul_inv_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    c * Inv.inv c = 1 := by
  simpa using Units.mul_inv (Units.mk0 c hc)

/-! ## Section 2: Repaired Mahajan-Vinay Layered ABP and Layer Counts (Prop. 3.2 & Lemma 3.3) -/

section MVConstruction

/-- Vertex predicate for layer `k` (`0 <= k < m`) of the repaired Mahajan-Vinay layered ABP
in 0-indexed coordinates `(h, u)` (`0 <= h, u < m`):
- layer `0` contains only `(0, 0)`;
- layer `k` (`1 <= k < m`) contains diagonal clow-openings `(h, h)` with `1 <= h <= k`
  (equivalently `2 <= h + 1 <= k + 1` in 1-indexed notation) and strict-upper vertices `(h, u)`
  with `0 <= h < k` and `h < u < m`. -/
def mvLayerPred (m k : Nat) (p : Prod (Fin m) (Fin m)) : Prop :=
  if k = 0 then p.1.val = 0 /\ p.2.val = 0
  else (p.1 = p.2 /\ 1 <= p.1.val /\ p.1.val <= k) \/ (p.1.val < p.2.val /\ p.1.val < k)

instance instDecidableMvLayerPred (m k : Nat) (p : Prod (Fin m) (Fin m)) :
    Decidable (mvLayerPred m k p) := by
  unfold mvLayerPred
  infer_instance

/-- Vertices in layer `k` (`0 <= k < m`) of the repaired Mahajan-Vinay layered ABP. -/
abbrev MVVertex (m k : Nat) : Type := { p : Prod (Fin m) (Fin m) // mvLayerPred m k p }

/-- Layer `0` of the Mahajan-Vinay ABP has exactly `1` vertex, namely `(0, 0)`. -/
theorem card_mvVertex_zero {m : Nat} (hm : 1 <= m) :
    Fintype.card (MVVertex m 0) = 1 := by
  let v0 : MVVertex m 0 := Subtype.mk (Fin.mk 0 hm, Fin.mk 0 hm) (by simp [mvLayerPred])
  rw [Fintype.card_eq_one_iff]
  refine Exists.intro v0 fun v => ?_
  apply Subtype.ext
  have hp := v.property
  simp only [mvLayerPred, ite_true] at hp
  exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)

/-- Helper: cardinality of `{ x : Fin m | a <= x.val /\ x.val < b }` for `b <= m` is `b - a`. -/
private theorem card_fin_filter_Ico {m a b : Nat} (hb : b <= m) :
    (Finset.univ.filter (fun x : Fin m => a <= x.val /\ x.val < b)).card = b - a := by
  have heq : (Finset.univ.filter (fun x : Fin m => a <= x.val /\ x.val < b)) =
      (Finset.Ico a b).attach.image
        (fun x => Fin.mk x.1 (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hb)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    constructor
    . intro hx; exact Exists.intro x.val (Exists.intro hx (Fin.ext rfl))
    . intro hy
      cases hy with | intro c hc => cases hc with | intro hc12 hx => rw [<- hx]; exact hc12
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico]

/-- Repaired Lemma 3.3 layer count: for `1 <= k < m`, layer `k` contains exactly
`k * (k + 1) / 2 + k * (m - k)` vertices. -/
theorem card_mvVertex_pos {m k : Nat} (hk1 : 1 <= k) (hkm : k < m) :
    Fintype.card (MVVertex m k) = k * (k + 1) / 2 + k * (m - k) := by
  have hk0 : Ne k 0 := by omega
  let D : Finset (Prod (Fin m) (Fin m)) :=
    Finset.univ.filter (fun p => p.1 = p.2 /\ 1 <= p.1.val /\ p.1.val <= k)
  let U : Finset (Prod (Fin m) (Fin m)) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val /\ p.1.val < k)
  have hS : Finset.univ.filter (mvLayerPred m k) = Union.union D U := by
    ext p; simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mvLayerPred, hk0, ite_false]
  have hdisj : Disjoint D U := Finset.disjoint_left.mpr fun p hD hU => by
    simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and] at hD hU
    rw [hD.1] at hU; exact Nat.lt_irrefl _ hU.1
  have hcardD : D.card = k := by
    have hD_eq : D = (Finset.univ.filter (fun x : Fin m => 1 <= x.val /\ x.val < k + 1)).image
        (fun x => (x, x)) := by
      ext p; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      . intro hp; exact Exists.intro p.1 (And.intro (by omega) (Prod.ext rfl hp.1))
      . intro hx; cases hx with | intro a ha =>
        rw [<- ha.2]; exact And.intro rfl (And.intro ha.1.1 (Nat.le_of_lt_succ ha.1.2))
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      card_fin_filter_Ico (show k + 1 <= m by omega)]
    omega
  let mkPair : Fin m -> Function.Embedding (Fin m) (Prod (Fin m) (Fin m)) := fun h =>
    Function.Embedding.mk (fun u => (h, u)) (fun _ _ heq => congrArg Prod.snd heq)
  have hcardU : U.card = Finset.sum (Finset.range k) (fun h => m - 1 - h) := by
    have hU_eq : U = (Finset.univ.filter (fun h : Fin m => h.val < k)).biUnion (fun h =>
        (Finset.univ.filter (fun u : Fin m => h.val < u.val)).map (mkPair h)) := by
      ext p; simp only [U, mkPair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      . intro hp; exact Exists.intro p.1 (And.intro hp.2 (Exists.intro p.2 (And.intro hp.1 rfl)))
      . intro hx; cases hx with | intro a ha => cases ha.2 with | intro b hb =>
        rw [<- hb.2]; exact And.intro hb.1 ha.1
    rw [hU_eq, Finset.card_biUnion]
    . have hmap : Finset.sum (Finset.univ.filter (fun h : Fin m => h.val < k))
          (fun h => ((Finset.univ.filter (fun u : Fin m => h.val < u.val)).map (mkPair h)).card) =
          Finset.sum (Finset.univ.filter (fun h : Fin m => h.val < k)) (fun h => m - 1 - h.val) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.card_map]
        have heq_f : Finset.univ.filter (fun u : Fin m => h.val < u.val) =
            Finset.univ.filter (fun u : Fin m => h.val + 1 <= u.val /\ u.val < m) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
            Iff.intro (fun hu => And.intro hu u.isLt) (fun hu => hu.1)
        rw [heq_f, card_fin_filter_Ico (le_refl m)]; omega
      rw [hmap]
      refine Finset.sum_bij (fun h _ => h.val)
        (fun _ hh => Finset.mem_range.mpr (Finset.mem_filter.mp hh).2)
        (fun _ _ _ _ heq => Fin.ext heq)
        (fun b hb => Exists.intro (Fin.mk b (by have := Finset.mem_range.mp hb; omega))
          (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Finset.mem_range.mp hb))) rfl))
        (fun _ _ => rfl)
    . intro h1 _ h2 _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Finset.mem_map, mkPair] at hp1 hp2
        cases hp1 with | intro a1 ha1 => cases hp2 with | intro a2 ha2 =>
        exact hne (congrArg Prod.fst (ha1.2.trans ha2.2.symm))
  rw [Fintype.card_subtype, hS, Finset.card_union_of_disjoint hdisj, hcardD, hcardU]
  have harith : forall t : Nat, t <= m ->
      2 * (t + Finset.sum (Finset.range t) (fun h => m - 1 - h)) =
        t * (t + 1) + 2 * t * (m - t) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; rw [Finset.sum_range_succ]; have hprev := ih (by omega)
      zify [ht, show t <= m by omega, show t <= m - 1 by omega, show 1 <= m by omega] at hprev
      zify [ht, show t <= m by omega, show t <= m - 1 by omega, show 1 <= m by omega]; linarith
  have h2 := harith k (Nat.le_of_lt hkm)
  cases even_iff_two_dvd.mp (Nat.even_mul_succ_self k) with
  | intro q hq =>
    rw [hq, Nat.mul_div_right q (by decide)]; rw [hq] at h2
    have hmul : 2 * k * (m - k) = 2 * (k * (m - k)) := by ring
    omega

/-- Exact Mahajan-Vinay total IMM size identity (Lemma 3.3):
`sum_{k < m} Fintype.card (MVVertex m k) = (m^3 - m) / 3 + 1` for every `1 <= m`. -/
theorem sum_card_mvVertex {m : Nat} (hm : 1 <= m) :
    Finset.sum Finset.univ (fun k : Fin m => Fintype.card (MVVertex m k.val)) =
      (m ^ 3 - m) / 3 + 1 := by
  have hsplit : Finset.sum Finset.univ (fun k : Fin m => Fintype.card (MVVertex m k.val)) =
      1 + Finset.sum (Finset.Ico 1 m) (fun k => k * (k + 1) / 2 + k * (m - k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Fintype.card (MVVertex m k)) m]
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), card_mvVertex_zero hm]
    exact congrArg (fun s => 1 + s) (Finset.sum_congr rfl fun k hk =>
      card_mvVertex_pos (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
  rw [hsplit]
  have hlin_all : forall u : Nat, 1 <= u -> 2 * Finset.sum (Finset.Ico 1 u) (fun k => k) = u * (u - 1) := by
    intro u; induction u with
    | zero => intro h; omega
    | succ t iht =>
      intro _; by_cases ht0 : t = 0
      . subst ht0; simp
      . have hI : Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), mul_add, iht (by omega), Nat.add_sub_cancel]
        have ht1 : 1 <= t := by omega
        zify [ht1]; ring
  have hsum6 : forall n : Nat, 1 <= n ->
      6 * Finset.sum (Finset.Ico 1 n) (fun k => k * (k + 1) / 2 + k * (n - k)) = 2 * (n ^ 3 - n) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _; by_cases hn0 : n = 0
      . subst hn0; simp
      . have hn1 : 1 <= n := by omega
        have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hshift : Finset.sum (Finset.Ico 1 n) (fun k => k * (k + 1) / 2 + k * (n + 1 - k)) =
            Finset.sum (Finset.Ico 1 n) (fun k => k * (k + 1) / 2 + k * (n - k)) +
              Finset.sum (Finset.Ico 1 n) (fun k => k) := by
          rw [<- Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k < n := (Finset.mem_Ico.mp hk).2
          rw [show n + 1 - k = (n - k) + 1 by omega]; ring
        rw [hshift]
        have hlin := hlin_all n hn1; have hprev := ih hn1
        cases even_iff_two_dvd.mp (Nat.even_mul_succ_self n) with
        | intro q hq =>
          have hterm : n * (n + 1) / 2 + n * (n + 1 - n) = q + n := by
            rw [show n + 1 - n = 1 by omega, mul_one, hq, Nat.mul_div_right q (by decide)]
          rw [hterm]
          have hle_n : n <= n ^ 3 := by nlinarith
          have hle_n1 : n + 1 <= (n + 1) ^ 3 := by nlinarith
          zify [hle_n, hle_n1, hn1] at hprev hlin hq; zify [hle_n, hle_n1, hn1]; linarith
  have h6 := hsum6 m hm
  cases (Exists.intro (Finset.sum (Finset.Ico 1 m) (fun k => k * (k + 1) / 2 + k * (m - k))) (by omega) :
      Dvd.dvd 3 (m ^ 3 - m)) with
  | intro q hq => omega

/-- Sign factor `(-1) ^ (m - 1)` attached to the final clow-closing edges of `mvHomogIMM`. -/
def mvFinalSign (R : Type*) [CommRing R] (m : Nat) : R :=
  (-1 : R) ^ (m - 1)

/-- Single-step linear weight between layer-`k` vertex `(h, u)` and layer-`(k + 1)` vertex
`(h', u')` in the repaired Mahajan-Vinay construction (`k + 1 < m`):
- extend current clow (`h' = h` and `h < u'`): `+ X (u, u')`;
- close current clow and open new head `h'` (`h' = u'` and `h < h'`, automatically satisfying
  `h' <= k + 1` by membership in `MVVertex m (k + 1)`): `- X (u, h)`;
- otherwise `0`. -/
def mvStepCoeff (R : Type*) [CommRing R] {m : Nat}
    (p q : Prod (Fin m) (Fin m)) (s : Prod (Fin m) (Fin m)) : R :=
  if q.1 = p.1 /\ p.1.val < q.2.val then
    if s = (p.2, q.2) then 1 else 0
  else if q.1 = q.2 /\ p.1.val < q.1.val then
    if s = (p.2, p.1) then -1 else 0
  else 0

/-- Layer width of `mvHomogIMM`: `Fintype.card (MVVertex m k)` for `k < m`, and `1` at `k = m`. -/
noncomputable def mvWidth (m : Nat) (k : Fin (m + 1)) : Nat :=
  if k.val < m then Fintype.card (MVVertex m k.val) else 1

private theorem mvWidth_lt {m : Nat} (k : Fin (m + 1)) (hk : k.val < m) :
    mvWidth m k = Fintype.card (MVVertex m k.val) := by
  unfold mvWidth; exact ite_eq_left hk

private theorem mvWidth_last {m : Nat} :
    mvWidth m (Fin.mk m (Nat.lt_succ_self m)) = 1 := by
  unfold mvWidth; exact ite_eq_right (Nat.lt_irrefl m)

private noncomputable def mvDecodeVertexEquiv (m : Nat) (k : Nat) (hk : k < m) :
    Equiv (Fin (mvWidth m (Fin.mk k (Nat.lt_succ_of_lt hk)))) (MVVertex m k) :=
  (finCongr (mvWidth_lt (Fin.mk k (Nat.lt_succ_of_lt hk)) hk)).trans
    (Fintype.equivFin (MVVertex m k)).symm

private noncomputable def mvDecodeVertex (m : Nat) (k : Nat) (hk : k < m)
    (i : Fin (mvWidth m (Fin.mk k (Nat.lt_succ_of_lt hk)))) : MVVertex m k :=
  mvDecodeVertexEquiv m k hk i

/-- Repaired Mahajan-Vinay homogeneous IMM `mvHomogIMM R m hm` of degree `m` and exact size
`(m^3 - m) / 3 + 1` over any commutative ring `R`. -/
noncomputable def mvHomogIMM (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    HomogIMM R (Prod (Fin m) (Fin m)) m where
  deg_ge_one := hm
  width := mvWidth m
  width_zero := by
    rw [mvWidth_lt (Fin.mk 0 (Nat.zero_lt_succ m)) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)]
    exact card_mvVertex_zero hm
  width_last := mvWidth_last
  factors := fun k => Matrix.of fun i j =>
    let vp := mvDecodeVertex m k.val k.isLt i
    if hk1 : k.val + 1 < m then
      let vq := mvDecodeVertex m (k.val + 1) hk1 j
      mvStepCoeff R vp.val vq.val
    else
      fun s => if s = (vp.val.2, vp.val.1) then mvFinalSign R m else 0

private theorem mvHomogIMM_factors_lt {R : Type*} [CommRing R] {m : Nat} (hm : 1 <= m)
    (t : Nat) (ht : t + 1 < m)
    (i : Fin (mvWidth m (Fin.mk t (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt ht)))))
    (j : Fin (mvWidth m (Fin.mk (t + 1) (Nat.lt_succ_of_lt ht)))) :
    (mvHomogIMM R m hm).factors (Fin.mk t (Nat.lt_of_succ_lt ht)) i j =
      mvStepCoeff R (mvDecodeVertex m t (Nat.lt_of_succ_lt ht) i).val
        (mvDecodeVertex m (t + 1) ht j).val := by
  change (if hk1 : t + 1 < m then _ else _) = _
  exact dite_eq_left ht

private theorem mvHomogIMM_factors_last {R : Type*} [CommRing R] {p : Nat} (hm : 1 <= p + 1)
    (i : Fin (mvWidth (p + 1) (Fin.mk p (Nat.lt_succ_of_lt (Nat.lt_succ_self p)))))
    (j : Fin (mvWidth (p + 1) (Fin.mk (p + 1) (Nat.lt_succ_self (p + 1))))) :
    (mvHomogIMM R (p + 1) hm).factors (Fin.mk p (Nat.lt_succ_self p)) i j =
      fun s => if s = ((mvDecodeVertex (p + 1) p (Nat.lt_succ_self p) i).val.2,
          (mvDecodeVertex (p + 1) p (Nat.lt_succ_self p) i).val.1)
        then mvFinalSign R (p + 1) else 0 := by
  change (if hk1 : p + 1 < p + 1 then _ else _) = _
  exact dite_eq_right (Nat.lt_irrefl (p + 1))

/-- Exact size of `mvHomogIMM R m hm`: `(m^3 - m) / 3 + 1`. -/
theorem mvHomogIMM_size {R : Type*} [CommRing R] (m : Nat) (hm : 1 <= m) :
    (mvHomogIMM R m hm).size = (m ^ 3 - m) / 3 + 1 := by
  unfold HomogIMM.size
  have h1 : Finset.sum Finset.univ (fun k : Fin m => mvWidth m k.castSucc) =
      Finset.sum Finset.univ (fun k : Fin m => Fintype.card (MVVertex m k.val)) := by
    refine Finset.sum_congr rfl fun k _ => mvWidth_lt k.castSucc k.isLt
  change Finset.sum Finset.univ (fun k : Fin m => mvWidth m k.castSucc) = _
  rw [h1, sum_card_mvVertex hm]

/-- Repaired Mahajan-Vinay degree-layered ABP `mvDegLayeredABP R m hm` of size
`(m^3 - m) / 3 + 2`. -/
noncomputable def mvDegLayeredABP (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    DegLayeredABP R (Prod (Fin m) (Fin m)) m ((mvHomogIMM R m hm).size + 1) :=
  (mvHomogIMM R m hm).toDegLayeredABP

/-- Exact size of `mvDegLayeredABP` is `(m^3 - m) / 3 + 2`. -/
theorem mvDegLayeredABP_size {R : Type*} [CommRing R] (m : Nat) (hm : 1 <= m) :
    (mvHomogIMM R m hm).size + 1 = (m ^ 3 - m) / 3 + 2 := by
  rw [mvHomogIMM_size]

/-- Concrete witness refuting the unpatched Lemma 3.3 layer-count typo `i(i+1)/2 + i(m-1)` at
`m = 3, i = 2`: the true layer-2 vertex count is `5`, whereas `2*3/2 + 2*(3-1) = 7`. -/
theorem lemma33_layer_count_typo_witness :
    Fintype.card (MVVertex 3 2) = 5 /\ Ne (Fintype.card (MVVertex 3 2)) (2 * (2 + 1) / 2 + 2 * (3 - 1)) := by
  have hc := card_mvVertex_pos (m := 3) (k := 2) (by decide) (by decide)
  exact And.intro hc (by omega)

/-- Concrete witness refuting the unpatched Proposition 3.2 target range `h + 1 <= h' <= m` at
`m = 3, i = 0`: closing from `(0, 0)` to 0-indexed `(2, 2)` (1-indexed `(3, 3, 1)`) targets a
pair absent from layer `1`. -/
theorem prop32_out_of_range_target_witness :
    Not (mvLayerPred 3 1 (Fin.mk 2 (by decide), Fin.mk 2 (by decide))) := by
  simp [mvLayerPred]

end MVConstruction

/-! ## Section 2: Inline Self-Contained Mahajan-Vinay Clow-Sequence Involution -/

section ClowInvolution

/-- Directed internal edges along a walk `cur :: rest` (excluding the closing edge). -/
def zipAdjInternal {alpha : Type*} (cur : alpha) : List alpha -> List (Prod alpha alpha)
  | [] => []
  | y :: rest => (cur, y) :: zipAdjInternal y rest

/-- Directed cyclic edges of a non-empty walk `cur :: rest` closing back to `first`. -/
def zipAdj {alpha : Type*} (cur : alpha) : List alpha -> alpha -> List (Prod alpha alpha)
  | [], first => [(cur, first)]
  | y :: rest, first => (cur, y) :: zipAdj y rest first

/-- Appending a single vertex `w` to `zipAdjInternal` appends `(last, w)`. -/
private theorem zipAdjInternal_append_singleton {alpha : Type*} (cur w : alpha) (xs : List alpha) :
    zipAdjInternal cur (xs ++ [w]) = zipAdjInternal cur xs ++ [(xs.getLastD cur, w)] := by
  induction xs generalizing cur with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.cons_append, zipAdjInternal, List.getLastD_cons, ih y]

/-- `zipAdj` equals `zipAdjInternal` followed by the single closing edge `(last, first)`. -/
private theorem zipAdj_eq_internal_append {alpha : Type*} (cur f : alpha) (xs : List alpha) :
    zipAdj cur xs f = zipAdjInternal cur xs ++ [(xs.getLastD cur, f)] := by
  induction xs generalizing cur with
  | nil => rfl
  | cons y rest ih =>
    simp only [zipAdj, zipAdjInternal, List.getLastD_cons, ih y, List.cons_append]

/-- Append law for `zipAdj`: splitting a walk at an intermediate vertex `w` splits its edges. -/
private theorem zipAdj_append {alpha : Type*} (a w f : alpha) (xs ys : List alpha) :
    zipAdj a (xs ++ (w :: ys)) f = zipAdj a xs w ++ zipAdj w ys f := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, zipAdj, ih x]

/-- Product of `MvPolynomial.X` over `List.Perm`-equivalent edge lists coincides. -/
private theorem prod_map_X_of_perm {R : Type*} [CommRing R] {sigma : Type*}
    {l1 l2 : List sigma} (h : l1.Perm l2) :
    (l1.map (MvPolynomial.X : sigma -> MvPolynomial sigma R)).prod =
      (l2.map (MvPolynomial.X : sigma -> MvPolynomial sigma R)).prod :=
  (h.map MvPolynomial.X).prod_eq

/-- A single clow in `{0, ..., m - 1}`: a minimum head `head` followed by `tail` whose elements
are all strictly greater than `head`. -/
@[ext]
structure Clow (m : Nat) where
  -- Minimum (head) vertex of the clow.
  head : Fin m
  -- Remaining vertices of the clow, all strictly greater than `head`.
  tail : List (Fin m)
  -- Strict head minimality invariant.
  head_lt : forall v : Fin m, Membership.mem tail v -> head < v

instance instDecidableEqClow {m : Nat} : DecidableEq (Clow m) := fun a b =>
  if h1 : a.head = b.head then
    if h2 : a.tail = b.tail then isTrue (Clow.ext h1 h2)
    else isFalse (fun h => h2 (congrArg Clow.tail h))
  else isFalse (fun h => h1 (congrArg Clow.head h))

/-- Vertex list `head :: tail` of a clow. -/
def Clow.verts {m : Nat} (c : Clow m) : List (Fin m) := c.head :: c.tail

/-- Length `tail.length + 1 >= 1` of a clow. -/
def Clow.len {m : Nat} (c : Clow m) : Nat := c.tail.length + 1

/-- Directed cyclic edges of a clow. -/
def Clow.edges {m : Nat} (c : Clow m) : List (Prod (Fin m) (Fin m)) :=
  zipAdj c.head c.tail c.head

/-- A valid Mahajan-Vinay clow sequence of total length `m` satisfying the exact repaired
prefix-head bound `head(c_i) <= sum_{j < i} len(c_j)`. -/
@[ext]
structure ClowSeq (m : Nat) where
  -- Non-empty list of clows with strictly increasing heads.
  clows : List (Clow m)
  -- At least one clow.
  nonempty : Ne clows []
  -- The first clow has head `0`.
  first_head : (clows.head nonempty).head.val = 0
  -- Heads strictly increase along the sequence.
  heads_sorted : (clows.map Clow.head).Pairwise (fun a b => a < b)
  -- Total length equals `m`.
  total_len : (clows.map Clow.len).sum = m
  -- Exact repaired prefix-head bound matching `MVVertex`.
  prefix_bound : forall (i : Nat) (hi : i < clows.length),
    (clows.get (Fin.mk i hi)).head.val <= ((clows.take i).map Clow.len).sum

instance instDecidableEqClowSeq {m : Nat} : DecidableEq (ClowSeq m) := fun a b =>
  if h : a.clows = b.clows then isTrue (ClowSeq.ext h)
  else isFalse (fun heq => h (congrArg ClowSeq.clows heq))

/-- Total directed edge list of a clow sequence. -/
def ClowSeq.edges {m : Nat} (W : ClowSeq m) : List (Prod (Fin m) (Fin m)) :=
  W.clows.flatMap Clow.edges

/-- Signed polynomial weight `(-1)^(m + r) * prod_e X_e` of a clow sequence with `r` clows. -/
noncomputable def ClowSeq.weight (R : Type*) [CommRing R] {m : Nat} (W : ClowSeq m) :
    MvPolynomial (Prod (Fin m) (Fin m)) R :=
  MvPolynomial.C ((-1 : R) ^ (m + W.clows.length)) * (W.edges.map MvPolynomial.X).prod

/-- Partial clow state `(closed, cur)` representing an open walk prefix inside `mvHomogIMM`. -/
@[ext]
private structure PartialClow (m : Nat) where
  closed : List (Clow m)
  cur : Clow m

private instance instDecidableEqPartialClow {m : Nat} : DecidableEq (PartialClow m) := fun a b =>
  if h1 : a.closed = b.closed then
    if h2 : a.cur = b.cur then isTrue (PartialClow.ext h1 h2)
    else isFalse (fun h => h2 (congrArg PartialClow.cur h))
  else isFalse (fun h => h1 (congrArg PartialClow.closed h))

-- Polynomial weight of a `PartialClow m`: sign `(-1)^closed.length` times all closed-clow
-- edges and the internal edges of the current open clow.
private noncomputable def partialWeight (R : Type*) [CommRing R] {m : Nat}
    (P : PartialClow m) : MvPolynomial (Prod (Fin m) (Fin m)) R :=
  MvPolynomial.C ((-1 : R) ^ P.closed.length) *
    ((P.closed.flatMap Clow.edges).map MvPolynomial.X).prod *
    ((zipAdjInternal P.cur.head P.cur.tail).map MvPolynomial.X).prod

/-- Valid partial clow invariant at layer `t` and vertex `v = (h, u)`. -/
private def IsValidPartial {m : Nat} (t : Nat) (v : Prod (Fin m) (Fin m))
    (P : PartialClow m) : Prop :=
  let cs := P.closed ++ [P.cur]
  P.cur.head = v.1 /\
  P.cur.tail.getLastD P.cur.head = v.2 /\
  (cs.head (List.append_ne_nil_of_right_ne_nil P.closed (List.cons_ne_nil _ _))).head.val = 0 /\
  (cs.map Clow.head).Pairwise (fun a b => a < b) /\
  (cs.map Clow.len).sum = t + 1 /\
  (forall (i : Nat) (hi : i < cs.length),
    (cs.get (Fin.mk i hi)).head.val <= ((cs.take i).map Clow.len).sum)

-- Inductively enumerate all partial clows reaching vertex `v` at layer `t` of `mvHomogIMM`.
private noncomputable def mvPartialClows (m : Nat) :
    (t : Nat) -> Prod (Fin m) (Fin m) -> List (PartialClow m)
  | 0, v =>
      if v.1.val = 0 /\ v.2.val = 0 then
        [{ closed := [], cur := { head := v.1, tail := [], head_lt := fun _ h => by cases h } }]
      else []
  | t + 1, v =>
      if v.1 = v.2 /\ 1 <= v.1.val /\ v.1.val <= t + 1 then
        (Finset.univ : Finset (MVVertex m t)).toList.flatMap (fun u =>
          if u.val.1.val < v.1.val then
            (mvPartialClows m t u.val).map (fun P =>
              { closed := P.closed ++ [P.cur]
                cur := { head := v.1, tail := [], head_lt := fun _ h => by cases h } })
          else [])
      else if v.1.val < v.2.val /\ v.1.val < t + 1 then
        (Finset.univ : Finset (MVVertex m t)).toList.flatMap (fun u =>
          if u.val.1 = v.1 then
            (mvPartialClows m t u.val).filterMap (fun P =>
              if hlt : P.cur.head < v.2 then
                some { closed := P.closed
                       cur := { head := P.cur.head
                                tail := P.cur.tail ++ [v.2]
                                head_lt := fun x hx => by
                                  cases List.mem_append.mp hx with
                                  | inl h => exact P.cur.head_lt x h
                                  | inr h => rw [List.mem_singleton.mp h]; exact hlt } }
              else none)
          else [])
      else []

/-- Helper: `l.getLastD a` always belongs to `a :: l`. -/
private theorem mem_cons_getLastD {alpha : Type*} (a : alpha) (l : List alpha) :
    Membership.mem (a :: l) (l.getLastD a) := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons b bs ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem a (ih b)

/-- Helper: `l.getLastD a = l.getLast hne` whenever `l` is non-empty. -/
private theorem getLastD_eq_getLast {alpha : Type*} (a : alpha) (l : List alpha) (hne : Ne l []) :
    l.getLastD a = l.getLast hne := by
  induction l generalizing a with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      have h1 := ih b (List.cons_ne_nil c cs)
      simp only [List.getLastD_cons] at h1
      simp only [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil c cs)]
      exact h1

/-- Helper: sum of a flattened list equals sum of chunk sums. -/
private theorem list_sum_flatMap {alpha beta : Type*} [AddCommMonoid beta]
    (l : List alpha) (f : alpha -> List beta) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: sum over a `Finset` equals the list sum over `s.toList.map f`. -/
private theorem finset_sum_eq_toList_sum {alpha beta : Type*} [AddCommMonoid beta]
    (s : Finset alpha) (f : alpha -> beta) :
    Finset.sum s f = (s.toList.map f).sum := by
  rw [<- Multiset.sum_coe, <- Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Helper: head of `l ++ [x]` agrees with head of non-empty `l`. -/
private theorem head_append_singleton {alpha : Type*} :
    forall (l : List alpha) (x : alpha) (h1 : Ne l []) (h2 : Ne (l ++ [x]) []),
      (l ++ [x]).head h2 = l.head h1
  | [], _, h1, _ => False.elim (h1 rfl)
  | _ :: _, _, _, _ => rfl

/-- Helper: first element of a non-empty list `cs` has index `0`. -/
private theorem head_eq_get_zero {alpha : Type*} (l : List alpha) (hne : Ne l []) :
    l.head hne = l.get (Fin.mk 0 (List.length_pos_of_ne_nil hne)) := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

/-- Helper: a valid clow sequence `pre ++ [lastC]` of total length `t + 1` ends at a vertex
satisfying `mvLayerPred m t`. -/
private theorem mvLayerPred_of_valid_clows {m t : Nat} (pre : List (Clow m)) (lastC : Clow m)
    (hhead0 : ((pre ++ [lastC]).head
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0)
    (hpw : ((pre ++ [lastC]).map Clow.head).Pairwise (fun a b => a < b))
    (hlen : ((pre ++ [lastC]).map Clow.len).sum = t + 1)
    (hpb : lastC.head.val <= (pre.map Clow.len).sum) :
    mvLayerPred m t (lastC.head, lastC.tail.getLastD lastC.head) := by
  by_cases ht0 : t = 0
  . subst ht0
    have hpre0 : pre = [] := by
      cases hp : pre with
      | nil => rfl
      | cons a as =>
        exfalso
        simp only [hp, List.cons_append, List.map_cons, List.sum_cons, List.map_append,
          List.sum_append, Clow.len] at hlen
        omega
    have ht_nil : lastC.tail = [] := by
      simp only [hpre0, List.nil_append, List.map_singleton, List.sum_singleton, Clow.len] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hhd0 : lastC.head.val = 0 := by simpa [hpre0] using hhead0
    simp [mvLayerPred, ht_nil, hhd0]
  . simp only [mvLayerPred, ite_eq_right ht0]
    cases hlt : lastC.tail with
    | nil =>
      left
      have hpre_ne : Ne pre [] := by
        intro hnil
        simp only [hnil, List.nil_append, List.map_singleton, List.sum_singleton, Clow.len,
          hlt, List.length_nil] at hlen
        omega
      have hpre_sum : (pre.map Clow.len).sum = t := by
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Clow.len, hlt, List.length_nil] at hlen
        omega
      have hhead_lt : (pre.head hpre_ne).head < lastC.head := by
        rw [List.map_append, List.map_singleton, List.pairwise_append] at hpw
        exact hpw.2.2 (pre.head hpre_ne).head
          (List.mem_map_of_mem (List.head_mem hpre_ne)) lastC.head (List.mem_singleton.mpr rfl)
      have hhead_z : (pre.head hpre_ne).head.val = 0 := by
        rw [<- head_append_singleton pre lastC hpre_ne _]
        exact hhead0
      have hpos : 0 < lastC.head.val := by rw [<- hhead_z]; exact hhead_lt
      simp only [List.getLastD_nil]
      exact And.intro trivial (And.intro (by omega) (by omega))
    | cons a as =>
      right
      have hmem : Membership.mem lastC.tail (as.getLastD a) := by
        rw [hlt]; exact mem_cons_getLastD a as
      have hlt_v : lastC.head < as.getLastD a := lastC.head_lt _ hmem
      have hpre_sum : (pre.map Clow.len).sum < t := by
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Clow.len, hlt, List.length_cons] at hlen
        omega
      simp only [List.getLastD_cons]
      exact And.intro hlt_v (by omega)

/-- Helper: `Pairwise` on `l ++ [x]` from `Pairwise l` and `last < x`. -/
private theorem pairwise_append_singleton_lt {alpha : Type*} [Preorder alpha]
    {l : List alpha} {x : alpha}
    (hl : l.Pairwise (fun a b => a < b))
    (hlast : forall a : alpha, Membership.mem l a -> a < x) :
    (l ++ [x]).Pairwise (fun a b => a < b) := by
  rw [List.pairwise_append]
  exact And.intro hl (And.intro (List.pairwise_singleton _ _)
    (fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hlast a ha))

/-- Every element of `mvPartialClows m t v.val` satisfies `IsValidPartial t v.val`. -/
private theorem mvPartialClows_sound {m : Nat} :
    forall (t : Nat) (v : MVVertex m t) (P : PartialClow m),
      Membership.mem (mvPartialClows m t v.val) P -> IsValidPartial t v.val P := by
  intro t
  induction t with
  | zero =>
    intro v P hmem
    have hv := v.property
    simp only [mvLayerPred, ite_true] at hv
    simp only [mvPartialClows, hv, and_self, ite_true, List.mem_singleton] at hmem
    subst hmem
    refine And.intro rfl (And.intro ?_ (And.intro hv.1 (And.intro (List.pairwise_singleton _ _)
      (And.intro rfl ?_))))
    . simp only [List.getLastD_nil]
      exact Fin.ext (hv.1.trans hv.2.symm)
    . intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [hv.1]
  | succ t ih =>
    intro v P hmem
    have hv := v.property
    simp only [mvLayerPred, ite_eq_right (Nat.succ_ne_zero t)] at hv
    cases hv with
    | inl hdiag =>
      simp only [mvPartialClows, ite_eq_left hdiag, List.mem_flatMap] at hmem
      cases hmem with
      | intro u hu =>
        have hlt : u.val.1.val < v.val.1.val := by
          by_contra hnot
          have hmt := hu.2
          rw [ite_eq_right hnot] at hmt
          cases hmt
        have hmap := hu.2
        rw [ite_eq_left hlt, List.mem_map] at hmap
        cases hmap with
        | intro Q hQ =>
          have hQv := ih u Q hQ.1
          rw [<- hQ.2]
          dsimp only [IsValidPartial] at hQv
          dsimp only [IsValidPartial]
          let csQ := Q.closed ++ [Q.cur]
          let cNew : Clow m := Clow.mk v.val.1 [] (fun _ h => by cases h)
          have hneQ : Ne csQ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          refine And.intro rfl (And.intro (by simp [hdiag.1]) (And.intro ?_ (And.intro ?_
            (And.intro ?_ ?_))))
          . have hhead : ((csQ ++ [cNew]).head
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val =
                (csQ.head hneQ).head.val :=
              congrArg (fun c : Clow m => c.head.val) (head_append_singleton csQ cNew hneQ _)
            rw [hhead]; exact hQv.2.2.1
          . rw [List.map_append, List.map_singleton]
            apply pairwise_append_singleton_lt hQv.2.2.2.1
            intro a ha
            rw [List.mem_map] at ha
            cases ha with
            | intro d hd =>
              rw [<- hd.2]
              have hd_le : d.head <= Q.cur.head := by
                cases List.mem_append.mp hd.1 with
                | inl hcl =>
                  have hpw := List.pairwise_append.mp
                    (by simpa [List.map_append, csQ] using hQv.2.2.2.1)
                  exact le_of_lt (hpw.2.2 d.head (List.mem_map_of_mem hcl)
                    Q.cur.head (List.mem_singleton.mpr rfl))
                | inr hcur => rw [List.mem_singleton.mp hcur]
              exact lt_of_le_of_lt hd_le (by rw [hQv.1]; exact hlt)
          . change ((csQ ++ [cNew]).map Clow.len).sum = t + 1 + 1
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              cNew, Clow.len, List.length_nil]
            have hsumQ : (csQ.map Clow.len).sum = t + 1 := hQv.2.2.2.2.1
            omega
          . intro i hi
            by_cases hilt : i < csQ.length
            . have htake : (csQ ++ [cNew]).take i = csQ.take i :=
                List.take_append_of_le_length (Nat.le_of_lt hilt)
              have hget : (csQ ++ [cNew]).get (Fin.mk i hi) =
                  csQ.get (Fin.mk i hilt) := by
                simp only [List.get_eq_getElem, List.getElem_append_left hilt]
              change ((csQ ++ [cNew]).get (Fin.mk i hi)).head.val <=
                (((csQ ++ [cNew]).take i).map Clow.len).sum
              rw [htake, hget]
              exact hQv.2.2.2.2.2 i hilt
            . have hieq : i = csQ.length := by
                have hlen_c : (csQ ++ [cNew]).length = csQ.length + 1 := by simp
                have hi' : i < (csQ ++ [cNew]).length := hi
                omega
              subst hieq
              have htake : (csQ ++ [cNew]).take csQ.length = csQ := List.take_left
              have hget : (csQ ++ [cNew]).get (Fin.mk csQ.length hi) = cNew := by
                simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _),
                  Nat.sub_self, List.getElem_singleton]
              change ((csQ ++ [cNew]).get (Fin.mk csQ.length hi)).head.val <=
                (((csQ ++ [cNew]).take csQ.length).map Clow.len).sum
              rw [htake, hget, hQv.2.2.2.2.1]
              exact hdiag.2.2
    | inr hup =>
      have hnot_diag : Not (v.val.1 = v.val.2 /\ 1 <= v.val.1.val /\ v.val.1.val <= t + 1) := by
        intro hd; have := hup.1; rw [hd.1] at this; omega
      simp only [mvPartialClows, ite_eq_right hnot_diag, ite_eq_left hup, List.mem_flatMap] at hmem
      cases hmem with
      | intro u hu =>
        have heq1 : u.val.1 = v.val.1 := by
          by_contra hne
          have hmt := hu.2; rw [ite_eq_right hne] at hmt; cases hmt
        have hfm := hu.2
        rw [ite_eq_left heq1, List.mem_filterMap] at hfm
        cases hfm with
        | intro Q hQ =>
          have hQv := ih u Q hQ.1
          have hltQ : Q.cur.head < v.val.2 := by rw [hQv.1, heq1]; exact hup.1
          have hsome := hQ.2
          rw [dite_eq_left hltQ] at hsome
          have hPeq := Option.some.inj hsome
          rw [<- hPeq]
          dsimp only [IsValidPartial] at hQv
          dsimp only [IsValidPartial]
          let cExt : Clow m := Clow.mk Q.cur.head (Q.cur.tail ++ [v.val.2])
            (fun x hx => by
              cases List.mem_append.mp hx with
              | inl h => exact Q.cur.head_lt x h
              | inr h => rw [List.mem_singleton.mp h]; exact hltQ)
          refine And.intro (hQv.1.trans heq1) (And.intro (by simp) (And.intro ?_ (And.intro ?_
            (And.intro ?_ ?_))))
          . cases hcl : Q.closed with
            | nil =>
              have h0 := hQv.2.2.1
              simp only [hcl, List.nil_append, List.head_cons] at h0
              exact h0
            | cons a as =>
              have h0 := hQv.2.2.1
              simp only [hcl, List.cons_append, List.head_cons] at h0
              exact h0
          . simpa [List.map_append] using hQv.2.2.2.1
          . simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              Clow.len, List.length_append, List.length_singleton]
            have hsumQ := hQv.2.2.2.2.1
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              Clow.len] at hsumQ
            omega
          . intro i hi
            by_cases hilt : i < Q.closed.length
            . have h1 : (Q.closed ++ [cExt]).take i = Q.closed.take i :=
                List.take_append_of_le_length (Nat.le_of_lt hilt)
              have h2 : (Q.closed ++ [Q.cur]).take i = Q.closed.take i :=
                List.take_append_of_le_length (Nat.le_of_lt hilt)
              have hg1 : (Q.closed ++ [cExt]).get (Fin.mk i hi) = Q.closed.get (Fin.mk i hilt) := by
                simp only [List.get_eq_getElem, List.getElem_append_left hilt]
              have hg2 : (Q.closed ++ [Q.cur]).get (Fin.mk i (by simp; omega)) =
                  Q.closed.get (Fin.mk i hilt) := by
                simp only [List.get_eq_getElem, List.getElem_append_left hilt]
              change ((Q.closed ++ [cExt]).get (Fin.mk i hi)).head.val <=
                (((Q.closed ++ [cExt]).take i).map Clow.len).sum
              rw [h1, hg1, <- h2, <- hg2]
              exact hQv.2.2.2.2.2 i (by simp; omega)
            . have hieq : i = Q.closed.length := by simp at hi; omega
              subst hieq
              have h1 : (Q.closed ++ [cExt]).take Q.closed.length = Q.closed := List.take_left
              have h2 : (Q.closed ++ [Q.cur]).take Q.closed.length = Q.closed := List.take_left
              have hg1 : ((Q.closed ++ [cExt]).get (Fin.mk Q.closed.length hi)).head = Q.cur.head := by
                simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _),
                  Nat.sub_self, List.getElem_singleton, cExt]
              have hg2 : ((Q.closed ++ [Q.cur]).get (Fin.mk Q.closed.length (by simp))).head =
                  Q.cur.head := by
                simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _),
                  Nat.sub_self, List.getElem_singleton]
              change ((Q.closed ++ [cExt]).get (Fin.mk Q.closed.length hi)).head.val <=
                (((Q.closed ++ [cExt]).take Q.closed.length).map Clow.len).sum
              rw [h1, hg1, <- h2, <- hg2]
              exact hQv.2.2.2.2.2 Q.closed.length (by simp)

/-- Completeness: every valid partial clow at layer `t` and vertex `v` belongs to
`mvPartialClows m t v.val`. -/
private theorem mvPartialClows_complete {m : Nat} :
    forall (t : Nat) (v : MVVertex m t) (P : PartialClow m),
      IsValidPartial t v.val P -> Membership.mem (mvPartialClows m t v.val) P := by
  intro t; induction t with
  | zero =>
    intro v P hval
    have hv := v.property; simp only [mvLayerPred, ite_true] at hv
    simp only [mvPartialClows, hv, and_self, ite_true, List.mem_singleton]
    have hcl0 : P.closed = [] := by
      cases hcl : P.closed with
      | nil => rfl
      | cons a as =>
        have hlen := hval.2.2.2.2.1
        simp only [hcl, List.cons_append, List.map_cons, List.sum_cons, List.map_append,
          List.sum_append, Clow.len] at hlen; omega
    have ht0 : P.cur.tail = [] := by
      have hlen := hval.2.2.2.2.1
      simp only [hcl0, List.nil_append, List.map_singleton, List.sum_singleton, Clow.len] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact PartialClow.ext hcl0 (Clow.ext hval.1 ht0)
  | succ t ih =>
    intro v P hval
    have hv := v.property; simp only [mvLayerPred, ite_eq_right (Nat.succ_ne_zero t)] at hv
    cases hv with
    | inl hdiag =>
      have ht_nil : P.cur.tail = [] := by
        cases htl : P.cur.tail with
        | nil => rfl
        | cons a rest =>
          have hlast := hval.2.1; rw [htl, List.getLastD_cons] at hlast
          have hlt := P.cur.head_lt (rest.getLastD a) (by rw [htl]; exact mem_cons_getLastD a rest)
          rw [hlast, hval.1, hdiag.1] at hlt; exact False.elim (lt_irrefl _ hlt)
      have hcl_ne : Ne P.closed [] := fun hnil => by
        have hlen := hval.2.2.2.2.1
        simp only [hnil, List.nil_append, List.map_singleton, List.sum_singleton, Clow.len,
          ht_nil, List.length_nil] at hlen; omega
      let pre := P.closed.dropLast; let lastC := P.closed.getLast hcl_ne
      have hsplit : P.closed = pre ++ [lastC] := (List.dropLast_append_getLast hcl_ne).symm
      let Q : PartialClow m := { closed := pre, cur := lastC }
      have hQ_len : ((pre ++ [lastC]).map Clow.len).sum = t + 1 := by
        have hlen := hval.2.2.2.2.1; rw [hsplit] at hlen
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Clow.len, ht_nil, List.length_nil] at hlen
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Clow.len]; omega
      have hQ_pb : forall (i : Nat) (hi : i < (pre ++ [lastC]).length),
          ((pre ++ [lastC]).get (Fin.mk i hi)).head.val <= (((pre ++ [lastC]).take i).map Clow.len).sum := by
        intro i hi
        have hi' : i < (P.closed ++ [P.cur]).length := by rw [hsplit]; simp at hi; simp; omega
        have h1 := hval.2.2.2.2.2 i hi'
        have htake : (P.closed ++ [P.cur]).take i = (pre ++ [lastC]).take i := by
          rw [hsplit, List.take_append_of_le_length (Nat.le_of_lt hi)]
        have hget : (P.closed ++ [P.cur]).get (Fin.mk i hi') = (pre ++ [lastC]).get (Fin.mk i hi) := by
          simp only [List.get_eq_getElem]
          have haux : forall (l : List (Clow m)) (heq : l = pre ++ [lastC])
              (h : i < (l ++ [P.cur]).length), (l ++ [P.cur])[i]'h = (pre ++ [lastC])[i]'hi := by
            intro l heq h; subst heq; exact List.getElem_append_left hi
          exact haux P.closed hsplit hi'
        rw [htake, hget] at h1; exact h1
      have hQ_head0 : ((pre ++ [lastC]).head
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0 := by
        have h0 := hval.2.2.1
        cases hpc : P.closed with
        | nil => exact False.elim (hcl_ne hpc)
        | cons a as =>
          have h1 : pre ++ [lastC] = a :: as := by rw [<- hsplit, hpc]
          simp only [h1, List.head_cons]; simp only [hpc, List.cons_append, List.head_cons] at h0; exact h0
      have hQ_pw : ((pre ++ [lastC]).map Clow.head).Pairwise (fun a b => a < b) := by
        have hpw := hval.2.2.2.1; rw [hsplit, List.map_append] at hpw; exact (List.pairwise_append.mp hpw).1
      have hpb_last : lastC.head.val <= (pre.map Clow.len).sum := by
        have h1 := hQ_pb pre.length (by simp); rw [List.take_left] at h1; simpa [List.get_eq_getElem] using h1
      let u : MVVertex m t :=
        Subtype.mk (lastC.head, lastC.tail.getLastD lastC.head)
          (mvLayerPred_of_valid_clows pre lastC hQ_head0 hQ_pw hQ_len hpb_last)
      have hQ_mem := ih u Q (And.intro rfl (And.intro rfl (And.intro hQ_head0
        (And.intro hQ_pw (And.intro hQ_len hQ_pb)))))
      have hlt_u : u.val.1.val < v.val.1.val := by
        have hpw := hval.2.2.2.1; rw [hsplit, List.map_append] at hpw
        have hrel := (List.pairwise_append.mp hpw).2.2 lastC.head
          (List.mem_map_of_mem (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
          P.cur.head (List.mem_singleton.mpr rfl)
        rw [hval.1] at hrel; exact hrel
      simp only [mvPartialClows, ite_eq_left hdiag, List.mem_flatMap]
      refine Exists.intro u (And.intro (Finset.mem_toList.mpr (Finset.mem_univ u)) ?_)
      rw [ite_eq_left hlt_u, List.mem_map]
      exact Exists.intro Q (And.intro hQ_mem (PartialClow.ext hsplit.symm (Clow.ext hval.1.symm ht_nil.symm)))
    | inr hup =>
      have hnot_diag : Not (v.val.1 = v.val.2 /\ 1 <= v.val.1.val /\ v.val.1.val <= t + 1) := fun hd => by
        have := hup.1; rw [hd.1] at this; omega
      have ht_ne : Ne P.cur.tail [] := fun hnil => by
        have hlast := hval.2.1; rw [hnil, List.getLastD_nil, hval.1] at hlast
        have := hup.1; rw [hlast] at this; exact Nat.lt_irrefl _ this
      let tPre := P.cur.tail.dropLast
      have htsplit : P.cur.tail = tPre ++ [v.val.2] := by
        have h1 := hval.2.1; rw [getLastD_eq_getLast P.cur.head P.cur.tail ht_ne] at h1
        rw [<- h1]; exact (List.dropLast_append_getLast ht_ne).symm
      let cQ : Clow m :=
        { head := P.cur.head, tail := tPre
          head_lt := fun x hx => P.cur.head_lt x (by rw [htsplit]; exact List.mem_append.mpr (Or.inl hx)) }
      let Q : PartialClow m := { closed := P.closed, cur := cQ }
      have hQ_len : ((P.closed ++ [cQ]).map Clow.len).sum = t + 1 := by
        have hlen := hval.2.2.2.2.1
        have hcl_len : P.cur.len = cQ.len + 1 := by unfold Clow.len; rw [htsplit]; simp [cQ]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hcl_len] at hlen
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
      have hQ_pb : forall (i : Nat) (hi : i < (P.closed ++ [cQ]).length),
          ((P.closed ++ [cQ]).get (Fin.mk i hi)).head.val <= (((P.closed ++ [cQ]).take i).map Clow.len).sum := by
        intro i hi
        have h1 := hval.2.2.2.2.2 i (by simp at hi; simp; exact hi)
        by_cases hilt : i < P.closed.length
        . rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at h1
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
          simp only [List.get_eq_getElem, List.getElem_append_left hilt] at h1
          simp only [List.get_eq_getElem, List.getElem_append_left hilt]; exact h1
        . have hieq : i = P.closed.length := by simp at hi; omega
          subst hieq; rw [List.take_left] at h1; rw [List.take_left]
          simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at h1
          simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton]; exact h1
      have hQ_head0 : ((P.closed ++ [cQ]).head
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0 := by
        have h0 := hval.2.2.1
        cases hcl : P.closed with | nil => simpa [hcl] using h0 | cons _ _ => simpa [hcl] using h0
      have hQ_pw : ((P.closed ++ [cQ]).map Clow.head).Pairwise (fun a b => a < b) := by
        simpa [List.map_append, cQ] using hval.2.2.2.1
      have hpb_last : cQ.head.val <= (P.closed.map Clow.len).sum := by
        have h1 := hQ_pb P.closed.length (by simp); rw [List.take_left] at h1; simpa [List.get_eq_getElem] using h1
      let u : MVVertex m t :=
        Subtype.mk (cQ.head, tPre.getLastD cQ.head)
          (mvLayerPred_of_valid_clows P.closed cQ hQ_head0 hQ_pw hQ_len hpb_last)
      have hQ_mem := ih u Q (And.intro rfl (And.intro rfl (And.intro hQ_head0
        (And.intro hQ_pw (And.intro hQ_len hQ_pb)))))
      simp only [mvPartialClows, ite_eq_right hnot_diag, ite_eq_left hup, List.mem_flatMap]
      refine Exists.intro u (And.intro (Finset.mem_toList.mpr (Finset.mem_univ u)) ?_)
      rw [ite_eq_left hval.1, List.mem_filterMap]
      refine Exists.intro Q (And.intro hQ_mem ?_)
      rw [dite_eq_left (show Q.cur.head < v.val.2 by rw [hval.1]; exact hup.1)]
      exact congrArg some (PartialClow.ext rfl (Clow.ext rfl htsplit.symm))

/-- `mvPartialClows m t v.val` has no duplicates. -/
private theorem mvPartialClows_nodup {m : Nat} :
    forall (t : Nat) (v : MVVertex m t), (mvPartialClows m t v.val).Nodup := by
  intro t; induction t with
  | zero =>
    intro v; have hv := v.property; simp only [mvLayerPred, ite_true] at hv; simp [mvPartialClows, hv]
  | succ t ih =>
    intro v; have hv := v.property; simp only [mvLayerPred, ite_eq_right (Nat.succ_ne_zero t)] at hv
    cases hv with
    | inl hdiag =>
      simp only [mvPartialClows, ite_eq_left hdiag, List.nodup_flatMap]
      refine And.intro (fun u _ => ?_) ((Finset.nodup_toList Finset.univ).imp fun {u1 u2} hne P hP1 hP2 => ?_)
      . by_cases hlt : u.val.1.val < v.val.1.val
        . rw [ite_eq_left hlt]
          refine List.Nodup.map (fun P1 P2 heq => ?_) (ih u)
          have hcl := congrArg PartialClow.closed heq; dsimp only at hcl
          exact PartialClow.ext (List.append_inj_left' hcl rfl)
            (List.singleton_injective (List.append_inj_right' hcl rfl))
        . rw [ite_eq_right hlt]; exact List.nodup_nil
      . by_cases hlt1 : u1.val.1.val < v.val.1.val
        . simp only [hlt1, ite_true, List.mem_map] at hP1
          by_cases hlt2 : u2.val.1.val < v.val.1.val
          . simp only [hlt2, ite_true, List.mem_map] at hP2
            cases hP1 with | intro Q1 hQ1 => cases hP2 with | intro Q2 hQ2 =>
            have hcur : Q1.cur = Q2.cur := List.singleton_injective
              (List.append_inj_right' (congrArg PartialClow.closed (hQ1.2.trans hQ2.2.symm)) rfl)
            have hs1 := mvPartialClows_sound t u1 Q1 hQ1.1; have hs2 := mvPartialClows_sound t u2 Q2 hQ2.1
            exact hne (Subtype.ext (Prod.ext (hs1.1.symm.trans (by rw [hcur]; exact hs2.1))
              (hs1.2.1.symm.trans (by rw [hcur]; exact hs2.2.1))))
          . simp only [hlt2, ite_false] at hP2; cases hP2
        . simp only [hlt1, ite_false] at hP1; cases hP1
    | inr hup =>
      have hnot_diag : Not (v.val.1 = v.val.2 /\ 1 <= v.val.1.val /\ v.val.1.val <= t + 1) := fun hd => by
        have := hup.1; rw [hd.1] at this; omega
      simp only [mvPartialClows, ite_eq_right hnot_diag, ite_eq_left hup, List.nodup_flatMap]
      refine And.intro (fun u _ => ?_) ((Finset.nodup_toList Finset.univ).imp fun {u1 u2} hne P hP1 hP2 => ?_)
      . by_cases heq1 : u.val.1 = v.val.1
        . rw [ite_eq_left heq1]
          refine List.Nodup.filterMap (fun Q1 Q2 P h1 h2 => ?_) (ih u)
          by_cases hlt1 : Q1.cur.head < v.val.2
          . rw [dite_eq_left hlt1] at h1
            by_cases hlt2 : Q2.cur.head < v.val.2
            . rw [dite_eq_left hlt2] at h2
              have heq := Option.some.inj (h1.trans h2.symm)
              have hcl := congrArg PartialClow.closed heq
              have hhd := congrArg (fun x : PartialClow m => x.cur.head) heq
              have htl := congrArg (fun x : PartialClow m => x.cur.tail) heq
              dsimp only at hcl hhd htl
              exact PartialClow.ext hcl (Clow.ext hhd (List.append_inj_left' htl rfl))
            . rw [dite_eq_right hlt2] at h2; cases h2
          . rw [dite_eq_right hlt1] at h1; cases h1
        . rw [ite_eq_right heq1]; exact List.nodup_nil
      . by_cases heq1 : u1.val.1 = v.val.1
        . simp only [heq1, ite_true, List.mem_filterMap] at hP1
          by_cases heq2 : u2.val.1 = v.val.1
          . simp only [heq2, ite_true, List.mem_filterMap] at hP2
            cases hP1 with | intro Q1 hQ1 => cases hP2 with | intro Q2 hQ2 =>
            have hs1 := mvPartialClows_sound t u1 Q1 hQ1.1; have hs2 := mvPartialClows_sound t u2 Q2 hQ2.1
            have h1 := hQ1.2; rw [dite_eq_left (by rw [hs1.1, heq1]; exact hup.1)] at h1
            have h2 := hQ2.2; rw [dite_eq_left (by rw [hs2.1, heq2]; exact hup.1)] at h2
            have heq := Option.some.inj (h1.trans h2.symm)
            have hhd := congrArg (fun x : PartialClow m => x.cur.head) heq
            have htl := congrArg (fun x : PartialClow m => x.cur.tail) heq
            dsimp only at hhd htl
            have ht_eq : Q1.cur.tail = Q2.cur.tail := List.append_inj_left' htl rfl
            exact hne (Subtype.ext (Prod.ext (hs1.1.symm.trans (hhd.trans hs2.1))
              (hs1.2.1.symm.trans (by rw [hhd, ht_eq]; exact hs2.2.1))))
          . simp only [heq2, ite_false] at hP2; cases hP2
        . simp only [heq1, ite_false] at hP1; cases hP1

/-- Diagonal-step partial-weight identity for `mvPartialClows m (t + 1) v.val`. -/
private theorem mvPartialClows_step_diag {R : Type*} [CommRing R] {m : Nat} (t : Nat)
    (v : MVVertex m (t + 1))
    (hdiag : v.val.1 = v.val.2 /\ 1 <= v.val.1.val /\ v.val.1.val <= t + 1) :
    Finset.sum Finset.univ (fun u : MVVertex m t =>
      ((mvPartialClows m t u.val).map (partialWeight R)).sum *
        linToPoly (mvStepCoeff R u.val v.val)) =
      ((mvPartialClows m (t + 1) v.val).map (partialWeight R)).sum := by
  rw [finset_sum_eq_toList_sum]
  simp only [mvPartialClows, ite_eq_left hdiag, List.map_flatMap, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  by_cases hlt : u.val.1.val < v.val.1.val
  . rw [ite_eq_left hlt, List.map_map, <- List.sum_map_mul_right]
    have hstep : linToPoly (mvStepCoeff R u.val v.val) = -MvPolynomial.X (u.val.2, u.val.1) := by
      have hnot1 : Not (v.val.1 = u.val.1 /\ u.val.1.val < v.val.2.val) := fun h => by
        rw [h.1] at hlt; omega
      have h2 : v.val.1 = v.val.2 /\ u.val.1.val < v.val.1.val := And.intro hdiag.1 hlt
      unfold mvStepCoeff linToPoly
      rw [Finset.sum_eq_single (u.val.2, u.val.1)]
      . dsimp only; rw [ite_eq_right hnot1, ite_eq_left h2, ite_eq_left rfl]; simp
      . intro s _ hs
        dsimp only; rw [ite_eq_right hnot1, ite_eq_left h2, ite_eq_right hs, map_zero, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hstep]
    refine congrArg List.sum (List.map_congr_left fun P hP => ?_)
    have hPs := mvPartialClows_sound t u P hP
    simp only [Function.comp_apply, partialWeight, List.length_append, List.length_singleton,
      List.flatMap_append, List.flatMap_singleton, Clow.edges, zipAdj_eq_internal_append,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      zipAdjInternal, List.map_nil, List.prod_nil, mul_one]
    rw [hPs.2.1, hPs.1, pow_succ, map_mul, map_neg, map_one]
    ring
  . rw [ite_eq_right hlt, List.map_nil, List.sum_nil]
    have hz : mvStepCoeff R u.val v.val = fun _ => 0 := by
      funext s
      have hnot1 : Not (v.val.1 = u.val.1 /\ u.val.1.val < v.val.2.val) := fun h => by
        rw [hdiag.1, h.1] at h; exact Nat.lt_irrefl _ h.2
      have hnot2 : Not (v.val.1 = v.val.2 /\ u.val.1.val < v.val.1.val) := fun h => hlt h.2
      unfold mvStepCoeff
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
    rw [hz, linToPoly_zero, mul_zero]

/-- Helper: mapping `g` over `l.filterMap f` when every element of `l` produces `some b`. -/
private theorem list_map_filterMap_of_all_some {alpha beta gamma : Type*}
    (l : List alpha) (f : alpha -> Option beta) (g : beta -> gamma) (h : alpha -> gamma)
    (hall : forall a, Membership.mem l a -> Exists fun b => f a = some b /\ g b = h a) :
    (l.filterMap f).map g = l.map h := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hall a (List.mem_cons_self ..) with
    | intro b hb =>
      rw [List.filterMap_cons, hb.1, List.map_cons, List.map_cons, hb.2,
        ih (fun x hx => hall x (List.mem_cons_of_mem a hx))]

/-- Strict-upper-step partial-weight identity for `mvPartialClows m (t + 1) v.val`. -/
private theorem mvPartialClows_step_up {R : Type*} [CommRing R] {m : Nat} (t : Nat)
    (v : MVVertex m (t + 1)) (hup : v.val.1.val < v.val.2.val /\ v.val.1.val < t + 1) :
    Finset.sum Finset.univ (fun u : MVVertex m t =>
      ((mvPartialClows m t u.val).map (partialWeight R)).sum *
        linToPoly (mvStepCoeff R u.val v.val)) =
      ((mvPartialClows m (t + 1) v.val).map (partialWeight R)).sum := by
  rw [finset_sum_eq_toList_sum]
  have hnot_diag : Not (v.val.1 = v.val.2 /\ 1 <= v.val.1.val /\ v.val.1.val <= t + 1) := by
    intro hd; have := hup.1; rw [hd.1] at this; omega
  simp only [mvPartialClows, ite_eq_right hnot_diag, ite_eq_left hup, List.map_flatMap,
    list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  by_cases heq1 : u.val.1 = v.val.1
  . rw [ite_eq_left heq1, <- List.sum_map_mul_right]
    have hstep : linToPoly (mvStepCoeff R u.val v.val) = MvPolynomial.X (u.val.2, v.val.2) := by
      have h1 : v.val.1 = u.val.1 /\ u.val.1.val < v.val.2.val :=
        And.intro heq1.symm (by rw [heq1]; exact hup.1)
      unfold mvStepCoeff linToPoly
      rw [Finset.sum_eq_single (u.val.2, v.val.2)]
      . dsimp only; rw [ite_eq_left h1, ite_eq_left rfl, map_one, one_mul]
      . intro s _ hs
        dsimp only; rw [ite_eq_left h1, ite_eq_right hs, map_zero, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hstep]
    refine congrArg List.sum (Eq.symm (list_map_filterMap_of_all_some _ _ (partialWeight R)
      (fun P => partialWeight R P * MvPolynomial.X (u.val.2, v.val.2)) fun P hP => ?_))
    have hPs := mvPartialClows_sound t u P hP
    have hltP : P.cur.head < v.val.2 := by rw [hPs.1, heq1]; exact hup.1
    refine Exists.intro
      { closed := P.closed
        cur := { head := P.cur.head
                 tail := P.cur.tail ++ [v.val.2]
                 head_lt := fun x hx => by
                   cases List.mem_append.mp hx with
                   | inl h => exact P.cur.head_lt x h
                   | inr h => rw [List.mem_singleton.mp h]; exact hltP } }
      (And.intro (dite_eq_left hltP) ?_)
    dsimp only [partialWeight]
    rw [zipAdjInternal_append_singleton, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, hPs.2.1]
    simp only [mul_assoc]
  . rw [ite_eq_right heq1, List.map_nil, List.sum_nil]
    have hz : mvStepCoeff R u.val v.val = fun _ => 0 := by
      funext s
      have hnot1 : Not (v.val.1 = u.val.1 /\ u.val.1.val < v.val.2.val) :=
        fun h => heq1 h.1.symm
      have hnot2 : Not (v.val.1 = v.val.2 /\ u.val.1.val < v.val.1.val) := fun h => by
        have := hup.1; rw [h.1] at this; exact Nat.lt_irrefl _ this
      unfold mvStepCoeff
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
    rw [hz, linToPoly_zero, mul_zero]

/-- Evaluating `mvHomogIMM` at layer `t < m`, vertex `v` equals the sum of `partialWeight` over
`mvPartialClows m t v.val`. -/
private theorem mvHomogIMM_evalPrefix_eq_partialSum {R : Type*} [CommRing R] {m : Nat}
    (hm : 1 <= m) :
    forall (t : Nat) (ht : t < m)
      (j : Fin (mvWidth m (Fin.mk t (Nat.lt_succ_of_lt ht)))),
      (mvHomogIMM R m hm).evalPrefix t (Nat.le_of_lt ht) j =
        ((mvPartialClows m t (mvDecodeVertex m t ht j).val).map (partialWeight R)).sum := by
  intro t
  induction t with
  | zero =>
    intro ht j
    have hv := (mvDecodeVertex m 0 ht j).property
    simp only [mvLayerPred, ite_true] at hv
    have hlhs : (mvHomogIMM R m hm).evalPrefix 0 (Nat.zero_le m) j = 1 := rfl
    rw [hlhs]
    simp only [mvPartialClows, hv, and_self, ite_true, List.map_singleton, List.sum_singleton,
      partialWeight, List.length_nil, pow_zero, map_one, List.flatMap_nil, List.map_nil,
      List.prod_nil, zipAdjInternal, mul_one]
  | succ t ih =>
    intro ht j
    have htt : t < m := Nat.lt_of_succ_lt ht
    have hstep : (mvHomogIMM R m hm).evalPrefix (t + 1) (Nat.le_of_lt ht) j =
        Finset.sum Finset.univ (fun u : MVVertex m t =>
          ((mvPartialClows m t u.val).map (partialWeight R)).sum *
            linToPoly (mvStepCoeff R u.val (mvDecodeVertex m (t + 1) ht j).val)) := by
      refine Eq.trans ((mvHomogIMM R m hm).evalPrefix_succ t (Nat.le_of_lt ht) j) ?_
      refine Fintype.sum_equiv (mvDecodeVertexEquiv m t htt) _ _ fun i => ?_
      rw [ih htt i, mvHomogIMM_factors_lt hm t ht i j]
      rfl
    refine hstep.trans ?_
    have hv := (mvDecodeVertex m (t + 1) ht j).property
    simp only [mvLayerPred, ite_eq_right (Nat.succ_ne_zero t)] at hv
    cases hv with
    | inl hdiag => exact mvPartialClows_step_diag t (mvDecodeVertex m (t + 1) ht j) hdiag
    | inr hup => exact mvPartialClows_step_up t (mvDecodeVertex m (t + 1) ht j) hup

-- Complete duplicate-free enumeration of all valid `ClowSeq m` (`1 <= m`).
private noncomputable def mvClowSeqList (m : Nat) (hm : 1 <= m) : List (ClowSeq m) :=
  (Finset.univ : Finset (MVVertex m (m - 1))).toList.flatMap (fun v =>
    (mvPartialClows m (m - 1) v.val).attach.map (fun x =>
      let hs := mvPartialClows_sound (m - 1) v x.1 x.2
      { clows := x.1.closed ++ [x.1.cur]
        nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        first_head := hs.2.2.1
        heads_sorted := hs.2.2.2.1
        total_len := by have := hs.2.2.2.2.1; omega
        prefix_bound := hs.2.2.2.2.2 }))

/-- `mvClowSeqList m hm` has no duplicates. -/
private theorem mvClowSeqList_nodup (m : Nat) (hm : 1 <= m) : (mvClowSeqList m hm).Nodup := by
  unfold mvClowSeqList
  rw [List.nodup_flatMap]
  refine And.intro ?_ ?_
  . intro v _
    apply List.Nodup.map _ ((mvPartialClows_nodup (m - 1) v).attach)
    intro x1 x2 heq
    have hcl := congrArg ClowSeq.clows heq
    dsimp only at hcl
    have h1 := List.append_inj_left' hcl rfl
    have h2 := List.singleton_injective (List.append_inj_right' hcl rfl)
    exact Subtype.ext (PartialClow.ext h1 h2)
  . apply (Finset.nodup_toList Finset.univ).imp
    intro v1 v2 hne W hW1 hW2
    rw [List.mem_map] at hW1 hW2
    cases hW1 with | intro x1 hx1 =>
    cases hW2 with | intro x2 hx2 =>
    have hcl : x1.1.closed ++ [x1.1.cur] = x2.1.closed ++ [x2.1.cur] :=
      congrArg ClowSeq.clows (hx1.2.trans hx2.2.symm)
    have hcur : x1.1.cur = x2.1.cur :=
      List.singleton_injective (List.append_inj_right' hcl rfl)
    have hs1 := mvPartialClows_sound (m - 1) v1 x1.1 x1.2
    have hs2 := mvPartialClows_sound (m - 1) v2 x2.1 x2.2
    apply hne
    apply Subtype.ext
    exact Prod.ext (hs1.1.symm.trans (by rw [hcur]; exact hs2.1))
      (hs1.2.1.symm.trans (by rw [hcur]; exact hs2.2.1))

/-- Every valid `W : ClowSeq m` appears in `mvClowSeqList m hm`. -/
private theorem mem_mvClowSeqList {m : Nat} (hm : 1 <= m) (W : ClowSeq m) :
    Membership.mem (mvClowSeqList m hm) W := by
  let pre := W.clows.dropLast
  let lastC := W.clows.getLast W.nonempty
  have hsplit : W.clows = pre ++ [lastC] := (List.dropLast_append_getLast W.nonempty).symm
  let P : PartialClow m := { closed := pre, cur := lastC }
  let vPair : Prod (Fin m) (Fin m) := (lastC.head, lastC.tail.getLastD lastC.head)
  have hv_pred : mvLayerPred m (m - 1) vPair := by
    have hhead0 : ((pre ++ [lastC]).head
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0 := by
      have h0 := W.first_head; simpa [hsplit] using h0
    have hpw : ((pre ++ [lastC]).map Clow.head).Pairwise (fun a b => a < b) := by
      simpa [hsplit] using W.heads_sorted
    have hlen : ((pre ++ [lastC]).map Clow.len).sum = (m - 1) + 1 := by
      have h1 := W.total_len; rw [hsplit] at h1; omega
    have hpb : lastC.head.val <= (pre.map Clow.len).sum := by
      have h1 := W.prefix_bound pre.length (by rw [hsplit]; simp)
      have htake : W.clows.take pre.length = pre := by rw [hsplit]; exact List.take_left
      have hget : W.clows.get (Fin.mk pre.length (by rw [hsplit]; simp)) = lastC := by
        simp [List.get_eq_getElem, hsplit]
      rw [htake, hget] at h1
      exact h1
    exact mvLayerPred_of_valid_clows pre lastC hhead0 hpw hlen hpb
  let v : MVVertex m (m - 1) := Subtype.mk vPair hv_pred
  have hP_val : IsValidPartial (m - 1) v.val P := by
    refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    . have h0 := W.first_head
      simpa [hsplit] using h0
    . simpa [hsplit] using W.heads_sorted
    . have hlen := W.total_len; rw [hsplit] at hlen; dsimp only [P]; omega
    . intro i hi
      simpa [hsplit] using W.prefix_bound i (by rw [hsplit]; exact hi)
  have hP_mem : Membership.mem (mvPartialClows m (m - 1) v.val) P :=
    mvPartialClows_complete (m - 1) v P hP_val
  unfold mvClowSeqList
  rw [List.mem_flatMap]
  refine Exists.intro v (And.intro (Finset.mem_toList.mpr (Finset.mem_univ v)) ?_)
  rw [List.mem_map]
  refine Exists.intro (Subtype.mk P hP_mem) (And.intro (List.mem_attach _ _) ?_)
  exact ClowSeq.ext hsplit.symm

/-- `Fintype` instance on `ClowSeq m` (`1 <= m`) via `mvClowSeqList`. -/
@[instance_reducible]
noncomputable def fintypeClowSeq (m : Nat) (hm : 1 <= m) : Fintype (ClowSeq m) :=
  { elems := Finset.mk (mvClowSeqList m hm) (mvClowSeqList_nodup m hm)
    complete := fun W => mem_mvClowSeqList hm W }

/-- Evaluating `mvHomogIMM R m hm` equals the sum of `ClowSeq.weight R` over all `ClowSeq m`. -/
theorem mvHomogIMM_eval_eq_sum_clowSeq {R : Type*} [CommRing R] {m : Nat} (hm : 1 <= m) :
    (mvHomogIMM R m hm).eval =
      @Finset.sum _ _ _ (@Finset.univ (ClowSeq m) (fintypeClowSeq m hm))
        (fun W : ClowSeq m => W.weight R) := by
  have hsum_list : @Finset.sum _ _ _ (@Finset.univ (ClowSeq m) (fintypeClowSeq m hm))
        (fun W : ClowSeq m => W.weight R) =
      ((mvClowSeqList m hm).map (ClowSeq.weight R)).sum := by
    change ((mvClowSeqList m hm : Multiset (ClowSeq m)).map (ClowSeq.weight R)).sum = _
    simp
  rw [hsum_list]
  have hmm : Exists fun p : Nat => m = p + 1 := Exists.intro (m - 1) (by omega)
  cases hmm with
  | intro p hp =>
    subst hp
    have hpm : p < p + 1 := Nat.lt_succ_self p
    let j0 : Fin (mvWidth (p + 1) (Fin.mk (p + 1) (Nat.lt_succ_self (p + 1)))) :=
      Fin.mk 0 (by rw [mvWidth_last]; exact Nat.zero_lt_one)
    have hsum1 : (mvHomogIMM R (p + 1) hm).eval =
        Finset.sum Finset.univ (fun v : MVVertex (p + 1) p =>
          ((mvPartialClows (p + 1) p v.val).map (partialWeight R)).sum *
            (MvPolynomial.C (mvFinalSign R (p + 1)) * MvPolynomial.X (v.val.2, v.val.1))) := by
      refine Eq.trans ((mvHomogIMM R (p + 1) hm).evalPrefix_succ p (le_refl (p + 1)) j0) ?_
      refine Fintype.sum_equiv (mvDecodeVertexEquiv (p + 1) p hpm) _ _ fun i => ?_
      rw [mvHomogIMM_evalPrefix_eq_partialSum (R := R) hm p hpm i,
        mvHomogIMM_factors_last hm i j0]
      change _ * linToPoly (fun s => if s = ((mvDecodeVertex (p + 1) p hpm i).val.2,
          (mvDecodeVertex (p + 1) p hpm i).val.1) then mvFinalSign R (p + 1) else 0) = _
      congr 1
      unfold linToPoly
      rw [Finset.sum_eq_single ((mvDecodeVertex (p + 1) p hpm i).val.2,
        (mvDecodeVertex (p + 1) p hpm i).val.1)]
      . dsimp only; rw [ite_eq_left rfl]; rfl
      . intro s _ hs; dsimp only; rw [ite_eq_right hs, map_zero, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum1, finset_sum_eq_toList_sum]
    unfold mvClowSeqList
    simp only [List.map_flatMap, list_sum_flatMap]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    rw [<- List.sum_map_mul_right, List.map_map]
    have hattach : forall (l : List (PartialClow (p + 1)))
        (hl : forall P, Membership.mem l P -> Membership.mem (mvPartialClows (p + 1) p v.val) P),
        (l.map (fun P => partialWeight R P *
            (MvPolynomial.C (mvFinalSign R (p + 1)) * MvPolynomial.X (v.val.2, v.val.1)))).sum =
        (l.attach.map (fun x =>
          let hs := mvPartialClows_sound p v x.1 (hl x.1 x.2)
          ClowSeq.weight R
            { clows := x.1.closed ++ [x.1.cur]
              nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              first_head := hs.2.2.1
              heads_sorted := hs.2.2.2.1
              total_len := hs.2.2.2.2.1
              prefix_bound := hs.2.2.2.2.2 })).sum := by
      intro l hl
      induction l with
      | nil => rfl
      | cons P rest ihr =>
        simp only [List.map_cons, List.attach_cons, List.sum_cons, List.map_map]
        congr 1
        . have hPs := mvPartialClows_sound p v P (hl P (List.mem_cons_self ..))
          dsimp only [partialWeight, ClowSeq.weight, ClowSeq.edges, mvFinalSign, Nat.add_sub_cancel]
          simp only [List.length_append, List.length_singleton, List.flatMap_append,
            List.flatMap_singleton, Clow.edges, zipAdj_eq_internal_append, List.map_append,
            List.prod_append, List.map_singleton, List.prod_singleton]
          rw [hPs.2.1, hPs.1]
          have hsign : (-1 : R) ^ P.closed.length * (-1 : R) ^ p =
              (-1 : R) ^ (p + 1 + (P.closed.length + 1)) := by
            rw [<- pow_add, show p + 1 + (P.closed.length + 1) = (P.closed.length + p) + 2 by omega,
              pow_add]
            ring
          calc MvPolynomial.C ((-1 : R) ^ P.closed.length) *
                ((P.closed.flatMap Clow.edges).map MvPolynomial.X).prod *
                ((zipAdjInternal v.val.1 P.cur.tail).map MvPolynomial.X).prod *
                (MvPolynomial.C ((-1 : R) ^ p) * MvPolynomial.X (v.val.2, v.val.1))
              = MvPolynomial.C ((-1 : R) ^ P.closed.length * (-1 : R) ^ p) *
                (((P.closed.flatMap Clow.edges).map MvPolynomial.X).prod *
                 (((zipAdjInternal v.val.1 P.cur.tail).map MvPolynomial.X).prod *
                   MvPolynomial.X (v.val.2, v.val.1))) := by rw [map_mul]; ring
            _ = _ := by rw [hsign]
        . exact ihr (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ))
    exact hattach _ (fun _ h => h)

/-- Split a list at the first occurrence of `x`, returning `(pre, post)`. -/
private def splitAtElem {alpha : Type*} [DecidableEq alpha] (x : alpha) :
    List alpha -> Prod (List alpha) (List alpha)
  | [] => ([], [])
  | a :: rest =>
    if a = x then ([], rest)
    else
      let r := splitAtElem x rest
      (a :: r.1, r.2)

private theorem splitAtElem_spec {alpha : Type*} [DecidableEq alpha] {x : alpha} :
    forall (l : List alpha), Membership.mem l x ->
      l = (splitAtElem x l).1 ++ (x :: (splitAtElem x l).2) /\
      Not (Membership.mem (splitAtElem x l).1 x) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hmem
    by_cases hax : a = x
    . subst hax; simp [splitAtElem]
    . have hrest : Membership.mem rest x := by
        cases List.mem_cons.mp hmem with
        | inl h => exact False.elim (hax h.symm)
        | inr h => exact h
      have hspec := ih hrest
      simp only [splitAtElem, ite_eq_right hax, List.cons_append, List.mem_cons]
      refine And.intro (congrArg (fun t => a :: t) hspec.1) ?_
      intro hc
      cases hc with
      | inl h => exact hax h.symm
      | inr h => exact hspec.2 h

private theorem splitAtElem_unique {alpha : Type*} [DecidableEq alpha] {x : alpha}
    (pre post : List alpha) (hnot : Not (Membership.mem pre x)) :
    splitAtElem x (pre ++ (x :: post)) = (pre, post) := by
  induction pre with
  | nil => simp [splitAtElem]
  | cons a rest ih =>
    have hne : Ne a x := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hnot' : Not (Membership.mem rest x) := fun h => hnot (List.mem_cons_of_mem a h)
    simp only [List.cons_append, splitAtElem, ite_eq_right hne, ih hnot']

/-- Minimum element of a non-empty list `x :: xs` of `Fin m`. -/
private def listMin {m : Nat} (x : Fin m) : List (Fin m) -> Fin m
  | [] => x
  | y :: rest => listMin (if y < x then y else x) rest

private theorem listMin_spec {m : Nat} :
    forall (x : Fin m) (xs : List (Fin m)),
      Membership.mem (x :: xs) (listMin x xs) /\
      (forall y : Fin m, Membership.mem (x :: xs) y -> listMin x xs <= y) := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    refine And.intro (List.mem_cons_self ..) fun y hy => ?_
    rw [List.mem_singleton.mp hy]; exact le_refl x
  | cons a rest ih =>
    let x' := if a < x then a else x
    have hx'_le_a : x' <= a := by
      dsimp only [x']
      by_cases h : a < x
      . rw [ite_eq_left h]
      . rw [ite_eq_right h]; exact le_of_not_gt h
    have hx'_le_x : x' <= x := by
      dsimp only [x']
      by_cases h : a < x
      . rw [ite_eq_left h]; exact le_of_lt h
      . rw [ite_eq_right h]
    have hspec := ih x'
    refine And.intro ?_ ?_
    . cases List.mem_cons.mp hspec.1 with
      | inl h =>
        dsimp only [listMin]; rw [h]; dsimp only [x']
        by_cases hlt : a < x
        . rw [ite_eq_left hlt]; exact List.mem_cons_of_mem x (List.mem_cons_self ..)
        . rw [ite_eq_right hlt]; exact List.mem_cons_self ..
      | inr h => exact List.mem_cons_of_mem x (List.mem_cons_of_mem a h)
    . intro y hy
      cases List.mem_cons.mp hy with
      | inl hyx => rw [hyx]; exact le_trans (hspec.2 x' (List.mem_cons_self ..)) hx'_le_x
      | inr hy1 =>
        cases List.mem_cons.mp hy1 with
        | inl hya => rw [hya]; exact le_trans (hspec.2 x' (List.mem_cons_self ..)) hx'_le_a
        | inr hyr => exact hspec.2 y (List.mem_cons_of_mem x' hyr)

/-- Rotate a `Nodup` simple cycle `v :: rest` to start at its unique minimum element. -/
private def clowOfCycle {m : Nat} (v : Fin m) (rest : List (Fin m))
    (hnd : (v :: rest).Nodup) : Clow m :=
  let hmin := listMin v rest
  let sp := splitAtElem hmin (v :: rest)
  { head := hmin
    tail := sp.2 ++ sp.1
    head_lt := fun w hw => by
      have hspec := splitAtElem_spec (v :: rest) (listMin_spec v rest).1
      have hnd' : (sp.1 ++ (hmin :: sp.2)).Nodup := by rw [<- hspec.1]; exact hnd
      have hmem : Membership.mem (v :: rest) w := by
        rw [hspec.1, List.mem_append, List.mem_cons]
        cases List.mem_append.mp hw with
        | inl h2 => exact Or.inr (Or.inr h2)
        | inr h1 => exact Or.inl h1
      have hle : hmin <= w := (listMin_spec v rest).2 w hmem
      have hne : Ne hmin w := by
        intro heq; subst heq
        have hp1 : (sp.1 ++ (hmin :: sp.2)).Perm (hmin :: (sp.1 ++ sp.2)) := List.perm_middle
        have hp2 : (hmin :: (sp.1 ++ sp.2)).Perm (hmin :: (sp.2 ++ sp.1)) :=
          List.Perm.cons hmin List.perm_append_comm
        have hnd_rot : (hmin :: (sp.2 ++ sp.1)).Nodup := (hp1.trans hp2).nodup_iff.mp hnd'
        exact (List.nodup_cons.mp hnd_rot).1 hw
      exact lt_of_le_of_ne hle hne }

/-- Vertices of `clowOfCycle v rest hnd` are a permutation of `v :: rest`. -/
private theorem clowOfCycle_verts_perm {m : Nat} (v : Fin m) (rest : List (Fin m))
    (hnd : (v :: rest).Nodup) :
    (clowOfCycle v rest hnd).verts.Perm (v :: rest) := by
  let hmin := listMin v rest
  let sp := splitAtElem hmin (v :: rest)
  have hspec := splitAtElem_spec (v :: rest) (listMin_spec v rest).1
  change (hmin :: (sp.2 ++ sp.1)).Perm (v :: rest)
  rw [hspec.1]
  have hp1 : (hmin :: (sp.2 ++ sp.1)).Perm (hmin :: (sp.1 ++ sp.2)) :=
    List.Perm.cons hmin List.perm_append_comm
  exact hp1.trans List.perm_middle.symm

/-- Applying `flatMap f` preserves list permutation equivalence. -/
private theorem perm_flatMap {alpha beta : Type*} {l1 l2 : List alpha}
    (h : l1.Perm l2) (f : alpha -> List beta) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, <- List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Cyclic edges of `clowOfCycle v rest hnd` are a permutation of `zipAdj v rest v`. -/
private theorem clowOfCycle_edges_perm {m : Nat} (v : Fin m) (rest : List (Fin m))
    (hnd : (v :: rest).Nodup) :
    (clowOfCycle v rest hnd).edges.Perm (zipAdj v rest v) := by
  have haux : forall (hmin : Fin m) (sp1 sp2 : List (Fin m)),
      v :: rest = sp1 ++ (hmin :: sp2) ->
      (zipAdj hmin (sp2 ++ sp1) hmin).Perm (zipAdj v rest v) := by
    intro hmin sp1 sp2 heq
    cases sp1 with
    | nil =>
      rw [List.nil_append] at heq
      have h1 : v = hmin := (List.cons.inj heq).1
      have h2 : rest = sp2 := (List.cons.inj heq).2
      rw [h1, h2, List.append_nil]
    | cons a p' =>
      rw [List.cons_append] at heq
      have h1 : v = a := (List.cons.inj heq).1
      have h2 : rest = p' ++ (hmin :: sp2) := (List.cons.inj heq).2
      rw [h2, zipAdj_append, zipAdj_append, h1]
      exact List.perm_append_comm
  exact haux (listMin v rest) (splitAtElem (listMin v rest) (v :: rest)).1
    (splitAtElem (listMin v rest) (v :: rest)).2
    (splitAtElem_spec (v :: rest) (listMin_spec v rest).1).1

/-- Rotate a clow `c` to start at a vertex `v` in `c.verts`. -/
private def rotateClowTo {m : Nat} (c : Clow m) (v : Fin m) : List (Fin m) :=
  if v = c.head then c.verts
  else
    let sp := splitAtElem v c.tail
    v :: (sp.2 ++ (c.head :: sp.1))

private theorem rotateClowTo_perm {m : Nat} (c : Clow m) (v : Fin m)
    (hv : Membership.mem c.verts v) :
    (rotateClowTo c v).Perm c.verts := by
  unfold rotateClowTo
  by_cases hvc : v = c.head
  . rw [ite_eq_left hvc]
  . rw [ite_eq_right hvc]
    have hvt : Membership.mem c.tail v := by
      cases List.mem_cons.mp hv with
      | inl h => exact False.elim (hvc h)
      | inr h => exact h
    have hsp := splitAtElem_spec c.tail hvt
    have hp1 : ((v :: (splitAtElem v c.tail).2) ++ (c.head :: (splitAtElem v c.tail).1)).Perm
        ((c.head :: (splitAtElem v c.tail).1) ++ (v :: (splitAtElem v c.tail).2)) :=
      List.perm_append_comm
    have hp2 : (v :: ((splitAtElem v c.tail).2 ++ (c.head :: (splitAtElem v c.tail).1))).Perm
        (c.head :: ((splitAtElem v c.tail).1 ++ (v :: (splitAtElem v c.tail).2))) := by
      simpa [List.cons_append, List.append_assoc] using hp1
    rw [<- hsp.1] at hp2
    exact hp2

private theorem rotateClowTo_head {m : Nat} (c : Clow m) (v : Fin m) :
    Exists fun rest : List (Fin m) => rotateClowTo c v = v :: rest := by
  unfold rotateClowTo
  by_cases hvc : v = c.head
  . rw [ite_eq_left hvc]; exact Exists.intro c.tail (by rw [hvc]; rfl)
  . rw [ite_eq_right hvc]; exact Exists.intro _ rfl

private theorem rotateClowTo_edges_perm {m : Nat} (c : Clow m) (v : Fin m) (rest : List (Fin m))
    (hv : Membership.mem c.verts v) (hrot : rotateClowTo c v = v :: rest) :
    (zipAdj v rest v).Perm c.edges := by
  unfold rotateClowTo at hrot
  by_cases hvc : v = c.head
  . rw [ite_eq_left hvc] at hrot
    have hrest : rest = c.tail := (List.cons.inj hrot).2.symm
    rw [hrest, hvc]; exact List.Perm.refl _
  . rw [ite_eq_right hvc] at hrot
    have hrest : rest = (splitAtElem v c.tail).2 ++ (c.head :: (splitAtElem v c.tail).1) :=
      (List.cons.inj hrot).2.symm
    have hvt : Membership.mem c.tail v := by
      cases List.mem_cons.mp hv with
      | inl h => exact False.elim (hvc h)
      | inr h => exact h
    have hsp := splitAtElem_spec c.tail hvt
    rw [hrest, zipAdj_append]
    unfold Clow.edges
    conv_rhs => rw [hsp.1]
    rw [zipAdj_append]
    exact List.perm_append_comm

private theorem rotateClowTo_clowOfCycle {m : Nat} (v : Fin m) (rest : List (Fin m))
    (hnd : (v :: rest).Nodup) :
    rotateClowTo (clowOfCycle v rest hnd) v = v :: rest := by
  let hmin := listMin v rest
  have hspec := splitAtElem_spec (v :: rest) (listMin_spec v rest).1
  unfold rotateClowTo clowOfCycle
  dsimp only
  by_cases hv : v = hmin
  . rw [ite_eq_left hv]
    have hsp : splitAtElem hmin (v :: rest) = ([], rest) := by
      simp [splitAtElem, hv]
    unfold Clow.verts
    dsimp only
    rw [hsp, List.append_nil]
    exact congrArg (fun x => x :: rest) hv.symm
  . rw [ite_eq_right hv]
    cases hsp1 : (splitAtElem hmin (v :: rest)).1 with
    | nil =>
      exfalso
      have heq := hspec.1
      rw [hsp1, List.nil_append] at heq
      exact hv (List.cons.inj heq).1
    | cons a p' =>
      have heq := hspec.1
      rw [hsp1, List.cons_append] at heq
      have hav : a = v := (List.cons.inj heq).1.symm
      rw [hav] at heq
      have hnd' : (v :: (p' ++ (hmin :: (splitAtElem hmin (v :: rest)).2))).Nodup := by
        rw [<- heq]; exact hnd
      have hv_not_2 : Not (Membership.mem (splitAtElem hmin (v :: rest)).2 v) := by
        intro hmem
        exact (List.nodup_cons.mp hnd').1
          (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem hmin hmem)))
      rw [hav, splitAtElem_unique (splitAtElem hmin (v :: rest)).2 p' hv_not_2]
      exact heq.symm

private theorem clowOfCycle_rotateClowTo {m : Nat} (c : Clow m) (v : Fin m)
    (hv : Membership.mem c.verts v) (u : Fin m) (rest : List (Fin m))
    (heq : rotateClowTo c v = u :: rest) (hnd_rot : (u :: rest).Nodup) :
    clowOfCycle u rest hnd_rot = c := by
  have hperm : (u :: rest).Perm c.verts := by
    rw [<- heq]; exact rotateClowTo_perm c v hv
  have hmin_eq : listMin u rest = c.head := by
    apply le_antisymm
    . exact (listMin_spec u rest).2 c.head (hperm.mem_iff.mpr (List.mem_cons_self ..))
    . have hmem : Membership.mem c.verts (listMin u rest) :=
        hperm.mem_iff.mp (listMin_spec u rest).1
      cases List.mem_cons.mp hmem with
      | inl h => rw [h]
      | inr h => exact le_of_lt (c.head_lt _ h)
  unfold clowOfCycle
  apply Clow.ext
  . exact hmin_eq
  . dsimp only
    rw [hmin_eq, <- heq]
    unfold rotateClowTo
    by_cases hvc : v = c.head
    . rw [ite_eq_left hvc]; simp [Clow.verts, splitAtElem]
    . rw [ite_eq_right hvc]
      have hvt : Membership.mem c.tail v := by
        cases List.mem_cons.mp hv with
        | inl h => exact False.elim (hvc h)
        | inr h => exact h
      have hsp := splitAtElem_spec c.tail hvt
      have hnot : Not (Membership.mem (v :: (splitAtElem v c.tail).2) c.head) := by
        intro hm
        cases List.mem_cons.mp hm with
        | inl h => exact hvc h.symm
        | inr h =>
          have hmem_t : Membership.mem c.tail c.head := by
            rw [hsp.1]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem v h))
          exact lt_irrefl c.head (c.head_lt c.head hmem_t)
      have hsp2 := splitAtElem_unique (v :: (splitAtElem v c.tail).2) (splitAtElem v c.tail).1 hnot
      simp only [List.cons_append] at hsp2
      rw [hsp2]
      exact hsp.1.symm

/-- Scan right-to-left for the rightmost clow `c` whose vertices fail `Nodup` together with the
pairwise-disjoint simple suffix `suf`. -/
private def splitRightmostBad {m : Nat} :
    List (Clow m) -> Option (Prod (List (Clow m)) (Prod (Clow m) (List (Clow m))))
  | [] => none
  | c :: rest =>
    match splitRightmostBad rest with
    | some r => some (c :: r.1, r.2)
    | none =>
      if (c.verts ++ rest.flatMap Clow.verts).Nodup then none
      else some ([], c, rest)

private theorem splitRightmostBad_none_iff {m : Nat} (cs : List (Clow m)) :
    splitRightmostBad cs = none <-> (cs.flatMap Clow.verts).Nodup := by
  induction cs with
  | nil => simp [splitRightmostBad]
  | cons c rest ih =>
    simp only [splitRightmostBad, List.flatMap_cons]
    cases h : splitRightmostBad rest with
    | some r =>
      have hnot : Not (rest.flatMap Clow.verts).Nodup := fun hnd => by
        rw [ih.mpr hnd] at h; cases h
      constructor
      . intro hc; cases hc
      . intro hnd; exact False.elim (hnot (List.Nodup.of_append_right hnd))
    | none =>
      have hnd_r : (rest.flatMap Clow.verts).Nodup := ih.mp h
      by_cases hnd : (c.verts ++ rest.flatMap Clow.verts).Nodup
      . simp [hnd]
      . simp [hnd]

private theorem splitRightmostBad_some_spec {m : Nat} :
    forall (cs pre suf : List (Clow m)) (c : Clow m),
      splitRightmostBad cs = some (pre, c, suf) ->
      cs = pre ++ (c :: suf) /\
      (suf.flatMap Clow.verts).Nodup /\
      Not ((c.verts ++ suf.flatMap Clow.verts).Nodup) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ h; cases h
  | cons a rest ih =>
    intro pre suf c h
    simp only [splitRightmostBad] at h
    cases hr : splitRightmostBad rest with
    | some r =>
      rw [hr] at h
      have heq := Option.some.inj h
      have hp : a :: r.1 = pre := congrArg Prod.fst heq
      have hc : r.2.1 = c := congrArg (fun x => x.2.1) heq
      have hs : r.2.2 = suf := congrArg (fun x => x.2.2) heq
      have hrec := ih r.1 r.2.2 r.2.1 hr
      rw [<- hp, <- hc, <- hs, List.cons_append, <- hrec.1]
      exact And.intro rfl hrec.2
    | none =>
      rw [hr] at h
      by_cases hnd : (a.verts ++ rest.flatMap Clow.verts).Nodup
      . rw [ite_eq_left hnd] at h; cases h
      . rw [ite_eq_right hnd] at h
        have heq := Option.some.inj h
        have hp : [] = pre := congrArg Prod.fst heq
        have hc : a = c := congrArg (fun x => x.2.1) heq
        have hs : rest = suf := congrArg (fun x => x.2.2) heq
        rw [<- hp, <- hc, <- hs]
        exact And.intro rfl (And.intro ((splitRightmostBad_none_iff rest).mp hr) hnd)

private theorem splitRightmostBad_unique {m : Nat} (pre suf : List (Clow m)) (c : Clow m)
    (hsuf : (suf.flatMap Clow.verts).Nodup)
    (hbad : Not ((c.verts ++ suf.flatMap Clow.verts).Nodup)) :
    splitRightmostBad (pre ++ (c :: suf)) = some (pre, c, suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, splitRightmostBad, (splitRightmostBad_none_iff suf).mpr hsuf,
      ite_eq_right hbad]
  | cons a rest ih =>
    simp only [List.cons_append, splitRightmostBad, ih]

/-- Scan `tail` left-to-right for the first vertex `v` either in `sufVerts` (Merge) or repeating
an earlier vertex of `pre` (Split). -/
private def findFirstConflict {m : Nat} (sufVerts pre : List (Fin m)) :
    List (Fin m) ->
    Option (Sum (Prod (List (Fin m)) (Prod (Fin m) (List (Fin m))))
                (Prod (List (Fin m)) (Prod (Fin m) (Prod (List (Fin m)) (List (Fin m))))))
  | [] => none
  | v :: rest =>
    if Membership.mem sufVerts v then some (Sum.inl (pre, v, rest))
    else if Membership.mem pre v then
      let sp := splitAtElem v pre
      some (Sum.inr (sp.1, v, sp.2, rest))
    else findFirstConflict sufVerts (pre ++ [v]) rest

private theorem findFirstConflict_none_imp {m : Nat} (sufVerts : List (Fin m)) :
    forall (pre tail : List (Fin m)),
      pre.Nodup ->
      (forall x : Fin m, Membership.mem pre x -> Not (Membership.mem sufVerts x)) ->
      findFirstConflict sufVerts pre tail = none ->
      (pre ++ tail).Nodup /\
        (forall x : Fin m, Membership.mem (pre ++ tail) x -> Not (Membership.mem sufVerts x)) := by
  intro pre tail
  induction tail generalizing pre with
  | nil =>
    intro hnd hdisj _
    rw [List.append_nil]; exact And.intro hnd hdisj
  | cons v rest ih =>
    intro hnd hdisj hnone
    simp only [findFirstConflict] at hnone
    by_cases hvs : Membership.mem sufVerts v
    . rw [ite_eq_left hvs] at hnone; cases hnone
    . rw [ite_eq_right hvs] at hnone
      by_cases hvp : Membership.mem pre v
      . rw [ite_eq_left hvp] at hnone; cases hnone
      . rw [ite_eq_right hvp] at hnone
        have hnd' : (pre ++ [v]).Nodup := by
          rw [List.nodup_append]
          exact And.intro hnd (And.intro (List.nodup_singleton v)
            (fun a ha b hb heq => hvp (by rw [<- List.mem_singleton.mp hb, <- heq]; exact ha)))
        have hdisj' : forall x : Fin m, Membership.mem (pre ++ [v]) x ->
            Not (Membership.mem sufVerts x) := by
          intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hdisj x h
          | inr h => rw [List.mem_singleton.mp h]; exact hvs
        have hres := ih (pre ++ [v]) hnd' hdisj' hnone
        simpa [List.append_assoc] using hres

private theorem findFirstConflict_merge_unique {m : Nat} (sufVerts : List (Fin m)) :
    forall (acc pre rest : List (Fin m)) (v : Fin m),
      (acc ++ pre).Nodup ->
      (forall x : Fin m, Membership.mem pre x -> Not (Membership.mem sufVerts x)) ->
      Membership.mem sufVerts v ->
      findFirstConflict sufVerts acc (pre ++ (v :: rest)) =
        some (Sum.inl (acc ++ pre, v, rest)) := by
  intro acc pre rest v
  induction pre generalizing acc with
  | nil =>
    intro _ _ hvs
    simp only [List.nil_append, List.append_nil, findFirstConflict, ite_eq_left hvs]
  | cons a ps ih =>
    intro hnd hdisj hvs
    have has : Not (Membership.mem sufVerts a) := hdisj a (List.mem_cons_self ..)
    have ha_not_acc : Not (Membership.mem acc a) := by
      have h1 := List.nodup_append.mp hnd
      intro hm
      exact h1.2.2 a hm a (List.mem_cons_self ..) rfl
    simp only [List.cons_append, findFirstConflict, ite_eq_right has, ite_eq_right ha_not_acc]
    have hres := ih (acc ++ [a]) (by simpa [List.append_assoc] using hnd)
      (fun x hx => hdisj x (List.mem_cons_of_mem a hx)) hvs
    simpa [List.append_assoc] using hres

private theorem findFirstConflict_split_unique {m : Nat} (sufVerts : List (Fin m)) :
    forall (acc pre1 mid rest : List (Fin m)) (v : Fin m),
      (acc ++ pre1 ++ (v :: mid)).Nodup ->
      (forall x : Fin m, Membership.mem (pre1 ++ (v :: mid)) x ->
        Not (Membership.mem sufVerts x)) ->
      findFirstConflict sufVerts acc (pre1 ++ (v :: mid) ++ (v :: rest)) =
        some (Sum.inr (acc ++ pre1, v, mid, rest)) := by
  intro acc pre1 mid rest v hnd hdisj
  have hstep : forall (l : List (Fin m)) (acc' : List (Fin m)) (tail : List (Fin m)),
      (acc' ++ l).Nodup ->
      (forall x : Fin m, Membership.mem l x -> Not (Membership.mem sufVerts x)) ->
      findFirstConflict sufVerts acc' (l ++ tail) =
        findFirstConflict sufVerts (acc' ++ l) tail := by
    intro l
    induction l with
    | nil => intro acc' tail _ _; simp
    | cons a ls ih =>
      intro acc' tail hndl hdl
      have has : Not (Membership.mem sufVerts a) := hdl a (List.mem_cons_self ..)
      have ha_not : Not (Membership.mem acc' a) := by
        intro hm
        exact (List.nodup_append.mp hndl).2.2 a hm a (List.mem_cons_self ..) rfl
      simp only [List.cons_append, findFirstConflict, ite_eq_right has, ite_eq_right ha_not]
      have hres := ih (acc' ++ [a]) tail (by simpa [List.append_assoc] using hndl)
        (fun x hx => hdl x (List.mem_cons_of_mem a hx))
      simpa [List.append_assoc] using hres
  rw [hstep (pre1 ++ (v :: mid)) acc (v :: rest) (by simpa [List.append_assoc] using hnd) hdisj]
  have hvs : Not (Membership.mem sufVerts v) :=
    hdisj v (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
  have hvp : Membership.mem (acc ++ (pre1 ++ (v :: mid))) v :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))))
  simp only [findFirstConflict, ite_eq_right hvs, ite_eq_left hvp]
  have hnot_pre : Not (Membership.mem (acc ++ pre1) v) := by
    have hnd2 : ((acc ++ pre1) ++ (v :: mid)).Nodup := by simpa [List.append_assoc] using hnd
    intro hm
    exact (List.nodup_append.mp hnd2).2.2 v hm v (List.mem_cons_self ..) rfl
  have hsp := splitAtElem_unique (acc ++ pre1) mid hnot_pre
  have hassoc : acc ++ (pre1 ++ (v :: mid)) = (acc ++ pre1) ++ (v :: mid) := by
    simp [List.append_assoc]
  rw [hassoc, hsp]

private theorem findFirstConflict_some_spec {m : Nat} (sufVerts : List (Fin m)) :
    forall (pre tail : List (Fin m)),
      pre.Nodup ->
      (forall x : Fin m, Membership.mem pre x -> Not (Membership.mem sufVerts x)) ->
      (forall (tpre trest : List (Fin m)) (v : Fin m),
        findFirstConflict sufVerts pre tail = some (Sum.inl (tpre, v, trest)) ->
        pre ++ tail = tpre ++ (v :: trest) /\
        tpre.Nodup /\
        (forall x : Fin m, Membership.mem tpre x -> Not (Membership.mem sufVerts x)) /\
        Membership.mem sufVerts v) /\
      (forall (pre1 mid rest : List (Fin m)) (v : Fin m),
        findFirstConflict sufVerts pre tail = some (Sum.inr (pre1, v, mid, rest)) ->
        pre ++ tail = pre1 ++ (v :: mid) ++ (v :: rest) /\
        (pre1 ++ (v :: mid)).Nodup /\
        (forall x : Fin m, Membership.mem (pre1 ++ (v :: mid)) x ->
          Not (Membership.mem sufVerts x))) := by
  intro pre tail
  induction tail generalizing pre with
  | nil =>
    intro _ _
    exact And.intro (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | cons w ws ih =>
    intro hnd hdisj
    by_cases hws : Membership.mem sufVerts w
    . constructor
      . intro tpre trest v h
        simp only [findFirstConflict, ite_eq_left hws] at h
        have heq := Sum.inl.inj (Option.some.inj h)
        have h1 : pre = tpre := congrArg Prod.fst heq
        have h2 : w = v := congrArg (fun x => x.2.1) heq
        have h3 : ws = trest := congrArg (fun x => x.2.2) heq
        rw [<- h1, <- h2, <- h3]
        exact And.intro rfl (And.intro hnd (And.intro hdisj hws))
      . intro _ _ _ _ h
        simp only [findFirstConflict, ite_eq_left hws] at h; cases h
    . by_cases hwp : Membership.mem pre w
      . constructor
        . intro _ _ _ h
          simp only [findFirstConflict, ite_eq_right hws, ite_eq_left hwp] at h; cases h
        . intro pre1 mid rest v h
          simp only [findFirstConflict, ite_eq_right hws, ite_eq_left hwp] at h
          have heq := Sum.inr.inj (Option.some.inj h)
          have h1 : (splitAtElem w pre).1 = pre1 := congrArg Prod.fst heq
          have h2 : w = v := congrArg (fun x => x.2.1) heq
          have h3 : (splitAtElem w pre).2 = mid := congrArg (fun x => x.2.2.1) heq
          have h4 : ws = rest := congrArg (fun x => x.2.2.2) heq
          have hsp := splitAtElem_spec pre hwp
          rw [<- h1, <- h2, <- h3, <- h4, <- hsp.1]
          exact And.intro rfl (And.intro hnd hdisj)
      . have hnd' : (pre ++ [w]).Nodup := by
          rw [List.nodup_append]
          exact And.intro hnd (And.intro (List.nodup_singleton w)
            (fun a ha b hb heq => hwp (by rw [<- List.mem_singleton.mp hb, <- heq]; exact ha)))
        have hdisj' : forall x : Fin m, Membership.mem (pre ++ [w]) x ->
            Not (Membership.mem sufVerts x) := by
          intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hdisj x h
          | inr h => rw [List.mem_singleton.mp h]; exact hws
        have hrec := ih (pre ++ [w]) hnd' hdisj'
        constructor
        . intro tpre trest v h
          simp only [findFirstConflict, ite_eq_right hws, ite_eq_right hwp] at h
          have r := hrec.1 tpre trest v h
          exact And.intro (by simpa [List.append_assoc] using r.1) r.2
        . intro pre1 mid rest v h
          simp only [findFirstConflict, ite_eq_right hws, ite_eq_right hwp] at h
          have r := hrec.2 pre1 mid rest v h
          exact And.intro (by simpa [List.append_assoc] using r.1) r.2

/-- Insert a clow `d` into a head-sorted clow list preserving sorted head order. -/
private def insertSortedClow {m : Nat} (d : Clow m) : List (Clow m) -> List (Clow m)
  | [] => [d]
  | c :: rest => if d.head < c.head then d :: c :: rest else c :: insertSortedClow d rest

/-- Extract the first clow in `suf` whose vertex list contains `v`, returning `(d, rest)`. -/
private def extractClowWithVert {m : Nat} (v : Fin m) :
    List (Clow m) -> Option (Prod (Clow m) (List (Clow m)))
  | [] => none
  | c :: rest =>
    if Membership.mem c.verts v then some (c, rest)
    else
      match extractClowWithVert v rest with
      | some r => some (r.1, c :: r.2)
      | none => none

private theorem insertSortedClow_perm {m : Nat} (d : Clow m) (suf : List (Clow m)) :
    (insertSortedClow d suf).Perm (d :: suf) := by
  induction suf with
  | nil => exact List.Perm.refl _
  | cons c rest ih =>
    unfold insertSortedClow
    by_cases h : d.head < c.head
    . rw [ite_eq_left h]
    . rw [ite_eq_right h]
      exact (List.Perm.cons c ih).trans (List.Perm.swap d c rest)

private theorem insertSortedClow_pairwise {m : Nat} (d : Clow m) (suf : List (Clow m))
    (hpw : (suf.map Clow.head).Pairwise (fun a b => a < b))
    (hne : forall c : Clow m, Membership.mem suf c -> Ne d.head c.head) :
    ((insertSortedClow d suf).map Clow.head).Pairwise (fun a b => a < b) := by
  induction suf with
  | nil => exact List.pairwise_singleton _ _
  | cons c rest ih =>
    unfold insertSortedClow
    have hpw_r : (rest.map Clow.head).Pairwise (fun a b => a < b) :=
      (List.pairwise_cons.mp hpw).2
    by_cases h : d.head < c.head
    . rw [ite_eq_left h, List.map_cons, List.pairwise_cons]
      refine And.intro (fun b hb => ?_) hpw
      cases List.mem_cons.mp hb with
      | inl hbc => rw [hbc]; exact h
      | inr hbr => exact lt_trans h ((List.pairwise_cons.mp hpw).1 b hbr)
    . rw [ite_eq_right h, List.map_cons, List.pairwise_cons]
      have hcd : c.head < d.head :=
        lt_of_le_of_ne (le_of_not_gt h) (hne c (List.mem_cons_self ..)).symm
      refine And.intro (fun b hb => ?_)
        (ih hpw_r (fun x hx => hne x (List.mem_cons_of_mem c hx)))
      have hmem : Membership.mem ((d :: rest).map Clow.head) b :=
        ((insertSortedClow_perm d rest).map Clow.head).mem_iff.mp hb
      cases List.mem_cons.mp hmem with
      | inl hbd => rw [hbd]; exact hcd
      | inr hbr => exact (List.pairwise_cons.mp hpw).1 b hbr

private theorem extractClowWithVert_spec {m : Nat} {v : Fin m} :
    forall (suf : List (Clow m)), Membership.mem (suf.flatMap Clow.verts) v ->
      Exists fun d : Clow m => Exists fun suf' : List (Clow m) =>
        extractClowWithVert v suf = some (d, suf') /\
        Membership.mem d.verts v /\
        suf.Perm (d :: suf') /\
        ((suf.map Clow.head).Pairwise (fun a b => a < b) ->
          (suf'.map Clow.head).Pairwise (fun a b => a < b) /\ insertSortedClow d suf' = suf) := by
  intro suf
  induction suf with
  | nil => intro h; simp at h
  | cons c rest ih =>
    intro hmem
    by_cases hvc : Membership.mem c.verts v
    . refine Exists.intro c (Exists.intro rest (And.intro (by simp [extractClowWithVert, hvc])
        (And.intro hvc (And.intro (List.Perm.refl _) fun hpw => ?_))))
      have hpw_r : (rest.map Clow.head).Pairwise (fun a b => a < b) :=
        (List.pairwise_cons.mp hpw).2
      refine And.intro hpw_r ?_
      cases hr : rest with
      | nil => rfl
      | cons c2 r2 =>
        rw [hr] at hpw
        have hlt : c.head < c2.head := (List.pairwise_cons.mp hpw).1 c2.head (List.mem_cons_self ..)
        simp [insertSortedClow, hlt]
    . have hrest : Membership.mem (rest.flatMap Clow.verts) v := by
        simp only [List.flatMap_cons, List.mem_append] at hmem
        cases hmem with
        | inl h => exact False.elim (hvc h)
        | inr h => exact h
      cases ih hrest with
      | intro d hd =>
      cases hd with
      | intro r' hr =>
      refine Exists.intro d (Exists.intro (c :: r')
        (And.intro (by simp [extractClowWithVert, hvc, hr.1])
          (And.intro hr.2.1 (And.intro
            ((List.Perm.cons c hr.2.2.1).trans (List.Perm.swap d c r')) fun hpw => ?_))))
      have hpw_r : (rest.map Clow.head).Pairwise (fun a b => a < b) :=
        (List.pairwise_cons.mp hpw).2
      have hrec := hr.2.2.2 hpw_r
      have hd_mem : Membership.mem rest d := hr.2.2.1.mem_iff.mpr (List.mem_cons_self ..)
      have hcd : c.head < d.head :=
        (List.pairwise_cons.mp hpw).1 d.head (List.mem_map_of_mem hd_mem)
      have hnot_lt : Not (d.head < c.head) := not_lt.mpr (le_of_lt hcd)
      refine And.intro ?_ (by simp [insertSortedClow, ite_eq_right hnot_lt, hrec.2])
      rw [List.map_cons, List.pairwise_cons]
      refine And.intro (fun b hb => ?_) hrec.1
      have hbr : Membership.mem (rest.map Clow.head) b :=
        (hr.2.2.1.map Clow.head).mem_iff.mpr (List.mem_cons_of_mem d.head hb)
      exact (List.pairwise_cons.mp hpw).1 b hbr

private theorem extractClowWithVert_insertSortedClow {m : Nat} (d : Clow m) (suf : List (Clow m))
    (v : Fin m) (hvd : Membership.mem d.verts v)
    (hdisj : Not (Membership.mem (suf.flatMap Clow.verts) v)) :
    extractClowWithVert v (insertSortedClow d suf) = some (d, suf) := by
  induction suf with
  | nil => simp [insertSortedClow, extractClowWithVert, hvd]
  | cons c rest ih =>
    have hvc : Not (Membership.mem c.verts v) := fun h =>
      hdisj (List.mem_append.mpr (Or.inl h))
    have hvr : Not (Membership.mem (rest.flatMap Clow.verts) v) := fun h =>
      hdisj (List.mem_append.mpr (Or.inr h))
    unfold insertSortedClow
    by_cases hlt : d.head < c.head
    . rw [ite_eq_left hlt]; simp [extractClowWithVert, hvd]
    . rw [ite_eq_right hlt]; simp [extractClowWithVert, hvc, ih hvr]

/-- General prefix-head bound for any suffix of pairwise-disjoint simple cycles inside a
length-`m` head-sorted clow sequence. -/
private theorem prefix_bound_of_nodup_drop {m : Nat} (cs : List (Clow m))
    (htot : (cs.map Clow.len).sum = m)
    (hpw : (cs.map Clow.head).Pairwise (fun a b => a < b))
    (i : Nat) (hi : i < cs.length)
    (hnd : ((cs.drop i).flatMap Clow.verts).Nodup) :
    (cs.get (Fin.mk i hi)).head.val <= ((cs.take i).map Clow.len).sum := by
  let suf := cs.drop i
  let h0 := (cs.get (Fin.mk i hi)).head
  let verts := suf.flatMap Clow.verts
  have hsub : verts.toFinset <= Finset.univ.filter (fun x : Fin m => h0.val <= x.val) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_flatMap] at hx
    cases hx with
    | intro d hd =>
      have hd_drop : Membership.mem (cs.drop i) d := hd.1
      have hge_d : h0 <= d.head := by
        cases hdrop : cs.drop i with
        | nil => rw [hdrop] at hd_drop; cases hd_drop
        | cons c0 cs0 =>
          have hc0 : c0 = cs.get (Fin.mk i hi) := by
            have := List.drop_eq_getElem_cons hi
            rw [hdrop] at this
            rw [List.get_eq_getElem]
            exact (List.cons.inj this).1
          have hpw_drop : ((c0 :: cs0).map Clow.head).Pairwise (fun a b => a < b) := by
            rw [<- hdrop]
            have hsublist : (cs.drop i).Sublist cs := List.drop_sublist i cs
            exact hpw.sublist (hsublist.map Clow.head)
          rw [hdrop] at hd_drop
          cases List.mem_cons.mp hd_drop with
          | inl heq => change (cs.get (Fin.mk i hi)).head <= d.head; rw [heq, hc0]
          | inr hmem =>
            have hlt := (List.pairwise_cons.mp hpw_drop).1 d.head (List.mem_map_of_mem hmem)
            change (cs.get (Fin.mk i hi)).head <= d.head
            rw [<- hc0]; exact le_of_lt hlt
      have hx_ge : d.head <= x := by
        cases List.mem_cons.mp hd.2 with
        | inl heq => rw [heq]
        | inr hmem => exact le_of_lt (d.head_lt x hmem)
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ x) (le_trans hge_d hx_ge))
  have hcard_le : verts.toFinset.card <= (Finset.univ.filter (fun x : Fin m => h0.val <= x.val)).card :=
    Finset.card_le_card hsub
  have hlen_flat : forall l : List (Clow m), (l.flatMap Clow.verts).length = (l.map Clow.len).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ihd =>
      simp only [List.flatMap_cons, List.length_append, Clow.verts, List.length_cons,
        List.map_cons, List.sum_cons, Clow.len, ihd]
  have hcard_lhs : verts.toFinset.card = (suf.map Clow.len).sum := by
    rw [List.toFinset_card_of_nodup hnd, hlen_flat]
  have hcard_rhs : (Finset.univ.filter (fun x : Fin m => h0.val <= x.val)).card = m - h0.val := by
    have heq : Finset.univ.filter (fun x : Fin m => h0.val <= x.val) =
        Finset.univ.filter (fun x : Fin m => h0.val <= x.val /\ x.val < m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.intro (fun hx => And.intro hx x.isLt) (fun hx => hx.1)
    rw [heq, card_fin_filter_Ico (le_refl m)]
  have hsplit : ((cs.take i).map Clow.len).sum + (suf.map Clow.len).sum = m := by
    rw [<- List.sum_append, <- List.map_append, List.take_append_drop, htot]
  have hh0 : h0.val < m := h0.isLt
  omega

/-- Helper: in a head-sorted list `pre ++ (c :: suf)`, every vertex in `suf` is strictly greater
than `c.head`. -/
private theorem head_lt_suf_verts {m : Nat} {pre suf : List (Clow m)} {c : Clow m}
    (hpw : ((pre ++ (c :: suf)).map Clow.head).Pairwise (fun a b => a < b))
    {w : Fin m} (hw : Membership.mem (suf.flatMap Clow.verts) w) :
    c.head < w := by
  have hpw_r : ((c :: suf).map Clow.head).Pairwise (fun a b => a < b) := by
    rw [List.map_append, List.pairwise_append] at hpw; exact hpw.2.1
  rw [List.mem_flatMap] at hw
  cases hw with
  | intro d hd =>
    have hcd : c.head < d.head :=
      (List.pairwise_cons.mp hpw_r).1 d.head (List.mem_map_of_mem hd.1)
    cases List.mem_cons.mp hd.2 with
    | inl h => rw [h]; exact hcd
    | inr h => exact lt_trans hcd (d.head_lt w h)

/-- Helper: when `c` fails `Nodup` with `suf` (which is itself `Nodup`) inside a head-sorted
clow sequence, `findFirstConflict` cannot return `none`. -/
private theorem findFirstConflict_ne_none_of_bad {m : Nat} {pre suf : List (Clow m)} {c : Clow m}
    (hpw : ((pre ++ (c :: suf)).map Clow.head).Pairwise (fun a b => a < b))
    (hsuf : (suf.flatMap Clow.verts).Nodup)
    (hbad : Not ((c.verts ++ suf.flatMap Clow.verts).Nodup)) :
    Ne (findFirstConflict (suf.flatMap Clow.verts) [] c.tail) none := by
  intro hnone
  have hres := findFirstConflict_none_imp (suf.flatMap Clow.verts) [] c.tail
    List.nodup_nil (fun _ h => by cases h) hnone
  rw [List.nil_append] at hres
  apply hbad
  unfold Clow.verts
  rw [List.cons_append, List.nodup_cons]
  refine And.intro ?_ ?_
  . intro hm
    cases List.mem_append.mp hm with
    | inl h => exact lt_irrefl c.head (c.head_lt c.head h)
    | inr h => exact lt_irrefl c.head (head_lt_suf_verts hpw h)
  . rw [List.nodup_append]
    exact And.intro hres.1 (And.intro hsuf (fun a ha b hb heq => hres.2 a ha (by rw [heq]; exact hb)))

/-- Helper: preserving `first_head = 0` when replacing `c` in `pre ++ (c :: suf)` by `c'` with
`c'.head = c.head`. -/
private theorem first_head_replace_eq {m : Nat} (pre suf suf' : List (Clow m)) (c c' : Clow m)
    (hhd : c'.head = c.head)
    (h0 : ((pre ++ (c :: suf)).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0) :
    ((pre ++ (c' :: suf')).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).head.val = 0 := by
  cases pre with
  | nil => simpa [hhd] using h0
  | cons a as => simpa using h0

/-- Helper: preserving `prefix_bound` for indices `i <= pre.length` when replacing `c :: suf`
by `c' :: suf'` with `c'.head = c.head`. -/
private theorem prefix_bound_of_eq_prefix {m : Nat} (W : ClowSeq m) (pre suf suf' : List (Clow m))
    (c c' : Clow m) (heq : W.clows = pre ++ (c :: suf)) (hhd : c'.head = c.head)
    (i : Nat) (hi : i < (pre ++ (c' :: suf')).length) (hile : i <= pre.length) :
    ((pre ++ (c' :: suf')).get (Fin.mk i hi)).head.val <=
      (((pre ++ (c' :: suf')).take i).map Clow.len).sum := by
  have hiW : i < W.clows.length := by rw [heq]; simp; omega
  have hpb := W.prefix_bound i hiW
  have htake1 : (pre ++ (c' :: suf')).take i = pre.take i := List.take_append_of_le_length hile
  have htakeW : W.clows.take i = pre.take i := by rw [heq]; exact List.take_append_of_le_length hile
  rw [htake1]
  rw [htakeW] at hpb
  have hget : ((pre ++ (c' :: suf')).get (Fin.mk i hi)).head =
      (W.clows.get (Fin.mk i hiW)).head := by
    simp only [List.get_eq_getElem]
    have hgetW : W.clows[i]'hiW = (pre ++ (c :: suf))[i]'(by rw [<- heq]; exact hiW) := by
      simp only [heq]
    rw [hgetW]
    by_cases hilt : i < pre.length
    . rw [List.getElem_append_left hilt, List.getElem_append_left hilt]
    . have hieq : i = pre.length := by omega
      subst hieq
      simp [hhd]
  rw [hget]
  exact hpb

/-- Merge step of the Mahajan-Vinay involution: splice the unique suffix cycle `d` containing `v`
into `c` at `v` and remove `d` from `suf`. -/
private def clowMergeStep {m : Nat} (W : ClowSeq m) (pre suf : List (Clow m)) (c : Clow m)
    (hbad : splitRightmostBad W.clows = some (pre, c, suf))
    (tpre trest : List (Fin m)) (v : Fin m)
    (hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail = some (Sum.inl (tpre, v, trest))) :
    ClowSeq m :=
  have hsp := splitRightmostBad_some_spec W.clows pre suf c hbad
  have hpwW : ((pre ++ (c :: suf)).map Clow.head).Pairwise (fun a b => a < b) := by
    rw [<- hsp.1]; exact W.heads_sorted
  have hcf_s := (findFirstConflict_some_spec (suf.flatMap Clow.verts) [] c.tail
    List.nodup_nil (fun _ h => by cases h)).1 tpre trest v hcf
  have htail_eq : c.tail = tpre ++ (v :: trest) := by simpa using hcf_s.1
  have hex := extractClowWithVert_spec suf hcf_s.2.2.2
  match hEx : extractClowWithVert v suf with
  | none => False.elim (by cases hex with | intro d hd => cases hd with | intro suf' hr => rw [hr.1] at hEx; cases hEx)
  | some (d, suf') =>
    have hEx_spec : Membership.mem d.verts v /\ suf.Perm (d :: suf') /\
        ((suf.map Clow.head).Pairwise (fun a b => a < b) ->
          (suf'.map Clow.head).Pairwise (fun a b => a < b) /\ insertSortedClow d suf' = suf) := by
      cases hex with | intro d0 hd0 => cases hd0 with | intro s0 hs0 =>
      rw [hs0.1] at hEx
      have heq := Option.some.inj hEx
      have h1 : d0 = d := congrArg Prod.fst heq
      have h2 : s0 = suf' := congrArg Prod.snd heq
      rw [<- h1, <- h2]; exact hs0.2
    let drot := rotateClowTo d v
    let c' : Clow m :=
      { head := c.head
        tail := tpre ++ drot ++ (v :: trest)
        head_lt := fun w hw => by
          cases List.mem_append.mp hw with
          | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl hp =>
              exact c.head_lt w (by rw [htail_eq]; exact List.mem_append.mpr (Or.inl hp))
            | inr hd_r =>
              have hdw : Membership.mem d.verts w := (rotateClowTo_perm d v hEx_spec.1).mem_iff.mp hd_r
              have hd_suf : Membership.mem suf d := hEx_spec.2.1.mem_iff.mpr (List.mem_cons_self ..)
              exact head_lt_suf_verts hpwW (List.mem_flatMap.mpr (Exists.intro d (And.intro hd_suf hdw)))
          | inr hr =>
            exact c.head_lt w (by rw [htail_eq]; exact List.mem_append.mpr (Or.inr hr)) }
    have hlen_c' : c'.len = c.len + d.len := by
      have hrot_len : drot.length = d.len := by
        rw [(rotateClowTo_perm d v hEx_spec.1).length_eq]; rfl
      have hcl : c.len = tpre.length + (trest.length + 1) + 1 := by
        unfold Clow.len; rw [htail_eq, List.length_append, List.length_cons]
      have hc'l : c'.len = tpre.length + drot.length + (trest.length + 1) + 1 := by
        change (tpre ++ drot ++ (v :: trest)).length + 1 = _
        simp only [List.length_append, List.length_cons]
      omega
    have hpw_cs' : ((pre ++ (c' :: suf')).map Clow.head).Pairwise (fun a b => a < b) := by
      rw [List.map_append, List.map_cons, List.pairwise_append] at hpwW
      rw [List.map_append, List.map_cons, List.pairwise_append]
      have hpw_suf : (suf.map Clow.head).Pairwise (fun a b => a < b) :=
        (List.pairwise_cons.mp hpwW.2.1).2
      have hsub_mem : forall b : Fin m, Membership.mem (suf'.map Clow.head) b ->
          Membership.mem (suf.map Clow.head) b := fun b hb =>
        (hEx_spec.2.1.map Clow.head).mem_iff.mpr (List.mem_cons_of_mem d.head hb)
      refine And.intro hpwW.1 (And.intro ?_ ?_)
      . rw [List.pairwise_cons]
        exact And.intro (fun b hb => (List.pairwise_cons.mp hpwW.2.1).1 b (hsub_mem b hb))
          (hEx_spec.2.2 hpw_suf).1
      . intro a ha b hb
        cases List.mem_cons.mp hb with
        | inl hbc => rw [hbc]; exact hpwW.2.2 a ha c.head (List.mem_cons_self ..)
        | inr hbs => exact hpwW.2.2 a ha b (List.mem_cons_of_mem c.head (hsub_mem b hbs))
    have htot' : ((pre ++ (c' :: suf')).map Clow.len).sum = m := by
      have hsum_suf : (suf.map Clow.len).sum = d.len + (suf'.map Clow.len).sum := by
        rw [(hEx_spec.2.1.map Clow.len).sum_eq]; rfl
      have htot := W.total_len
      rw [hsp.1] at htot
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hsum_suf] at htot
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hlen_c']
      omega
    { clows := pre ++ (c' :: suf')
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      first_head := first_head_replace_eq pre suf suf' c c' rfl (by
        have h0 := W.first_head; simpa [hsp.1] using h0)
      heads_sorted := hpw_cs'
      total_len := htot'
      prefix_bound := fun i hi => by
        by_cases hile : i <= pre.length
        . exact prefix_bound_of_eq_prefix W pre suf suf' c c' hsp.1 rfl i hi hile
        . have hdrop_sub : ((pre ++ (c' :: suf')).drop i).Sublist suf' := by
            have h1 : (pre ++ (c' :: suf')).drop i = suf'.drop (i - (pre.length + 1)) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (show pre.length <= i by omega),
                List.nil_append]
              have hpos : Exists fun t => i - pre.length = t + 1 := Exists.intro (i - pre.length - 1) (by omega)
              cases hpos with | intro t ht =>
              rw [ht, List.drop_succ_cons]
              congr 1; omega
            rw [h1]; exact List.drop_sublist _ _
          have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := by
            have hp : (suf.flatMap Clow.verts).Perm (d.verts ++ suf'.flatMap Clow.verts) :=
              perm_flatMap hEx_spec.2.1 Clow.verts
            exact List.Nodup.of_append_right (hp.nodup_iff.mp hsp.2.1)
          have hdrop_nd : (((pre ++ (c' :: suf')).drop i).flatMap Clow.verts).Nodup :=
            hsuf'_nd.sublist (hdrop_sub.flatMap Clow.verts)
          exact prefix_bound_of_nodup_drop (pre ++ (c' :: suf')) htot' hpw_cs' i hi hdrop_nd }

/-- Split step of the Mahajan-Vinay involution: excise the first repeated simple cycle `v :: mid`
from `c` and insert its canonical rotation into `suf` in sorted head order. -/
private def clowSplitStep {m : Nat} (W : ClowSeq m) (pre suf : List (Clow m)) (c : Clow m)
    (hbad : splitRightmostBad W.clows = some (pre, c, suf))
    (pre1 mid rest : List (Fin m)) (v : Fin m)
    (hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail = some (Sum.inr (pre1, v, mid, rest))) :
    ClowSeq m :=
  have hsp := splitRightmostBad_some_spec W.clows pre suf c hbad
  have hpwW : ((pre ++ (c :: suf)).map Clow.head).Pairwise (fun a b => a < b) := by
    rw [<- hsp.1]; exact W.heads_sorted
  have hcf_s := (findFirstConflict_some_spec (suf.flatMap Clow.verts) [] c.tail
    List.nodup_nil (fun _ h => by cases h)).2 pre1 mid rest v hcf
  have htail_eq : c.tail = pre1 ++ (v :: mid) ++ (v :: rest) := by simpa using hcf_s.1
  have hnd_mid : (v :: mid).Nodup := List.Nodup.of_append_right hcf_s.2.1
  let d := clowOfCycle v mid hnd_mid
  let suf' := insertSortedClow d suf
  let c' : Clow m :=
    { head := c.head
      tail := pre1 ++ (v :: rest)
      head_lt := fun w hw => by
        apply c.head_lt w
        rw [htail_eq]
        cases List.mem_append.mp hw with
        | inl h => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
        | inr h => exact List.mem_append.mpr (Or.inr h) }
  have hd_disj : forall x : Fin m, Membership.mem d.verts x ->
      Not (Membership.mem (suf.flatMap Clow.verts) x) := by
    intro x hx
    have hxm : Membership.mem (v :: mid) x := (clowOfCycle_verts_perm v mid hnd_mid).mem_iff.mp hx
    exact hcf_s.2.2 x (List.mem_append.mpr (Or.inr hxm))
  have hcd_lt : c.head < d.head := by
    have hmem : Membership.mem (v :: mid) d.head :=
      (clowOfCycle_verts_perm v mid hnd_mid).mem_iff.mp (List.mem_cons_self ..)
    exact c.head_lt d.head (by rw [htail_eq]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem))))
  have hpw_cs' : ((pre ++ (c' :: suf')).map Clow.head).Pairwise (fun a b => a < b) := by
    rw [List.map_append, List.map_cons, List.pairwise_append] at hpwW
    rw [List.map_append, List.map_cons, List.pairwise_append]
    have hpw_suf : (suf.map Clow.head).Pairwise (fun a b => a < b) :=
      (List.pairwise_cons.mp hpwW.2.1).2
    have hd_ne_suf : forall x : Clow m, Membership.mem suf x -> Ne d.head x.head := by
      intro x hx heq
      exact hd_disj d.head (List.mem_cons_self ..)
        (List.mem_flatMap.mpr (Exists.intro x (And.intro hx (by rw [heq]; exact List.mem_cons_self ..))))
    have hpw_suf' : (suf'.map Clow.head).Pairwise (fun a b => a < b) :=
      insertSortedClow_pairwise d suf hpw_suf hd_ne_suf
    have hmem_suf' : forall b : Fin m, Membership.mem (suf'.map Clow.head) b ->
        b = d.head \/ Membership.mem (suf.map Clow.head) b := fun b hb =>
      List.mem_cons.mp (((insertSortedClow_perm d suf).map Clow.head).mem_iff.mp hb)
    refine And.intro hpwW.1 (And.intro ?_ ?_)
    . rw [List.pairwise_cons]
      refine And.intro (fun b hb => ?_) hpw_suf'
      cases hmem_suf' b hb with
      | inl hbd => rw [hbd]; exact hcd_lt
      | inr hbs => exact (List.pairwise_cons.mp hpwW.2.1).1 b hbs
    . intro a ha b hb
      cases List.mem_cons.mp hb with
      | inl hbc => rw [hbc]; exact hpwW.2.2 a ha c.head (List.mem_cons_self ..)
      | inr hbs =>
        cases hmem_suf' b hbs with
        | inl hbd => rw [hbd]; exact lt_trans (hpwW.2.2 a ha c.head (List.mem_cons_self ..)) hcd_lt
        | inr hbr => exact hpwW.2.2 a ha b (List.mem_cons_of_mem c.head hbr)
  have htot' : ((pre ++ (c' :: suf')).map Clow.len).sum = m := by
    have hd_len : d.len = mid.length + 1 := by
      have := (clowOfCycle_verts_perm v mid hnd_mid).length_eq
      simpa [Clow.verts, Clow.len] using this
    have hc_len : c.len = c'.len + d.len := by
      have hcl : c.len = pre1.length + (mid.length + 1) + (rest.length + 1) + 1 := by
        unfold Clow.len; rw [htail_eq]; simp only [List.length_append, List.length_cons]
      have hc'l : c'.len = pre1.length + (rest.length + 1) + 1 := by
        change (pre1 ++ (v :: rest)).length + 1 = _
        simp only [List.length_append, List.length_cons]
      omega
    have hsuf'_sum : (suf'.map Clow.len).sum = d.len + (suf.map Clow.len).sum := by
      rw [((insertSortedClow_perm d suf).map Clow.len).sum_eq]; rfl
    have htot := W.total_len
    rw [hsp.1] at htot
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at htot
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hsuf'_sum]
    omega
  { clows := pre ++ (c' :: suf')
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    first_head := first_head_replace_eq pre suf suf' c c' rfl (by
      have h0 := W.first_head; simpa [hsp.1] using h0)
    heads_sorted := hpw_cs'
    total_len := htot'
    prefix_bound := fun i hi => by
      by_cases hile : i <= pre.length
      . exact prefix_bound_of_eq_prefix W pre suf suf' c c' hsp.1 rfl i hi hile
      . have hdrop_sub : ((pre ++ (c' :: suf')).drop i).Sublist suf' := by
          have h1 : (pre ++ (c' :: suf')).drop i = suf'.drop (i - (pre.length + 1)) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (show pre.length <= i by omega),
              List.nil_append]
            have hpos : Exists fun t => i - pre.length = t + 1 := Exists.intro (i - pre.length - 1) (by omega)
            cases hpos with | intro t ht =>
            rw [ht, List.drop_succ_cons]
            congr 1; omega
          rw [h1]; exact List.drop_sublist _ _
        have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := by
          have hp : (suf'.flatMap Clow.verts).Perm (d.verts ++ suf.flatMap Clow.verts) :=
            perm_flatMap (insertSortedClow_perm d suf) Clow.verts
          rw [hp.nodup_iff, List.nodup_append]
          refine And.intro ((clowOfCycle_verts_perm v mid hnd_mid).nodup_iff.mpr hnd_mid)
            (And.intro hsp.2.1 (fun a ha b hb heq => hd_disj a ha (by rw [heq]; exact hb)))
        have hdrop_nd : (((pre ++ (c' :: suf')).drop i).flatMap Clow.verts).Nodup :=
          hsuf'_nd.sublist (hdrop_sub.flatMap Clow.verts)
        exact prefix_bound_of_nodup_drop (pre ++ (c' :: suf')) htot' hpw_cs' i hi hdrop_nd }

/-- The right-to-left Mahajan-Vinay sign-reversing involution on valid clow sequences `ClowSeq m`. -/
def clowInvolution {m : Nat} (W : ClowSeq m) : ClowSeq m :=
  match hbad : splitRightmostBad W.clows with
  | none => W
  | some (pre, c, suf) =>
    match hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail with
    | none => W
    | some (Sum.inl (tpre, v, trest)) => clowMergeStep W pre suf c hbad tpre trest v hcf
    | some (Sum.inr (pre1, v, mid, rest)) => clowSplitStep W pre suf c hbad pre1 mid rest v hcf

private theorem clowInvolution_merge {m : Nat} (W : ClowSeq m) (pre suf : List (Clow m))
    (c : Clow m) (hbad : splitRightmostBad W.clows = some (pre, c, suf))
    (tpre trest : List (Fin m)) (v : Fin m)
    (hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail = some (Sum.inl (tpre, v, trest))) :
    clowInvolution W = clowMergeStep W pre suf c hbad tpre trest v hcf := by
  unfold clowInvolution
  split
  . rename_i h; rw [hbad] at h; cases h
  . rename_i pre0 c0 suf0 h0
    rw [hbad] at h0
    have heq := Option.some.inj h0
    have h1 : pre = pre0 := congrArg Prod.fst heq
    have h2 : c = c0 := congrArg (fun x => x.2.1) heq
    have h3 : suf = suf0 := congrArg (fun x => x.2.2) heq
    subst h1; subst h2; subst h3
    split
    . rename_i hc; rw [hcf] at hc; cases hc
    . rename_i tp0 v0 tr0 hc
      rw [hcf] at hc
      have hceq := Sum.inl.inj (Option.some.inj hc)
      have h4 : tpre = tp0 := congrArg Prod.fst hceq
      have h5 : v = v0 := congrArg (fun x => x.2.1) hceq
      have h6 : trest = tr0 := congrArg (fun x => x.2.2) hceq
      subst h4; subst h5; subst h6; rfl
    . rename_i p0 v0 m0 r0 hc; rw [hcf] at hc; cases hc

private theorem clowInvolution_split {m : Nat} (W : ClowSeq m) (pre suf : List (Clow m))
    (c : Clow m) (hbad : splitRightmostBad W.clows = some (pre, c, suf))
    (pre1 mid rest : List (Fin m)) (v : Fin m)
    (hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail = some (Sum.inr (pre1, v, mid, rest))) :
    clowInvolution W = clowSplitStep W pre suf c hbad pre1 mid rest v hcf := by
  unfold clowInvolution
  split
  . rename_i h; rw [hbad] at h; cases h
  . rename_i pre0 c0 suf0 h0
    rw [hbad] at h0
    have heq := Option.some.inj h0
    have h1 : pre = pre0 := congrArg Prod.fst heq
    have h2 : c = c0 := congrArg (fun x => x.2.1) heq
    have h3 : suf = suf0 := congrArg (fun x => x.2.2) heq
    subst h1; subst h2; subst h3
    split
    . rename_i hc; rw [hcf] at hc; cases hc
    . rename_i tp0 v0 tr0 hc; rw [hcf] at hc; cases hc
    . rename_i p0 v0 m0 r0 hc
      rw [hcf] at hc
      have hceq := Sum.inr.inj (Option.some.inj hc)
      have h4 : pre1 = p0 := congrArg Prod.fst hceq
      have h5 : v = v0 := congrArg (fun x => x.2.1) hceq
      have h6 : mid = m0 := congrArg (fun x => x.2.2.1) hceq
      have h7 : rest = r0 := congrArg (fun x => x.2.2.2) hceq
      subst h4; subst h5; subst h6; subst h7; rfl

/-- On every non-cycle-cover `W`, `clowInvolution W` is strictly involutive, distinct from `W`,
and negates `W.weight R`. -/
theorem clowInvolution_props {R : Type*} [CommRing R] {m : Nat} (W : ClowSeq m)
    (hnot : Not (W.clows.flatMap Clow.verts).Nodup) :
    clowInvolution (clowInvolution W) = W /\
    Ne (clowInvolution W) W /\
    (clowInvolution W).weight R = -W.weight R := by
  cases hbad : splitRightmostBad W.clows with
  | none => exact False.elim (hnot ((splitRightmostBad_none_iff W.clows).mp hbad))
  | some pcs =>
    cases pcs with | mk pre cs =>
    cases cs with | mk c suf =>
    have hsp := splitRightmostBad_some_spec W.clows pre suf c hbad
    have hpwW : ((pre ++ (c :: suf)).map Clow.head).Pairwise (fun a b => a < b) := by
      rw [<- hsp.1]; exact W.heads_sorted
    have hcf_ne := findFirstConflict_ne_none_of_bad hpwW hsp.2.1 hsp.2.2
    cases hcf : findFirstConflict (suf.flatMap Clow.verts) [] c.tail with
    | none => exact False.elim (hcf_ne hcf)
    | some res =>
      cases res with
      | inl mrg =>
        cases mrg with | mk tpre vt =>
        cases vt with | mk v trest =>
        have hW' : clowInvolution W = clowMergeStep W pre suf c hbad tpre trest v hcf :=
          clowInvolution_merge W pre suf c hbad tpre trest v hcf
        have hcf_s := (findFirstConflict_some_spec (suf.flatMap Clow.verts) [] c.tail
          List.nodup_nil (fun _ h => by cases h)).1 tpre trest v hcf
        have htail_eq : c.tail = tpre ++ (v :: trest) := by simpa using hcf_s.1
        have hex := extractClowWithVert_spec suf hcf_s.2.2.2
        cases hex with | intro d hd =>
        cases hd with | intro suf' hEx =>
        cases rotateClowTo_head d v with | intro drest hdrot =>
        let c' : Clow m :=
          { head := c.head
            tail := tpre ++ (v :: drest) ++ (v :: trest)
            head_lt := fun w hw => by
              cases List.mem_append.mp hw with
              | inl h1 =>
                cases List.mem_append.mp h1 with
                | inl hp => exact c.head_lt w (by rw [htail_eq]; exact List.mem_append.mpr (Or.inl hp))
                | inr hdr =>
                  have hdw : Membership.mem d.verts w :=
                    (rotateClowTo_perm d v hEx.2.1).mem_iff.mp (by rw [hdrot]; exact hdr)
                  have hds : Membership.mem suf d := hEx.2.2.1.mem_iff.mpr (List.mem_cons_self ..)
                  exact head_lt_suf_verts hpwW (List.mem_flatMap.mpr (Exists.intro d (And.intro hds hdw)))
              | inr hr => exact c.head_lt w (by rw [htail_eq]; exact List.mem_append.mpr (Or.inr hr)) }
        have hcl_W'' : (clowMergeStep W pre suf c hbad tpre trest v hcf).clows = pre ++ (c' :: suf') := by
          unfold clowMergeStep
          split
          . exfalso; rename_i hnone; rw [hEx.1] at hnone; cases hnone
          . rename_i d0 s0 hsome
            rw [hEx.1] at hsome; have heq := Option.some.inj hsome
            have h1 : d = d0 := congrArg Prod.fst heq; have h2 : suf' = s0 := congrArg Prod.snd heq
            subst h1; subst h2; dsimp only; congr 2; exact Clow.ext rfl (by simp [c', hdrot])
        have hperm_verts : (suf.flatMap Clow.verts).Perm (d.verts ++ suf'.flatMap Clow.verts) :=
          perm_flatMap hEx.2.2.1 Clow.verts
        have hnd_dsuf' : (d.verts ++ suf'.flatMap Clow.verts).Nodup := hperm_verts.nodup_iff.mp hsp.2.1
        have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := List.Nodup.of_append_right hnd_dsuf'
        have hdrot_nd : (v :: drest).Nodup := by
          rw [<- hdrot]; exact (rotateClowTo_perm d v hEx.2.1).nodup_iff.mpr (List.Nodup.of_append_left hnd_dsuf')
        have hc'_bad : Not ((c'.verts ++ suf'.flatMap Clow.verts).Nodup) := fun hnd_all =>
          (List.nodup_append.mp (List.nodup_cons.mp (List.Nodup.of_append_left hnd_all)).2).2.2
            v (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) v (List.mem_cons_self ..) rfl
        have hbad' : splitRightmostBad (clowMergeStep W pre suf c hbad tpre trest v hcf).clows =
            some (pre, c', suf') := by
          rw [hcl_W'']; exact splitRightmostBad_unique pre suf' c' hsuf'_nd hc'_bad
        have hnd_pre_d : (tpre ++ (v :: drest)).Nodup := by
          rw [List.nodup_append]
          refine And.intro hcf_s.2.1 (And.intro hdrot_nd fun a ha b hb heq => hcf_s.2.2.1 a ha
            (hperm_verts.mem_iff.mpr (List.mem_append.mpr (Or.inl (by
              rw [heq]; exact (rotateClowTo_perm d v hEx.2.1).mem_iff.mp (by rw [hdrot]; exact hb))))))
        have hdisj_pre_d : forall x : Fin m, Membership.mem (tpre ++ (v :: drest)) x ->
            Not (Membership.mem (suf'.flatMap Clow.verts) x) := fun x hx hxs => by
          cases List.mem_append.mp hx with
          | inl hp => exact hcf_s.2.2.1 x hp (hperm_verts.mem_iff.mpr (List.mem_append.mpr (Or.inr hxs)))
          | inr hdr =>
            exact (List.nodup_append.mp hnd_dsuf').2.2 x
              ((rotateClowTo_perm d v hEx.2.1).mem_iff.mp (by rw [hdrot]; exact hdr)) x hxs rfl
        have hcf' : findFirstConflict (suf'.flatMap Clow.verts) [] c'.tail =
            some (Sum.inr (tpre, v, drest, trest)) := by
          simpa [c'] using findFirstConflict_split_unique (suf'.flatMap Clow.verts)
            [] tpre drest trest v (by simpa using hnd_pre_d) hdisj_pre_d
        have hlen_lt : (clowMergeStep W pre suf c hbad tpre trest v hcf).clows.length + 1 =
            W.clows.length := by
          rw [hcl_W'', hsp.1]; have hls := hEx.2.2.1.length_eq
          simp only [List.length_cons] at hls; simp only [List.length_append, List.length_cons]; omega
        refine And.intro ?_ (And.intro ?_ ?_)
        . rw [hW', clowInvolution_split _ pre suf' c' hbad' tpre drest trest v hcf']
          apply ClowSeq.ext
          have hcl_back : (clowSplitStep (clowMergeStep W pre suf c hbad tpre trest v hcf)
              pre suf' c' hbad' tpre drest trest v hcf').clows =
              pre ++ ({ head := c'.head, tail := tpre ++ (v :: trest), head_lt := _ } ::
                insertSortedClow (clowOfCycle v drest hdrot_nd) suf') := rfl
          have hpw_s : (suf.map Clow.head).Pairwise (fun a b => a < b) := by
            rw [List.map_append, List.pairwise_append] at hpwW; exact (List.pairwise_cons.mp hpwW.2.1).2
          rw [hcl_back, hsp.1, clowOfCycle_rotateClowTo d v hEx.2.1 v drest hdrot hdrot_nd,
            (hEx.2.2.2 hpw_s).2]
          congr 2; exact Clow.ext rfl htail_eq.symm
        . intro heq; have h1 := congrArg (fun x : ClowSeq m => x.clows.length) heq; rw [hW'] at h1; omega
        . rw [hW']; unfold ClowSeq.weight ClowSeq.edges; rw [hcl_W'', hsp.1]
          have hsign : (-1 : R) ^ (m + (pre ++ (c' :: suf')).length) =
              -((-1 : R) ^ (m + (pre ++ (c :: suf)).length)) := by
            have h1 : (pre ++ (c' :: suf')).length + 1 = (pre ++ (c :: suf)).length := by
              rw [<- hcl_W'', <- hsp.1]; exact hlen_lt
            rw [show m + (pre ++ (c :: suf)).length = (m + (pre ++ (c' :: suf')).length) + 1 by omega, pow_succ]; ring
          have hedge_perm : ((pre ++ (c' :: suf')).flatMap Clow.edges).Perm
              ((pre ++ (c :: suf)).flatMap Clow.edges) := by
            simp only [List.flatMap_append, List.flatMap_cons]; apply List.Perm.append_left
            have hc'_e : c'.edges.Perm (c.edges ++ d.edges) := by
              have h1 : c'.edges = zipAdj c.head tpre v ++ (zipAdj v drest v ++ zipAdj v trest c.head) := by
                unfold Clow.edges; dsimp only [c']
                rw [zipAdj_append c.head v c.head (tpre ++ (v :: drest)) trest,
                  zipAdj_append c.head v v tpre drest, List.append_assoc]
              have h2 : c.edges = zipAdj c.head tpre v ++ zipAdj v trest c.head := by
                unfold Clow.edges; rw [htail_eq, zipAdj_append c.head v c.head tpre trest]
              rw [h1, h2]
              have hp1 : (zipAdj c.head tpre v ++ (zipAdj v drest v ++ zipAdj v trest c.head)).Perm
                  ((zipAdj c.head tpre v ++ zipAdj v trest c.head) ++ zipAdj v drest v) := by
                simpa [List.append_assoc] using List.Perm.append_left (zipAdj c.head tpre v)
                  (List.perm_append_comm : (zipAdj v drest v ++ zipAdj v trest c.head).Perm _)
              exact hp1.trans (List.Perm.append_left _ (rotateClowTo_edges_perm d v drest hEx.2.1 hdrot))
            have hp2 : (c'.edges ++ suf'.flatMap Clow.edges).Perm
                (c.edges ++ (d.edges ++ suf'.flatMap Clow.edges)) := by
              simpa [List.append_assoc] using List.Perm.append_right (suf'.flatMap Clow.edges) hc'_e
            exact hp2.trans (List.Perm.append_left _ (perm_flatMap hEx.2.2.1 Clow.edges).symm)
          rw [hsign, map_neg, prod_map_X_of_perm hedge_perm]; ring
      | inr spl =>
        cases spl with | mk pre1 vmr => cases vmr with | mk v mr => cases mr with | mk mid rest =>
        have hW' : clowInvolution W = clowSplitStep W pre suf c hbad pre1 mid rest v hcf :=
          clowInvolution_split W pre suf c hbad pre1 mid rest v hcf
        have hcf_s := (findFirstConflict_some_spec (suf.flatMap Clow.verts) [] c.tail
          List.nodup_nil (fun _ h => by cases h)).2 pre1 mid rest v hcf
        have htail_eq : c.tail = pre1 ++ (v :: mid) ++ (v :: rest) := by simpa using hcf_s.1
        have hnd_mid : (v :: mid).Nodup := List.Nodup.of_append_right hcf_s.2.1
        let d := clowOfCycle v mid hnd_mid; let suf' := insertSortedClow d suf
        let c' : Clow m :=
          { head := c.head, tail := pre1 ++ (v :: rest)
            head_lt := fun w hw => c.head_lt w (by
              rw [htail_eq]; cases List.mem_append.mp hw with
              | inl h => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
              | inr h => exact List.mem_append.mpr (Or.inr h)) }
        have hcl_W' : (clowSplitStep W pre suf c hbad pre1 mid rest v hcf).clows = pre ++ (c' :: suf') := rfl
        have hperm_suf' : (suf'.flatMap Clow.verts).Perm (d.verts ++ suf.flatMap Clow.verts) :=
          perm_flatMap (insertSortedClow_perm d suf) Clow.verts
        have hd_disj : forall x : Fin m, Membership.mem d.verts x ->
            Not (Membership.mem (suf.flatMap Clow.verts) x) := fun x hx =>
          hcf_s.2.2 x (List.mem_append.mpr (Or.inr ((clowOfCycle_verts_perm v mid hnd_mid).mem_iff.mp hx)))
        have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := by
          rw [hperm_suf'.nodup_iff, List.nodup_append]
          exact And.intro ((clowOfCycle_verts_perm v mid hnd_mid).nodup_iff.mpr hnd_mid)
            (And.intro hsp.2.1 (fun a ha b hb heq => hd_disj a ha (by rw [heq]; exact hb)))
        have hv_d : Membership.mem d.verts v :=
          (clowOfCycle_verts_perm v mid hnd_mid).mem_iff.mpr (List.mem_cons_self ..)
        have hv_suf' : Membership.mem (suf'.flatMap Clow.verts) v :=
          hperm_suf'.mem_iff.mpr (List.mem_append.mpr (Or.inl hv_d))
        have hc'_bad : Not ((c'.verts ++ suf'.flatMap Clow.verts).Nodup) := fun hnd_all =>
          (List.nodup_append.mp hnd_all).2.2 v
            (List.mem_cons_of_mem c.head (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))) v hv_suf' rfl
        have hbad' : splitRightmostBad (clowSplitStep W pre suf c hbad pre1 mid rest v hcf).clows =
            some (pre, c', suf') := by rw [hcl_W']; exact splitRightmostBad_unique pre suf' c' hsuf'_nd hc'_bad
        have hdisj_pre1 : forall x : Fin m, Membership.mem pre1 x ->
            Not (Membership.mem (suf'.flatMap Clow.verts) x) := fun x hx hxs => by
          cases List.mem_append.mp (hperm_suf'.mem_iff.mp hxs) with
          | inl hxd =>
            exact (List.nodup_append.mp hcf_s.2.1).2.2 x hx x
              ((clowOfCycle_verts_perm v mid hnd_mid).mem_iff.mp hxd) rfl
          | inr hxsuf => exact hcf_s.2.2 x (List.mem_append.mpr (Or.inl hx)) hxsuf
        have hcf' : findFirstConflict (suf'.flatMap Clow.verts) [] c'.tail =
            some (Sum.inl (pre1, v, rest)) := by
          simpa [c'] using findFirstConflict_merge_unique (suf'.flatMap Clow.verts)
            [] pre1 rest v (List.Nodup.of_append_left hcf_s.2.1) hdisj_pre1 hv_suf'
        have hlen_gt : (clowSplitStep W pre suf c hbad pre1 mid rest v hcf).clows.length = W.clows.length + 1 := by
          rw [hcl_W', hsp.1]
          have hls : suf'.length = suf.length + 1 := by simpa [suf'] using (insertSortedClow_perm d suf).length_eq
          simp only [List.length_append, List.length_cons]; omega
        refine And.intro ?_ (And.intro ?_ ?_)
        . rw [hW', clowInvolution_merge _ pre suf' c' hbad' pre1 rest v hcf']
          apply ClowSeq.ext
          have hex_back : extractClowWithVert v suf' = some (d, suf) :=
            extractClowWithVert_insertSortedClow d suf v hv_d (hd_disj v hv_d)
          unfold clowMergeStep
          split
          . exfalso; rename_i hnone; rw [hex_back] at hnone; cases hnone
          . rename_i d0 s0 hsome
            rw [hex_back] at hsome; have heq := Option.some.inj hsome
            have h1 : d = d0 := congrArg Prod.fst heq; have h2 : suf = s0 := congrArg Prod.snd heq
            subst h1; subst h2; dsimp only; rw [hsp.1]; congr 2
            exact Clow.ext rfl (by dsimp only; rw [rotateClowTo_clowOfCycle v mid hnd_mid]; exact htail_eq.symm)
        . intro heq; have h1 := congrArg (fun x : ClowSeq m => x.clows.length) heq; rw [hW'] at h1; omega
        . rw [hW']; unfold ClowSeq.weight ClowSeq.edges; rw [hcl_W', hsp.1]
          have hsign : (-1 : R) ^ (m + (pre ++ (c' :: suf')).length) =
              -((-1 : R) ^ (m + (pre ++ (c :: suf)).length)) := by
            have h1 : (pre ++ (c' :: suf')).length = (pre ++ (c :: suf)).length + 1 := by
              rw [<- hcl_W', <- hsp.1]; exact hlen_gt
            rw [h1, show m + ((pre ++ (c :: suf)).length + 1) = (m + (pre ++ (c :: suf)).length) + 1 by omega,
              pow_succ]; ring
          have hedge_perm : ((pre ++ (c' :: suf')).flatMap Clow.edges).Perm
              ((pre ++ (c :: suf)).flatMap Clow.edges) := by
            simp only [List.flatMap_append, List.flatMap_cons]; apply List.Perm.append_left
            have hc_e : (c'.edges ++ d.edges).Perm c.edges := by
              have h1 : c'.edges = zipAdj c.head pre1 v ++ zipAdj v rest c.head := by
                unfold Clow.edges; dsimp only [c']; exact zipAdj_append c.head v c.head pre1 rest
              have h2 : c.edges = zipAdj c.head pre1 v ++ (zipAdj v mid v ++ zipAdj v rest c.head) := by
                unfold Clow.edges
                rw [htail_eq, zipAdj_append c.head v c.head (pre1 ++ (v :: mid)) rest,
                  zipAdj_append c.head v v pre1 mid, List.append_assoc]
              rw [h1, h2]
              have hp1 := List.Perm.append_left (zipAdj c.head pre1 v ++ zipAdj v rest c.head)
                (clowOfCycle_edges_perm v mid hnd_mid)
              have hp2 : ((zipAdj c.head pre1 v ++ zipAdj v rest c.head) ++ zipAdj v mid v).Perm
                  (zipAdj c.head pre1 v ++ (zipAdj v mid v ++ zipAdj v rest c.head)) := by
                simpa [List.append_assoc] using List.Perm.append_left (zipAdj c.head pre1 v)
                  (List.perm_append_comm : (zipAdj v rest c.head ++ zipAdj v mid v).Perm _)
              exact hp1.trans hp2
            have hp_step := List.Perm.append_left c'.edges (perm_flatMap (insertSortedClow_perm d suf) Clow.edges)
            exact hp_step.trans
              (by simpa [List.append_assoc] using List.Perm.append_right (suf.flatMap Clow.edges) hc_e)
          rw [hsign, map_neg, prod_map_X_of_perm hedge_perm]; ring

private theorem zipAdj_map_fst {alpha : Type*} (cur f : alpha) (tail : List alpha) :
    (zipAdj cur tail f).map Prod.fst = cur :: tail := by
  induction tail generalizing cur with
  | nil => rfl
  | cons y rest ih => simp only [zipAdj, List.map_cons, ih y]

private theorem mem_zipAdj_fst_mem {alpha : Type*} {cur f u v : alpha} {tail : List alpha}
    (h : Membership.mem (zipAdj cur tail f) (u, v)) : Membership.mem (cur :: tail) u := by
  rw [<- zipAdj_map_fst cur f tail]; exact List.mem_map.mpr (Exists.intro (u, v) (And.intro h rfl))

private theorem mem_zipAdj_snd_mem {alpha : Type*} {cur f u v : alpha} {tail : List alpha}
    (h : Membership.mem (zipAdj cur tail f) (u, v)) : Membership.mem (f :: tail) v := by
  induction tail generalizing cur with
  | nil =>
    cases Prod.mk.inj (List.mem_singleton.mp h) with | intro _ hv => rw [hv]; exact List.mem_cons_self ..
  | cons y rest ih =>
    cases List.mem_cons.mp h with
    | inl heq =>
      cases Prod.mk.inj heq with | intro _ hv =>
      rw [hv]; exact List.mem_cons_of_mem f (List.mem_cons_self ..)
    | inr h2 =>
      cases List.mem_cons.mp (ih h2) with
      | inl hf => rw [hf]; exact List.mem_cons_self ..
      | inr hr => exact List.mem_cons_of_mem f (List.mem_cons_of_mem y hr)

private theorem list_pairs_eq_map_fst {alpha beta : Type*} (l : List (Prod alpha beta))
    (f : alpha -> beta) (hf : forall u v, Membership.mem l (u, v) -> v = f u) :
    l = (l.map Prod.fst).map (fun u => (u, f u)) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons]
    congr 1
    . exact Prod.ext rfl (hf p.1 p.2 (List.mem_cons_self ..))
    . exact ih (fun u v h => hf u v (List.mem_cons_of_mem p h))

/-- Structurally recursive cyclic permutation sending `a -> tail[0] -> ... -> a`. -/
private def cyclePermAux {m : Nat} (a : Fin m) : List (Fin m) -> Equiv.Perm (Fin m)
  | [] => 1
  | b :: rest => cyclePermAux a rest * Equiv.swap a b

private theorem cyclePermAux_apply_of_not_mem {m : Nat} (a : Fin m) :
    forall (tail : List (Fin m)) (x : Fin m),
      Not (Membership.mem (a :: tail) x) -> cyclePermAux a tail x = x
  | [], _, _ => rfl
  | b :: rest, x, hnot => by
    have hxa : Ne x a := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hxb : Ne x b := fun h => hnot (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
    have hxr : Not (Membership.mem (a :: rest) x) := fun h =>
      hnot (match List.mem_cons.mp h with
        | Or.inl ha => by rw [ha]; exact List.mem_cons_self ..
        | Or.inr hr => List.mem_cons_of_mem a (List.mem_cons_of_mem b hr))
    change cyclePermAux a rest (Equiv.swap a b x) = x
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    exact cyclePermAux_apply_of_not_mem a rest x hxr

private theorem cyclePermAux_apply_of_mem_zipAdj {m : Nat} (a : Fin m) :
    forall (rest : List (Fin m)) (u v : Fin m),
      (a :: rest).Nodup -> Membership.mem (zipAdj a rest a) (u, v) -> cyclePermAux a rest u = v
  | [], u, v, _, hmem => by
    cases Prod.mk.inj (List.mem_singleton.mp hmem) with | intro hu hv => rw [hu, hv]; rfl
  | [b], u, v, _, hmem => by
    cases List.mem_cons.mp hmem with
    | inl heq => cases Prod.mk.inj heq with | intro hu hv => rw [hu, hv]; simp [cyclePermAux]
    | inr h2 => cases Prod.mk.inj (List.mem_singleton.mp h2) with | intro hu hv => rw [hu, hv]; simp [cyclePermAux]
  | b :: c :: r, u, v, hnd, hmem => by
    have hnd_a := List.nodup_cons.mp hnd; have hnd_b := List.nodup_cons.mp hnd_a.2
    have hnd_acr : (a :: c :: r).Nodup :=
      List.nodup_cons.mpr (And.intro (fun h => hnd_a.1 (List.mem_cons_of_mem b h)) hnd_b.2)
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases Prod.mk.inj heq with | intro hu hv =>
      rw [hu, hv]; change cyclePermAux a (c :: r) (Equiv.swap a b a) = b
      rw [Equiv.swap_apply_left]
      exact cyclePermAux_apply_of_not_mem a (c :: r) b (fun h =>
        match List.mem_cons.mp h with
        | Or.inl h1 => hnd_a.1 (by rw [<- h1]; exact List.mem_cons_self ..)
        | Or.inr h2 => hnd_b.1 h2)
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl heq =>
        cases Prod.mk.inj heq with | intro hu hv =>
        rw [hu, hv]; change cyclePermAux a (c :: r) (Equiv.swap a b b) = c
        rw [Equiv.swap_apply_right]
        exact cyclePermAux_apply_of_mem_zipAdj a (c :: r) a c hnd_acr (List.mem_cons_self ..)
      | inr h3 =>
        have hu_in := mem_zipAdj_fst_mem h3
        have hua : Ne u a := fun h => hnd_a.1 (List.mem_cons_of_mem b (by rw [<- h]; exact hu_in))
        have hub : Ne u b := fun h => hnd_b.1 (by rw [<- h]; exact hu_in)
        change cyclePermAux a (c :: r) (Equiv.swap a b u) = v
        rw [Equiv.swap_apply_of_ne_of_ne hua hub]
        exact cyclePermAux_apply_of_mem_zipAdj a (c :: r) u v hnd_acr (List.mem_cons_of_mem (a, c) h3)

private theorem sign_cyclePermAux {m : Nat} (a : Fin m) :
    forall (tail : List (Fin m)), (a :: tail).Nodup ->
      Equiv.Perm.sign (cyclePermAux a tail) = (-1 : Units Int) ^ tail.length
  | [], _ => by simp [cyclePermAux]
  | b :: rest, hnd => by
    have hnd_a := List.nodup_cons.mp hnd; have hnd_b := List.nodup_cons.mp hnd_a.2
    have hab : Ne a b := fun h => hnd_a.1 (by rw [h]; exact List.mem_cons_self ..)
    have hnd_ar : (a :: rest).Nodup :=
      List.nodup_cons.mpr (And.intro (fun h => hnd_a.1 (List.mem_cons_of_mem b h)) hnd_b.2)
    change Equiv.Perm.sign (cyclePermAux a rest * Equiv.swap a b) = _
    rw [map_mul, Equiv.Perm.sign_swap hab, sign_cyclePermAux a rest hnd_ar, List.length_cons, pow_succ]

private def clowsToPerm {m : Nat} (cs : List (Clow m)) : Equiv.Perm (Fin m) :=
  (cs.map (fun c => cyclePermAux c.head c.tail)).prod

private theorem clowsToPerm_apply_of_not_mem {m : Nat} (cs : List (Clow m)) (x : Fin m)
    (hnot : Not (Membership.mem (cs.flatMap Clow.verts) x)) : clowsToPerm cs x = x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    change cyclePermAux c.head c.tail (clowsToPerm rest x) = x
    rw [ih (fun h => hnot (List.mem_append.mpr (Or.inr h))),
      cyclePermAux_apply_of_not_mem c.head c.tail x (fun h => hnot (List.mem_append.mpr (Or.inl h)))]

private theorem clowsToPerm_apply_of_mem_edges {m : Nat} (cs : List (Clow m))
    (hnd : (cs.flatMap Clow.verts).Nodup) {u v : Fin m}
    (hmem : Membership.mem (cs.flatMap Clow.edges) (u, v)) : clowsToPerm cs u = v := by
  induction cs with
  | nil => cases hmem
  | cons c rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.flatMap_cons, List.mem_append] at hmem
    change cyclePermAux c.head c.tail (clowsToPerm rest u) = v
    cases hmem with
    | inl hc =>
      rw [clowsToPerm_apply_of_not_mem rest u (fun h => hnd.2.2 u (mem_zipAdj_fst_mem hc) u h rfl)]
      exact cyclePermAux_apply_of_mem_zipAdj c.head c.tail u v hnd.1 hc
    | inr hr =>
      rw [ih hnd.2.1 hr]
      cases List.mem_flatMap.mp hr with | intro d hd =>
      exact cyclePermAux_apply_of_not_mem c.head c.tail v (fun h =>
        hnd.2.2 v h v (List.mem_flatMap.mpr (Exists.intro d (And.intro hd.1 (mem_zipAdj_snd_mem hd.2)))) rfl)

private theorem sign_clowsToPerm {m : Nat} (cs : List (Clow m))
    (hnd : (cs.flatMap Clow.verts).Nodup) :
    Equiv.Perm.sign (clowsToPerm cs) = (-1 : Units Int) ^ ((cs.map Clow.len).sum + cs.length) := by
  induction cs with
  | nil => simp [clowsToPerm]
  | cons c rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    change Equiv.Perm.sign (cyclePermAux c.head c.tail * clowsToPerm rest) = _
    rw [map_mul, sign_cyclePermAux c.head c.tail hnd.1, ih hnd.2.1, <- pow_add]
    have hstep : forall k : Nat, (-1 : Units Int) ^ (k + 2) = (-1 : Units Int) ^ k := fun k => by
      rw [pow_succ, pow_succ, mul_assoc]; simp
    simp only [List.map_cons, List.sum_cons, List.length_cons, Clow.len]
    rw [show c.tail.length + 1 + (rest.map Clow.len).sum + (rest.length + 1) =
        (c.tail.length + ((rest.map Clow.len).sum + rest.length)) + 2 by omega, hstep]

/-- Permutation induced by a valid clow sequence `W : ClowSeq m`. -/
def clowSeqToPerm {m : Nat} (W : ClowSeq m) : Equiv.Perm (Fin m) :=
  clowsToPerm W.clows

private theorem flatMap_verts_length {m : Nat} (l : List (Clow m)) :
    (l.flatMap Clow.verts).length = (l.map Clow.len).sum := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, Clow.verts, List.length_cons,
      List.map_cons, List.sum_cons, Clow.len, ih]

private theorem clowSeq_verts_toFinset_univ {m : Nat} (W : ClowSeq m)
    (hnd : (W.clows.flatMap Clow.verts).Nodup) :
    (W.clows.flatMap Clow.verts).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hnd, flatMap_verts_length, W.total_len, Fintype.card_fin]

private theorem clowSeq_weight_of_nodup {R : Type*} [CommRing R] {m : Nat} (W : ClowSeq m)
    (hnd : (W.clows.flatMap Clow.verts).Nodup) :
    W.weight R =
      MvPolynomial.C (((Equiv.Perm.sign (clowSeqToPerm W) : Int) : R)) *
        Finset.prod Finset.univ (fun u : Fin m => MvPolynomial.X (u, clowSeqToPerm W u)) := by
  have hsign_R : (((Equiv.Perm.sign (clowSeqToPerm W) : Int) : R)) = (-1 : R) ^ (m + W.clows.length) := by
    rw [clowSeqToPerm, sign_clowsToPerm W.clows hnd, W.total_len, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hfst : W.edges.map Prod.fst = W.clows.flatMap Clow.verts := by
    unfold ClowSeq.edges; rw [List.map_flatMap]
    induction W.clows with
    | nil => rfl
    | cons c rest ih => rw [List.flatMap_cons, List.flatMap_cons, Clow.edges, zipAdj_map_fst, ih]; rfl
  have hedges : W.edges = (W.clows.flatMap Clow.verts).map (fun u => (u, clowSeqToPerm W u)) := by
    rw [<- hfst]; exact list_pairs_eq_map_fst W.edges (clowSeqToPerm W)
      (fun u v h => (clowsToPerm_apply_of_mem_edges W.clows hnd h).symm)
  unfold ClowSeq.weight
  rw [<- hsign_R, hedges, List.map_map, <- clowSeq_verts_toFinset_univ W hnd]
  congr 1; exact (List.prod_toFinset _ hnd).symm

private theorem exists_perm_period {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m) :
    Exists fun k : Nat => 1 <= k /\ (sigma ^ k) x = x := by
  cases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) => (sigma ^ i.val) x) (by simp) with
  | intro i hi => cases hi with | intro j hj =>
    cases lt_or_gt_of_ne (fun h => hj.1 (Fin.ext h)) with
    | inl hlt =>
      refine Exists.intro (j.val - i.val) (And.intro (by omega) ((sigma ^ i.val).injective ?_))
      change ((sigma ^ i.val) * (sigma ^ (j.val - i.val))) x = (sigma ^ i.val) x
      rw [<- pow_add, show i.val + (j.val - i.val) = j.val by omega, hj.2]
    | inr hgt =>
      refine Exists.intro (i.val - j.val) (And.intro (by omega) ((sigma ^ j.val).injective ?_))
      change ((sigma ^ j.val) * (sigma ^ (i.val - j.val))) x = (sigma ^ j.val) x
      rw [<- pow_add, show j.val + (i.val - j.val) = i.val by omega, hj.2]

private noncomputable def permPeriod {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m) : Nat :=
  @Nat.find _ (Classical.decPred _) (exists_perm_period sigma x)

private theorem permPeriod_spec {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m) :
    1 <= permPeriod sigma x /\ (sigma ^ permPeriod sigma x) x = x :=
  @Nat.find_spec _ (Classical.decPred _) (exists_perm_period sigma x)

private theorem permPeriod_minimal {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m)
    {j : Nat} (hj1 : 1 <= j) (hjlt : j < permPeriod sigma x) : Ne ((sigma ^ j) x) x := fun heq =>
  @Nat.find_min _ (Classical.decPred _) (exists_perm_period sigma x) j hjlt (And.intro hj1 heq)

private theorem perm_pow_mul_fix {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m)
    (k : Nat) (hk : (sigma ^ k) x = x) : forall q : Nat, (sigma ^ (k * q)) x = x
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, pow_add]; change (sigma ^ (k * q)) ((sigma ^ k) x) = x
    rw [hk, perm_pow_mul_fix sigma x k hk q]

private theorem permPeriod_pow_mod {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m) (t : Nat) :
    (sigma ^ t) x = (sigma ^ (t % permPeriod sigma x)) x := by
  have hdiv : t = t % permPeriod sigma x + permPeriod sigma x * (t / permPeriod sigma x) := by
    have := Nat.div_add_mod t (permPeriod sigma x); omega
  conv_lhs => rw [hdiv, pow_add]
  change (sigma ^ (t % permPeriod sigma x)) ((sigma ^ (permPeriod sigma x * (t / permPeriod sigma x))) x) = _
  rw [perm_pow_mul_fix sigma x (permPeriod sigma x) (permPeriod_spec sigma x).2]

private theorem permPeriod_inj {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m)
    {i j : Nat} (hi : i < permPeriod sigma x) (hj : j < permPeriod sigma x)
    (heq : (sigma ^ i) x = (sigma ^ j) x) : i = j := by
  by_contra hne
  have hsub : forall a b : Nat, a < b -> b < permPeriod sigma x ->
      (sigma ^ a) x = (sigma ^ b) x -> False := fun a b hab hblt h =>
    permPeriod_minimal sigma x (j := b - a) (by omega) (by omega) ((sigma ^ a).injective (by
      change ((sigma ^ a) * (sigma ^ (b - a))) x = (sigma ^ a) x
      rw [<- pow_add, show a + (b - a) = b by omega, h]))
  cases lt_or_gt_of_ne hne with
  | inl hlt => exact hsub i j hlt hj heq
  | inr hgt => exact hsub j i hgt hi heq.symm

private def isCycleHead {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m) : Prop :=
  forall t : Nat, h <= (sigma ^ t) h

private noncomputable def isCycleHeadBool {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m) : Bool :=
  @decide (isCycleHead sigma h) (Classical.dec _)

private theorem isCycleHeadBool_iff {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m) :
    isCycleHeadBool sigma h = true <-> isCycleHead sigma h := by
  unfold isCycleHeadBool; exact @decide_eq_true_iff (isCycleHead sigma h) (Classical.dec _)

private noncomputable def permCycle {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m)
    (hh : isCycleHead sigma h) : Clow m where
  head := h
  tail := (List.range (permPeriod sigma h - 1)).map (fun j => (sigma ^ (j + 1)) h)
  head_lt := fun w hw => by
    cases List.mem_map.mp hw with | intro j hj =>
    have hjlt := List.mem_range.mp hj.1; have hpos := (permPeriod_spec sigma h).1; rw [<- hj.2]
    exact lt_of_le_of_ne (hh (j + 1)) (fun heq => permPeriod_minimal sigma h (by omega) (by omega) heq.symm)

private theorem permCycle_congr {m : Nat} (sigma : Equiv.Perm (Fin m)) {h1 h2 : Fin m}
    (heq : h1 = h2) (hh1 : isCycleHead sigma h1) (hh2 : isCycleHead sigma h2) :
    permCycle sigma h1 hh1 = permCycle sigma h2 hh2 := by subst heq; rfl

private theorem permCycle_verts {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m)
    (hh : isCycleHead sigma h) :
    (permCycle sigma h hh).verts = (List.range (permPeriod sigma h)).map (fun j => (sigma ^ j) h) := by
  have hk : permPeriod sigma h = (permPeriod sigma h - 1) + 1 := by have := (permPeriod_spec sigma h).1; omega
  conv_rhs => rw [hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem permCycle_verts_nodup {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m)
    (hh : isCycleHead sigma h) : (permCycle sigma h hh).verts.Nodup := by
  rw [permCycle_verts]
  exact List.nodup_range.map_on (fun _ ha _ hb heq =>
    permPeriod_inj sigma h (List.mem_range.mp ha) (List.mem_range.mp hb) heq)

private theorem mem_zipAdj_pow_map {m : Nat} (sigma : Equiv.Perm (Fin m)) :
    forall (k : Nat) (cur f : Fin m), (sigma ^ (k + 1)) cur = f ->
      forall u v, Membership.mem
        (zipAdj cur ((List.range k).map (fun j => (sigma ^ (j + 1)) cur)) f) (u, v) -> v = sigma u
  | 0, cur, f, hpow, u, v, hmem => by
    cases Prod.mk.inj (List.mem_singleton.mp hmem) with | intro hu hv => rw [hu, hv, <- hpow, pow_one]
  | k + 1, cur, f, hpow, u, v, hmem => by
    have hmap : (List.range (k + 1)).map (fun j => (sigma ^ (j + 1)) cur) =
        sigma cur :: (List.range k).map (fun j => (sigma ^ (j + 1)) (sigma cur)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, pow_one]
      refine congrArg (List.cons (sigma cur)) (List.map_congr_left fun j _ => ?_)
      change (sigma ^ ((j + 1) + 1)) cur = (sigma ^ (j + 1)) (sigma cur); rw [pow_succ]; rfl
    rw [hmap] at hmem
    cases List.mem_cons.mp hmem with
    | inl heq => cases Prod.mk.inj heq with | intro hu hv => rw [hu, hv]
    | inr hrest =>
      exact mem_zipAdj_pow_map sigma k (sigma cur) f
        (by change ((sigma ^ (k + 1)) * sigma) cur = f; rw [<- pow_succ]; exact hpow) u v hrest

private theorem permCycle_edges_spec {m : Nat} (sigma : Equiv.Perm (Fin m)) (h : Fin m)
    (hh : isCycleHead sigma h) {u v : Fin m}
    (hmem : Membership.mem (permCycle sigma h hh).edges (u, v)) : v = sigma u := by
  have hk : permPeriod sigma h - 1 + 1 = permPeriod sigma h := by have := (permPeriod_spec sigma h).1; omega
  exact mem_zipAdj_pow_map sigma (permPeriod sigma h - 1) h h
    (by rw [hk]; exact (permPeriod_spec sigma h).2) u v hmem

private theorem exists_orbit_cycleHead {m : Nat} (sigma : Equiv.Perm (Fin m)) (x : Fin m) :
    Exists fun h : Fin m => Exists fun hh : isCycleHead sigma h =>
      Membership.mem (permCycle sigma h hh).verts x := by
  let k := permPeriod sigma x; have hk_pos : 1 <= k := (permPeriod_spec sigma x).1
  let S : Finset (Fin m) := (Finset.range k).image (fun j => (sigma ^ j) x)
  have hne : S.Nonempty := Exists.intro x (Finset.mem_image.mpr
    (Exists.intro 0 (And.intro (Finset.mem_range.mpr (by omega)) (by simp))))
  cases Finset.mem_image.mp (Finset.min'_mem S hne) with | intro j0 hj0 =>
  have hj0_lt : j0 < k := Finset.mem_range.mp hj0.1
  have hh : isCycleHead sigma (S.min' hne) := fun t => Finset.min'_le S _ (by
    have h1 : (sigma ^ t) (S.min' hne) = (sigma ^ ((t + j0) % k)) x := by
      rw [<- hj0.2]; change ((sigma ^ t) * (sigma ^ j0)) x = _; rw [<- pow_add, permPeriod_pow_mod sigma x (t + j0)]
    rw [h1]; exact Finset.mem_image.mpr (Exists.intro ((t + j0) % k)
      (And.intro (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) rfl)))
  refine Exists.intro (S.min' hne) (Exists.intro hh ?_)
  rw [permCycle_verts, List.mem_map]
  have hkh_pos := (permPeriod_spec sigma (S.min' hne)).1
  refine Exists.intro ((k - j0) % permPeriod sigma (S.min' hne))
    (And.intro (List.mem_range.mpr (Nat.mod_lt _ (by omega))) ?_)
  rw [<- permPeriod_pow_mod sigma (S.min' hne) (k - j0), <- hj0.2]
  change ((sigma ^ (k - j0)) * (sigma ^ j0)) x = x
  rw [<- pow_add, show k - j0 + j0 = k by omega]; exact (permPeriod_spec sigma x).2

private theorem permCycle_disjoint {m : Nat} (sigma : Equiv.Perm (Fin m))
    {h1 h2 : Fin m} (hh1 : isCycleHead sigma h1) (hh2 : isCycleHead sigma h2)
    {w : Fin m} (hw1 : Membership.mem (permCycle sigma h1 hh1).verts w)
    (hw2 : Membership.mem (permCycle sigma h2 hh2).verts w) : h1 = h2 := by
  rw [permCycle_verts, List.mem_map] at hw1 hw2
  cases hw1 with | intro a ha => cases hw2 with | intro b hb =>
  have hle : forall (u1 u2 : Fin m) (_ : isCycleHead sigma u1) (hu2 : isCycleHead sigma u2)
      (p q : Nat), (sigma ^ p) u1 = (sigma ^ q) u2 -> u2 <= u1 := fun u1 u2 _ hu2 p q hpq => by
    let k1 := permPeriod sigma u1; have hk1 : 1 <= k1 := (permPeriod_spec sigma u1).1
    have hr_le : p <= k1 * (p + 1) := by nlinarith
    let r := k1 * (p + 1) - p
    have h1 : (sigma ^ (r + q)) u2 = u1 := by
      rw [pow_add]; change (sigma ^ r) ((sigma ^ q) u2) = u1; rw [<- hpq]
      change ((sigma ^ r) * (sigma ^ p)) u1 = u1
      rw [<- pow_add, show r + p = k1 * (p + 1) by omega]
      exact perm_pow_mul_fix sigma u1 k1 (permPeriod_spec sigma u1).2 (p + 1)
    rw [<- h1]; exact hu2 (r + q)
  exact le_antisymm (hle h2 h1 hh2 hh1 b a (hb.2.trans ha.2.symm))
    (hle h1 h2 hh1 hh2 a b (ha.2.trans hb.2.symm))

private noncomputable def permHeads {m : Nat} (sigma : Equiv.Perm (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (isCycleHeadBool sigma)

private noncomputable def permClows {m : Nat} (sigma : Equiv.Perm (Fin m)) : List (Clow m) :=
  (permHeads sigma).attach.map (fun x =>
    permCycle sigma x.1 ((isCycleHeadBool_iff sigma x.1).mp (List.mem_filter.mp x.2).2))

private theorem permClows_map_head {m : Nat} (sigma : Equiv.Perm (Fin m)) :
    (permClows sigma).map Clow.head = permHeads sigma := by
  unfold permClows; rw [List.map_map]
  exact (List.attach_map_val (l := permHeads sigma) (f := id)).trans (List.map_id _)

private theorem permClows_pairwise {m : Nat} (sigma : Equiv.Perm (Fin m)) :
    ((permClows sigma).map Clow.head).Pairwise (fun a b => a < b) := by
  rw [permClows_map_head]; exact (List.pairwise_lt_finRange m).sublist List.filter_sublist

private theorem permClows_nodup {m : Nat} (sigma : Equiv.Perm (Fin m)) :
    ((permClows sigma).flatMap Clow.verts).Nodup := by
  rw [List.nodup_flatMap]
  refine And.intro (fun c hc => ?_)
    ((List.pairwise_map.mp (permClows_pairwise sigma)).imp_of_mem
      fun {c1 c2} hc1 hc2 hlt w hw1 hw2 => ?_)
  . cases List.mem_map.mp hc with | intro x hx => rw [<- hx.2]; exact permCycle_verts_nodup sigma x.1 _
  . cases List.mem_map.mp hc1 with | intro x1 hx1 => cases List.mem_map.mp hc2 with | intro x2 hx2 =>
    rw [<- hx1.2] at hw1 hlt; rw [<- hx2.2] at hw2 hlt
    exact ne_of_lt hlt (permCycle_disjoint sigma _ _ hw1 hw2)

/-- Canonical cycle-cover `ClowSeq m` of any permutation `sigma : Equiv.Perm (Fin m)`. -/
noncomputable def permToClowSeq {m : Nat} (sigma : Equiv.Perm (Fin m)) (hm : 1 <= m) : ClowSeq m :=
  have h0_head : isCycleHead sigma (Fin.mk 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)) :=
    fun _ => Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hheads_cons : Exists fun rest : List (Fin m) =>
      permHeads sigma = Fin.mk 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) :: rest := by
    cases h : List.finRange m with
    | nil => have hlen := List.length_finRange (n := m); rw [h] at hlen; simp at hlen; omega
    | cons a r =>
      have ha : a = Fin.mk 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) := by
        have h0 := List.getElem_finRange (n := m) (i := 0) (by rw [List.length_finRange]; omega)
        have h1 : (List.finRange m)[0]'(by rw [List.length_finRange]; omega) = a := by simp [h]
        exact h1.symm.trans h0
      refine Exists.intro (r.filter (isCycleHeadBool sigma)) ?_
      unfold permHeads; rw [h, ha, List.filter_cons, (isCycleHeadBool_iff sigma _).mpr h0_head]; rfl
  have hcs_ne : Ne (permClows sigma) [] := fun hnil => by
    cases hheads_cons with | intro rest hrest =>
    have hlen : (permClows sigma).length = (permHeads sigma).length := by simp [permClows]
    rw [hnil, hrest] at hlen; cases hlen
  have htot : ((permClows sigma).map Clow.len).sum = m := by
    have huniv : ((permClows sigma).flatMap Clow.verts).toFinset = Finset.univ := by
      ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_flatMap]
      cases exists_orbit_cycleHead sigma x with | intro h hh => cases hh with | intro hh hx =>
      have hm_h : Membership.mem (permHeads sigma) h :=
        List.mem_filter.mpr (And.intro (List.mem_finRange h) ((isCycleHeadBool_iff sigma h).mpr hh))
      exact Exists.intro (permCycle sigma h hh)
        (And.intro (List.mem_map.mpr (Exists.intro (Subtype.mk h hm_h) (And.intro (List.mem_attach _ _) rfl))) hx)
    have hcard := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup (permClows_nodup sigma), flatMap_verts_length,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  { clows := permClows sigma
    nonempty := hcs_ne
    first_head := by
      cases hheads_cons with | intro rest hrest =>
      have h0 : ((permClows sigma).head hcs_ne).head =
          ((permClows sigma).map Clow.head).head (by simp [hcs_ne]) :=
        (List.head_map (f := Clow.head) (l := permClows sigma) (w := by simp [hcs_ne])).symm
      rw [h0]; simp [permClows_map_head, hrest]
    heads_sorted := permClows_pairwise sigma
    total_len := htot
    prefix_bound := fun i hi =>
      prefix_bound_of_nodup_drop (permClows sigma) htot (permClows_pairwise sigma) i hi
        ((permClows_nodup sigma).sublist ((List.drop_sublist i (permClows sigma)).flatMap Clow.verts)) }

private theorem clowSeqToPerm_permToClowSeq {m : Nat} (sigma : Equiv.Perm (Fin m)) (hm : 1 <= m) :
    clowSeqToPerm (permToClowSeq sigma hm) = sigma := by
  refine Equiv.ext fun u => ?_
  have hnd : ((permToClowSeq sigma hm).clows.flatMap Clow.verts).Nodup := permClows_nodup sigma
  have hu_v : Membership.mem ((permToClowSeq sigma hm).clows.flatMap Clow.verts) u :=
    List.mem_toFinset.mp (by rw [clowSeq_verts_toFinset_univ (permToClowSeq sigma hm) hnd]; exact Finset.mem_univ u)
  cases List.mem_flatMap.mp hu_v with | intro c hc =>
  have hu_e : Membership.mem (c.edges.map Prod.fst) u := by rw [Clow.edges, zipAdj_map_fst]; exact hc.2
  cases List.mem_map.mp hu_e with | intro e he =>
  have h1 : clowSeqToPerm (permToClowSeq sigma hm) u = e.2 :=
    clowsToPerm_apply_of_mem_edges _ hnd
      (by rw [<- he.2]; exact List.mem_flatMap.mpr (Exists.intro c (And.intro hc.1 he.1)))
  cases List.mem_map.mp hc.1 with | intro x hx =>
  exact h1.trans (permCycle_edges_spec sigma x.1 _ (u := u) (v := e.2) (by rw [hx.2, <- he.2]; exact he.1))

private theorem pairwise_lt_eq_of_mem_iff {alpha : Type*} [LinearOrder alpha] :
    forall (l1 l2 : List alpha),
      l1.Pairwise (fun a b => a < b) -> l2.Pairwise (fun a b => a < b) ->
      (forall x, Membership.mem l1 x <-> Membership.mem l2 x) -> l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => False.elim (by cases (hiff b).mpr (List.mem_cons_self ..))
  | a :: _, [], _, _, hiff => False.elim (by cases (hiff a).mp (List.mem_cons_self ..))
  | a :: r1, b :: r2, hp1, hp2, hiff => by
    have hp1' := List.pairwise_cons.mp hp1; have hp2' := List.pairwise_cons.mp hp2
    have hab : a = b := by
      cases List.mem_cons.mp ((hiff a).mp (List.mem_cons_self ..)) with
      | inl h => exact h
      | inr h =>
        cases List.mem_cons.mp ((hiff b).mpr (List.mem_cons_self ..)) with
        | inl h' => exact h'.symm
        | inr h' => exact False.elim (lt_asymm (hp1'.1 b h') (hp2'.1 a h))
    subst hab; congr 1
    refine pairwise_lt_eq_of_mem_iff r1 r2 hp1'.2 hp2'.2 fun x => Iff.intro
      (fun hx => match List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with
        | Or.inl hxa => False.elim (lt_irrefl a (by rw [hxa] at hx; exact hp1'.1 a hx))
        | Or.inr h => h)
      (fun hx => match List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with
        | Or.inl hxa => False.elim (lt_irrefl a (by rw [hxa] at hx; exact hp2'.1 a hx))
        | Or.inr h => h)

private theorem zipAdj_getElem_mem {alpha : Type*} :
    forall (tail : List alpha) (cur f : alpha) (j : Nat) (hj : j + 1 < (cur :: tail).length),
      Membership.mem (zipAdj cur tail f) ((cur :: tail)[j]'(Nat.lt_of_succ_lt hj), (cur :: tail)[j + 1]'hj)
  | [], _, _, _, hj => by simp at hj
  | _ :: _, _, _, 0, _ => List.mem_cons_self ..
  | b :: r, cur, f, j + 1, hj => List.mem_cons_of_mem (cur, b) (zipAdj_getElem_mem r b f j (Nat.lt_of_succ_lt_succ hj))

private theorem zipAdj_last_mem {alpha : Type*} :
    forall (tail : List alpha) (cur f : alpha),
      Membership.mem (zipAdj cur tail f) ((cur :: tail)[tail.length]'(Nat.lt_succ_self tail.length), f)
  | [], _, _ => List.mem_cons_self ..
  | b :: r, cur, f => List.mem_cons_of_mem (cur, b) (zipAdj_last_mem r b f)

private theorem clow_verts_pow_spec {m : Nat} (W : ClowSeq m)
    (hnd : (W.clows.flatMap Clow.verts).Nodup) {c : Clow m} (hc : Membership.mem W.clows c) :
    (forall (j : Nat) (hj : j < c.verts.length), c.verts[j]'hj = ((clowSeqToPerm W) ^ j) c.head) /\
    ((clowSeqToPerm W) ^ c.verts.length) c.head = c.head := by
  have hget : forall (j : Nat) (hj : j < c.verts.length), c.verts[j]'hj = ((clowSeqToPerm W) ^ j) c.head := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep : clowSeqToPerm W (c.verts[j]'(Nat.lt_of_succ_lt hj)) = c.verts[j + 1]'hj :=
        clowsToPerm_apply_of_mem_edges W.clows hnd
          (List.mem_flatMap.mpr (Exists.intro c (And.intro hc (zipAdj_getElem_mem c.tail c.head c.head j hj))))
      rw [<- hstep, ih (Nat.lt_of_succ_lt hj), pow_succ']; rfl
  refine And.intro hget ?_
  have hlast : clowSeqToPerm W (c.verts[c.tail.length]'(Nat.lt_succ_self c.tail.length)) = c.head :=
    clowsToPerm_apply_of_mem_edges W.clows hnd
      (List.mem_flatMap.mpr (Exists.intro c (And.intro hc (zipAdj_last_mem c.tail c.head c.head))))
  change ((clowSeqToPerm W) ^ (c.tail.length + 1)) c.head = c.head
  rw [pow_succ']; change clowSeqToPerm W (((clowSeqToPerm W) ^ c.tail.length) c.head) = c.head
  rw [<- hget c.tail.length (Nat.lt_succ_self c.tail.length), hlast]

private theorem permToClowSeq_clowSeqToPerm {m : Nat} (hm : 1 <= m) (W : ClowSeq m)
    (hnd : (W.clows.flatMap Clow.verts).Nodup) : permToClowSeq (clowSeqToPerm W) hm = W := by
  let sigma := clowSeqToPerm W
  have hclow_eq : forall c : Clow m, Membership.mem W.clows c ->
      Exists fun hh : isCycleHead sigma c.head => permCycle sigma c.head hh = c := fun c hc => by
    have hspec := clow_verts_pow_spec W hnd hc
    have hnd_c : c.verts.Nodup := (List.nodup_flatMap.mp hnd).1 c hc
    have hper : permPeriod sigma c.head = c.verts.length := by
      apply le_antisymm
      . exact @Nat.find_min' _ (Classical.decPred _) (exists_perm_period sigma c.head)
          c.verts.length (And.intro (Nat.succ_le_succ (Nat.zero_le _)) hspec.2)
      . by_contra hlt
        have hlt' : permPeriod sigma c.head < c.verts.length := by omega
        have hpos := (permPeriod_spec sigma c.head).1
        have heq : (fun k : Fin c.verts.length => c.verts[k.val]) (Fin.mk (permPeriod sigma c.head) hlt') =
            (fun k : Fin c.verts.length => c.verts[k.val]) (Fin.mk 0 (Nat.zero_lt_succ _)) := by
          dsimp only; rw [hspec.1 _ hlt', (permPeriod_spec sigma c.head).2]; rfl
        have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_c heq)
        simp at hidx; omega
    have hh : isCycleHead sigma c.head := fun t => by
      rw [permPeriod_pow_mod sigma c.head t]
      have hlt : t % permPeriod sigma c.head < c.verts.length := by rw [hper]; exact Nat.mod_lt t (Nat.zero_lt_succ _)
      rw [<- hspec.1 _ hlt]
      cases List.mem_cons.mp (List.getElem_mem hlt) with | inl h => rw [h] | inr h => exact le_of_lt (c.head_lt _ h)
    have hverts_eq : (permCycle sigma c.head hh).verts = c.verts := by
      rw [permCycle_verts, hper]
      refine List.ext_getElem (by simp) fun j _ hj2 => ?_
      simp only [List.getElem_map, List.getElem_range]; exact (hspec.1 j hj2).symm
    exact Exists.intro hh (Clow.ext rfl (List.cons.inj hverts_eq).2)
  have hheads_eq : permHeads sigma = W.clows.map Clow.head := by
    refine pairwise_lt_eq_of_mem_iff _ _
      ((List.pairwise_lt_finRange m).sublist List.filter_sublist) W.heads_sorted fun h => ?_
    unfold permHeads; rw [List.mem_filter, List.mem_map, isCycleHeadBool_iff]
    constructor
    . intro hf
      have hu_v : Membership.mem (W.clows.flatMap Clow.verts) h :=
        List.mem_toFinset.mp (by rw [clowSeq_verts_toFinset_univ W hnd]; exact Finset.mem_univ h)
      cases List.mem_flatMap.mp hu_v with | intro c hc =>
      cases hclow_eq c hc.1 with | intro hch hceq =>
      exact Exists.intro c (And.intro hc.1 (permCycle_disjoint sigma hch hf.2
        (by rw [hceq]; exact hc.2) (List.mem_cons_self ..)))
    . intro hm_c; cases hm_c with | intro c hc => cases hclow_eq c hc.1 with | intro hch _ =>
      rw [<- hc.2]; exact And.intro (List.mem_finRange c.head) hch
  apply ClowSeq.ext
  change permClows sigma = W.clows
  have hmap : (permClows sigma).map Clow.head = W.clows.map Clow.head :=
    (permClows_map_head sigma).trans hheads_eq
  refine List.ext_getElem (by have := congrArg List.length hmap; simpa using this) fun i hi1 hi2 => ?_
  have hhd_i : (permClows sigma)[i].head = W.clows[i].head := by
    have h1 : ((permClows sigma).map Clow.head)[i]'(by rw [List.length_map]; exact hi1) =
        (W.clows.map Clow.head)[i]'(by rw [List.length_map]; exact hi2) := by simp only [hmap]
    simpa [List.getElem_map] using h1
  cases hclow_eq (W.clows[i]'hi2) (List.getElem_mem hi2) with | intro hch hceq =>
  have hi' : i < (permHeads sigma).length := by simpa [permClows] using hi1
  have h1 : (permClows sigma)[i]'hi1 =
      permCycle sigma ((permHeads sigma)[i]'hi')
        ((isCycleHeadBool_iff sigma _).mp (List.mem_filter.mp (List.getElem_mem hi')).2) := by
    simp only [permClows, List.getElem_map, List.getElem_attach]
  have hhd' : (permHeads sigma)[i]'hi' = W.clows[i].head :=
    (congrArg Clow.head h1).symm.trans hhd_i
  exact h1.trans ((permCycle_congr sigma hhd' _ hch).trans hceq)

private theorem clowInvolution_fix {m : Nat} (W : ClowSeq m)
    (hnd : (W.clows.flatMap Clow.verts).Nodup) : clowInvolution W = W := by
  unfold clowInvolution
  split
  . rfl
  . rename_i _ _ _ hbad; rw [(splitRightmostBad_none_iff _).mpr hnd] at hbad; cases hbad

private theorem sum_eq_zero_of_involution {alpha beta : Type*} [DecidableEq alpha] [AddCommGroup beta] :
    forall (n : Nat) (s : Finset alpha) (f : alpha -> beta) (g : alpha -> alpha),
      s.card <= n ->
      (forall a, Membership.mem s a -> Membership.mem s (g a)) ->
      (forall a, Membership.mem s a -> g (g a) = a) ->
      (forall a, Membership.mem s a -> Ne (g a) a) ->
      (forall a, Membership.mem s a -> f (g a) = -f a) -> Finset.sum s f = 0
  | 0, s, _, _, hcard, _, _, _, _ => by
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]; rfl
  | n + 1, s, f, g, hcard, hmem, hinv, hne, hneg => by
    by_cases hempty : s = Finset.empty
    . rw [hempty]; rfl
    . cases Finset.nonempty_iff_ne_empty.mpr hempty with | intro a ha =>
      let s1 := s.erase a; let s2 := s1.erase (g a)
      have hga_s1 : Membership.mem s1 (g a) := Finset.mem_erase.mpr (And.intro (hne a ha) (hmem a ha))
      rw [<- Finset.add_sum_erase s f ha, <- Finset.add_sum_erase s1 f hga_s1, <- add_assoc,
        hneg a ha, add_neg_cancel, zero_add]
      have hcard2 : s2.card <= n := by
        have h1 : s1.card = s.card - 1 := Finset.card_erase_of_mem ha
        have h2 : s2.card = s1.card - 1 := Finset.card_erase_of_mem hga_s1
        have hpos : 1 <= s.card := Finset.card_pos.mpr (Exists.intro a ha)
        omega
      refine sum_eq_zero_of_involution n s2 f g hcard2 (fun x hx => ?_)
        (fun x hx => hinv x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
        (fun x hx => hne x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
        (fun x hx => hneg x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
      have hx1 := Finset.mem_erase.mp hx; have hx0 := Finset.mem_erase.mp hx1.2
      exact Finset.mem_erase.mpr (And.intro (fun heq => hx0.1 (by rw [<- hinv x hx0.2, heq, hinv a ha]))
        (Finset.mem_erase.mpr (And.intro (fun heq => hx1.1 (by rw [<- hinv x hx0.2, heq])) (hmem x hx0.2))))

private theorem detPoly_eq_sum_perm (R : Type*) [CommRing R] (m : Nat) :
    detPoly R m =
      Finset.sum Finset.univ (fun sigma : Equiv.Perm (Fin m) =>
        MvPolynomial.C (((Equiv.Perm.sign sigma : Int) : R)) *
          Finset.prod Finset.univ (fun u : Fin m => MvPolynomial.X (u, sigma u))) := by
  unfold detPoly genericMatrix; rw [Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun sigma => ?_
  dsimp only [Matrix.of_apply]
  change HSMul.hSMul (Equiv.Perm.sign sigma)
      (Finset.prod Finset.univ (fun i : Fin m => MvPolynomial.X (sigma i, i))) =
    MvPolynomial.C (((Equiv.Perm.sign (Inv.inv sigma) : Int) : R)) *
      Finset.prod Finset.univ (fun u : Fin m => MvPolynomial.X (u, (Inv.inv sigma) u))
  rw [Units.smul_def, zsmul_eq_mul,
    <- map_intCast (MvPolynomial.C : RingHom R (MvPolynomial (Prod (Fin m) (Fin m)) R)),
    Equiv.Perm.sign_inv]
  congr 1; exact Fintype.prod_equiv sigma _ _ fun i => by simp

/-- Main Mahajan-Vinay evaluation theorem: `(mvHomogIMM R m hm).eval = detPoly R m` over every
commutative ring `R` and `1 <= m`. -/
theorem mvHomogIMM_eval_eq_detPoly {R : Type*} [CommRing R] {m : Nat} (hm : 1 <= m) :
    (mvHomogIMM R m hm).eval = detPoly R m := by
  rw [mvHomogIMM_eval_eq_sum_clowSeq hm, detPoly_eq_sum_perm R m]
  let _instF : Fintype (ClowSeq m) := fintypeClowSeq m hm
  let _instD : DecidablePred (fun W : ClowSeq m => (W.clows.flatMap Clow.verts).Nodup) :=
    fun _ => Classical.dec _
  rw [<- Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun W : ClowSeq m => (W.clows.flatMap Clow.verts).Nodup) (ClowSeq.weight R)]
  have hbad_zero : Finset.sum (Finset.univ.filter
      (fun W : ClowSeq m => Not (W.clows.flatMap Clow.verts).Nodup)) (ClowSeq.weight R) = 0 := by
    refine sum_eq_zero_of_involution _ _ (ClowSeq.weight R) clowInvolution (le_refl _) (fun W hW => ?_)
      (fun W hW => (clowInvolution_props (R := R) W (Finset.mem_filter.mp hW).2).1)
      (fun W hW => (clowInvolution_props (R := R) W (Finset.mem_filter.mp hW).2).2.1)
      (fun W hW => (clowInvolution_props (R := R) W (Finset.mem_filter.mp hW).2).2.2)
    have hp := clowInvolution_props (R := R) W (Finset.mem_filter.mp hW).2
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) fun hnd =>
      hp.2.1 (hp.1.symm.trans (clowInvolution_fix (clowInvolution W) hnd)).symm)
  rw [hbad_zero, add_zero]
  refine Finset.sum_bij (fun W _ => clowSeqToPerm W) (fun _ _ => Finset.mem_univ _)
    (fun W1 hW1 W2 hW2 heq => by
      rw [<- permToClowSeq_clowSeqToPerm hm W1 (Finset.mem_filter.mp hW1).2,
        <- permToClowSeq_clowSeqToPerm hm W2 (Finset.mem_filter.mp hW2).2, heq])
    (fun sigma _ => Exists.intro (permToClowSeq sigma hm)
      (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (permClows_nodup sigma)))
        (clowSeqToPerm_permToClowSeq sigma hm)))
    (fun W hW => clowSeq_weight_of_nodup W (Finset.mem_filter.mp hW).2)

/-- The Mahajan-Vinay degree-layered ABP computes `detPoly R m` over every commutative ring `R`. -/
theorem mvDegLayeredABP_eval_eq_detPoly {R : Type*} [CommRing R] {m : Nat} (hm : 1 <= m) :
    (mvDegLayeredABP R m hm).toLayeredABP.toABP.eval = detPoly R m := by
  unfold mvDegLayeredABP; rw [HomogIMM.toDegLayeredABP_eval, mvHomogIMM_eval_eq_detPoly hm]

end ClowInvolution

/-! ## Section 3: Proposition 2.3 and Theorem 4.1(2)-(3) -/

section DetABPComparison

/-- Proposition 2.3: regular determinantal complexity of `detPoly F m` is at most
`(m^3 - m) / 3 + 1` for every field `F` and `1 <= m`. -/
theorem prop23_rdc_detPoly_le {F : Type*} [Field F] {m : Nat} (hm : 1 <= m) :
    rdc F (detPoly F m) <= (m ^ 3 - m) / 3 + 1 := by
  have hzero : MvPolynomial.eval (fun _ : Prod (Fin m) (Fin m) => (0 : F)) (detPoly F m) = 0 := by
    have h1 := eval_detPoly (0 : Matrix (Fin m) (Fin m) F)
    have hfn : Function.uncurry (0 : Matrix (Fin m) (Fin m) F) = fun _ => (0 : F) := by funext _; rfl
    rw [hfn] at h1; rw [h1]
    have _instNE : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
    exact Matrix.det_zero
  have hlabp : HasLayeredABP F (detPoly F m) ((m ^ 3 - m) / 3 + 2) := by
    rw [<- mvDegLayeredABP_size (R := F) m hm]
    exact Exists.intro (mvDegLayeredABP F m hm).toLayeredABP (mvDegLayeredABP_eval_eq_detPoly hm)
  have hle : labpc F (detPoly F m) <= (m ^ 3 - m) / 3 + 2 := Nat.sInf_le hlabp
  have hrdc := thm41_part1_rdc_le_labpc_sub_one hzero
  omega

/-- Substitute the affine entries of `rep : AffineDetRep R P m` into an affine form over
`Prod (Fin m) (Fin m)`. -/
def substAffineForm {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m : Nat} (rep : AffineDetRep R P m)
    (e : AffineForm R (Prod (Fin m) (Fin m))) : AffineForm R sigma where
  constTerm := e.constTerm +
    Finset.sum Finset.univ (fun p : Prod (Fin m) (Fin m) => e.linCoeff p * rep.constPart p.1 p.2)
  linCoeff := fun s =>
    Finset.sum Finset.univ (fun p : Prod (Fin m) (Fin m) => e.linCoeff p * rep.linPart p s)

private theorem substAffineForm_zero {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m : Nat} (rep : AffineDetRep R P m) :
    substAffineForm rep AffineForm.zero = AffineForm.zero := by
  unfold substAffineForm AffineForm.zero; simp

private noncomputable def detRepSubHom {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m : Nat} (rep : AffineDetRep R P m) :
    RingHom (MvPolynomial (Prod (Fin m) (Fin m)) R) (MvPolynomial sigma R) :=
  (MvPolynomial.aeval (fun p : Prod (Fin m) (Fin m) =>
    MvPolynomial.C (rep.constPart p.1 p.2) +
      Finset.sum Finset.univ (fun s : sigma =>
        MvPolynomial.C (rep.linPart p s) * MvPolynomial.X s))).toRingHom

private theorem substAffineForm_toPoly {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m : Nat} (rep : AffineDetRep R P m)
    (e : AffineForm R (Prod (Fin m) (Fin m))) :
    (substAffineForm rep e).toPoly = detRepSubHom rep e.toPoly := by
  unfold substAffineForm AffineForm.toPoly linToPoly detRepSubHom
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, add_assoc]
  congr 1; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by rw [mul_assoc]

private theorem matrix_map_pow {S1 S2 : Type*} [Semiring S1] [Semiring S2] {n : Nat}
    (phi : RingHom S1 S2) (A : Matrix (Fin n) (Fin n) S1) :
    forall k : Nat, (A.map phi) ^ k = (A ^ k).map phi
  | 0 => by
    ext i j; by_cases h : i = j
    . simp [h]
    . simp [h]
  | k + 1 => by
    rw [pow_succ, pow_succ, matrix_map_pow phi A k]
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

/-- Compose an `AffineDetRep R P m` into any `LayeredABP` over `Prod (Fin m) (Fin m)` while
preserving the vertex count `N` and layer structure. -/
def layeredABPSubstDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m N : Nat}
    (rep : AffineDetRep R P m) (G : LayeredABP R (Prod (Fin m) (Fin m)) N) :
    LayeredABP R sigma N where
  size_ge_two := G.size_ge_two
  src := G.src
  snk := G.snk
  src_ne_snk := G.src_ne_snk
  edgeWeight := fun u v => substAffineForm rep (G.edgeWeight u v)
  acyclic := fun u v huv => by rw [G.acyclic u v huv, substAffineForm_zero]
  numLayers := G.numLayers
  numLayers_ge_one := G.numLayers_ge_one
  layer := G.layer
  layer_src := G.layer_src
  layer_snk := G.layer_snk
  unique_src := G.unique_src
  unique_snk := G.unique_snk
  edge_layer := fun u v hne =>
    G.edge_layer u v (fun hz => hne (by rw [hz]; exact substAffineForm_zero rep))

/-- Evaluating `layeredABPSubstDetRep rep G` applies `detRepSubHom rep` to `G.toABP.eval`. -/
theorem layeredABPSubstDetRep_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m N : Nat}
    (rep : AffineDetRep R P m) (G : LayeredABP R (Prod (Fin m) (Fin m)) N) :
    (layeredABPSubstDetRep rep G).toABP.eval =
      MvPolynomial.aeval (fun p : Prod (Fin m) (Fin m) =>
        MvPolynomial.C (rep.constPart p.1 p.2) +
          Finset.sum Finset.univ (fun s : sigma =>
            MvPolynomial.C (rep.linPart p s) * MvPolynomial.X s)) G.toABP.eval := by
  have hadj : (layeredABPSubstDetRep rep G).toABP.adjMatrix =
      G.toABP.adjMatrix.map (detRepSubHom rep) :=
    Matrix.ext fun u v => substAffineForm_toPoly rep (G.edgeWeight u v)
  rw [(layeredABPSubstDetRep rep G).eval_eq_pow, G.eval_eq_pow]
  change ((layeredABPSubstDetRep rep G).toABP.adjMatrix ^ G.numLayers) G.src G.snk = _
  rw [hadj, matrix_map_pow (detRepSubHom rep) G.toABP.adjMatrix G.numLayers]
  rfl

private theorem detRepSubHom_detPoly {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma R} {m : Nat} (rep : AffineDetRep R P m) :
    detRepSubHom rep (detPoly R m) = P := by
  refine Eq.trans ?_ rep.det_eq
  unfold detPoly genericMatrix detRepSubHom
  simp only [Matrix.det_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ => MvPolynomial.aeval_X _ _

/-- Theorem 4.1(2): `labpc(P) <= (dc(P)^3 - dc(P)) / 3 + 2` over every commutative ring `R`. -/
theorem thm41_part2_labpc_le_phi_dc {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    (P : MvPolynomial sigma R) :
    labpc R P <= ((dc R P) ^ 3 - dc R P) / 3 + 2 := by
  have hmem : 1 <= dc R P /\ HasDetRep R P (dc R P) := Nat.sInf_mem (exists_hasDetRep P)
  cases hmem.2 with | intro rep =>
  have hlabp : HasLayeredABP R P (((dc R P) ^ 3 - dc R P) / 3 + 2) := by
    rw [<- mvDegLayeredABP_size (R := R) (dc R P) hmem.1]
    refine Exists.intro (layeredABPSubstDetRep rep (mvDegLayeredABP R (dc R P) hmem.1).toLayeredABP) ?_
    rw [layeredABPSubstDetRep_eval, mvDegLayeredABP_eval_eq_detPoly hmem.1]
    exact detRepSubHom_detPoly rep
  exact Nat.sInf_le hlabp

/-- Theorem 4.1(3b): if `P(0) = 0`, then `rdc(P) <= (dc(P)^3 - dc(P)) / 3 + 1` over every
field `F`. -/
theorem thm41_part3_rdc_le_phi_dc_sub_one {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {P : MvPolynomial sigma F} (hzero : MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0) :
    rdc F P <= ((dc F P) ^ 3 - dc F P) / 3 + 1 := by
  have h1 := thm41_part1_rdc_le_labpc_sub_one hzero
  have h2 := thm41_part2_labpc_le_phi_dc P
  omega

end DetABPComparison

end PNP.IkenmeyerL16MahajanVinayClowTheorem
