/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Hall.Basic
import PNP.ChistikovV19RepairingCore
import PNP.Parikh66CFGSemilinearCore
import PNP.RS59FiniteAutomataCore

/-!
# Universal One-Counter Set, NFA SCC Condensation DAG, Hall Pairing, and Claim 43

This module (`M3a`) formalizes the automata-theoretic core of Section 5 and Appendix F.1-F.2 of
Dmitry Chistikov and Mikhail Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*,
pp. 312-326, `doi:10.1145/3373718.3394752`; full 54-page version `arXiv:1904.08402v1`),
bridging one-counter automata and Parikh-equivalent NFAs to Dyck bracket re-pairings:

1. **Universal One-Counter Set `U_n` and Standalone `(n + 2)`-State `OneWayOCA` (`Section 1`):**
   - Alphabet `OCASym n` (`a_i` for `0 <= i < n` and `c_{ij}` for `0 <= i < j < n`) with explicit
     bijection to `Fin (ocaAlphaCard n)` (`n * (n + 1) / 2`) for native `ParikhVec` interoperation
     with `PNP.Parikh66CFGSemilinearCore`.
   - Balanced cone `InBalancedCone n`, monotone chain condition `IsChainVec n` (`(U1)/(U2)`), and
     universal one-counter set `InUniversalOCASet n` (`U_n`).
   - Standalone `OneWayOCA` enforcing non-negative counter updates and `c_end.cnt = 0` acceptance,
     together with the `(n + 2)`-state `universalOCA` whose Parikh image equals `U_n`.
2. **Condensation SCC DAG `SCC A` and `Claims 31-37` (`Section 2`):**
   - Explicit runs `NFARun`, cycle decomposition, live-state SCC quotient `SCC A` with
     `Fintype.card (SCC A) <= Fintype.card Q`, and DAG acyclicity (`sccReach_antisymm`).
   - Intra-SCC `c_{ij}`-exclusion, balanced cycle counts (`claim31_cycle_balanced`), prefix/suffix
     cut-count invariance (`claim35_prefix_cutCount_invariant`), vertex label sets `sccS`, `sccI`,
     `sccL`, `sccR`, `sccB`, inclusion `sccB <= chainVerts`, and crossing properties (`Claim 37`).
3. **Chain-Subset `C_F`, Pure-`Nat` `Claim 41`, Single-`lambda` Hall `Claim 42`, and `Claim 43`
   (`Section 3`):**
   - Strictly increasing enumeration of `F <= Fin (n / 2)`, chain-subset `cfSet F sigma`, low
     intersection bound `cfSet_inter_card_le`, and universal-set vectors `vecF F sigma lam`.
   - Pure-`Nat` balanced-cone generator decomposition (`claim41_balancedCone_decomp`), single-`lambda`
     Hall's Marriage pairing (`claim42_hall_pairing`) via `Mathlib.Combinatorics.Hall.Basic`
     without cone subtraction or Birkhoff-von Neumann, and repaired `Claim 43`
     (`claim43_repairing_width_le_max_B`, `claim43_exists_large_scc`) proving both
     `wordWidth sigma <= (sccB A v).card` and `2 * wordWidth sigma <= 3 * (sccB A v).card`.
-/

set_option autoImplicit false

namespace PNP.ChistikovV19OCASCCCore

open PNP.ChistikovV19RepairingCore
open PNP.Parikh66CFGSemilinearCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Universal One-Counter Set `U_n` and Standalone `(n + 2)`-State `OneWayOCA` -/

private theorem finset_sum_le_sum {alpha : Type} [DecidableEq alpha]
    {s : Finset alpha} {f g : alpha -> Nat}
    (h : forall x, Membership.mem s x -> f x <= g x) : s.sum f <= s.sum g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    linarith

private theorem finset_single_le_sum {alpha : Type} [DecidableEq alpha]
    {s : Finset alpha} (f : alpha -> Nat) {a : alpha} (ha : Membership.mem s a) :
    f a <= s.sum f := by
  rw [<- Finset.add_sum_erase s f ha]
  exact Nat.le_add_right _ _

private theorem finset_sum_le_sum_of_subset {alpha : Type} [DecidableEq alpha]
    {s t : Finset alpha} (hst : s <= t) (f : alpha -> Nat) : s.sum f <= t.sum f := by
  rw [<- Finset.union_sdiff_of_subset hst, Finset.sum_union Finset.disjoint_sdiff]
  exact Nat.le_add_right _ _

private theorem finset_mul_sum_int {alpha : Type} [DecidableEq alpha]
    (s : Finset alpha) (c : Int) (f : alpha -> Int) :
    c * s.sum f = s.sum (fun x => c * f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private theorem finset_sum_nonneg_int {alpha : Type} [DecidableEq alpha]
    {s : Finset alpha} {f : alpha -> Int}
    (h : forall x, Membership.mem s x -> 0 <= f x) : 0 <= s.sum f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_nonneg (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private theorem finset_sum_const_nat {alpha : Type} [DecidableEq alpha]
    (s : Finset alpha) (c : Nat) : s.sum (fun _ => c) = s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]; ring

private theorem finset_sum_eq_zero_iff {alpha : Type} [DecidableEq alpha]
    (s : Finset alpha) (f : alpha -> Nat) :
    s.sum f = 0 <-> forall x, Membership.mem s x -> f x = 0 :=
  Iff.intro (fun h x hx => by have := finset_single_le_sum f hx; linarith) Finset.sum_eq_zero

/-- Triangular number `m * (m - 1) / 2`, counting pairs `(i, j)` with `0 <= i < j < m`. -/
def triNum (m : Nat) : Nat := m * (m - 1) / 2

/-- Step identity `triNum (m + 1) = triNum m + m`. -/
theorem triNum_succ (m : Nat) : triNum (m + 1) = triNum m + m := by
  unfold triNum
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
    have h2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have h3 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h1, h2, h3, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- `triNum` is monotone. -/
theorem triNum_mono {a b : Nat} (h : a <= b) : triNum a <= triNum b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]
    | inr hlt => rw [triNum_succ]; exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (Nat.le_add_right _ _)

/-- Cardinality `n * (n + 1) / 2` of the universal one-counter alphabet `Sigma_n`. -/
def ocaAlphaCard (n : Nat) : Nat := n * (n + 1) / 2

/-- Decomposition `ocaAlphaCard n = n + triNum n`. -/
theorem ocaAlphaCard_eq (n : Nat) : ocaAlphaCard n = n + triNum n := by
  unfold ocaAlphaCard triNum
  cases n with
  | zero => rfl
  | succ k =>
    have h1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have h2 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h1, h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]

/-- Input alphabet `Sigma_n` of the universal one-counter set: `aSym i` (`a_i`, `0 <= i < n`)
and `cSym i j hij` (`c_{ij}`, `0 <= i < j < n`). -/
inductive OCASym (n : Nat) where
  | aSym (i : Fin n) : OCASym n
  | cSym (i j : Fin n) (hij : i.val < j.val) : OCASym n
  deriving DecidableEq

/-- Encodes a symbol of `OCASym n` into `Fin (ocaAlphaCard n)`. -/
def ocaSymToFin (n : Nat) : OCASym n -> Fin (ocaAlphaCard n)
  | OCASym.aSym i => Fin.mk i.val (by rw [ocaAlphaCard_eq]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))
  | OCASym.cSym i j hij =>
    Fin.mk (n + triNum j.val + i.val) (by
      rw [ocaAlphaCard_eq, add_assoc]
      have h1 : triNum j.val + i.val < triNum (j.val + 1) := by
        rw [triNum_succ]; exact Nat.add_lt_add_left hij _
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 (triNum_mono (Nat.succ_le_of_lt j.isLt))) n)

private def decodePairAux : Nat -> Nat -> Prod Nat Nat
  | 0, _ => (0, 0)
  | m + 1, r => if triNum m <= r then (r - triNum m, m) else decodePairAux m r

private theorem decodePairAux_spec :
    forall (m r : Nat), r < triNum m ->
      let p := decodePairAux m r
      p.1 < p.2 /\ p.2 < m /\ triNum p.2 + p.1 = r
  | 0, r, hr => by simp [triNum] at hr
  | m + 1, r, hr => by
    simp only [decodePairAux]
    by_cases hge : triNum m <= r
    . simp only [hge, ite_true]
      rw [triNum_succ] at hr
      have hadd : triNum m + (r - triNum m) = r := by rw [add_comm]; exact Nat.sub_add_cancel hge
      exact And.intro (by linarith) (And.intro (Nat.lt_succ_self m) hadd)
    . simp only [hge, ite_false]
      have ih := decodePairAux_spec m r (Nat.lt_of_not_ge hge)
      exact And.intro ih.1 (And.intro (Nat.lt_trans ih.2.1 (Nat.lt_succ_self m)) ih.2.2)

private theorem triPair_inj {i1 j1 i2 j2 : Nat}
    (h1 : i1 < j1) (h2 : i2 < j2) (heq : triNum j1 + i1 = triNum j2 + i2) :
    i1 = i2 /\ j1 = j2 := by
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | heqj | hgt
    . have hs : triNum j1 + i1 < triNum (j1 + 1) := by rw [triNum_succ]; exact Nat.add_lt_add_left h1 _
      have hl := triNum_mono (Nat.succ_le_of_lt hlt); linarith
    . exact heqj
    . have hs : triNum j2 + i2 < triNum (j2 + 1) := by rw [triNum_succ]; exact Nat.add_lt_add_left h2 _
      have hl := triNum_mono (Nat.succ_le_of_lt hgt); linarith
  subst hj; exact And.intro (Nat.add_left_cancel heq) rfl

/-- Decodes `Fin (ocaAlphaCard n)` back to `OCASym n`. -/
def finToOCASym (n : Nat) (k : Fin (ocaAlphaCard n)) : OCASym n :=
  if hk : k.val < n then OCASym.aSym (Fin.mk k.val hk)
  else
    let r := k.val - n
    have hr : r < triNum n := by
      have hcard := ocaAlphaCard_eq n; have hklt := k.isLt
      have hsub : r + n = k.val := Nat.sub_add_cancel (Nat.le_of_not_lt hk); linarith
    let p := decodePairAux n r
    have hp := decodePairAux_spec n r hr
    OCASym.cSym (Fin.mk p.1 (Nat.lt_trans hp.1 hp.2.1)) (Fin.mk p.2 hp.2.1) hp.1

/-- Left inverse: decoding an encoded `OCASym n` recovers the original symbol. -/
@[simp] theorem finToOCASym_ocaSymToFin (n : Nat) (s : OCASym n) :
    finToOCASym n (ocaSymToFin n s) = s := by
  cases s with
  | aSym i => unfold finToOCASym ocaSymToFin; simp only [i.isLt, dite_true]
  | cSym i j hij =>
    unfold finToOCASym ocaSymToFin
    have hnot : Not (n + triNum j.val + i.val < n) := by linarith
    simp only [hnot, dite_false]
    have hr : n + triNum j.val + i.val - n = triNum j.val + i.val := by rw [add_assoc, Nat.add_sub_cancel_left]
    have hlt : n + triNum j.val + i.val - n < triNum n := by
      rw [hr]
      have h1 : triNum j.val + i.val < triNum (j.val + 1) := by rw [triNum_succ]; exact Nat.add_lt_add_left hij _
      exact Nat.lt_of_lt_of_le h1 (triNum_mono (Nat.succ_le_of_lt j.isLt))
    have hsp := decodePairAux_spec n (n + triNum j.val + i.val - n) hlt
    have hpair := triPair_inj hsp.1 hij (by rw [hsp.2.2, hr])
    have hi : Fin.mk (decodePairAux n (n + triNum j.val + i.val - n)).1
        (Nat.lt_trans hsp.1 hsp.2.1) = i := Fin.ext hpair.1
    have hj : Fin.mk (decodePairAux n (n + triNum j.val + i.val - n)).2 hsp.2.1 = j := Fin.ext hpair.2
    congr 1

/-- Right inverse: encoding a decoded `Fin (ocaAlphaCard n)` recovers the original index. -/
@[simp] theorem ocaSymToFin_finToOCASym (n : Nat) (k : Fin (ocaAlphaCard n)) :
    ocaSymToFin n (finToOCASym n k) = k := by
  unfold finToOCASym
  by_cases hk : k.val < n
  . simp only [hk, dite_true, ocaSymToFin]
  . simp only [hk, dite_false, ocaSymToFin]; apply Fin.ext; dsimp only
    have hcard := ocaAlphaCard_eq n; have hklt := k.isLt
    have hsub := Nat.sub_add_cancel (Nat.le_of_not_lt hk)
    have hsp := decodePairAux_spec n (k.val - n) (by linarith)
    rw [add_assoc, hsp.2.2, add_comm, hsub]

/-- `ocaSymToFin n` is injective. -/
theorem ocaSymToFin_injective (n : Nat) : Function.Injective (ocaSymToFin n) := by
  intro s1 s2 h
  have h1 := congrArg (finToOCASym n) h
  rw [finToOCASym_ocaSymToFin, finToOCASym_ocaSymToFin] at h1; exact h1

/-- Multiplicity `x_i` of letter `a_i` in a Parikh vector `v : ParikhVec (ocaAlphaCard n)`. -/
def vecX {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (i : Fin n) : Nat :=
  v (ocaSymToFin n (OCASym.aSym i))

/-- Totalized `c_{ij}` multiplicity in `v`: `v (c_{ij})` when `i < j` and `0` otherwise. -/
def vecYNat {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (i j : Fin n) : Nat :=
  if h : i.val < j.val then v (ocaSymToFin n (OCASym.cSym i j h)) else 0

/-- Out-degree of vertex `i` in the `y`-edge multigraph of `v`. -/
def yOutDeg {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (i : Fin n) : Nat :=
  (Finset.univ : Finset (Fin n)).sum fun j => vecYNat v i j

/-- In-degree of vertex `j` in the `y`-edge multigraph of `v`. -/
def yInDeg {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (j : Fin n) : Nat :=
  (Finset.univ : Finset (Fin n)).sum fun i => vecYNat v i j

/-- Total incidence degree `yInDeg v i + yOutDeg v i` of vertex `i`. -/
def yIncident {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (i : Fin n) : Nat :=
  yInDeg v i + yOutDeg v i

/-- Number of `c_{ij}` edges of `v` crossing cut `k` (`i < k <= j`). -/
def cutCount {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (k : Nat) : Nat :=
  (Finset.univ : Finset (Fin n)).sum fun i =>
    (Finset.univ : Finset (Fin n)).sum fun j =>
      if i.val < k /\ k <= j.val then vecYNat v i j else 0

/-- `vecX` is additive. -/
@[simp] theorem vecX_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (i : Fin n) :
    vecX (u + v) i = vecX u i + vecX v i := rfl

/-- `vecX` on zero is zero. -/
@[simp] theorem vecX_zero {n : Nat} (i : Fin n) : vecX (0 : ParikhVec (ocaAlphaCard n)) i = 0 := rfl

/-- `vecX` scales with `HSMul.hSMul`. -/
@[simp] theorem vecX_smul {n : Nat} (c : Nat) (v : ParikhVec (ocaAlphaCard n)) (i : Fin n) :
    vecX (HSMul.hSMul c v) i = c * vecX v i := by simp only [vecX, Pi.smul_apply, Nat.nsmul_eq_mul]

/-- `vecYNat` is additive. -/
@[simp] theorem vecYNat_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (i j : Fin n) :
    vecYNat (u + v) i j = vecYNat u i j + vecYNat v i j := by
  unfold vecYNat; by_cases h : i.val < j.val
  . simp only [h, dite_true, Pi.add_apply]
  . simp only [h, dite_false, add_zero]

/-- `vecYNat` on zero is zero. -/
@[simp] theorem vecYNat_zero {n : Nat} (i j : Fin n) :
    vecYNat (0 : ParikhVec (ocaAlphaCard n)) i j = 0 := by
  unfold vecYNat; by_cases h : i.val < j.val <;> simp [h]

/-- `vecYNat` scales with `HSMul.hSMul`. -/
@[simp] theorem vecYNat_smul {n : Nat} (c : Nat) (v : ParikhVec (ocaAlphaCard n)) (i j : Fin n) :
    vecYNat (HSMul.hSMul c v) i j = c * vecYNat v i j := by
  unfold vecYNat; by_cases h : i.val < j.val
  . simp only [h, dite_true, Pi.smul_apply, Nat.nsmul_eq_mul]
  . simp only [h, dite_false, mul_zero]

/-- `vecYNat v i j` is `0` whenever `j.val <= i.val`. -/
theorem vecYNat_of_not_lt {n : Nat} (v : ParikhVec (ocaAlphaCard n)) {i j : Fin n}
    (h : Not (i.val < j.val)) : vecYNat v i j = 0 := by unfold vecYNat; simp only [h, dite_false]

/-- `yOutDeg` is additive. -/
@[simp] theorem yOutDeg_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (i : Fin n) :
    yOutDeg (u + v) i = yOutDeg u i + yOutDeg v i := by unfold yOutDeg; simp [Finset.sum_add_distrib]

/-- `yInDeg` is additive. -/
@[simp] theorem yInDeg_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (j : Fin n) :
    yInDeg (u + v) j = yInDeg u j + yInDeg v j := by unfold yInDeg; simp [Finset.sum_add_distrib]

/-- `yIncident` is additive. -/
@[simp] theorem yIncident_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (i : Fin n) :
    yIncident (u + v) i = yIncident u i + yIncident v i := by unfold yIncident; rw [yInDeg_add, yOutDeg_add]; ring

/-- `cutCount` is additive. -/
@[simp] theorem cutCount_add {n : Nat} (u v : ParikhVec (ocaAlphaCard n)) (k : Nat) :
    cutCount (u + v) k = cutCount u k + cutCount v k := by
  unfold cutCount
  rw [<- Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [<- Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i.val < k /\ k <= j.val
  . simp only [h.1, h.2, and_self, ite_true, vecYNat_add]
  . simp only [h, ite_false, add_zero]

/-- `cutCount` at `0` is always `0`. -/
@[simp] theorem cutCount_zero {n : Nat} (v : ParikhVec (ocaAlphaCard n)) : cutCount v 0 = 0 :=
  Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by
    have hnot : Not (i.val < 0 /\ 0 <= j.val) := fun h => Nat.not_lt_zero i.val h.1
    simp only [hnot, ite_false]))

/-- `cutCount` at any `k >= n` is `0`. -/
theorem cutCount_of_ge {n : Nat} (v : ParikhVec (ocaAlphaCard n)) {k : Nat} (hk : n <= k) :
    cutCount v k = 0 :=
  Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by
    have hnot : Not (i.val < k /\ k <= j.val) := fun h => by have := j.isLt; linarith
    simp only [hnot, ite_false]))

/-- Every incoming edge to `j` crosses cut `j.val`, so `yInDeg v j <= cutCount v j.val`. -/
theorem yInDeg_le_cutCount {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (j : Fin n) :
    yInDeg v j <= cutCount v j.val := by
  refine finset_sum_le_sum (fun i _ => ?_)
  have hterm : vecYNat v i j <= (if i.val < j.val /\ j.val <= j.val then vecYNat v i j else 0) := by
    by_cases h : i.val < j.val
    . have hb : i.val < j.val /\ j.val <= j.val := And.intro h le_rfl
      simp only [hb.1, hb.2, and_self, ite_true]; exact le_rfl
    . rw [vecYNat_of_not_lt v h]; exact Nat.zero_le _
  exact le_trans hterm (finset_single_le_sum (fun b : Fin n =>
    if i.val < j.val /\ j.val <= b.val then vecYNat v i b else 0) (Finset.mem_univ j))

/-- Every outgoing edge from `i` crosses cut `i.val + 1`, so `yOutDeg v i <= cutCount v (i.val + 1)`. -/
theorem yOutDeg_le_cutCount_succ {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (i : Fin n) :
    yOutDeg v i <= cutCount v (i.val + 1) := by
  have hinner : yOutDeg v i <= (Finset.univ : Finset (Fin n)).sum (fun j =>
      if i.val < i.val + 1 /\ i.val + 1 <= j.val then vecYNat v i j else 0) :=
    finset_sum_le_sum (fun j _ => by
      by_cases h : i.val < j.val
      . have hb : i.val < i.val + 1 /\ i.val + 1 <= j.val := And.intro (Nat.lt_succ_self _) (Nat.succ_le_of_lt h)
        simp only [hb.1, hb.2, and_self, ite_true]; exact le_rfl
      . rw [vecYNat_of_not_lt v h]; exact Nat.zero_le _)
  exact le_trans hinner (finset_single_le_sum (fun a : Fin n =>
    (Finset.univ : Finset (Fin n)).sum fun j =>
      if a.val < i.val + 1 /\ i.val + 1 <= j.val then vecYNat v a j else 0) (Finset.mem_univ i))

/-- Exact pure-`Nat` cut-flow balance identity at vertex `m : Fin n`:
`cutCount v (m.val + 1) + yInDeg v m = cutCount v m.val + yOutDeg v m`. -/
theorem cutCount_step {n : Nat} (v : ParikhVec (ocaAlphaCard n)) (m : Fin n) :
    cutCount v (m.val + 1) + yInDeg v m = cutCount v m.val + yOutDeg v m := by
  have h_in : yInDeg v m = (Finset.univ : Finset (Fin n)).sum fun i =>
      (Finset.univ : Finset (Fin n)).sum fun j => if j = m then vecYNat v i j else 0 :=
    Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_ite_eq']; simp)
  have h_out : yOutDeg v m = (Finset.univ : Finset (Fin n)).sum fun i =>
      (Finset.univ : Finset (Fin n)).sum fun j => if i = m then vecYNat v i j else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_ite_eq']; simp)
  rw [h_in, h_out]; unfold cutCount
  rw [<- Finset.sum_add_distrib, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [<- Finset.sum_add_distrib, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hij : i.val < j.val
  . rcases lt_trichotomy i.val m.val with him | him | him
    . rcases lt_trichotomy j.val m.val with hjm | hjm | hjm
      . have h1 : Not (i.val < m.val + 1 /\ m.val + 1 <= j.val) := fun h => by linarith
        have h2 : Not (j = m) := fun h => by rw [h] at hjm; exact lt_irrefl _ hjm
        have h3 : Not (i.val < m.val /\ m.val <= j.val) := fun h => by linarith
        have h4 : Not (i = m) := fun h => by rw [h] at him; exact lt_irrefl _ him
        simp only [h1, h2, h3, h4, ite_false]
      . have hjm' : j = m := Fin.ext hjm; subst hjm'
        have h1 : Not (i.val < j.val + 1 /\ j.val + 1 <= j.val) := fun h => by linarith
        have h3 : i.val < j.val /\ j.val <= j.val := And.intro him le_rfl
        have h4 : Not (i = j) := fun h => by rw [h] at him; exact lt_irrefl _ him
        simp only [h1, h3.1, h3.2, and_self, h4, ite_true, ite_false, zero_add, add_zero]
      . have h1 : i.val < m.val + 1 /\ m.val + 1 <= j.val :=
          And.intro (Nat.lt_trans him (Nat.lt_succ_self _)) (Nat.succ_le_of_lt hjm)
        have h2 : Not (j = m) := fun h => by rw [h] at hjm; exact lt_irrefl _ hjm
        have h3 : i.val < m.val /\ m.val <= j.val := And.intro him (Nat.le_of_lt hjm)
        have h4 : Not (i = m) := fun h => by rw [h] at him; exact lt_irrefl _ him
        simp only [h1.1, h1.2, h3.1, h3.2, and_self, h2, h4, ite_true, ite_false]
    . have him' : i = m := Fin.ext him; subst him'
      have h1 : i.val < i.val + 1 /\ i.val + 1 <= j.val := And.intro (Nat.lt_succ_self _) (Nat.succ_le_of_lt hij)
      have h2 : Not (j = i) := fun h => by rw [h] at hij; exact lt_irrefl _ hij
      have h3 : Not (i.val < i.val /\ i.val <= j.val) := fun h => lt_irrefl _ h.1
      simp only [h1.1, h1.2, and_self, h2, h3, ite_true, ite_false, zero_add, add_zero]
    . have hjm : m.val < j.val := Nat.lt_trans him hij
      have h1 : Not (i.val < m.val + 1 /\ m.val + 1 <= j.val) := fun h => by linarith
      have h2 : Not (j = m) := fun h => by rw [h] at hjm; exact lt_irrefl _ hjm
      have h3 : Not (i.val < m.val /\ m.val <= j.val) := fun h => by linarith
      have h4 : Not (i = m) := fun h => by rw [h] at him; exact lt_irrefl _ him
      simp only [h1, h2, h3, h4, ite_false]
  . rw [vecYNat_of_not_lt v hij]; simp only [ite_self]

/-- `vecYNat` of a single `aSym` unit vector is `0`. -/
@[simp] theorem vecYNat_singleVec_aSym {n : Nat} (a i j : Fin n) :
    vecYNat (singleVec (ocaSymToFin n (OCASym.aSym a))) i j = 0 := by
  unfold vecYNat; by_cases h : i.val < j.val
  . simp only [h, dite_true]; exact singleVec_ne (fun heq => by cases ocaSymToFin_injective n heq)
  . simp only [h, dite_false]

/-- `vecX` of a single `aSym` unit vector. -/
theorem vecX_singleVec_aSym {n : Nat} (a i : Fin n) :
    vecX (singleVec (ocaSymToFin n (OCASym.aSym a))) i = if i = a then 1 else 0 := by
  unfold vecX; by_cases h : i = a
  . subst h; simp only [ite_true, singleVec_self]
  . simp only [h, ite_false]; exact singleVec_ne (fun heq => h (by cases ocaSymToFin_injective n heq; rfl))

/-- `vecX` of a single `cSym` unit vector is `0`. -/
@[simp] theorem vecX_singleVec_cSym {n : Nat} (i j : Fin n) (hij : i.val < j.val) (k : Fin n) :
    vecX (singleVec (ocaSymToFin n (OCASym.cSym i j hij))) k = 0 :=
  singleVec_ne (fun heq => by cases ocaSymToFin_injective n heq)

/-- `vecYNat` of a single `cSym` unit vector. -/
theorem vecYNat_singleVec_cSym {n : Nat} (i j : Fin n) (hij : i.val < j.val) (a b : Fin n) :
    vecYNat (singleVec (ocaSymToFin n (OCASym.cSym i j hij))) a b =
      if a = i /\ b = j then 1 else 0 := by
  unfold vecYNat; by_cases hab : a.val < b.val
  . simp only [hab, dite_true]
    by_cases h : a = i /\ b = j
    . cases h with | intro ha hb => subst ha; subst hb; simp only [and_self, ite_true, singleVec_self]
    . simp only [h, ite_false]
      exact singleVec_ne (fun heq => h (by cases ocaSymToFin_injective n heq; exact And.intro rfl rfl))
  . simp only [hab, dite_false]
    have hnot : Not (a = i /\ b = j) := fun h => by
      cases h with | intro ha hb => subst ha; subst hb; exact hab hij
    simp only [hnot, ite_false]

/-- Alternating sign `(-1)^i`: `+1` on even indices, `-1` on odd indices. -/
def altSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

/-- Prefix alternating sum `sum_{i < m} (-1)^i * x_i` over `i : Fin n`. -/
def prefixBalance {n : Nat} (x : Fin n -> Nat) (m : Nat) : Int :=
  ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m).sum fun i => altSign i.val * (x i : Int)

/-- `prefixBalance x 0 = 0`. -/
@[simp] theorem prefixBalance_zero {n : Nat} (x : Fin n -> Nat) : prefixBalance x 0 = 0 := by
  unfold prefixBalance
  have hemp : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < 0) =
      EmptyCollection.emptyCollection := by ext i; simp
  rw [hemp, Finset.sum_empty]

/-- Step identity for `prefixBalance` at `m : Fin n`. -/
theorem prefixBalance_succ {n : Nat} (x : Fin n -> Nat) (m : Fin n) :
    prefixBalance x (m.val + 1) = prefixBalance x m.val + altSign m.val * (x m : Int) := by
  unfold prefixBalance
  have hfilt : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m.val + 1) =
      insert m ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    . intro h; cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with
      | inl heq => exact Or.inl (Fin.ext heq)
      | inr hlt => exact Or.inr hlt
    . intro h; rcases h with rfl | hlt
      . exact Nat.lt_succ_self _
      . exact Nat.lt_trans hlt (Nat.lt_succ_self _)
  have hnot : Not (Membership.mem ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m.val) m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_irrefl m.val
  rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- `prefixBalance` is additive in `x`. -/
theorem prefixBalance_add {n : Nat} (x y : Fin n -> Nat) (m : Nat) :
    prefixBalance (fun i => x i + y i) m = prefixBalance x m + prefixBalance y m := by
  unfold prefixBalance; rw [<- Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)

/-- `prefixBalance` scales by `c : Nat`. -/
theorem prefixBalance_mul {n : Nat} (c : Nat) (x : Fin n -> Nat) (m : Nat) :
    prefixBalance (fun i => c * x i) m = (c : Int) * prefixBalance x m := by
  unfold prefixBalance; rw [finset_mul_sum_int]
  exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)

/-- `prefixBalance` on a single indicator `if i = p then 1 else 0`. -/
theorem prefixBalance_single {n : Nat} (p : Fin n) (m : Nat) :
    prefixBalance (fun i : Fin n => if i = p then 1 else 0) m =
      if p.val < m then altSign p.val else 0 := by
  unfold prefixBalance
  have hc : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m).sum
      (fun i => altSign i.val * ((if i = p then 1 else 0 : Nat) : Int)) =
      ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m).sum
        (fun i => if i = p then altSign p.val else 0) :=
    Finset.sum_congr rfl (fun i _ => by
      by_cases hi : i = p
      . subst hi; simp only [ite_true, Nat.cast_one, mul_one]
      . simp only [hi, ite_false, Nat.cast_zero, mul_zero])
  rw [hc, Finset.sum_ite_eq']
  by_cases hlt : p.val < m
  . have hm : Membership.mem ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m) p :=
      Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hlt)
    simp only [hm, hlt, ite_true]
  . have hnm : Not (Membership.mem ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m) p) :=
      fun hm => hlt (Finset.mem_filter.mp hm).2
    simp only [hnm, hlt, ite_false]

/-- The balanced cone `K_n`: total alternating sum is `0` and every prefix sum is `>= 0`. -/
def InBalancedCone (n : Nat) (x : Fin n -> Nat) : Prop :=
  prefixBalance x n = 0 /\ forall m : Nat, m <= n -> 0 <= prefixBalance x m

/-- List of consecutive pairs `[(a_0, a_1), (a_1, a_2), ...]` of a list. -/
def consecPairs {alpha : Type} : List alpha -> List (Prod alpha alpha)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecPairs (b :: rest)

private theorem mem_consecPairs_left {alpha : Type} {vs : List alpha} {a b : alpha}
    (hm : Membership.mem (consecPairs vs) (a, b)) : Membership.mem vs a := by
  induction vs with
  | nil => cases hm
  | cons x rest ih =>
    cases rest with
    | nil => cases hm
    | cons y tail =>
      rcases List.mem_cons.mp hm with heq | hrest
      . injection heq with h1 _; rw [h1]; exact List.mem_cons_self
      . exact List.mem_cons_of_mem x (ih hrest)

private theorem mem_consecPairs_right {alpha : Type} {vs : List alpha} {a b : alpha}
    (hm : Membership.mem (consecPairs vs) (a, b)) : Membership.mem vs b := by
  induction vs with
  | nil => cases hm
  | cons x rest ih =>
    cases rest with
    | nil => cases hm
    | cons y tail =>
      rcases List.mem_cons.mp hm with heq | hrest
      . injection heq with _ h2; rw [h2]; exact List.mem_cons_of_mem x List.mem_cons_self
      . exact List.mem_cons_of_mem x (ih hrest)

private theorem mem_consecPairs_lt {n : Nat} {vs : List (Fin n)}
    (hp : vs.Pairwise fun a b => a.val < b.val) {i j : Fin n}
    (hm : Membership.mem (consecPairs vs) (i, j)) : i.val < j.val := by
  induction vs with
  | nil => cases hm
  | cons a rest ih =>
    cases rest with
    | nil => cases hm
    | cons b tail =>
      rcases List.mem_cons.mp hm with heq | htail
      . injection heq with hi hj; subst hi; subst hj
        exact (List.pairwise_cons.mp hp).1 j List.mem_cons_self
      . exact ih (List.pairwise_cons.mp hp).2 htail

private theorem mem_vs_has_adj_pair {alpha : Type} {vs : List alpha} {x : alpha}
    (hmem : Membership.mem vs x) (hnsing : Not (vs = [x])) :
    Exists (fun y : alpha =>
      Membership.mem (consecPairs vs) (x, y) \/ Membership.mem (consecPairs vs) (y, x)) := by
  induction vs with
  | nil => cases hmem
  | cons a rest ih =>
    cases rest with
    | nil =>
      rcases List.mem_cons.mp hmem with rfl | hnil
      . exact False.elim (hnsing rfl)
      . cases hnil
    | cons b tail =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      . exact Exists.intro b (Or.inl List.mem_cons_self)
      . rcases List.mem_cons.mp hrest with rfl | ht
        . exact Exists.intro a (Or.inr List.mem_cons_self)
        . have hne' : Not (b :: tail = [x]) := fun hs => by
            injection hs with _ htn; rw [htn] at ht; cases ht
          cases ih hrest hne' with | intro y hy =>
          rcases hy with h1 | h2
          . exact Exists.intro y (Or.inl (List.mem_cons_of_mem (a, b) h1))
          . exact Exists.intro y (Or.inr (List.mem_cons_of_mem (a, b) h2))

/-- Condition `(U1)/(U2)` of Chistikov & Vyalyi (2020), Section 5: `2 <= n` and the `c_{ij}`
multiplicities of `v` are `{0, 1}` indicators of a strictly increasing monotone path from `0` to
`n - 1`. -/
def IsChainVec (n : Nat) (v : ParikhVec (ocaAlphaCard n)) : Prop :=
  Exists (fun hn : 2 <= n => Exists (fun vs : List (Fin n) =>
    vs.Pairwise (fun a b => a.val < b.val) /\
    vs.head? = some (Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)) /\
    vs.getLast? = some (Fin.mk (n - 1)
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (by decide : 0 < 1))) /\
    forall i j : Fin n,
      vecYNat v i j = if Membership.mem (consecPairs vs) (i, j) then 1 else 0))

/-- Set of vertices of `[n]` incident to at least one `c_{ij}` edge of `v`. -/
def chainVerts {n : Nat} (v : ParikhVec (ocaAlphaCard n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i => 1 <= yIncident v i

/-- Under `IsChainVec n v`, every `c_{ij}` edge has multiplicity `<= 1`. -/
theorem isChainVec_edge_le_one {n : Nat} {v : ParikhVec (ocaAlphaCard n)} (hc : IsChainVec n v)
    (i j : Fin n) : vecYNat v i j <= 1 := by
  cases hc with | intro _ h => cases h with | intro vs h =>
  rw [h.2.2.2 i j]; by_cases hm : Membership.mem (consecPairs vs) (i, j) <;> simp [hm]

private theorem consecPairs_cut_unique {n : Nat} :
    forall (vs : List (Fin n)) (a b : Fin n) (k : Nat),
      vs.Pairwise (fun x y => x.val < y.val) ->
      vs.head? = some a -> vs.getLast? = some b -> a.val < k -> k <= b.val ->
      Exists (fun e : Prod (Fin n) (Fin n) =>
        Membership.mem (consecPairs vs) e /\ e.1.val < k /\ k <= e.2.val /\
        forall e' : Prod (Fin n) (Fin n),
          Membership.mem (consecPairs vs) e' -> e'.1.val < k -> k <= e'.2.val -> e' = e) := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons x rest ih =>
    intro a b k hpw hhead hlast hak hkb
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; linarith
    | cons y tail =>
      have hxy : x.val < y.val := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      have htail_ge : forall e' : Prod (Fin n) (Fin n),
          Membership.mem (consecPairs (y :: tail)) e' -> y.val <= e'.1.val := by
        intro e' he'
        rcases List.mem_cons.mp (mem_consecPairs_left he') with rfl | ht
        . exact le_rfl
        . exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 e'.1 ht)
      by_cases hky : k <= y.val
      . refine Exists.intro (x, y) (And.intro List.mem_cons_self (And.intro hak (And.intro hky ?_)))
        intro e' he' h1 _
        rcases List.mem_cons.mp he' with rfl | hrest
        . rfl
        . have := htail_ge e' hrest; linarith
      . have hyk : y.val < k := Nat.lt_of_not_ge hky
        rw [List.getLast?_cons_cons] at hlast
        cases ih y b k (List.pairwise_cons.mp hpw).2 rfl hlast hyk hkb with | intro e he =>
        refine Exists.intro e (And.intro (List.mem_cons_of_mem (x, y) he.1)
          (And.intro he.2.1 (And.intro he.2.2.1 (fun e' he' h1 h2 => ?_))))
        rcases List.mem_cons.mp he' with rfl | hrest
        . linarith
        . exact he.2.2.2 e' hrest h1 h2

/-- Under `IsChainVec n v`, every interior cut `1 <= k <= n - 1` is crossed by exactly `1` edge. -/
theorem isChainVec_cutCount_eq_one {n : Nat} {v : ParikhVec (ocaAlphaCard n)} (hc : IsChainVec n v)
    {k : Nat} (hk1 : 1 <= k) (hkn : k <= n - 1) : cutCount v k = 1 := by
  cases hc with | intro hn h => cases h with | intro vs h =>
  cases h with | intro hpw h => cases h with | intro hhead h => cases h with | intro hlast hy =>
  cases consecPairs_cut_unique vs _ _ k hpw hhead hlast (by dsimp only; linarith) (by dsimp only; exact hkn) with
  | intro e he =>
  unfold cutCount
  have hcongr : (Finset.univ : Finset (Fin n)).sum (fun i =>
      (Finset.univ : Finset (Fin n)).sum fun j => if i.val < k /\ k <= j.val then vecYNat v i j else 0) =
      (Finset.univ : Finset (Fin n)).sum (fun i => if i = e.1 then 1 else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i = e.1
    . subst hi; simp only [ite_true]
      have h2 : (Finset.univ : Finset (Fin n)).sum (fun j =>
          if e.1.val < k /\ k <= j.val then vecYNat v e.1 j else 0) =
          (Finset.univ : Finset (Fin n)).sum (fun j => if j = e.2 then 1 else 0) :=
        Finset.sum_congr rfl (fun j _ => by
          by_cases hj : j = e.2
          . subst hj; rw [hy e.1 e.2]
            simp only [he.1, he.2.1, he.2.2.1, and_self, ite_true]
          . simp only [hj, ite_false]
            by_cases hcut : e.1.val < k /\ k <= j.val
            . simp only [hcut.1, hcut.2, and_self, ite_true, hy e.1 j]
              have hnot : Not (Membership.mem (consecPairs vs) (e.1, j)) := fun hm =>
                hj (congrArg Prod.snd (he.2.2.2 (e.1, j) hm hcut.1 hcut.2))
              simp only [hnot, ite_false]
            . simp only [hcut, ite_false])
      rw [h2, Finset.sum_ite_eq']; simp
    . simp only [hi, ite_false]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hcut : i.val < k /\ k <= j.val
      . simp only [hcut.1, hcut.2, and_self, ite_true, hy i j]
        have hnot : Not (Membership.mem (consecPairs vs) (i, j)) := fun hm =>
          hi (congrArg Prod.fst (he.2.2.2 (i, j) hm hcut.1 hcut.2))
        simp only [hnot, ite_false]
      . simp only [hcut, ite_false]
  rw [hcongr, Finset.sum_ite_eq']; simp

/-- Characterization of `chainVerts v` for a chain path `vs`: `j in chainVerts v <-> j in vs`. -/
theorem chainVerts_iff_mem_path {n : Nat} (hn : 2 <= n) {v : ParikhVec (ocaAlphaCard n)}
    {vs : List (Fin n)} (hhead : vs.head? = some (Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)))
    (hlast : vs.getLast? = some (Fin.mk (n - 1)
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (by decide : 0 < 1))))
    (hy : forall i j : Fin n, vecYNat v i j = if Membership.mem (consecPairs vs) (i, j) then 1 else 0)
    (j : Fin n) : Membership.mem (chainVerts v) j <-> Membership.mem vs j := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hsub := Nat.sub_add_cancel hnpos
  constructor
  . intro hcv
    have hinc : 1 <= yInDeg v j + yOutDeg v j := (Finset.mem_filter.mp hcv).2
    apply Classical.byContradiction; intro hnj
    have hin0 : yInDeg v j = 0 := Finset.sum_eq_zero (fun a _ => by
      rw [hy a j]; have hn : Not (Membership.mem (consecPairs vs) (a, j)) :=
        fun hm => hnj (mem_consecPairs_right hm)
      simp only [hn, ite_false])
    have hout0 : yOutDeg v j = 0 := Finset.sum_eq_zero (fun b _ => by
      rw [hy j b]; have hn : Not (Membership.mem (consecPairs vs) (j, b)) :=
        fun hm => hnj (mem_consecPairs_left hm)
      simp only [hn, ite_false])
    linarith
  . intro hmj
    refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
    unfold yIncident
    have hnsing : Not (vs = [j]) := fun hs => by
      rw [hs] at hhead hlast
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      have h0 := congrArg Fin.val hhead; have hl := congrArg Fin.val hlast
      dsimp only at h0 hl; linarith
    cases mem_vs_has_adj_pair hmj hnsing with | intro k hk =>
    rcases hk with h1 | h2
    . have h := finset_single_le_sum (fun b => vecYNat v j b) (Finset.mem_univ k)
      rw [hy j k] at h; simp only [h1, ite_true] at h
      change 1 <= yOutDeg v j at h; linarith
    . have h := finset_single_le_sum (fun a => vecYNat v a j) (Finset.mem_univ k)
      rw [hy k j] at h; simp only [h2, ite_true] at h
      change 1 <= yInDeg v j at h; linarith

/-- The universal one-counter set `U_n` of Chistikov & Vyalyi (2020), Section 5:
`(U1)/(U2)` monotone chain, `(U3)` balanced cone `K_n`, and `(U4)` compatibility
(`x_j > 0 -> j in chainVerts v`). -/
def InUniversalOCASet (n : Nat) (v : ParikhVec (ocaAlphaCard n)) : Prop :=
  2 <= n /\
  IsChainVec n v /\
  InBalancedCone n (vecX v) /\
  forall j : Fin n, 0 < vecX v j -> Membership.mem (chainVerts v) j

/-- One-step counter update `{-1, 0, +1}` for a one-way one-counter automaton. -/
inductive CounterDelta where
  | dec : CounterDelta
  | zero : CounterDelta
  | inc : CounterDelta
  deriving DecidableEq

/-- Integer value of a `CounterDelta`. -/
def CounterDelta.toInt : CounterDelta -> Int
  | CounterDelta.dec => -1
  | CounterDelta.zero => 0
  | CounterDelta.inc => 1

/-- Configuration `(state, cnt)` of a one-way one-counter automaton with non-negative counter. -/
structure OCACfg (Q : Type) where
  -- Control state.
  state : Q
  -- Non-negative counter value.
  cnt : Nat

/-- Standalone one-way one-counter automaton (`OneWayOCA`) with non-negative counter updates
and explicit zero-counter acceptance (`c_end.cnt = 0`), contrasting with zero-test-free
one-counter nets whose acceptance ignores counter value. -/
structure OneWayOCA (Q alpha : Type) where
  -- Initial control state.
  start : Q
  -- Transition predicate `q --(a, d)--> q'`.
  step : Q -> alpha -> CounterDelta -> Q -> Bool
  -- Accepting control-state predicate.
  accept : Q -> Bool

namespace OneWayOCA

variable {Q alpha : Type}

/-- Reachability relation of `OneWayOCA` enforcing non-negative counter values at every step. -/
def reaches (M : OneWayOCA Q alpha) : OCACfg Q -> List alpha -> OCACfg Q -> Prop
  | c1, [], c2 => c1 = c2
  | c1, a :: w, c2 =>
    Exists (fun d : CounterDelta => Exists (fun cm : OCACfg Q =>
      M.step c1.state a d cm.state = true /\
      (c1.cnt : Int) + d.toInt = (cm.cnt : Int) /\
      M.reaches cm w c2))

/-- `M` accepts `w` iff it reaches an accepting control state with counter `0` from `(start, 0)`. -/
def accepts (M : OneWayOCA Q alpha) (w : List alpha) : Prop :=
  Exists (fun qf : Q => M.accept qf = true /\
    M.reaches { state := M.start, cnt := 0 } w { state := qf, cnt := 0 })

/-- Reachability composes under list concatenation. -/
theorem reaches_append (M : OneWayOCA Q alpha) (c1 c2 c3 : OCACfg Q) (u v : List alpha)
    (hu : M.reaches c1 u c2) (hv : M.reaches c2 v c3) : M.reaches c1 (u ++ v) c3 := by
  induction u generalizing c1 with
  | nil => cases hu; exact hv
  | cons a u ih =>
    cases hu with | intro d hm => cases hm with | intro cm hm =>
    exact Exists.intro d (Exists.intro cm (And.intro hm.1 (And.intro hm.2.1 (ih cm hm.2.2))))

end OneWayOCA

/-- The `(n + 2)`-state one-way one-counter automaton recognizing a language with Parikh image
`U_n` (active states `0 .. n - 1` plus two padded states matching the `n + 2` state count). -/
def universalOCA (n : Nat) (_hn : 2 <= n) : OneWayOCA (Fin (n + 2)) (Fin (ocaAlphaCard n)) where
  start := Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_left 2 n))
  accept := fun q => decide (q.val = n - 1)
  step := fun q a d q' =>
    match finToOCASym n a with
    | OCASym.aSym i =>
      decide (q.val = i.val /\ q'.val = i.val /\
        d = (if i.val % 2 = 0 then CounterDelta.inc else CounterDelta.dec))
    | OCASym.cSym i j _ =>
      decide (q.val = i.val /\ q'.val = j.val /\ d = CounterDelta.zero)

/-- Exact state count of `universalOCA n hn` is `n + 2`. -/
theorem universalOCA_state_card (n : Nat) (_hn : 2 <= n) :
    Fintype.card (Fin (n + 2)) = n + 2 := Fintype.card_fin (n + 2)

private theorem universalOCA_reaches_rep_aSym (n : Nat) (hn : 2 <= n) (i : Fin n) :
    forall (k c1 c2 : Nat),
      (c1 : Int) + altSign i.val * (k : Int) = (c2 : Int) ->
      (universalOCA n hn).reaches
        { state := Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c1 }
        (List.replicate k (ocaSymToFin n (OCASym.aSym i)))
        { state := Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c2 } := by
  intro k; induction k with
  | zero => intro c1 c2 h; simp only [Nat.cast_zero, mul_zero, add_zero, Int.ofNat_inj] at h; subst h; rfl
  | succ k ih =>
    intro c1 c2 h; rw [List.replicate_succ]
    by_cases hev : i.val % 2 = 0
    . have hs : altSign i.val = 1 := by unfold altSign; simp only [hev, ite_true]
      rw [hs] at h
      refine Exists.intro CounterDelta.inc (Exists.intro
        { state := Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c1 + 1 }
        (And.intro (by simp only [universalOCA, finToOCASym_ocaSymToFin, hev, ite_true, and_self, decide_true])
          (And.intro (by simp [CounterDelta.toInt])
            (ih (c1 + 1) c2 (by rw [hs]; push_cast at h; push_cast; linarith)))))
    . have hs : altSign i.val = -1 := by unfold altSign; simp only [hev, ite_false]
      rw [hs] at h
      have hc1_pos : 1 <= c1 := Int.ofNat_le.mp (by
        have hle := Int.natCast_nonneg c2; have hk0 := Int.natCast_nonneg k; push_cast at h
        have h1 : (1 : Int) <= (c1 : Int) := by linarith
        exact h1)
      have hsubI : ((c1 - 1 : Nat) : Int) + 1 = (c1 : Int) := by exact_mod_cast Nat.sub_add_cancel hc1_pos
      refine Exists.intro CounterDelta.dec (Exists.intro
        { state := Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c1 - 1 }
        (And.intro (by simp only [universalOCA, finToOCASym_ocaSymToFin, hev, ite_false, and_self, decide_true])
          (And.intro (by simp only [CounterDelta.toInt]; linarith)
            (ih (c1 - 1) c2 (by rw [hs]; push_cast at h; linarith)))))

private def chainWordAux (n : Nat) (v : ParikhVec (ocaAlphaCard n)) :
    List (Fin n) -> List (Fin (ocaAlphaCard n))
  | [] => []
  | [u] => List.replicate (vecX v u) (ocaSymToFin n (OCASym.aSym u))
  | u :: w :: rest =>
    if h : u.val < w.val then
      List.replicate (vecX v u) (ocaSymToFin n (OCASym.aSym u)) ++
      [ocaSymToFin n (OCASym.cSym u w h)] ++ chainWordAux n v (w :: rest)
    else []

private theorem universalOCA_chainWord_reaches (n : Nat) (hn : 2 <= n)
    (v : ParikhVec (ocaAlphaCard n)) (hbal : InBalancedCone n (vecX v)) :
    forall (vs : List (Fin n)) (u : Fin n) (c1 : Nat),
      vs.Pairwise (fun a b => a.val < b.val) -> vs.head? = some u ->
      vs.getLast? =
        some (Fin.mk (n - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (by decide : 0 < 1))) ->
      (forall j : Fin n, u.val <= j.val -> Not (Membership.mem vs j) -> vecX v j = 0) ->
      (c1 : Int) = prefixBalance (vecX v) u.val ->
      (universalOCA n hn).reaches
        { state := Fin.mk u.val (Nat.lt_trans u.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c1 }
        (chainWordAux n v vs)
        { state := Fin.mk (n - 1) (Nat.lt_trans (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
            (by decide : 0 < 1)) (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := 0 } := by
  intro vs; have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn; have hsub := Nat.sub_add_cancel hnpos
  induction vs with
  | nil => intro _ _ _ hh; simp at hh
  | cons a rest ih =>
    intro u c1 hpw hhead hlast hcompat hc1
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; simp only [chainWordAux]
      let uLast : Fin n := Fin.mk (n - 1) (Nat.sub_lt hnpos (by decide : 0 < 1))
      refine universalOCA_reaches_rep_aSym n hn uLast (vecX v uLast) c1 0 ?_
      have hstep := prefixBalance_succ (vecX v) uLast
      dsimp only [uLast] at hstep hc1; dsimp only [uLast]
      rw [hsub, hbal.1] at hstep; simp only [Nat.cast_zero]; linarith
    | cons b tail =>
      have hab : a.val < b.val := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      simp only [chainWordAux, hab, dite_true]
      let c_mid := (prefixBalance (vecX v) (a.val + 1)).toNat
      have hc_mid : (c_mid : Int) = prefixBalance (vecX v) (a.val + 1) :=
        Int.toNat_of_nonneg (hbal.2 (a.val + 1) (Nat.succ_le_of_lt a.isLt))
      have h1 := universalOCA_reaches_rep_aSym n hn a (vecX v a) c1 c_mid
        (by have := prefixBalance_succ (vecX v) a; linarith)
      have h2 : (universalOCA n hn).reaches
          { state := Fin.mk a.val (Nat.lt_trans a.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c_mid }
          [ocaSymToFin n (OCASym.cSym a b hab)]
          { state := Fin.mk b.val (Nat.lt_trans b.isLt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), cnt := c_mid } :=
        Exists.intro CounterDelta.zero (Exists.intro _ (And.intro
          (by simp only [universalOCA, finToOCASym_ocaSymToFin, and_self, decide_true])
          (And.intro (by simp [CounterDelta.toInt]) rfl)))
      have hbal_b : prefixBalance (vecX v) b.val = prefixBalance (vecX v) (a.val + 1) := by
        unfold prefixBalance; symm
        refine Finset.sum_subset (fun i hi => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
          (Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (Nat.succ_le_of_lt hab)))) (fun j hj hnj => ?_)
        have hja : a.val + 1 <= j.val :=
          Nat.le_of_not_lt (fun h => hnj (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h)))
        have hjb : j.val < b.val := (Finset.mem_filter.mp hj).2
        rw [hcompat j (by linarith) (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hrest
          . linarith
          . rcases List.mem_cons.mp hrest with rfl | ht
            . exact lt_irrefl _ hjb
            . exact lt_irrefl _ (Nat.lt_trans hjb
                ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 j ht)))]; simp
      have h3 := ih b c_mid (List.pairwise_cons.mp hpw).2 rfl
        (by rw [List.getLast?_cons_cons] at hlast; exact hlast)
        (fun j hjb hnm => hcompat j (Nat.le_trans (Nat.le_of_lt hab) hjb) (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hrest
          . exact lt_irrefl _ (Nat.lt_of_lt_of_le hab hjb)
          . exact hnm hrest)) (by rw [hc_mid, hbal_b])
      exact OneWayOCA.reaches_append _ _ _ _ _ _ (OneWayOCA.reaches_append _ _ _ _ _ _ h1 h2) h3

private theorem chainWordAux_parikh (n : Nat) (v : ParikhVec (ocaAlphaCard n))
    (vs : List (Fin n)) (hpw : vs.Pairwise (fun a b => a.val < b.val))
    (hxz : forall i : Fin n, Not (Membership.mem vs i) -> vecX v i = 0)
    (hy : forall i j : Fin n, vecYNat v i j = if Membership.mem (consecPairs vs) (i, j) then 1 else 0) :
    parikhVec (chainWordAux n v vs) = v := by
  have hcount : forall (ws : List (Fin n)), ws.Pairwise (fun a b => a.val < b.val) ->
      (forall i : Fin n, vecX (parikhVec (chainWordAux n v ws)) i = if Membership.mem ws i then vecX v i else 0) /\
      (forall i j : Fin n, vecYNat (parikhVec (chainWordAux n v ws)) i j =
        if Membership.mem (consecPairs ws) (i, j) then 1 else 0) := by
    intro ws; induction ws with
    | nil => intro _; exact And.intro (fun _ => by simp [chainWordAux]) (fun _ _ => by simp [chainWordAux, consecPairs])
    | cons a rest ih =>
      intro hpw'
      cases rest with
      | nil =>
        refine And.intro (fun i => ?_) (fun i j => by
          simp only [chainWordAux, consecPairs, List.not_mem_nil, ite_false, parikhVec_replicate,
            vecYNat_smul, vecYNat_singleVec_aSym, mul_zero])
        simp only [chainWordAux, parikhVec_replicate, vecX_smul, vecX_singleVec_aSym, List.mem_singleton]
        by_cases hia : i = a
        . subst hia; simp only [ite_true, mul_one]
        . simp only [hia, ite_false, mul_zero]
      | cons b tail =>
        have hab : a.val < b.val := (List.pairwise_cons.mp hpw').1 b List.mem_cons_self
        have hih := ih (List.pairwise_cons.mp hpw').2
        have hna : Not (Membership.mem (b :: tail) a) := fun hm => lt_irrefl _ ((List.pairwise_cons.mp hpw').1 a hm)
        refine And.intro (fun i => ?_) (fun i j => ?_)
        . simp only [chainWordAux, hab, dite_true, parikhVec_append, parikhVec_replicate, parikhVec_singleton,
            vecX_add, vecX_smul, vecX_singleVec_aSym, vecX_singleVec_cSym, add_zero, hih.1 i]
          by_cases hia : i = a
          . subst hia; simp only [ite_true, mul_one, hna, ite_false, add_zero, List.mem_cons_self]
          . simp only [hia, ite_false, mul_zero, zero_add, List.mem_cons, false_or]
        . simp only [chainWordAux, hab, dite_true, parikhVec_append, parikhVec_replicate, parikhVec_singleton,
            vecYNat_add, vecYNat_smul, vecYNat_singleVec_aSym, mul_zero, zero_add, vecYNat_singleVec_cSym,
            hih.2 i j, consecPairs, List.mem_cons]
          by_cases heq : i = a /\ j = b
          . cases heq with | intro ha hb =>
            subst ha; subst hb
            have hnp : Not (Membership.mem (consecPairs (j :: tail)) (i, j)) := fun hm => hna (mem_consecPairs_left hm)
            simp only [and_self, ite_true, hnp, ite_false, add_zero, true_or]
          . have hneq : Not ((i, j) = (a, b)) := fun h => by injection h with h1 h2; exact heq (And.intro h1 h2)
            simp only [heq, hneq, ite_false, zero_add, false_or]
  have hres := hcount vs hpw
  ext k; rw [<- ocaSymToFin_finToOCASym n k]
  cases hsym : finToOCASym n k with
  | aSym i =>
    change vecX (parikhVec (chainWordAux n v vs)) i = vecX v i; rw [hres.1 i]
    by_cases hm : Membership.mem vs i
    . simp only [hm, ite_true]
    . simp only [hm, ite_false]; exact (hxz i hm).symm
  | cSym i j hij =>
    have h1 : parikhVec (chainWordAux n v vs) (ocaSymToFin n (OCASym.cSym i j hij)) =
        vecYNat (parikhVec (chainWordAux n v vs)) i j := by unfold vecYNat; simp only [hij, dite_true]
    have h2 : v (ocaSymToFin n (OCASym.cSym i j hij)) = vecYNat v i j := by unfold vecYNat; simp only [hij, dite_true]
    rw [h1, h2, hres.2 i j, hy i j]

private theorem universalOCA_reaches_to_path (n : Nat) (hn : 2 <= n) :
    forall (w : List (Fin (ocaAlphaCard n))) (c1 c2 : OCACfg (Fin (n + 2))) (hc1 : c1.state.val < n),
      (universalOCA n hn).reaches c1 w c2 ->
      Exists (fun hc2 : c2.state.val < n => Exists (fun vs : List (Fin n) =>
        vs.Pairwise (fun a b => a.val < b.val) /\
        vs.head? = some (Fin.mk c1.state.val hc1) /\ vs.getLast? = some (Fin.mk c2.state.val hc2) /\
        (forall i j : Fin n, vecYNat (parikhVec w) i j = if Membership.mem (consecPairs vs) (i, j) then 1 else 0) /\
        (forall i : Fin n, 0 < vecX (parikhVec w) i -> Membership.mem vs i) /\
        (c1.cnt : Int) + prefixBalance (vecX (parikhVec w)) n = (c2.cnt : Int) /\
        (forall m : Nat, m <= n -> 0 <= (c1.cnt : Int) + prefixBalance (vecX (parikhVec w)) m))) := by
  intro w; induction w with
  | nil =>
    intro c1 c2 hc1 hreach; cases hreach
    have hpb0 : forall m : Nat, prefixBalance (vecX (0 : ParikhVec (ocaAlphaCard n))) m = 0 := fun m => by
      unfold prefixBalance; simp
    exact Exists.intro hc1 (Exists.intro [Fin.mk c1.state.val hc1]
      (And.intro (by simp) (And.intro rfl (And.intro rfl (And.intro (fun _ _ => by simp [consecPairs])
      (And.intro (fun _ hi => by simp at hi) (And.intro (by simp [hpb0]) (fun m _ => by simp [hpb0]))))))))
  | cons a w' ih =>
    intro c1 c2 hc1 hreach
    cases hreach with | intro d hm => cases hm with | intro cm hm =>
    cases hm with | intro hstep hm => cases hm with | intro hcnt hrest =>
    have hka := ocaSymToFin_finToOCASym n a
    cases hsym : finToOCASym n a with
    | aSym p =>
      simp only [universalOCA, hsym, decide_eq_true_eq] at hstep
      cases hstep with | intro hq1 hst => cases hst with | intro hqm hd =>
      have ha_eq : a = ocaSymToFin n (OCASym.aSym p) := by rw [<- hka, hsym]
      have hcm_lt : cm.state.val < n := by rw [hqm]; exact p.isLt
      cases ih cm c2 hcm_lt hrest with | intro hc2 hvs => cases hvs with | intro vs hvs =>
      cases hvs with | intro hpw hvs => cases hvs with | intro hhead hvs =>
      cases hvs with | intro hlast hvs => cases hvs with | intro hy hvs =>
      cases hvs with | intro hsupp hvs => cases hvs with | intro hbal hpre =>
      have hv_eq : parikhVec (a :: w') = singleVec (ocaSymToFin n (OCASym.aSym p)) + parikhVec w' := by
        rw [parikhVec_cons, ha_eq]
      have hd_int : d.toInt = altSign p.val := by
        rw [hd]; unfold altSign; by_cases hev : p.val % 2 = 0 <;> simp [hev, CounterDelta.toInt]
      have hpb : forall m : Nat, prefixBalance (vecX (parikhVec (a :: w'))) m =
          (if p.val < m then altSign p.val else 0) + prefixBalance (vecX (parikhVec w')) m := by
        intro m; rw [hv_eq]
        have hfn : vecX (singleVec (ocaSymToFin n (OCASym.aSym p)) + parikhVec w') =
            fun i => (if i = p then 1 else 0) + vecX (parikhVec w') i := by
          funext i; rw [vecX_add, vecX_singleVec_aSym]
        rw [hfn, prefixBalance_add, prefixBalance_single]
      have hp_mem : Membership.mem vs p := by
        cases vs with
        | nil => simp at hhead
        | cons x _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          have hpx : p = x := (Fin.ext (by have h1 := congrArg Fin.val hhead; dsimp only at h1; rw [h1, hqm])).symm
          rw [hpx]; exact List.mem_cons_self
      refine Exists.intro hc2 (Exists.intro vs (And.intro hpw
        (And.intro (by rw [hhead]; congr 1; exact Fin.ext (by rw [hqm, hq1]))
        (And.intro hlast
        (And.intro (fun i j => by rw [hv_eq, vecYNat_add, vecYNat_singleVec_aSym, zero_add]; exact hy i j)
        (And.intro (fun i hi => ?_)
        (And.intro (by rw [hpb n]; simp only [p.isLt, ite_true]; linarith) (fun m hm => ?_))))))))
      . rw [hv_eq, vecX_add, vecX_singleVec_aSym] at hi
        by_cases hip : i = p
        . rw [hip]; exact hp_mem
        . simp only [hip, ite_false, zero_add] at hi; exact hsupp i hi
      . rw [hpb m]; by_cases hpm : p.val < m
        . simp only [hpm, ite_true]; have := hpre m hm; linarith
        . simp only [hpm, ite_false, zero_add]
          have hpb0 : prefixBalance (vecX (parikhVec w')) m = 0 := Finset.sum_eq_zero (fun i hi => by
            have hilt : i.val < m := (Finset.mem_filter.mp hi).2
            have hxz : vecX (parikhVec w') i = 0 := Nat.le_zero.mp (Classical.byContradiction (fun hgt => by
              have hmi := hsupp i (Nat.lt_of_not_ge hgt)
              have hge_p : p.val <= i.val := by
                cases vs with
                | nil => cases hmi
                | cons x xs =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead
                  have hxp : x.val = p.val := by have h1 := congrArg Fin.val hhead; dsimp only at h1; rw [h1, hqm]
                  rcases List.mem_cons.mp hmi with rfl | hxs
                  . exact le_of_eq hxp.symm
                  . exact Nat.le_of_lt (by rw [<- hxp]; exact (List.pairwise_cons.mp hpw).1 i hxs)
              have hmp := Nat.le_of_not_lt hpm; linarith))
            rw [hxz]; simp)
          rw [hpb0]; exact Int.natCast_nonneg c1.cnt
    | cSym p q hpq =>
      simp only [universalOCA, hsym, decide_eq_true_eq] at hstep
      cases hstep with | intro hq1 hst => cases hst with | intro hqm hd =>
      have ha_eq : a = ocaSymToFin n (OCASym.cSym p q hpq) := by rw [<- hka, hsym]
      have hcm_lt : cm.state.val < n := by rw [hqm]; exact q.isLt
      cases ih cm c2 hcm_lt hrest with | intro hc2 hvs => cases hvs with | intro vs hvs =>
      cases hvs with | intro hpw hvs => cases hvs with | intro hhead hvs =>
      cases hvs with | intro hlast hvs => cases hvs with | intro hy hvs =>
      cases hvs with | intro hsupp hvs => cases hvs with | intro hbal hpre =>
      have hv_eq : parikhVec (a :: w') = singleVec (ocaSymToFin n (OCASym.cSym p q hpq)) + parikhVec w' := by
        rw [parikhVec_cons, ha_eq]
      have hcnt_eq : c1.cnt = cm.cnt := by
        rw [hd] at hcnt; simp only [CounterDelta.toInt, add_zero, Int.ofNat_inj] at hcnt; exact hcnt
      have hvx_eq : vecX (parikhVec (a :: w')) = vecX (parikhVec w') := by
        funext i; rw [hv_eq, vecX_add, vecX_singleVec_cSym, zero_add]
      cases vs with
      | nil => simp at hhead
      | cons b tail =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have hbq : b = q := Fin.ext (by have h1 := congrArg Fin.val hhead; dsimp only at h1; rw [h1, hqm])
        subst hbq
        have hpw' : (p :: b :: tail).Pairwise (fun x y => x.val < y.val) :=
          List.pairwise_cons.mpr (And.intro (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | ht
            . exact hpq
            . exact Nat.lt_trans hpq ((List.pairwise_cons.mp hpw).1 x ht)) hpw)
        have hnp_vs : Not (Membership.mem (b :: tail) p) := fun hm => lt_irrefl _ ((List.pairwise_cons.mp hpw').1 p hm)
        have hpeq : p = Fin.mk c1.state.val hc1 := Fin.ext hq1.symm
        refine Exists.intro hc2 (Exists.intro (p :: b :: tail) (And.intro hpw'
          (And.intro (by simp [hpeq]) (And.intro (by rw [List.getLast?_cons_cons]; exact hlast)
          (And.intro (fun i j => ?_)
          (And.intro (fun i hi => List.mem_cons_of_mem p (hsupp i (by rw [<- hvx_eq]; exact hi)))
          (And.intro (by rw [hvx_eq, hcnt_eq]; exact hbal) (fun m hm => by rw [hvx_eq, hcnt_eq]; exact hpre m hm))))))))
        rw [hv_eq, vecYNat_add, vecYNat_singleVec_cSym, hy i j]; simp only [consecPairs, List.mem_cons]
        by_cases heq : i = p /\ j = b
        . cases heq with | intro hi hj =>
          subst hi; subst hj
          have hnp : Not (Membership.mem (consecPairs (j :: tail)) (i, j)) := fun hm => hnp_vs (mem_consecPairs_left hm)
          simp only [and_self, ite_true, hnp, ite_false, add_zero, true_or]
        . have hneq : Not ((i, j) = (p, b)) := fun h => by injection h with h1 h2; exact heq (And.intro h1 h2)
          simp only [heq, hneq, ite_false, zero_add, false_or]

/-- The Parikh image of the `(n + 2)`-state one-way one-counter automaton `universalOCA n hn`
is identically the universal one-counter set `U_n`. -/
theorem universalOCA_parikh_image (n : Nat) (hn : 2 <= n) (v : ParikhVec (ocaAlphaCard n)) :
    InUniversalOCASet n v <->
      Exists (fun w : List (Fin (ocaAlphaCard n)) => (universalOCA n hn).accepts w /\ parikhVec w = v) := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  constructor
  . intro huv
    cases huv with | intro _ hrest => cases hrest with | intro hchain hrest =>
    cases hrest with | intro hbal hcompat =>
    cases hchain with | intro _ hvs => cases hvs with | intro vs hvs =>
    cases hvs with | intro hpw hvs => cases hvs with | intro hhead hvs => cases hvs with | intro hlast hy =>
    have hxz : forall j : Fin n, Not (Membership.mem vs j) -> vecX v j = 0 := fun j hnj =>
      Nat.le_zero.mp (Classical.byContradiction (fun hgt =>
        hnj ((chainVerts_iff_mem_path hn hhead hlast hy j).mp (hcompat j (Nat.lt_of_not_ge hgt)))))
    refine Exists.intro (chainWordAux n v vs) (And.intro ?_ (chainWordAux_parikh n v vs hpw hxz hy))
    refine Exists.intro (Fin.mk (n - 1)
      (Nat.lt_trans (Nat.sub_lt hnpos (by decide : 0 < 1)) (Nat.lt_add_of_pos_right (by decide : 0 < 2))))
      (And.intro (by simp [universalOCA]) ?_)
    exact universalOCA_chainWord_reaches n hn v hbal vs (Fin.mk 0 hnpos) 0
      hpw hhead hlast (fun j _ hnm => hxz j hnm) (by simp)
  . intro hex
    cases hex with | intro w hw => cases hw with | intro hacc hpar =>
    cases hacc with | intro qf hqf => cases hqf with | intro hacc_qf hreach =>
    simp only [universalOCA, decide_eq_true_eq] at hacc_qf
    cases universalOCA_reaches_to_path n hn w _ _ hnpos hreach with | intro hc2 hvs =>
    cases hvs with | intro vs hvs =>
    cases hvs with | intro hpw hvs => cases hvs with | intro hhead hvs =>
    cases hvs with | intro hlast hvs => cases hvs with | intro hy hvs =>
    cases hvs with | intro hsupp hvs => cases hvs with | intro hbal hpre =>
    rw [<- hpar]
    have hlast' : vs.getLast? = some (Fin.mk (n - 1) (Nat.sub_lt hnpos (by decide : 0 < 1))) := by
      rw [hlast]; congr 1; exact Fin.ext hacc_qf
    refine And.intro hn (And.intro (Exists.intro hn (Exists.intro vs
      (And.intro hpw (And.intro hhead (And.intro hlast' hy)))))
      (And.intro (And.intro (by simp only [Nat.cast_zero, zero_add] at hbal; exact hbal)
        (fun m hm => by have hp := hpre m hm; simp only [Nat.cast_zero, zero_add] at hp; exact hp))
        (fun j hj => (chainVerts_iff_mem_path hn hhead hlast' hy j).mpr (hsupp j hj))))

/-! ## Section 2: Condensation SCC DAG `SCC A` and `Claims 31-37` -/

/-- An `RS59NFA` over `Fin (ocaAlphaCard n)` recognizes a language whose Parikh image is
identically the universal one-counter set `U_n`. -/
def NFAHasUniversalParikhImage {Q : Type} (n : Nat) (A : RS59NFA Q (Fin (ocaAlphaCard n))) : Prop :=
  forall v : ParikhVec (ocaAlphaCard n),
    InUniversalOCASet n v <-> Exists (fun w : List (Fin (ocaAlphaCard n)) => A.accepts w /\ parikhVec w = v)

/-- Explicit transition path in an `RS59NFA` from `q1` to `q2`. -/
inductive NFARun {Q alpha : Type} (A : RS59NFA Q alpha) : Q -> Q -> Type
  | nil (q : Q) : NFARun A q q
  | cons {q1 q2 q3 : Q} (a : alpha) (hstep : A.step q1 a q2 = true) (rest : NFARun A q2 q3) : NFARun A q1 q3

/-- Input word read along an explicit `NFARun`. -/
def NFARun.word {Q alpha : Type} {A : RS59NFA Q alpha} : forall {q1 q2 : Q}, NFARun A q1 q2 -> List alpha
  | _, _, NFARun.nil _ => []
  | _, _, NFARun.cons a _ rest => a :: rest.word

/-- Nonempty list of states visited along an explicit `NFARun`. -/
def NFARun.states {Q alpha : Type} {A : RS59NFA Q alpha} : forall {q1 q2 : Q}, NFARun A q1 q2 -> List Q
  | _, _, NFARun.nil q => [q]
  | q1, _, NFARun.cons _ _ rest => q1 :: rest.states

/-- Concatenation of two composable `NFARun` paths. -/
def NFARun.append {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 q3 : Q}, NFARun A q1 q2 -> NFARun A q2 q3 -> NFARun A q1 q3
  | _, _, _, NFARun.nil _, r2 => r2
  | _, _, _, NFARun.cons a hstep rest, r2 => NFARun.cons a hstep (rest.append r2)

/-- Transport the start state of an `NFARun` along an equality `q1 = q1'`. -/
def NFARun.castStart {Q alpha : Type} {A : RS59NFA Q alpha} {q1 q1' q2 : Q}
    (h : q1 = q1') (r : NFARun A q1 q2) : NFARun A q1' q2 := h.rec r

/-- `NFARun.castStart` preserves `word`. -/
@[simp] theorem NFARun.word_castStart {Q alpha : Type} {A : RS59NFA Q alpha} {q1 q1' q2 : Q}
    (h : q1 = q1') (r : NFARun A q1 q2) : (r.castStart h).word = r.word := by subst h; rfl

/-- `NFARun.castStart` preserves `states`. -/
@[simp] theorem NFARun.states_castStart {Q alpha : Type} {A : RS59NFA Q alpha} {q1 q1' q2 : Q}
    (h : q1 = q1') (r : NFARun A q1 q2) : (r.castStart h).states = r.states := by subst h; rfl

/-- `NFARun.states` has length `r.word.length + 1`. -/
theorem NFARun.states_length {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 : Q} (r : NFARun A q1 q2), r.states.length = r.word.length + 1
  | _, _, NFARun.nil _ => rfl
  | _, _, NFARun.cons _ _ rest => by simp only [NFARun.states, NFARun.word, List.length_cons, rest.states_length]

/-- `NFARun.word` distributes over `NFARun.append`. -/
theorem NFARun.word_append {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 q3 : Q} (r1 : NFARun A q1 q2) (r2 : NFARun A q2 q3),
      (r1.append r2).word = r1.word ++ r2.word
  | _, _, _, NFARun.nil _, _ => rfl
  | _, _, _, NFARun.cons a _ rest, r2 => by
      simp only [NFARun.append, NFARun.word, List.cons_append, rest.word_append r2]

/-- Every state of `r1.append r2` is a state of `r1` or `r2`. -/
theorem NFARun.mem_states_append {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 q3 : Q} (r1 : NFARun A q1 q2) (r2 : NFARun A q2 q3) (q : Q),
      Membership.mem (r1.append r2).states q -> Membership.mem r1.states q \/ Membership.mem r2.states q
  | _, _, _, NFARun.nil _, _, _, hq => Or.inr hq
  | _, _, _, NFARun.cons _ _ rest, r2, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hrest
    . exact Or.inl List.mem_cons_self
    . rcases rest.mem_states_append r2 q hrest with h1 | h2
      . exact Or.inl (List.mem_cons_of_mem _ h1)
      . exact Or.inr h2

/-- Every explicit `NFARun A q1 q2` witnesses `A.reaches q1 r.word q2`. -/
theorem NFARun.toReaches {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 : Q} (r : NFARun A q1 q2), A.reaches q1 r.word q2
  | _, _, NFARun.nil _ => rfl
  | _, _, NFARun.cons _ hstep rest => Exists.intro _ (And.intro hstep rest.toReaches)

/-- Conversely, every `A.reaches q1 w q2` lifts to an explicit `NFARun A q1 q2` with word `w`. -/
theorem reaches_to_run {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 : Q} {w : List alpha}, A.reaches q1 w q2 -> Nonempty { r : NFARun A q1 q2 // r.word = w }
  | q1, _, [], h => by cases h; exact Nonempty.intro (Subtype.mk (NFARun.nil q1) rfl)
  | _, _, a :: _, h => by
    cases h with | intro _ hm => cases hm with | intro hstep hrest =>
    cases reaches_to_run hrest with | intro rsub =>
    exact Nonempty.intro (Subtype.mk (NFARun.cons a hstep rsub.val) (by simp only [NFARun.word, rsub.property]))

/-- Splitting an `NFARun` at index `idx < r.states.length` produces prefix and suffix runs
meeting at `r.states[idx]`, preserving exact words and state indices. -/
theorem NFARun.split_at_idx {Q alpha : Type} {A : RS59NFA Q alpha} :
    forall {q1 q2 : Q} (r : NFARun A q1 q2) (idx : Nat) (hidx : idx < r.states.length),
      Nonempty { p : Prod (NFARun A q1 r.states[idx]) (NFARun A r.states[idx] q2) //
        r.word = p.1.word ++ p.2.word /\ p.1.word.length = idx /\
        (forall q, Membership.mem p.1.states q -> Membership.mem r.states q) /\
        (forall q, Membership.mem p.2.states q -> Membership.mem r.states q) /\
        (forall k : Nat, forall hk : k < p.2.states.length,
          Exists (fun hk2 : idx + k < r.states.length => p.2.states[k] = r.states[idx + k])) }
  | q1, _, NFARun.nil _, 0, _ =>
    Nonempty.intro (Subtype.mk (NFARun.nil q1, NFARun.nil q1)
      (And.intro rfl (And.intro rfl (And.intro (fun _ h => h) (And.intro (fun _ h => h)
        (fun k hk => Exists.intro (by rw [Nat.zero_add]; exact hk) (by congr 1; exact (Nat.zero_add k).symm)))))))
  | _, _, NFARun.nil _, _ + 1, hidx => by simp [NFARun.states] at hidx
  | q1, _, NFARun.cons a hstep rest, 0, _ =>
    Nonempty.intro (Subtype.mk (NFARun.nil q1, NFARun.cons a hstep rest)
      (And.intro rfl (And.intro rfl (And.intro (fun _ hq => by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
        (And.intro (fun _ h => h) (fun k hk => Exists.intro (by rw [Nat.zero_add]; exact hk)
          (by congr 1; exact (Nat.zero_add k).symm)))))))
  | q1, _, NFARun.cons a hstep rest, idx + 1, hidx => by
    cases rest.split_at_idx idx (Nat.lt_of_succ_lt_succ hidx) with | intro psub =>
    cases psub with | mk pair hp =>
    cases hp with | intro hw hp => cases hp with | intro hlen hp =>
    cases hp with | intro hs1 hp => cases hp with | intro hs2 hget =>
    refine Nonempty.intro (Subtype.mk (NFARun.cons a hstep pair.1, pair.2)
      (And.intro (congrArg (List.cons a) hw) (And.intro (congrArg Nat.succ hlen)
      (And.intro (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq1
        . exact List.mem_cons_self
        . exact List.mem_cons_of_mem _ (hs1 q hq1))
      (And.intro (fun q hq => List.mem_cons_of_mem _ (hs2 q hq)) (fun k hk => ?_))))))
    cases hget k hk with | intro hk2 heq =>
    have hidx_eq : idx + 1 + k = (idx + k) + 1 := by ring
    have hk3 : idx + 1 + k < (NFARun.cons a hstep rest).states.length := by
      simp only [NFARun.states, List.length_cons]; rw [hidx_eq]; exact Nat.succ_lt_succ hk2
    refine Exists.intro hk3 (Eq.trans heq ?_)
    have h1 : (NFARun.cons a hstep rest).states[idx + 1 + k]'hk3 =
        (q1 :: rest.states)[(idx + k) + 1]'(by simp only [NFARun.states] at hk3; rw [<- hidx_eq]; exact hk3) := by
      simp only [NFARun.states]; congr 1
    exact h1.symm

/-- Splitting an `NFARun` at two ordered indices `i <= j < r.states.length` produces three runs
`q1 -> r.states[i] -> r.states[j] -> q2` whose words concatenate to `r.word`. -/
theorem NFARun.split_at_two_idx {Q alpha : Type} {A : RS59NFA Q alpha}
    {q1 q2 : Q} (r : NFARun A q1 q2) {i j : Nat} (hij : i <= j) (hj : j < r.states.length) :
    Exists (fun w1 : List alpha => Exists (fun w2 : List alpha => Exists (fun w3 : List alpha =>
      r.word = w1 ++ w2 ++ w3 /\ w2.length = j - i /\
      A.reaches q1 w1 (r.states[i]'(Nat.lt_of_le_of_lt hij hj)) /\
      A.reaches (r.states[i]'(Nat.lt_of_le_of_lt hij hj)) w2 (r.states[j]'hj) /\
      A.reaches (r.states[j]'hj) w3 q2 /\
      Nonempty { r13 : NFARun A q1 (r.states[i]'(Nat.lt_of_le_of_lt hij hj)) //
        r13.word = w1 /\ forall q, Membership.mem r13.states q -> Membership.mem r.states q } /\
      Nonempty { r3 : NFARun A (r.states[j]'hj) q2 //
        r3.word = w3 /\ forall q, Membership.mem r3.states q -> Membership.mem r.states q }))) := by
  have hi : i < r.states.length := Nat.lt_of_le_of_lt hij hj
  cases r.split_at_idx i hi with | intro p1 => cases p1 with | mk pair1 hp1 =>
  cases hp1 with | intro hw1 hp1 => cases hp1 with | intro hlen1 hp1 =>
  cases hp1 with | intro hs1 hp1 => cases hp1 with | intro hs2 hget1 =>
  have hji_lt : j - i < pair1.2.states.length := by
    have h1 := congrArg List.length hw1; rw [List.length_append, hlen1] at h1
    have h2 := r.states_length; have h3 := pair1.2.states_length
    have hsub := Nat.sub_add_cancel hij; linarith
  cases pair1.2.split_at_idx (j - i) hji_lt with | intro p2 => cases p2 with | mk pair2 hp2 =>
  cases hp2 with | intro hw2 hp2 => cases hp2 with | intro hlen2 hp2 =>
  cases hp2 with | intro _ hp2 => cases hp2 with | intro hs22 _ =>
  cases hget1 (j - i) hji_lt with | intro hji_r hget_eq =>
  have hadd_ji : i + (j - i) = j := by rw [add_comm]; exact Nat.sub_add_cancel hij
  have hst_eq : pair1.2.states[j - i]'hji_lt = r.states[j]'hj := by rw [hget_eq]; congr 1
  have hr2 : A.reaches (r.states[i]'hi) pair2.1.word (r.states[j]'hj) := by rw [<- hst_eq]; exact pair2.1.toReaches
  have hr3_run : Nonempty { r3 : NFARun A (r.states[j]'hj) q2 //
      r3.word = pair2.2.word /\ forall q, Membership.mem r3.states q -> Membership.mem r.states q } :=
    Nonempty.intro (Subtype.mk (pair2.2.castStart hst_eq)
      (And.intro (NFARun.word_castStart hst_eq pair2.2)
        (fun q hq => by rw [NFARun.states_castStart] at hq; exact hs2 q (hs22 q hq))))
  refine Exists.intro pair1.1.word (Exists.intro pair2.1.word (Exists.intro pair2.2.word
    (And.intro (by rw [hw1, hw2, List.append_assoc]) (And.intro hlen2 (And.intro pair1.1.toReaches
      (And.intro hr2 (And.intro ?_ (And.intro (Nonempty.intro (Subtype.mk pair1.1 (And.intro rfl hs1))) hr3_run))))))))
  cases hr3_run with | intro r3s => rw [<- r3s.property.1]; exact r3s.val.toReaches

private theorem exists_dup_indices {alpha : Type} [DecidableEq alpha] {l : List alpha} (hnot : Not l.Nodup) :
    Exists (fun i : Nat => Exists (fun j : Nat => Exists (fun hij : i < j => Exists (fun hj : j < l.length =>
      l[i]'(Nat.lt_trans hij hj) = l[j]'hj)))) := by
  induction l with
  | nil => exact False.elim (hnot List.nodup_nil)
  | cons x xs ih =>
    by_cases hmem : Membership.mem xs x
    . cases List.mem_iff_getElem.mp hmem with | intro k hk =>
      exact Exists.intro 0 (Exists.intro (k + 1) (Exists.intro (Nat.succ_pos k)
        (Exists.intro (Nat.succ_lt_succ hk.1) hk.2.symm)))
    . cases ih (fun hnd => hnot (List.nodup_cons.mpr (And.intro hmem hnd))) with | intro i hi =>
      cases hi with | intro j hj => cases hj with | intro hij hj => cases hj with | intro hjl heq =>
      exact Exists.intro (i + 1) (Exists.intro (j + 1)
        (Exists.intro (Nat.succ_lt_succ hij) (Exists.intro (Nat.succ_lt_succ hjl) heq)))

/-- Cycle decomposition of any `NFARun` over a finite state space `Q` into a simple spine word of
length `< Fintype.card Q` plus a list of cycles `(q, u)` rooted at states `q in r.states`,
preserving the exact `parikhVec` over `Fin k`. -/
theorem nfaRun_cycle_decomp {Q : Type} [Fintype Q] [DecidableEq Q] {k : Nat}
    {A : RS59NFA Q (Fin k)} {q1 q2 : Q} (r : NFARun A q1 q2) :
    Exists (fun spine : List (Fin k) => Exists (fun cycs : List (Prod Q (List (Fin k))) =>
      spine.length < Fintype.card Q /\
      (forall c, Membership.mem cycs c -> Membership.mem r.states c.1 /\ A.reaches c.1 c.2 c.1) /\
      parikhVec r.word = parikhVec spine + (cycs.map fun c => parikhVec c.2).sum)) := by
  induction hn : r.word.length using Nat.strong_induction_on generalizing q1 q2 r with
  | h m ih =>
    by_cases hnd : r.states.Nodup
    . refine Exists.intro r.word (Exists.intro [] (And.intro ?_ (And.intro (fun _ hc => by cases hc) (by simp))))
      have hcard : r.states.toFinset.card <= Fintype.card Q := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnd, r.states_length] at hcard; linarith
    . cases exists_dup_indices hnd with | intro i hi => cases hi with | intro j hj =>
      cases hj with | intro hij hj => cases hj with | intro hjl heq =>
      cases r.split_at_two_idx (Nat.le_of_lt hij) hjl with | intro w1 hw =>
      cases hw with | intro w2 hw => cases hw with | intro w3 hw =>
      cases hw with | intro hword hw => cases hw with | intro hlen2 hw =>
      cases hw with | intro _ hw => cases hw with | intro hr2 hw =>
      cases hw with | intro _ hw => cases hw with | intro hr1s hr3s =>
      cases hr1s with | intro r1s => cases hr3s with | intro r3s =>
      let q := r.states[i]'(Nat.lt_trans hij hjl)
      have hq_mem : Membership.mem r.states q := List.getElem_mem (Nat.lt_trans hij hjl)
      have hr2_cyc : A.reaches q w2 q := by dsimp only [q]; rw [<- heq] at hr2; exact hr2
      let hr3' : NFARun A q q2 := r3s.val.castStart heq.symm
      let r' : NFARun A q1 q2 := r1s.val.append hr3'
      have hr'_word : r'.word = w1 ++ w3 := by
        rw [NFARun.word_append, r1s.property.1, NFARun.word_castStart, r3s.property.1]
      have hlen_lt : r'.word.length < m := by
        have h1 := congrArg List.length hword; rw [List.length_append, List.length_append] at h1
        have hsub := Nat.sub_add_cancel (Nat.le_of_lt hij); rw [hr'_word, List.length_append]; linarith
      cases ih r'.word.length hlen_lt r' rfl with | intro spine hs =>
      cases hs with | intro cycs hs => cases hs with | intro hslen hs => cases hs with | intro hcycs hpar =>
      refine Exists.intro spine (Exists.intro ((q, w2) :: cycs) (And.intro hslen (And.intro ?_ ?_)))
      . intro c hc
        rcases List.mem_cons.mp hc with rfl | hct
        . exact And.intro hq_mem hr2_cyc
        . have hc' := hcycs c hct
          refine And.intro ?_ hc'.2
          rcases r1s.val.mem_states_append hr3' c.1 hc'.1 with h1 | h2
          . exact r1s.property.2 c.1 h1
          . rw [NFARun.states_castStart] at h2; exact r3s.property.2 c.1 h2
      . simp only [List.map_cons, List.sum_cons]
        rw [hword, parikhVec_append, parikhVec_append]; rw [hr'_word, parikhVec_append] at hpar
        rw [add_right_comm, hpar]; abel

/-- Reachability relation `NFAReach A q1 q2` (`Exists w, A.reaches q1 w q2`). -/
def NFAReach {Q alpha : Type} (A : RS59NFA Q alpha) (q1 q2 : Q) : Prop :=
  Exists (fun w : List alpha => A.reaches q1 w q2)

/-- `NFAReach` is reflexive. -/
theorem nfaReach_refl {Q alpha : Type} (A : RS59NFA Q alpha) (q : Q) : NFAReach A q q := Exists.intro [] rfl

/-- `NFAReach` is transitive. -/
theorem nfaReach_trans {Q alpha : Type} {A : RS59NFA Q alpha} {q1 q2 q3 : Q}
    (h1 : NFAReach A q1 q2) (h2 : NFAReach A q2 q3) : NFAReach A q1 q3 := by
  cases h1 with | intro w1 hw1 => cases h2 with | intro w2 hw2 =>
  exact Exists.intro (w1 ++ w2) ((A.reaches_append q1 w1 w2 q3).mpr (Exists.intro q2 (And.intro hw1 hw2)))

/-- A state `q` of `A` is live iff reachable from some start state and able to reach an accept state. -/
def IsLive {Q alpha : Type} (A : RS59NFA Q alpha) (q : Q) : Prop :=
  (Exists (fun q0 => A.start q0 = true /\ NFAReach A q0 q)) /\
  (Exists (fun qf => NFAReach A q qf /\ A.accept qf = true))

/-- Subtype of live states of `A`. -/
abbrev LiveQ {Q alpha : Type} (A : RS59NFA Q alpha) : Type := { q : Q // IsLive A q }

/-- Mutual reachability (strong connectivity) equivalence relation on live states of `A`. -/
def SameSCC {Q alpha : Type} (A : RS59NFA Q alpha) (q1 q2 : LiveQ A) : Prop :=
  NFAReach A q1.val q2.val /\ NFAReach A q2.val q1.val

/-- Setoid of strong connectivity on `LiveQ A`. -/
def sameSCCSetoid {Q alpha : Type} (A : RS59NFA Q alpha) : Setoid (LiveQ A) where
  r := SameSCC A
  iseqv := {
    refl := fun q => And.intro (nfaReach_refl A q.val) (nfaReach_refl A q.val)
    symm := fun h => And.intro h.2 h.1
    trans := fun h1 h2 => And.intro (nfaReach_trans h1.1 h2.1) (nfaReach_trans h2.2 h1.2)
  }

/-- Vertices of the condensation SCC DAG `B` of `A`: strongly connected components of live states. -/
def SCC {Q alpha : Type} (A : RS59NFA Q alpha) : Type := Quotient (sameSCCSetoid A)

/-- Canonical projection mapping a live state to its strongly connected component. -/
def sccOf {Q alpha : Type} {A : RS59NFA Q alpha} (q : LiveQ A) : SCC A := Quotient.mk (sameSCCSetoid A) q

-- Classical `Fintype` instance on live states of a finite-state `RS59NFA`.
noncomputable instance instFintypeLiveQ {Q alpha : Type} [Fintype Q] (A : RS59NFA Q alpha) :
    Fintype (LiveQ A) := by classical exact Subtype.fintype (IsLive A)

-- Classical `Fintype` instance on the SCC quotient `SCC A` of a finite-state `RS59NFA`.
noncomputable instance instFintypeSCC {Q alpha : Type} [Fintype Q] (A : RS59NFA Q alpha) :
    Fintype (SCC A) := by classical exact Fintype.ofSurjective (@sccOf Q alpha A) Quotient.mk_surjective

/-- The number of live SCCs never exceeds the number of states `Fintype.card Q`. -/
theorem card_scc_le_card_states {Q alpha : Type} [Fintype Q] (A : RS59NFA Q alpha) :
    Fintype.card (SCC A) <= Fintype.card Q :=
  le_trans (Fintype.card_le_of_surjective (@sccOf Q alpha A) Quotient.mk_surjective)
    (Fintype.card_subtype_le (IsLive A))

/-- Reachability order on the condensation SCC DAG `SCC A`. -/
def SCCReach {Q alpha : Type} (A : RS59NFA Q alpha) (u v : SCC A) : Prop :=
  Exists (fun q1 : LiveQ A => Exists (fun q2 : LiveQ A =>
    sccOf q1 = u /\ sccOf q2 = v /\ NFAReach A q1.val q2.val))

/-- `SCCReach` is antisymmetric, establishing that `SCC A` forms a DAG. -/
theorem sccReach_antisymm {Q alpha : Type} {A : RS59NFA Q alpha} {u v : SCC A}
    (huv : SCCReach A u v) (hvu : SCCReach A v u) : u = v := by
  cases huv with | intro q1 h1 => cases h1 with | intro q2 h1 =>
  cases h1 with | intro hu1 h1 => cases h1 with | intro hv2 h12 =>
  cases hvu with | intro q3 h2 => cases h2 with | intro q4 h2 =>
  cases h2 with | intro hv3 h2 => cases h2 with | intro hu4 h34 =>
  have h23 : SameSCC A q2 q3 := Quotient.exact (hv2.trans hv3.symm)
  have h41 : SameSCC A q4 q1 := Quotient.exact (hu4.trans hu1.symm)
  rw [<- hu1, <- hv2]
  exact Quotient.sound (And.intro h12 (nfaReach_trans h23.1 (nfaReach_trans h34 h41.1)))

/-- Prefix word to SCC `v`: takes some start state to some live state in `v`. -/
def IsPrefixWord {Q alpha : Type} (A : RS59NFA Q alpha) (v : SCC A) (w : List alpha) : Prop :=
  Exists (fun q0 : Q => Exists (fun q : LiveQ A =>
    A.start q0 = true /\ A.reaches q0 w q.val /\ sccOf q = v))

/-- Suffix word from SCC `v`: takes some live state in `v` to some accepting state. -/
def IsSuffixWord {Q alpha : Type} (A : RS59NFA Q alpha) (v : SCC A) (w : List alpha) : Prop :=
  Exists (fun q : LiveQ A => Exists (fun qf : Q =>
    sccOf q = v /\ A.reaches q.val w qf /\ A.accept qf = true))

/-- Every live SCC admits at least one prefix word. -/
theorem exists_prefixWord {Q alpha : Type} (A : RS59NFA Q alpha) (v : SCC A) :
    Exists (fun w : List alpha => IsPrefixWord A v w) := by
  cases Quotient.exists_rep v with | intro q hq =>
  cases q.property.1 with | intro q0 h0 => cases h0.2 with | intro w hw =>
  exact Exists.intro w (Exists.intro q0 (Exists.intro q (And.intro h0.1 (And.intro hw hq))))

/-- Every live SCC admits at least one suffix word. -/
theorem exists_suffixWord {Q alpha : Type} (A : RS59NFA Q alpha) (v : SCC A) :
    Exists (fun w : List alpha => IsSuffixWord A v w) := by
  cases Quotient.exists_rep v with | intro q hq =>
  cases q.property.2 with | intro qf hf => cases hf.1 with | intro w hw =>
  exact Exists.intro w (Exists.intro q (Exists.intro qf (And.intro hq (And.intro hw hf.2))))

/-- Observation 1 (Appendix F.1): every `c_{ij}` transition between live states crosses between
two distinct SCCs. -/
theorem cSym_crosses_scc {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q1 q2 : LiveQ A} {i j : Fin n} (hij : i.val < j.val)
    (hstep : A.step q1.val (ocaSymToFin n (OCASym.cSym i j hij)) q2.val = true) :
    Not (sccOf q1 = sccOf q2) := by
  intro hsame
  cases (Quotient.exact hsame).2 with | intro wback hback =>
  cases q1.property.1 with | intro q0 h0 => cases h0.2 with | intro wpre hpre =>
  cases q2.property.2 with | intro qf hf => cases hf.1 with | intro wsuf hsuf =>
  let a := ocaSymToFin n (OCASym.cSym i j hij)
  let w := wpre ++ [a] ++ wback ++ [a] ++ wsuf
  have hacc : A.accepts w := by
    refine Exists.intro q0 (Exists.intro qf (And.intro h0.1 (And.intro ?_ hf.2)))
    have hr1 : A.reaches q1.val [a] q2.val := Exists.intro q2.val (And.intro hstep rfl)
    have hr12 := (A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro hr1 hback))
    have hr123 := (A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro hr12 hr1))
    have hr_tail := (A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro hr123 hsuf))
    simpa only [w, List.append_assoc] using
      (A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro hpre hr_tail))
  have hle1 := isChainVec_edge_le_one ((hA (parikhVec w)).mpr (Exists.intro w (And.intro hacc rfl))).2.1 i j
  have hge2 : 2 <= vecYNat (parikhVec w) i j := by
    simp only [w, parikhVec_append, parikhVec_singleton, vecYNat_add, a, vecYNat_singleVec_cSym,
      and_self, ite_true]; linarith
  linarith

/-- Any run between two live states in the same SCC reads zero `c_{ij}` letters. -/
theorem intra_scc_zero_y {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q1 q2 : LiveQ A} (hsame : sccOf q1 = sccOf q2)
    {w : List (Fin (ocaAlphaCard n))} (hr : A.reaches q1.val w q2.val) :
    forall a b : Fin n, vecYNat (parikhVec w) a b = 0 := by
  induction w generalizing q1 with
  | nil => intro a b; simp
  | cons sym w' ih =>
    cases hr with | intro qm hm => cases hm with | intro hstep hrest =>
    have hqm_live : IsLive A qm := And.intro
      (by cases q1.property.1 with | intro q0 h0 =>
        exact Exists.intro q0 (And.intro h0.1
          (nfaReach_trans h0.2 (Exists.intro [sym] (Exists.intro qm (And.intro hstep rfl))))))
      (by cases q2.property.2 with | intro qf hf =>
        exact Exists.intro qf (And.intro (nfaReach_trans (Exists.intro w' hrest) hf.1) hf.2))
    let qm' : LiveQ A := Subtype.mk qm hqm_live
    have hqm_scc : sccOf qm' = sccOf q2 := Quotient.sound (And.intro (Exists.intro w' hrest)
      (nfaReach_trans (Quotient.exact hsame).2 (Exists.intro [sym] (Exists.intro qm (And.intro hstep rfl)))))
    have hsym_y : forall a b : Fin n, vecYNat (singleVec sym) a b = 0 := by
      rw [<- ocaSymToFin_finToOCASym n sym]
      cases hdec : finToOCASym n sym with
      | aSym p => intro a b; exact vecYNat_singleVec_aSym p a b
      | cSym i j hij =>
        have hstep' : A.step q1.val (ocaSymToFin n (OCASym.cSym i j hij)) qm'.val = true := by
          rw [<- hdec, ocaSymToFin_finToOCASym]; exact hstep
        exact False.elim (cSym_crosses_scc hA hij hstep' (by rw [hsame, hqm_scc]))
    intro a b; rw [parikhVec_cons, vecYNat_add, hsym_y a b, ih hqm_scc hrest a b]

/-- Zero `vecYNat` implies zero `yInDeg`, `yOutDeg`, `yIncident`, and `cutCount`. -/
theorem zero_y_stats {n : Nat} {v : ParikhVec (ocaAlphaCard n)}
    (hz : forall a b : Fin n, vecYNat v a b = 0) :
    (forall i : Fin n, yInDeg v i = 0 /\ yOutDeg v i = 0 /\ yIncident v i = 0) /\
    (forall k : Nat, cutCount v k = 0) :=
  And.intro (fun i => by
    have hin : yInDeg v i = 0 := Finset.sum_eq_zero (fun a _ => hz a i)
    have hout : yOutDeg v i = 0 := Finset.sum_eq_zero (fun b _ => hz i b)
    exact And.intro hin (And.intro hout (by unfold yIncident; rw [hin, hout])))
    (fun _ => Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by rw [hz a b]; simp)))

/-- Glue Lemma: any prefix word `w1` to SCC `v` and suffix word `w2` from SCC `v` join via an
intra-SCC word `wmid` with zero `c_{ij}` letters to form an accepted word `w1 ++ wmid ++ w2`. -/
theorem prefix_suffix_complete {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {v : SCC A} {w1 w2 : List (Fin (ocaAlphaCard n))}
    (h1 : IsPrefixWord A v w1) (h2 : IsSuffixWord A v w2) :
    Exists (fun wmid : List (Fin (ocaAlphaCard n)) =>
      (forall a b : Fin n, vecYNat (parikhVec wmid) a b = 0) /\ A.accepts (w1 ++ wmid ++ w2)) := by
  cases h1 with | intro q0 h1 => cases h1 with | intro q1 h1 =>
  cases h1 with | intro hstart h1 => cases h1 with | intro hr1 hscc1 =>
  cases h2 with | intro q2 h2 => cases h2 with | intro qf h2 =>
  cases h2 with | intro hscc2 h2 => cases h2 with | intro hr2 hacc =>
  have hsame : sccOf q1 = sccOf q2 := by rw [hscc1, hscc2]
  cases (Quotient.exact hsame).1 with | intro wmid hmid =>
  refine Exists.intro wmid (And.intro (intra_scc_zero_y hA hsame hmid)
    (Exists.intro q0 (Exists.intro qf (And.intro hstart (And.intro ?_ hacc)))))
  exact (A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro
    ((A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro hr1 hmid))) hr2))

/-- Claim 31 (Appendix F.1, `cycle-balanced`): for every cycle `A.reaches q w q` at a live state
`q`, `vecX (parikhVec w)` belongs to `InBalancedCone n` and `vecYNat (parikhVec w)` is `0`. -/
theorem claim31_cycle_balanced {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q : LiveQ A} {w : List (Fin (ocaAlphaCard n))}
    (hcyc : A.reaches q.val w q.val) :
    InBalancedCone n (vecX (parikhVec w)) /\ (forall a b : Fin n, vecYNat (parikhVec w) a b = 0) := by
  refine And.intro ?_ (intra_scc_zero_y hA rfl hcyc)
  cases q.property.1 with | intro q0 h0 => cases h0.2 with | intro wpre hpre =>
  cases q.property.2 with | intro qf hf => cases hf.1 with | intro wsuf hsuf =>
  have hrep : forall t : Nat, A.reaches q.val (List.replicate t w).flatten q.val := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ, List.flatten_cons]
      exact (A.reaches_append _ _ _ _).mpr (Exists.intro q.val (And.intro hcyc ih))
  have hflat : forall m : Nat, parikhVec (List.replicate m w).flatten = HSMul.hSMul m (parikhVec w) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, parikhVec_append, ih, succ_nsmul']
  have hbal_t : forall t : Nat, InBalancedCone n
      (fun i => vecX (parikhVec (wpre ++ wsuf)) i + t * vecX (parikhVec w) i) := by
    intro t; let wt := wpre ++ (List.replicate t w).flatten ++ wsuf
    have hacc_t : A.accepts wt := Exists.intro q0 (Exists.intro qf (And.intro h0.1 (And.intro
      ((A.reaches_append _ _ _ _).mpr (Exists.intro q.val (And.intro
        ((A.reaches_append _ _ _ _).mpr (Exists.intro q.val (And.intro hpre (hrep t)))) hsuf))) hf.2)))
    have huv := (hA (parikhVec wt)).mpr (Exists.intro wt (And.intro hacc_t rfl))
    have hvec : vecX (parikhVec wt) = fun i => vecX (parikhVec (wpre ++ wsuf)) i + t * vecX (parikhVec w) i := by
      funext i; simp only [wt, parikhVec_append, hflat t, vecX_add, vecX_smul]; ring
    rw [<- hvec]; exact huv.2.2.1
  have hb0 := hbal_t 0; have hb1 := hbal_t 1
  have hbase_fn : (fun i => vecX (parikhVec (wpre ++ wsuf)) i + 0 * vecX (parikhVec w) i) =
      vecX (parikhVec (wpre ++ wsuf)) := by funext i; simp
  have hbase_tot : prefixBalance (vecX (parikhVec (wpre ++ wsuf))) n = 0 := by rw [hbase_fn] at hb0; exact hb0.1
  refine And.intro ?_ (fun m hm => ?_)
  . have h1 := hb1.1
    have hfn : (fun i => vecX (parikhVec (wpre ++ wsuf)) i + 1 * vecX (parikhVec w) i) =
        fun i => vecX (parikhVec (wpre ++ wsuf)) i + vecX (parikhVec w) i := by funext i; simp
    rw [hfn, prefixBalance_add, hbase_tot, zero_add] at h1; exact h1
  . apply Classical.byContradiction; intro hneg
    have hlt : prefixBalance (vecX (parikhVec w)) m <= -1 := by linarith
    let base_m := prefixBalance (vecX (parikhVec (wpre ++ wsuf))) m
    have hbase_ge : 0 <= base_m := by rw [hbase_fn] at hb0; exact hb0.2 m hm
    let t := base_m.toNat + 1
    have ht_ge : (t : Int) = base_m + 1 := by dsimp only [t]; push_cast; rw [Int.toNat_of_nonneg hbase_ge]
    have hpos_t := (hbal_t t).2 m hm; rw [prefixBalance_add, prefixBalance_mul] at hpos_t
    have hmul : (t : Int) * prefixBalance (vecX (parikhVec w)) m <= (t : Int) * (-1) :=
      mul_le_mul_of_nonneg_left hlt (Int.natCast_nonneg t)
    linarith

/-- Claim 32 (Appendix F.1): every accepting word of `A` induces a valid monotone chain vector. -/
theorem claim32_accepts_chain {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {w : List (Fin (ocaAlphaCard n))} (hacc : A.accepts w) :
    IsChainVec n (parikhVec w) :=
  ((hA (parikhVec w)).mpr (Exists.intro w (And.intro hacc rfl))).2.1

/-- Claim 34 (`sccS`): set of indices `i : Fin n` with an `a_i`-labeled edge inside SCC `v`. -/
noncomputable def sccS {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter fun i =>
    Exists (fun q1 : LiveQ A => Exists (fun q2 : LiveQ A =>
      sccOf q1 = v /\ sccOf q2 = v /\ A.step q1.val (ocaSymToFin n (OCASym.aSym i)) q2.val = true))

/-- Claim 34 (`inclusion`): for every accepting run `w1 ++ w2` visiting `q`, `S(sccOf q) <= C(w)`. -/
theorem claim34_sccS_subset_chainVerts {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q0 qf : Q} {q : LiveQ A}
    {w1 w2 : List (Fin (ocaAlphaCard n))} (hstart : A.start q0 = true)
    (hr1 : A.reaches q0 w1 q.val) (hr2 : A.reaches q.val w2 qf) (hacc : A.accept qf = true) :
    sccS A (sccOf q) <= chainVerts (parikhVec (w1 ++ w2)) := by
  classical
  intro i hi
  cases (Finset.mem_filter.mp hi).2 with | intro q1 h1 => cases h1 with | intro q2 h1 =>
  cases h1 with | intro hs1 h1 => cases h1 with | intro hs2 hstep =>
  cases (Quotient.exact hs1.symm).1 with | intro u1 hu1 =>
  cases (Quotient.exact hs2).1 with | intro u2 hu2 =>
  let a := ocaSymToFin n (OCASym.aSym i)
  let w' := w1 ++ u1 ++ [a] ++ u2 ++ w2
  have hacc' : A.accepts w' := by
    refine Exists.intro q0 (Exists.intro qf (And.intro hstart (And.intro ?_ hacc)))
    have ha_r : A.reaches q1.val [a] q2.val := Exists.intro q2.val (And.intro hstep rfl)
    have h_a2 := (A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro ha_r hu2))
    have h_u1a2 := (A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro hu1 h_a2))
    have h_tail : A.reaches q.val (u1 ++ [a] ++ u2 ++ w2) qf := by
      simpa only [List.append_assoc] using (A.reaches_append _ _ _ _).mpr (Exists.intro q.val (And.intro h_u1a2 hr2))
    simpa only [w', List.append_assoc] using (A.reaches_append _ _ _ _).mpr (Exists.intro q.val (And.intro hr1 h_tail))
  have huv := (hA (parikhVec w')).mpr (Exists.intro w' (And.intro hacc' rfl))
  have hmem' := huv.2.2.2 i (by
    simp only [w', parikhVec_append, parikhVec_singleton, vecX_add, a, vecX_singleVec_aSym, ite_true]; linarith)
  have hu1z := zero_y_stats (intra_scc_zero_y hA hs1.symm hu1)
  have hu2z := zero_y_stats (intra_scc_zero_y hA hs2 hu2)
  have ha0 : yIncident (singleVec a) i = 0 := (zero_y_stats (fun x y => vecYNat_singleVec_aSym i x y)).1 i |>.2.2
  have hinc_eq : yIncident (parikhVec w') i = yIncident (parikhVec (w1 ++ w2)) i := by
    simp only [w', parikhVec_append, parikhVec_singleton, yIncident_add, (hu1z.1 i).2.2, (hu2z.1 i).2.2, ha0]; ring
  refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
  rw [<- hinc_eq]; exact (Finset.mem_filter.mp hmem').2

/-- Claim 35 (Appendix F.1, `I(v)` well-defined): `cutCount (parikhVec w1) k` is identical across
all prefix words `w1` to an SCC `v`, and always lies in `{0, 1}`. -/
theorem claim35_prefix_cutCount_invariant {Q : Type} {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} (hA : NFAHasUniversalParikhImage n A)
    (v : SCC A) {w1 w1' : List (Fin (ocaAlphaCard n))}
    (h1 : IsPrefixWord A v w1) (h1' : IsPrefixWord A v w1') (k : Nat) :
    cutCount (parikhVec w1) k = cutCount (parikhVec w1') k /\ cutCount (parikhVec w1) k <= 1 := by
  cases exists_suffixWord A v with | intro w2 h2 =>
  cases prefix_suffix_complete hA h1 h2 with | intro wm1 hwm1 =>
  cases prefix_suffix_complete hA h1' h2 with | intro wm2 hwm2 =>
  have hc1 := claim32_accepts_chain hA hwm1.2; have hc2 := claim32_accepts_chain hA hwm2.2
  have hzm1 := (zero_y_stats hwm1.1).2 k; have hzm2 := (zero_y_stats hwm2.1).2 k
  by_cases hk0 : k = 0
  . subst hk0; simp
  . by_cases hkn : n <= k
    . rw [cutCount_of_ge _ hkn, cutCount_of_ge _ hkn]; exact And.intro rfl (Nat.zero_le 1)
    . have hn : 2 <= n := Classical.choose hc1
      have hsub := Nat.sub_add_cancel (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
      have hkn1 : k <= n - 1 := by have := Nat.lt_of_not_ge hkn; linarith
      have he1 := isChainVec_cutCount_eq_one hc1 (Nat.pos_of_ne_zero hk0) hkn1
      have he2 := isChainVec_cutCount_eq_one hc2 (Nat.pos_of_ne_zero hk0) hkn1
      simp only [parikhVec_append, cutCount_add, hzm1, hzm2, add_zero] at he1 he2
      exact And.intro (by linarith) (by linarith)

/-- Canonical cut-count profile `sccCut A v k in {0, 1}` of an SCC `v` at cut `k`. -/
noncomputable def sccCut {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) (k : Nat) : Nat :=
  cutCount (parikhVec (Classical.choose (exists_prefixWord A v))) k

/-- Every prefix word `w1` to `v` has `cutCount (parikhVec w1) k = sccCut A v k`. -/
theorem sccCut_eq_prefix {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {v : SCC A} {w1 : List (Fin (ocaAlphaCard n))}
    (h1 : IsPrefixWord A v w1) (k : Nat) : cutCount (parikhVec w1) k = sccCut A v k :=
  (claim35_prefix_cutCount_invariant hA v h1 (Classical.choose_spec (exists_prefixWord A v)) k).1

/-- `sccCut A v 0 = 0`. -/
@[simp] theorem sccCut_zero {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : sccCut A v 0 = 0 := cutCount_zero _

/-- `sccCut A v k = 0` for all `k >= n`. -/
theorem sccCut_of_ge {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) {k : Nat} (hk : n <= k) : sccCut A v k = 0 := cutCount_of_ge _ hk

/-- `sccCut A v k <= 1` for every `k`. -/
theorem sccCut_le_one {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) (v : SCC A) (k : Nat) : sccCut A v k <= 1 :=
  (claim35_prefix_cutCount_invariant hA v
    (Classical.choose_spec (exists_prefixWord A v)) (Classical.choose_spec (exists_prefixWord A v)) k).2

/-- Prefix/suffix cut-count complementarity: for any suffix `w2` from `v` and interior cut
`1 <= k <= n - 1`, `sccCut A v k + cutCount (parikhVec w2) k = 1`. -/
theorem sccCut_add_suffix {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {v : SCC A} {w2 : List (Fin (ocaAlphaCard n))}
    (h2 : IsSuffixWord A v w2) {k : Nat} (hk1 : 1 <= k) (hkn : k <= n - 1) :
    sccCut A v k + cutCount (parikhVec w2) k = 1 := by
  cases prefix_suffix_complete hA (Classical.choose_spec (exists_prefixWord A v)) h2 with | intro wm hwm =>
  have he := isChainVec_cutCount_eq_one (claim32_accepts_chain hA hwm.2) hk1 hkn
  simp only [parikhVec_append, cutCount_add, (zero_y_stats hwm.1).2 k, add_zero] at he; exact he

/-- Left interval endpoints `{ j | sccCut v j = 0 /\ sccCut v (j + 1) = 1 }` of SCC `v`. -/
noncomputable def sccLeftEndpoints {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun j => sccCut A v j.val = 0 /\ sccCut A v (j.val + 1) = 1

/-- Right interval endpoints `{ j | sccCut v j = 1 /\ sccCut v (j + 1) = 0 }` of SCC `v`. -/
noncomputable def sccRightEndpoints {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun j => sccCut A v j.val = 1 /\ sccCut A v (j.val + 1) = 0

/-- Interval-endpoint set `I(v) = sccLeftEndpoints A v U sccRightEndpoints A v`. -/
noncomputable def sccI {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) := Union.union (sccLeftEndpoints A v) (sccRightEndpoints A v)

/-- Predicate: vertex `j` is strictly internal to the intervals of SCC `v`. -/
def sccIsInternal {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) (j : Fin n) : Prop := sccCut A v j.val = 1 /\ sccCut A v (j.val + 1) = 1

/-- Predicate: vertex `j` is strictly external to the intervals of SCC `v`. -/
def sccIsExternal {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) (j : Fin n) : Prop := sccCut A v j.val = 0 /\ sccCut A v (j.val + 1) = 0

/-- Set `L(v)` of internal vertices forced to be visited by every prefix word to `v`. -/
noncomputable def sccL {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter fun j =>
    sccIsInternal A v j /\ forall w1, IsPrefixWord A v w1 -> 1 <= yIncident (parikhVec w1) j

/-- Set `R(v)` of external vertices forced to be visited by every suffix word from `v`. -/
noncomputable def sccR {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter fun j =>
    sccIsExternal A v j /\ forall w2, IsSuffixWord A v w2 -> 1 <= yIncident (parikhVec w2) j

/-- Combined SCC vertex label set `B(v) = S(v) U I(v) U L(v) U R(v)`. -/
noncomputable def sccB {Q : Type} {n : Nat} (A : RS59NFA Q (Fin (ocaAlphaCard n)))
    (v : SCC A) : Finset (Fin n) :=
  Union.union (Union.union (Union.union (sccS A v) (sccI A v)) (sccL A v)) (sccR A v)

/-- Every vertex of `[n]` lies in exactly one of `sccI A v`, `sccIsInternal A v`, or
`sccIsExternal A v`. -/
theorem scc_partition_trichotomy {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) (v : SCC A) (j : Fin n) :
    (Membership.mem (sccI A v) j /\ Not (sccIsInternal A v j) /\ Not (sccIsExternal A v j)) \/
    (Not (Membership.mem (sccI A v) j) /\ sccIsInternal A v j /\ Not (sccIsExternal A v j)) \/
    (Not (Membership.mem (sccI A v) j) /\ Not (sccIsInternal A v j) /\ sccIsExternal A v j) := by
  have h1 := sccCut_le_one hA v j.val; have h2 := sccCut_le_one hA v (j.val + 1)
  cases hc1 : sccCut A v j.val with
  | zero =>
    cases hc2 : sccCut A v (j.val + 1) with
    | zero =>
      refine Or.inr (Or.inr (And.intro (fun hm => ?_) (And.intro (fun hi => by linarith [hi.1]) (And.intro hc1 hc2))))
      rcases Finset.mem_union.mp hm with hl | hr
      . have := (Finset.mem_filter.mp hl).2; linarith
      . have := (Finset.mem_filter.mp hr).2; linarith
    | succ c2 =>
      have hc2' : c2 = 0 := by linarith
      subst hc2'
      exact Or.inl (And.intro (Finset.mem_union_left _
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hc1 hc2))))
        (And.intro (fun hi => by linarith [hi.1]) (fun he => by linarith [he.2])))
  | succ c1 =>
    have hc1' : c1 = 0 := by linarith
    subst hc1'
    cases hc2 : sccCut A v (j.val + 1) with
    | zero =>
      exact Or.inl (And.intro (Finset.mem_union_right _
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hc1 hc2))))
        (And.intro (fun hi => by linarith [hi.2]) (fun he => by linarith [he.1])))
    | succ c2 =>
      have hc2' : c2 = 0 := by linarith
      subst hc2'
      refine Or.inr (Or.inl (And.intro (fun hm => ?_) (And.intro (And.intro hc1 hc2) (fun he => by linarith [he.1]))))
      rcases Finset.mem_union.mp hm with hl | hr
      . have := (Finset.mem_filter.mp hl).2; linarith
      . have := (Finset.mem_filter.mp hr).2; linarith

/-- Proposition `prop:oca:vertices-and-paths`: for every accepting run `w1 ++ w2` visiting a live
state `q` in SCC `v = sccOf q`, `B(v) <= chainVerts (parikhVec (w1 ++ w2))`. -/
theorem sccB_subset_chainVerts {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q0 qf : Q} {q : LiveQ A}
    {w1 w2 : List (Fin (ocaAlphaCard n))} (hstart : A.start q0 = true)
    (hr1 : A.reaches q0 w1 q.val) (hr2 : A.reaches q.val w2 qf) (hacc : A.accept qf = true) :
    sccB A (sccOf q) <= chainVerts (parikhVec (w1 ++ w2)) := by
  classical
  have hpre : IsPrefixWord A (sccOf q) w1 := Exists.intro q0 (Exists.intro q (And.intro hstart (And.intro hr1 rfl)))
  have hsuf : IsSuffixWord A (sccOf q) w2 := Exists.intro q (Exists.intro qf (And.intro rfl (And.intro hr2 hacc)))
  intro j hj
  rcases Finset.mem_union.mp hj with hSIL | hR
  . rcases Finset.mem_union.mp hSIL with hSI | hL
    . rcases Finset.mem_union.mp hSI with hS | hI
      . exact claim34_sccS_subset_chainVerts hA hstart hr1 hr2 hacc hS
      . refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
        have hstep := cutCount_step (parikhVec w1) j
        rw [sccCut_eq_prefix hA hpre j.val, sccCut_eq_prefix hA hpre (j.val + 1)] at hstep
        rw [parikhVec_append, yIncident_add]; unfold yIncident
        rcases Finset.mem_union.mp hI with hl | hr
        . have := (Finset.mem_filter.mp hl).2; linarith
        . have := (Finset.mem_filter.mp hr).2; linarith
    . refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
      rw [parikhVec_append, yIncident_add]; have := (Finset.mem_filter.mp hL).2.2 w1 hpre; linarith
  . refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
    rw [parikhVec_append, yIncident_add]; have := (Finset.mem_filter.mp hR).2.2 w2 hsuf; linarith

/-- Claim 37 part 1 (`crossing` for `L`): if an accepting run visits `q1` before `q2`, then every
`j in S(sccOf q2)` that is internal for `sccOf q1` belongs to `L(sccOf q1)`. -/
theorem claim37_crossing_L {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q0 qf : Q} {q1 q2 : LiveQ A}
    {w1 w2 w3 : List (Fin (ocaAlphaCard n))} (_hstart : A.start q0 = true)
    (_hr1 : A.reaches q0 w1 q1.val) (hr2 : A.reaches q1.val w2 q2.val)
    (hr3 : A.reaches q2.val w3 qf) (hacc : A.accept qf = true)
    {j : Fin n} (hjS : Membership.mem (sccS A (sccOf q2)) j) (hjInt : sccIsInternal A (sccOf q1) j) :
    Membership.mem (sccL A (sccOf q1)) j := by
  classical
  refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hjInt (fun wpre hwpre => ?_)))
  cases hwpre with | intro q0' h0' => cases h0' with | intro q1' h0' =>
  cases h0' with | intro hst' h0' => cases h0' with | intro hr1' hscc1' =>
  cases (Quotient.exact hscc1').1 with | intro wmid hmid =>
  have hzmid := zero_y_stats (intra_scc_zero_y hA hscc1' hmid)
  have hr_pre := (A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro
    ((A.reaches_append _ _ _ _).mpr (Exists.intro q1'.val (And.intro hr1' hmid))) hr2))
  have hinc_tot : 1 <= yIncident (parikhVec (wpre ++ wmid ++ w2 ++ w3)) j :=
    (Finset.mem_filter.mp (claim34_sccS_subset_chainVerts hA hst' hr_pre hr3 hacc hjS)).2
  have hsuf_q1 : IsSuffixWord A (sccOf q1) (w2 ++ w3) := Exists.intro q1 (Exists.intro qf (And.intro rfl
    (And.intro ((A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro hr2 hr3))) hacc)))
  have hj_pos : 1 <= j.val := Classical.byContradiction (fun h0 => by
    have hj0 : j.val = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h0))
    have hcz := hjInt.1; rw [hj0, sccCut_zero] at hcz; cases hcz)
  have hj_lt : j.val + 1 <= n - 1 := Classical.byContradiction (fun hge => by
    have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hsub := Nat.sub_add_cancel hnpos; have := Nat.lt_of_not_ge hge
    have hcz := hjInt.2; rw [sccCut_of_ge A (sccOf q1) (by linarith)] at hcz; cases hcz)
  have hcut1 := sccCut_add_suffix hA hsuf_q1 hj_pos (by linarith); rw [hjInt.1] at hcut1
  have hcut2 := sccCut_add_suffix hA hsuf_q1 (by linarith) hj_lt; rw [hjInt.2] at hcut2
  have hin := yInDeg_le_cutCount (parikhVec (w2 ++ w3)) j
  have hout := yOutDeg_le_cutCount_succ (parikhVec (w2 ++ w3)) j
  have hinc_suf : yIncident (parikhVec (w2 ++ w3)) j = 0 := by unfold yIncident; linarith
  simp only [List.append_assoc] at hinc_tot
  rw [parikhVec_append, parikhVec_append, yIncident_add, yIncident_add, (hzmid.1 j).2.2, hinc_suf] at hinc_tot
  linarith

/-- Claim 37 part 2 (`crossing` for `R`): if an accepting run visits `q1` before `q2`, then every
`j in S(sccOf q1)` that is external for `sccOf q2` belongs to `R(sccOf q2)`. -/
theorem claim37_crossing_R {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) {q0 qf : Q} {q1 q2 : LiveQ A}
    {w1 w2 w3 : List (Fin (ocaAlphaCard n))} (hstart : A.start q0 = true)
    (hr1 : A.reaches q0 w1 q1.val) (hr2 : A.reaches q1.val w2 q2.val)
    (_hr3 : A.reaches q2.val w3 qf) (_hacc : A.accept qf = true)
    {j : Fin n} (hjS : Membership.mem (sccS A (sccOf q1)) j) (hjExt : sccIsExternal A (sccOf q2) j) :
    Membership.mem (sccR A (sccOf q2)) j := by
  classical
  refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hjExt (fun wsuf hwsuf => ?_)))
  cases hwsuf with | intro q2' h2' => cases h2' with | intro qf' h2' =>
  cases h2' with | intro hscc2' h2' => cases h2' with | intro hr3' hacc' =>
  cases (Quotient.exact hscc2'.symm).1 with | intro wmid hmid =>
  have hzmid := zero_y_stats (intra_scc_zero_y hA hscc2'.symm hmid)
  have hr_suf := (A.reaches_append _ _ _ _).mpr (Exists.intro q2'.val (And.intro
    ((A.reaches_append _ _ _ _).mpr (Exists.intro q2.val (And.intro hr2 hmid))) hr3'))
  have hinc_tot : 1 <= yIncident (parikhVec (w1 ++ (w2 ++ wmid ++ wsuf))) j :=
    (Finset.mem_filter.mp (claim34_sccS_subset_chainVerts hA hstart hr1 hr_suf hacc' hjS)).2
  have hpre_q2 : IsPrefixWord A (sccOf q2) (w1 ++ w2) := Exists.intro q0 (Exists.intro q2 (And.intro hstart
    (And.intro ((A.reaches_append _ _ _ _).mpr (Exists.intro q1.val (And.intro hr1 hr2))) rfl)))
  have hin := yInDeg_le_cutCount (parikhVec (w1 ++ w2)) j; rw [sccCut_eq_prefix hA hpre_q2 j.val, hjExt.1] at hin
  have hout := yOutDeg_le_cutCount_succ (parikhVec (w1 ++ w2)) j
  rw [sccCut_eq_prefix hA hpre_q2 (j.val + 1), hjExt.2] at hout
  have hinc_pre : yIncident (parikhVec (w1 ++ w2)) j = 0 := by unfold yIncident; linarith
  have hre : w1 ++ (w2 ++ wmid ++ wsuf) = (w1 ++ w2) ++ wmid ++ wsuf := by simp only [List.append_assoc]
  rw [hre, parikhVec_append, parikhVec_append, yIncident_add, yIncident_add, hinc_pre, (hzmid.1 j).2.2] at hinc_tot
  linarith

/-! ## Section 3: Chain-Subset `C_F`, Pure-`Nat` `Claim 41`, Single-`lambda` Hall `Claim 42`, and `Claim 43` -/

/-- Strictly increasing list enumeration of a subset `F : Finset (Fin m)`. -/
def sortedFinList {m : Nat} (F : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (fun x => decide (Membership.mem F x))

/-- Membership in `sortedFinList F` coincides with membership in `F`. -/
@[simp] theorem mem_sortedFinList {m : Nat} (F : Finset (Fin m)) (x : Fin m) :
    Membership.mem (sortedFinList F) x <-> Membership.mem F x := by simp [sortedFinList, List.mem_finRange]

/-- `sortedFinList F` is strictly increasing in `.val`. -/
theorem sortedFinList_pairwise {m : Nat} (F : Finset (Fin m)) :
    (sortedFinList F).Pairwise (fun a b => a.val < b.val) :=
  (List.pairwise_iff_getElem.mpr (fun _ _ _ _ hij => by simp only [List.getElem_finRange]; exact hij)).filter _

/-- `sortedFinList F` has no duplicates. -/
theorem sortedFinList_nodup {m : Nat} (F : Finset (Fin m)) : (sortedFinList F).Nodup :=
  (List.nodup_finRange m).filter _

/-- Length of `sortedFinList F` equals `F.card`. -/
theorem sortedFinList_length {m : Nat} (F : Finset (Fin m)) : (sortedFinList F).length = F.card := by
  have htf : (sortedFinList F).toFinset = F := by ext x; simp
  rw [<- List.toFinset_card_of_nodup (sortedFinList_nodup F), htf]

/-- If `0 in F`, then the head of `sortedFinList F` is `0`. -/
theorem sortedFinList_head_zero {m : Nat} (hm : 0 < m) {F : Finset (Fin m)}
    (h0 : Membership.mem F (Fin.mk 0 hm)) : (sortedFinList F).head? = some (Fin.mk 0 hm) := by
  have hmem := (mem_sortedFinList F (Fin.mk 0 hm)).mpr h0
  have hpw := sortedFinList_pairwise F
  cases h : sortedFinList F with
  | nil => rw [h] at hmem; cases hmem
  | cons a ts =>
    rw [h] at hmem hpw
    rcases List.mem_cons.mp hmem with rfl | hts
    . rfl
    . exact False.elim (Nat.not_lt_zero a.val ((List.pairwise_cons.mp hpw).1 _ hts))

/-- If `m - 1 in F`, then the last element of `sortedFinList F` is `m - 1`. -/
theorem sortedFinList_last_max {m : Nat} (hm : 0 < m) {F : Finset (Fin m)}
    (hlast : Membership.mem F (Fin.mk (m - 1) (Nat.sub_lt hm (by decide : 0 < 1)))) :
    (sortedFinList F).getLast? = some (Fin.mk (m - 1) (Nat.sub_lt hm (by decide : 0 < 1))) := by
  have hmem := (mem_sortedFinList F (Fin.mk (m - 1) (Nat.sub_lt hm (by decide : 0 < 1)))).mpr hlast
  have hne : Not (sortedFinList F = []) := fun h => by rw [h] at hmem; cases hmem
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]; congr 1
  cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
  have hlp : 0 < (sortedFinList F).length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx.1
  have hsub := Nat.sub_add_cancel hlp
  have hle_last : idx <= (sortedFinList F).length - 1 := by have := hidx.1; linarith
  cases Nat.eq_or_lt_of_le hle_last with
  | inl heqi => rw [<- hidx.2]; congr 1; exact heqi.symm
  | inr hlti =>
    have hltv := List.pairwise_iff_getElem.mp (sortedFinList_pairwise F) idx ((sortedFinList F).length - 1)
      hidx.1 (Nat.sub_lt hlp (by decide : 0 < 1)) hlti
    rw [hidx.2] at hltv
    have htop := ((sortedFinList F)[(sortedFinList F).length - 1]'(Nat.sub_lt hlp (by decide : 0 < 1))).isLt
    have hsubm := Nat.sub_add_cancel hm; dsimp only at hltv; linarith

/-- Every nonempty Dyck word has length `>= 2`, starts with `true`, and ends with `false`. -/
theorem isDyck_endpoints {sigma : List Bool} (hd : IsDyck sigma) (hne : Not (sigma = [])) :
    2 <= sigma.length /\ sigma[0]? = some true /\ sigma[sigma.length - 1]? = some false := by
  have hlen_pos : 0 < sigma.length := List.length_pos_of_ne_nil hne
  have hlen2 : 2 <= sigma.length := by
    cases isDyck_even_length hd with | intro k hk =>
    have hk1 : 1 <= k := by linarith
    linarith
  have h0 : sigma[0]? = some true := by
    cases sigma with
    | nil => exact False.elim (hne rfl)
    | cons b _ =>
      cases b with
      | true => rfl
      | false =>
        have hp := hd.2 1
        simp only [List.take_succ_cons, List.take_zero, wordDelta_cons, wordDelta_nil,
          signWeight, Bool.false_eq_true, ite_false, add_zero] at hp; linarith
  have hlast : sigma[sigma.length - 1]? = some false := by
    have hlt : sigma.length - 1 < sigma.length := Nat.sub_lt hlen_pos (by decide : 0 < 1)
    rw [List.getElem?_eq_getElem hlt]
    cases hb : sigma[sigma.length - 1]'hlt with
    | false => rfl
    | true =>
      have hsplit : sigma = sigma.take (sigma.length - 1) ++ [sigma[sigma.length - 1]'hlt] := by
        have hdrop : sigma.drop (sigma.length - 1) = [sigma[sigma.length - 1]'hlt] := by
          rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by have := Nat.sub_add_cancel hlen_pos; linarith)]
        rw [<- hdrop, List.take_append_drop]
      have htot := hd.1; rw [hsplit, wordDelta_append, hb] at htot
      have hpre := hd.2 (sigma.length - 1)
      simp only [wordDelta_cons, wordDelta_nil, signWeight, ite_true, add_zero] at htot; linarith
  exact And.intro hlen2 (And.intro h0 hlast)

/-- Element of `C_F` at position `i : Fin sigma.length`: `2 * j` if `sigma[i] = true` and
`2 * j + 1` if `sigma[i] = false`, where `j` is the `i`-th smallest element of `F`. -/
def cfElem {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2))) (sigma : List Bool)
    (hFcard : F.card = sigma.length) (i : Fin sigma.length) : Fin n :=
  let j := (sortedFinList F)[i.val]'(by rw [sortedFinList_length, hFcard]; exact i.isLt)
  Fin.mk (if sigma[i.val]'i.isLt then 2 * j.val else 2 * j.val + 1) (by
    have hj := j.isLt; cases sigma[i.val]'i.isLt <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)

/-- `cfElem` is strictly monotone in `i`. -/
theorem cfElem_strictMono {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) {i1 i2 : Fin sigma.length} (hlt : i1.val < i2.val) :
    (cfElem hn_even F sigma hFcard i1).val < (cfElem hn_even F sigma hFcard i2).val := by
  unfold cfElem; dsimp only
  have hjlt := List.pairwise_iff_getElem.mp (sortedFinList_pairwise F) i1.val i2.val
    (by rw [sortedFinList_length, hFcard]; exact i1.isLt)
    (by rw [sortedFinList_length, hFcard]; exact i2.isLt) hlt
  cases sigma[i1.val]'i1.isLt <;> cases sigma[i2.val]'i2.isLt <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith

/-- `cfElem` is injective. -/
theorem cfElem_injective {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) : Function.Injective (cfElem hn_even F sigma hFcard) := by
  intro i1 i2 heq; apply Fin.ext
  rcases lt_trichotomy i1.val i2.val with hlt | heqv | hgt
  . exact False.elim (lt_irrefl _ (by have h := cfElem_strictMono hn_even F sigma hFcard hlt; rw [heq] at h; exact h))
  . exact heqv
  . exact False.elim (lt_irrefl _ (by have h := cfElem_strictMono hn_even F sigma hFcard hgt; rw [heq] at h; exact h))

/-- Parity of `cfElem` encodes the sign of `sigma`: even iff `sigma[i] = true`. -/
theorem cfElem_even_iff {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) (i : Fin sigma.length) :
    (cfElem hn_even F sigma hFcard i).val % 2 = 0 <-> sigma[i.val]'i.isLt = true := by
  unfold cfElem; dsimp only; cases sigma[i.val]'i.isLt <;> simp

/-- Dividing `cfElem ... i` by `2` recovers the `i`-th element of `sortedFinList F`. -/
theorem cfElem_div_two {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) (i : Fin sigma.length) :
    (cfElem hn_even F sigma hFcard i).val / 2 =
      ((sortedFinList F)[i.val]'(by rw [sortedFinList_length, hFcard]; exact i.isLt)).val := by
  unfold cfElem; dsimp only
  cases sigma[i.val]'i.isLt
  . simp only [Bool.false_eq_true, ite_false]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; simp
  . simp only [ite_true]; exact Nat.mul_div_right _ (by decide : 0 < 2)

/-- The chain-vertex set `C_F <= Fin n` associated with `F <= Fin (n / 2)` and Dyck word `sigma`. -/
def cfSet {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2))) (sigma : List Bool)
    (hFcard : F.card = sigma.length) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin sigma.length)).image (cfElem hn_even F sigma hFcard)

/-- Pairwise intersection bound for `M3b` (`Theorem 5`): `|C_{F1} inter C_{F2}| <= |F1 inter F2|`. -/
theorem cfSet_inter_card_le {n : Nat} (hn_even : 2 * (n / 2) = n)
    {F1 F2 : Finset (Fin (n / 2))} {sigma : List Bool} (h1 : F1.card = sigma.length) (h2 : F2.card = sigma.length) :
    (Inter.inter (cfSet hn_even F1 sigma h1) (cfSet hn_even F2 sigma h2)).card <= (Inter.inter F1 F2).card := by
  let g : Fin n -> Fin (n / 2) := fun c => Fin.mk (c.val / 2) (by
    have hc := c.isLt; have := Nat.mul_div_le c.val 2; linarith)
  refine Finset.card_le_card_of_injOn g (fun c hc => ?_) (fun c1 hc1 c2 hc2 hgeq => ?_)
  . cases Finset.mem_image.mp (Finset.mem_inter.mp hc).1 with | intro i1 hi1 =>
    cases Finset.mem_image.mp (Finset.mem_inter.mp hc).2 with | intro i2 hi2 =>
    refine Finset.mem_inter.mpr (And.intro ?_ ?_)
    . rw [show g c = (sortedFinList F1)[i1.val]'(by rw [sortedFinList_length, h1]; exact i1.isLt) from
        Fin.ext (by dsimp only [g]; rw [<- hi1.2]; exact cfElem_div_two hn_even F1 sigma h1 i1)]
      exact (mem_sortedFinList F1 _).mp (List.getElem_mem _)
    . rw [show g c = (sortedFinList F2)[i2.val]'(by rw [sortedFinList_length, h2]; exact i2.isLt) from
        Fin.ext (by dsimp only [g]; rw [<- hi2.2]; exact cfElem_div_two hn_even F2 sigma h2 i2)]
      exact (mem_sortedFinList F2 _).mp (List.getElem_mem _)
  . cases Finset.mem_image.mp (Finset.mem_inter.mp hc1).1 with | intro i1 hi1 =>
    cases Finset.mem_image.mp (Finset.mem_inter.mp hc2).1 with | intro i2 hi2 =>
    have hval := congrArg Fin.val hgeq
    dsimp only [g] at hval
    rw [<- hi1.2, cfElem_div_two, <- hi2.2, cfElem_div_two] at hval
    have hi_eq : i1 = i2 := Fin.ext (by
      rcases lt_trichotomy i1.val i2.val with hlt | heq | hgt
      . exact False.elim (lt_irrefl _ (by
          have h := List.pairwise_iff_getElem.mp (sortedFinList_pairwise F1) i1.val i2.val
            (by rw [sortedFinList_length, h1]; exact i1.isLt)
            (by rw [sortedFinList_length, h1]; exact i2.isLt) hlt
          rw [hval] at h; exact h))
      . exact heq
      . exact False.elim (lt_irrefl _ (by
          have h := List.pairwise_iff_getElem.mp (sortedFinList_pairwise F1) i2.val i1.val
            (by rw [sortedFinList_length, h1]; exact i2.isLt)
            (by rw [sortedFinList_length, h1]; exact i1.isLt) hgt
          rw [<- hval] at h; exact h)))
    rw [<- hi1.2, <- hi2.2, hi_eq]

/-- Strictly increasing list of elements of `C_F`. -/
def cfChainList {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) : List (Fin n) :=
  (List.finRange sigma.length).map (cfElem hn_even F sigma hFcard)

/-- Universal-set Parikh vector `(y_F(lam), x_F(lam))` (Definition `def:many`). -/
def vecF {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2))) (sigma : List Bool)
    (hFcard : F.card = sigma.length) (lam : Nat) : ParikhVec (ocaAlphaCard n) :=
  fun k =>
    match finToOCASym n k with
    | OCASym.aSym i => if Membership.mem (cfSet hn_even F sigma hFcard) i then lam else 0
    | OCASym.cSym i j _ =>
      if Membership.mem (consecPairs (cfChainList hn_even F sigma hFcard)) (i, j) then 1 else 0

/-- `vecX` of `vecF` equals `lam` on `cfSet` and `0` outside. -/
theorem vecX_vecF {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) (lam : Nat) (i : Fin n) :
    vecX (vecF hn_even F sigma hFcard lam) i =
      if Membership.mem (cfSet hn_even F sigma hFcard) i then lam else 0 := by
  unfold vecX vecF; rw [finToOCASym_ocaSymToFin]

/-- `vecYNat` of `vecF` is the indicator of `consecPairs (cfChainList ...)`. -/
theorem vecYNat_vecF {n : Nat} (hn_even : 2 * (n / 2) = n) (F : Finset (Fin (n / 2)))
    (sigma : List Bool) (hFcard : F.card = sigma.length) (lam : Nat) (i j : Fin n) :
    vecYNat (vecF hn_even F sigma hFcard lam) i j =
      if Membership.mem (consecPairs (cfChainList hn_even F sigma hFcard)) (i, j) then 1 else 0 := by
  unfold vecYNat
  have hpw : (cfChainList hn_even F sigma hFcard).Pairwise (fun a b => a.val < b.val) :=
    List.pairwise_iff_getElem.mpr (fun a b _ _ hab => by
      simp only [cfChainList, List.getElem_map, List.getElem_finRange]
      exact cfElem_strictMono hn_even F sigma hFcard hab)
  by_cases hij : i.val < j.val
  . simp only [hij, dite_true, vecF, finToOCASym_ocaSymToFin]
  . simp only [hij, dite_false]
    have hnot : Not (Membership.mem (consecPairs (cfChainList hn_even F sigma hFcard)) (i, j)) :=
      fun hm => hij (mem_consecPairs_lt hpw hm)
    simp only [hnot, ite_false]

private theorem wordDelta_take_eq_fin_sum (sigma : List Bool) :
    forall (k : Nat), k <= sigma.length ->
      wordDelta (sigma.take k) =
        ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < k).sum
          (fun p => signWeight (sigma[p.val]'p.isLt)) := by
  intro k; induction k with
  | zero =>
    intro _; have hemp : ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < 0) =
        EmptyCollection.emptyCollection := by ext p; simp
    rw [List.take_zero, wordDelta_nil, hemp, Finset.sum_empty]
  | succ k ih =>
    intro hk; have hklt : k < sigma.length := Nat.lt_of_succ_le hk
    let fk : Fin sigma.length := Fin.mk k hklt
    have hfilt : ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < k + 1) =
        insert fk ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < k) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      . intro h; cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with
        | inl heq => exact Or.inl (Fin.ext heq)
        | inr hlt => exact Or.inr hlt
      . intro h; rcases h with rfl | hlt
        . exact Nat.lt_succ_self _
        . exact Nat.lt_trans hlt (Nat.lt_succ_self _)
    have hnot : Not (Membership.mem ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < k) fk) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fk]; exact lt_irrefl k
    rw [List.take_succ_eq_append_getElem hklt, wordDelta_append, wordDelta_cons, wordDelta_nil, add_zero,
      ih (Nat.le_of_lt hklt), hfilt, Finset.sum_insert hnot, add_comm]

/-- For every `lam : Nat`, `vecF ... lam` belongs to `InUniversalOCASet n` and satisfies
`chainVerts (vecF ... lam) = cfSet ...`. -/
theorem vecF_inUniversalOCASet {n : Nat} (hn_even : 2 * (n / 2) = n) (hn2 : 2 <= n)
    {F : Finset (Fin (n / 2))} {sigma : List Bool} (hdyck : IsDyck sigma) (hne : Not (sigma = []))
    (hFcard : F.card = sigma.length) (hF0 : Membership.mem F (Fin.mk 0 (by linarith)))
    (hFlast : Membership.mem F (Fin.mk (n / 2 - 1) (Nat.sub_lt (by linarith) (by decide : 0 < 1))))
    (lam : Nat) :
    InUniversalOCASet n (vecF hn_even F sigma hFcard lam) /\
    chainVerts (vecF hn_even F sigma hFcard lam) = cfSet hn_even F sigma hFcard := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hhalf_pos : 0 < n / 2 := by linarith
  have hsub_half := Nat.sub_add_cancel hhalf_pos; have hsub_n := Nat.sub_add_cancel hnpos
  have hends := isDyck_endpoints hdyck hne; have hs_pos : 0 < sigma.length := by linarith [hends.1]
  have hpw : (cfChainList hn_even F sigma hFcard).Pairwise (fun a b => a.val < b.val) :=
    List.pairwise_iff_getElem.mpr (fun _ _ _ _ hab => by
      simp only [cfChainList, List.getElem_map, List.getElem_finRange]
      exact cfElem_strictMono hn_even F sigma hFcard hab)
  have hne_c : Not (cfChainList hn_even F sigma hFcard = []) := fun h => by
    have := congrArg List.length h
    simp only [cfChainList, List.length_map, List.length_finRange, List.length_nil] at this; linarith
  have hne_f : Not (sortedFinList F = []) := fun h => by
    have := congrArg List.length h
    rw [sortedFinList_length, hFcard] at this; simp only [List.length_nil] at this; linarith
  have hhead : (cfChainList hn_even F sigma hFcard).head? = some (Fin.mk 0 hnpos) := by
    rw [List.head?_eq_some_head hne_c, List.head_eq_getElem_zero]; congr 1
    simp only [cfChainList, List.getElem_map, List.getElem_finRange]; apply Fin.ext; unfold cfElem; dsimp only
    have hs0 : sigma[0]'hs_pos = true := Option.some.inj (by rw [<- List.getElem?_eq_getElem hs_pos]; exact hends.2.1)
    have hf0 : ((sortedFinList F)[0]'(by rw [sortedFinList_length, hFcard]; exact hs_pos)).val = 0 := by
      have hh := sortedFinList_head_zero hhalf_pos hF0
      rw [List.head?_eq_some_head hne_f, List.head_eq_getElem_zero] at hh
      exact congrArg Fin.val (Option.some.inj hh)
    simp only [Fin.val_cast]
    rw [hs0, hf0]; rfl
  have hlast : (cfChainList hn_even F sigma hFcard).getLast? =
      some (Fin.mk (n - 1) (Nat.sub_lt hnpos (by decide : 0 < 1))) := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne_c, List.getLast_eq_getElem]; congr 1
    simp only [cfChainList, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    apply Fin.ext; unfold cfElem; dsimp only
    have hslt : sigma.length - 1 < sigma.length := Nat.sub_lt hs_pos (by decide : 0 < 1)
    have hsl : sigma[sigma.length - 1]'hslt = false :=
      Option.some.inj (by rw [<- List.getElem?_eq_getElem hslt]; exact hends.2.2)
    have hfl : ((sortedFinList F)[sigma.length - 1]'(by rw [sortedFinList_length, hFcard]; exact hslt)).val =
        n / 2 - 1 := by
      have hl := sortedFinList_last_max hhalf_pos hFlast
      rw [List.getLast?_eq_getLast_of_ne_nil hne_f, List.getLast_eq_getElem] at hl
      have h2 := congrArg Fin.val (Option.some.inj hl)
      dsimp only at h2; rw [<- h2]; congr 2; rw [sortedFinList_length, hFcard]
    simp only [Fin.val_cast]
    rw [hsl, hfl]; simp only [Bool.false_eq_true, ite_false]; linarith
  have hcv : chainVerts (vecF hn_even F sigma hFcard lam) = cfSet hn_even F sigma hFcard := by
    ext c; rw [chainVerts_iff_mem_path hn2 hhead hlast (vecYNat_vecF hn_even F sigma hFcard lam) c]
    simp [cfChainList, cfSet, List.mem_finRange]
  have hbal : InBalancedCone n (vecX (vecF hn_even F sigma hFcard lam)) := by
    have hpb_eq : forall m : Nat,
        let cnt := ((Finset.univ : Finset (Fin sigma.length)).filter
          (fun p => (cfElem hn_even F sigma hFcard p).val < m)).card
        prefixBalance (vecX (vecF hn_even F sigma hFcard lam)) m = (lam : Int) * wordDelta (sigma.take cnt) := by
      intro m
      let S := (Finset.univ : Finset (Fin sigma.length)).filter (fun p => (cfElem hn_even F sigma hFcard p).val < m)
      have hcard_le : S.card <= sigma.length := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact this
      have hS_eq : S = (Finset.univ : Finset (Fin sigma.length)).filter (fun p => p.val < S.card) := by
        have hsub : S <= (Finset.univ : Finset (Fin sigma.length)).filter (fun p => p.val < S.card) := by
          intro p hp; refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
          have hlt_sub : ((Finset.univ : Finset (Fin sigma.length)).filter
              fun q => q.val <= p.val) <= S := fun q hq => by
            cases Nat.eq_or_lt_of_le (Finset.mem_filter.mp hq).2 with
            | inl heq => rw [Fin.ext heq]; exact hp
            | inr hlt => exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
                (Nat.lt_trans (cfElem_strictMono hn_even F sigma hFcard hlt) (Finset.mem_filter.mp hp).2))
          have himg : ((Finset.univ : Finset (Fin sigma.length)).filter fun q => q.val <= p.val).image Fin.val =
              Finset.range (p.val + 1) := by
            ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact Iff.intro (fun hk => by cases hk with | intro q hq => rw [<- hq.2]; exact Nat.lt_succ_of_le hq.1)
              (fun hk => Exists.intro (Fin.mk k (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) p.isLt))
                (And.intro (Nat.lt_succ_iff.mp hk) rfl))
          have hc := Finset.card_le_card hlt_sub
          rw [<- Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range] at hc; linarith
        have himg2 : ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < S.card).image Fin.val =
            Finset.range S.card := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact Iff.intro (fun hk => by cases hk with | intro q hq => rw [<- hq.2]; exact hq.1)
            (fun hk => Exists.intro (Fin.mk k (Nat.lt_of_lt_of_le hk hcard_le)) (And.intro hk rfl))
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [<- Finset.card_image_of_injective _ Fin.val_injective, himg2, Finset.card_range])
      dsimp only; rw [wordDelta_take_eq_fin_sum sigma S.card hcard_le, <- hS_eq, finset_mul_sum_int]
      unfold prefixBalance
      have himg_eq : S.image (cfElem hn_even F sigma hFcard) =
          ((Finset.univ : Finset (Fin n)).filter fun i =>
            i.val < m /\ Membership.mem (cfSet hn_even F sigma hFcard) i) := by
        ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact Iff.intro (fun hc => by cases hc with | intro p hp =>
            rw [<- hp.2]
            exact And.intro hp.1 (Finset.mem_image.mpr (Exists.intro p (And.intro (Finset.mem_univ _) rfl))))
          (fun hc => by cases Finset.mem_image.mp hc.2 with | intro p hp =>
            exact Exists.intro p (And.intro (by rw [hp.2]; exact hc.1) hp.2))
      have hsub : ((Finset.univ : Finset (Fin n)).filter fun i =>
          i.val < m /\ Membership.mem (cfSet hn_even F sigma hFcard) i) <=
          ((Finset.univ : Finset (Fin n)).filter fun i => i.val < m) := fun i hi =>
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Finset.mem_filter.mp hi).2.1)
      rw [<- Finset.sum_subset hsub (fun i hi hni => by
        have hncf : Not (Membership.mem (cfSet hn_even F sigma hFcard) i) := fun hm =>
          hni (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro (Finset.mem_filter.mp hi).2 hm)))
        rw [vecX_vecF]; simp only [hncf, ite_false, Nat.cast_zero, mul_zero])]
      rw [<- himg_eq, Finset.sum_image (fun _ _ _ _ h => cfElem_injective hn_even F sigma hFcard h)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hmem_cf : Membership.mem (cfSet hn_even F sigma hFcard) (cfElem hn_even F sigma hFcard p) :=
        Finset.mem_image.mpr (Exists.intro p (And.intro (Finset.mem_univ _) rfl))
      rw [vecX_vecF]; simp only [hmem_cf, ite_true]
      have hsgn : altSign (cfElem hn_even F sigma hFcard p).val = signWeight (sigma[p.val]'p.isLt) := by
        unfold altSign signWeight; have hev := cfElem_even_iff hn_even F sigma hFcard p
        cases hb : sigma[p.val]'p.isLt
        . have hne0 : Not ((cfElem hn_even F sigma hFcard p).val % 2 = 0) := fun h => by
            have := hev.mp h; rw [hb] at this; cases this
          simp only [hne0, Bool.false_eq_true, ite_false]
        . simp only [hev.mpr hb, ite_true]
      rw [hsgn, mul_comm]
    refine And.intro ?_ (fun m _ => by rw [hpb_eq m]; exact mul_nonneg (Int.natCast_nonneg lam) (hdyck.2 _))
    have h := hpb_eq n
    have hfn : ((Finset.univ : Finset (Fin sigma.length)).filter fun p => (cfElem hn_even F sigma hFcard p).val < n) =
        Finset.univ := by ext p; simp
    dsimp only at h; rw [hfn, Finset.card_univ, Fintype.card_fin, List.take_length, hdyck.1, mul_zero] at h; exact h
  refine And.intro (And.intro hn2 (And.intro (Exists.intro hn2 (Exists.intro (cfChainList hn_even F sigma hFcard)
    (And.intro hpw (And.intro hhead (And.intro hlast (vecYNat_vecF hn_even F sigma hFcard lam))))))
    (And.intro hbal (fun j hj => ?_)))) hcv
  rw [vecX_vecF] at hj
  by_cases hm : Membership.mem (cfSet hn_even F sigma hFcard) j
  . rw [hcv]; exact hm
  . simp only [hm, ite_false] at hj; cases hj

/-- Claim 41 (Appendix F.2, `K-gen`): every vector `x : Fin n -> Nat` in `InBalancedCone n`
decomposes as a pure-`Nat` matrix `U : Fin n -> Fin n -> Nat` supported strictly on pairs `(i, j)`
with `i` even, `j` odd, `i < j`, `0 < x i`, `0 < x j`, recovering `x` via even row sums and odd
column sums. -/
theorem claim41_balancedCone_decomp {n : Nat} {x : Fin n -> Nat} (hx : InBalancedCone n x) :
    Exists (fun U : Fin n -> Fin n -> Nat =>
      (forall i j : Fin n, 0 < U i j ->
        i.val % 2 = 0 /\ j.val % 2 = 1 /\ i.val < j.val /\ 0 < x i /\ 0 < x j) /\
      (forall i : Fin n, i.val % 2 = 0 -> (Finset.univ : Finset (Fin n)).sum (fun j => U i j) = x i) /\
      (forall j : Fin n, j.val % 2 = 1 -> (Finset.univ : Finset (Fin n)).sum (fun i => U i j) = x j)) := by
  induction hM : (Finset.univ : Finset (Fin n)).sum x using Nat.strong_induction_on generalizing x with
  | h M ih =>
    by_cases hM0 : M = 0
    . subst hM0
      have hxz := (finset_sum_eq_zero_iff Finset.univ x).mp hM
      exact Exists.intro (fun _ _ => 0) (And.intro (fun _ _ h => False.elim (Nat.not_lt_zero 0 h))
        (And.intro (fun i _ => by simp [hxz i (Finset.mem_univ _)]) (fun j _ => by simp [hxz j (Finset.mem_univ _)])))
    . have hex_odd : Exists (fun k : Nat => Exists (fun hk : k < n => k % 2 = 1 /\ 0 < x (Fin.mk k hk))) := by
        apply Classical.byContradiction; intro hno
        have hall0 : forall i : Fin n, i.val % 2 = 1 -> x i = 0 := fun i hi => Nat.le_zero.mp
          (Classical.byContradiction (fun hg =>
            hno (Exists.intro i.val (Exists.intro i.isLt (And.intro hi (Nat.lt_of_not_ge hg))))))
        have htot : prefixBalance x n = (((Finset.univ : Finset (Fin n)).sum x : Nat) : Int) := by
          unfold prefixBalance
          have hfu : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < n) = Finset.univ := by ext i; simp
          have hcast : (((Finset.univ : Finset (Fin n)).sum x : Nat) : Int) =
              (Finset.univ : Finset (Fin n)).sum (fun i => (x i : Int)) := by
            generalize (Finset.univ : Finset (Fin n)) = T
            induction T using Finset.induction_on with
            | empty => simp
            | insert a s ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ihT]
          rw [hfu, hcast]
          refine Finset.sum_congr rfl (fun i _ => by
            unfold altSign; by_cases hev : i.val % 2 = 0
            . simp only [hev, ite_true, one_mul]
            . have hodd : i.val % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.mod_lt i.val (by decide : 0 < 2)))
                (Nat.pos_of_ne_zero hev)
              rw [hall0 i hodd]; simp)
        have hbal0 := hx.1; rw [htot, hM] at hbal0; exact hM0 (Int.ofNat_inj.mp hbal0)
      classical
      let jVal := Nat.find hex_odd
      have hjSpec := Nat.find_spec hex_odd
      let j0 : Fin n := Fin.mk jVal (Classical.choose hjSpec)
      have hj0_odd : j0.val % 2 = 1 := (Classical.choose_spec hjSpec).1
      have hj0_pos : 0 < x j0 := (Classical.choose_spec hjSpec).2
      have hmin_odd : forall u : Fin n, u.val < j0.val -> u.val % 2 = 1 -> x u = 0 := fun u hu hodd =>
        Nat.le_zero.mp (Classical.byContradiction (fun hg =>
          Nat.find_min hex_odd hu (Exists.intro u.isLt (And.intro hodd (Nat.lt_of_not_ge hg)))))
      have hex_even : Exists (fun i0 : Fin n => i0.val < j0.val /\ i0.val % 2 = 0 /\ 0 < x i0) := by
        apply Classical.byContradiction; intro hno
        have hpb0 : prefixBalance x j0.val = 0 := Finset.sum_eq_zero (fun u hu => by
          have hult := (Finset.mem_filter.mp hu).2
          by_cases hev : u.val % 2 = 0
          . rw [Nat.le_zero.mp (Classical.byContradiction (fun hg =>
              hno (Exists.intro u (And.intro hult (And.intro hev (Nat.lt_of_not_ge hg))))))]; simp
          . have hodd : u.val % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.mod_lt u.val (by decide : 0 < 2)))
              (Nat.pos_of_ne_zero hev)
            rw [hmin_odd u hult hodd]; simp)
        have hstep := prefixBalance_succ x j0
        have hsgn : altSign j0.val = -1 := by
          unfold altSign; have hne0 : Not (j0.val % 2 = 0) := fun h => by rw [hj0_odd] at h; cases h
          simp only [hne0, ite_false]
        rw [hpb0, zero_add, hsgn] at hstep
        have hpos := hx.2 (j0.val + 1) (Nat.succ_le_of_lt j0.isLt)
        have hj0I : (1 : Int) <= (x j0 : Int) := Int.ofNat_le.mpr hj0_pos; linarith
      cases hex_even with | intro i0 hi0 =>
      cases hi0 with | intro hij hi0 => cases hi0 with | intro hi0_ev hi0_pos =>
      have hne_ij : Not (i0 = j0) := fun h => by rw [h] at hij; exact lt_irrefl _ hij
      let x' : Fin n -> Nat := fun u => if u = i0 then x u - 1 else if u = j0 then x u - 1 else x u
      have hx_eq : x = fun u => x' u + ((if u = i0 then 1 else 0) + (if u = j0 then 1 else 0)) := by
        funext u; dsimp only [x']
        by_cases hui : u = i0
        . subst hui; simp only [hne_ij, ite_true, ite_false, add_zero]; exact (Nat.sub_add_cancel hi0_pos).symm
        . by_cases huj : u = j0
          . subst huj; simp only [hui, ite_true, ite_false, zero_add]; exact (Nat.sub_add_cancel hj0_pos).symm
          . simp only [hui, huj, ite_false, add_zero]
      have hx'_le : forall u : Fin n, x' u <= x u := fun u => by
        rw [congrFun hx_eq u]; exact Nat.le_add_right _ _
      have hpb_x' : forall m : Nat,
          prefixBalance x' m = prefixBalance x m - (if i0.val < m /\ m <= j0.val then 1 else 0) := by
        intro m
        have heq : prefixBalance x m = prefixBalance x' m +
            ((if i0.val < m then altSign i0.val else 0) + (if j0.val < m then altSign j0.val else 0)) := by
          conv_lhs => rw [hx_eq]
          rw [prefixBalance_add, prefixBalance_add, prefixBalance_single, prefixBalance_single]
        have hs1 : altSign i0.val = 1 := by unfold altSign; simp only [hi0_ev, ite_true]
        have hs2 : altSign j0.val = -1 := by
          unfold altSign; have hne0 : Not (j0.val % 2 = 0) := fun h => by rw [hj0_odd] at h; cases h
          simp only [hne0, ite_false]
        rw [hs1, hs2] at heq
        by_cases h1 : i0.val < m
        . by_cases h2 : m <= j0.val
          . have h2n : Not (j0.val < m) := Nat.not_lt_of_ge h2
            simp only [h1, h2n, ite_true, ite_false, add_zero] at heq
            simp only [h1, h2, and_self, ite_true]; linarith
          . have h2l : j0.val < m := Nat.lt_of_not_ge h2
            have hn : Not (i0.val < m /\ m <= j0.val) := fun h => h2 h.2
            simp only [h1, h2l, ite_true] at heq
            simp only [hn, ite_false]; linarith
        . have h2n : Not (j0.val < m) := fun h => h1 (Nat.lt_trans hij h)
          have hn : Not (i0.val < m /\ m <= j0.val) := fun h => h1 h.1
          simp only [h1, h2n, ite_false, add_zero] at heq
          simp only [hn, ite_false]; linarith
      have hbal' : InBalancedCone n x' := by
        refine And.intro ?_ (fun m hm => ?_)
        . rw [hpb_x' n]
          have hnot : Not (i0.val < n /\ n <= j0.val) := fun h => Nat.not_lt_of_ge h.2 j0.isLt
          simp only [hnot, ite_false, sub_zero]; exact hx.1
        . rw [hpb_x' m]; by_cases hmid : i0.val < m /\ m <= j0.val
          . simp only [hmid.1, hmid.2, and_self, ite_true]
            have hi0_mem : Membership.mem ((Finset.univ : Finset (Fin n)).filter fun u => u.val < m) i0 :=
              Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hmid.1)
            have hsum_eq : prefixBalance x m = altSign i0.val * (x i0 : Int) +
                (((Finset.univ : Finset (Fin n)).filter fun u => u.val < m).erase i0).sum
                  (fun u => altSign u.val * (x u : Int)) := (Finset.add_sum_erase _ _ hi0_mem).symm
            have hnn : 0 <= (((Finset.univ : Finset (Fin n)).filter fun u => u.val < m).erase i0).sum
                (fun u => altSign u.val * (x u : Int)) := finset_sum_nonneg_int (fun u hu => by
              have hult := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
              by_cases hev : u.val % 2 = 0
              . unfold altSign; simp only [hev, ite_true, one_mul]; exact Int.natCast_nonneg _
              . have hodd : u.val % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.mod_lt u.val (by decide : 0 < 2)))
                  (Nat.pos_of_ne_zero hev)
                rw [hmin_odd u (Nat.lt_of_lt_of_le hult hmid.2) hodd]; simp)
            have ht1 : (1 : Int) <= altSign i0.val * (x i0 : Int) := by
              unfold altSign; simp only [hi0_ev, ite_true, one_mul]; exact Int.ofNat_le.mpr hi0_pos
            linarith
          . simp only [hmid, ite_false, sub_zero]; exact hx.2 m hm
      have hsum_lt : (Finset.univ : Finset (Fin n)).sum x' < M := by
        rw [<- hM]
        have hstep : (Finset.univ : Finset (Fin n)).sum x = (Finset.univ : Finset (Fin n)).sum x' + 2 := by
          conv_lhs => rw [hx_eq]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
        linarith
      cases ih _ hsum_lt hbal' rfl with | intro U' hU' =>
      cases hU' with | intro hsupp' hU' => cases hU' with | intro hrow' hcol' =>
      refine Exists.intro (fun a b => U' a b + if a = i0 /\ b = j0 then 1 else 0)
        (And.intro (fun a b hab => ?_) (And.intro (fun a ha => ?_) (fun b hb => ?_)))
      . by_cases hp : a = i0 /\ b = j0
        . cases hp with | intro ha hb =>
          rw [ha, hb]; exact And.intro hi0_ev (And.intro hj0_odd (And.intro hij (And.intro hi0_pos hj0_pos)))
        . simp only [hp, ite_false, add_zero] at hab
          have hs := hsupp' a b hab
          exact And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1
            (And.intro (Nat.lt_of_lt_of_le hs.2.2.2.1 (hx'_le a)) (Nat.lt_of_lt_of_le hs.2.2.2.2 (hx'_le b)))))
      . rw [Finset.sum_add_distrib, hrow' a ha]
        by_cases hai : a = i0
        . subst hai
          have h1 : (Finset.univ : Finset (Fin n)).sum (fun b => if a = a /\ b = j0 then 1 else 0) =
              (Finset.univ : Finset (Fin n)).sum (fun b => if b = j0 then 1 else 0) :=
            Finset.sum_congr rfl (fun b _ => by simp only [true_and])
          rw [h1, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; dsimp only [x']
          simp only [ite_true]; exact Nat.sub_add_cancel hi0_pos
        . have hc : (Finset.univ : Finset (Fin n)).sum (fun b => if a = i0 /\ b = j0 then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun b _ => by
              have h : Not (a = i0 /\ b = j0) := fun h => hai h.1; simp only [h, ite_false])
          have haj : Not (a = j0) := fun h => by rw [h, hj0_odd] at ha; cases ha
          rw [hc, add_zero]; dsimp only [x']; simp only [hai, haj, ite_false]
      . rw [Finset.sum_add_distrib, hcol' b hb]
        by_cases hbj : b = j0
        . subst hbj
          have h1 : (Finset.univ : Finset (Fin n)).sum (fun a => if a = i0 /\ j0 = j0 then 1 else 0) =
              (Finset.univ : Finset (Fin n)).sum (fun a => if a = i0 then 1 else 0) :=
            Finset.sum_congr rfl (fun a _ => by simp only [and_true])
          rw [h1, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; dsimp only [x']
          have hne_ji : Not (j0 = i0) := fun h => hne_ij h.symm
          simp only [hne_ji, ite_true, ite_false]; exact Nat.sub_add_cancel hj0_pos
        . have hc : (Finset.univ : Finset (Fin n)).sum (fun a => if a = i0 /\ b = j0 then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun a _ => by
              have h : Not (a = i0 /\ b = j0) := fun h => hbj h.2; simp only [h, ite_false])
          have hbi : Not (b = i0) := fun h => by rw [h, hi0_ev] at hb; cases hb
          rw [hc, add_zero]; dsimp only [x']; simp only [hbi, hbj, ite_false]

private theorem reaches_intra_scc_aSym_mem_sccS {Q : Type} {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} {q1 q2 : LiveQ A} (hsame : sccOf q1 = sccOf q2)
    {w : List (Fin (ocaAlphaCard n))} (hr : A.reaches q1.val w q2.val) {i : Fin n}
    (hpos : 0 < vecX (parikhVec w) i) : Membership.mem (sccS A (sccOf q1)) i := by
  classical
  induction w generalizing q1 with
  | nil => simp at hpos
  | cons sym w' ih =>
    cases hr with | intro qm hm => cases hm with | intro hstep hrest =>
    have hqm_live : IsLive A qm := And.intro
      (by cases q1.property.1 with | intro q0 h0 =>
        exact Exists.intro q0 (And.intro h0.1
          (nfaReach_trans h0.2 (Exists.intro [sym] (Exists.intro qm (And.intro hstep rfl))))))
      (by cases q2.property.2 with | intro qf hf =>
        exact Exists.intro qf (And.intro (nfaReach_trans (Exists.intro w' hrest) hf.1) hf.2))
    let qm' : LiveQ A := Subtype.mk qm hqm_live
    have hqm_scc : sccOf qm' = sccOf q2 := Quotient.sound (And.intro (Exists.intro w' hrest)
      (nfaReach_trans (Quotient.exact hsame).2 (Exists.intro [sym] (Exists.intro qm (And.intro hstep rfl)))))
    rw [parikhVec_cons, vecX_add] at hpos
    by_cases hsym : sym = ocaSymToFin n (OCASym.aSym i)
    . rw [hsym] at hstep
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
        (Exists.intro q1 (Exists.intro qm' (And.intro rfl (And.intro (hqm_scc.trans hsame.symm) hstep)))))
    . have hz : vecX (singleVec sym) i = 0 := singleVec_ne (fun heq => hsym heq.symm)
      rw [hz, zero_add] at hpos
      have hres := ih hqm_scc hrest hpos
      rw [hqm_scc, <- hsame] at hres; exact hres

private theorem sum_vecX_le_length {n : Nat} (w : List (Fin (ocaAlphaCard n))) :
    (Finset.univ : Finset (Fin n)).sum (fun i => vecX (parikhVec w) i) <= w.length := by
  let f : Fin n -> Fin (ocaAlphaCard n) := fun i => ocaSymToFin n (OCASym.aSym i)
  have hf_inj : Function.Injective f := fun a b h => by cases ocaSymToFin_injective n h; rfl
  have h1 : (Finset.univ : Finset (Fin n)).sum (fun i => vecX (parikhVec w) i) =
      ((Finset.univ : Finset (Fin n)).image f).sum (fun k => parikhVec w k) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]; rfl
  rw [h1, <- parikhVec_sum_eq_length w]
  exact finset_sum_le_sum_of_subset (Finset.subset_univ _) (fun k => parikhVec w k)

private theorem isDyck_plus_eq_minus_card {sigma : List Bool} (hd : IsDyck sigma) :
    ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = true).card =
    ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = false).card := by
  have hwd := wordDelta_take_eq_fin_sum sigma sigma.length le_rfl
  rw [List.take_length, hd.1] at hwd
  have hfu : ((Finset.univ : Finset (Fin sigma.length)).filter fun p => p.val < sigma.length) = Finset.univ := by
    ext p; simp
  rw [hfu] at hwd
  let P := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = true
  let M := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = false
  have hdisj : Disjoint P M := Finset.disjoint_left.mpr (fun p hp hm => by
    have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hm).2; rw [h1] at h2; cases h2)
  have hunion : Union.union P M = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, M, iff_true]
    cases sigma[p.val]'p.isLt
    . exact Or.inr rfl
    . exact Or.inl rfl
  rw [<- hunion, Finset.sum_union hdisj] at hwd
  have hP : P.sum (fun p => signWeight (sigma[p.val]'p.isLt)) = (P.card : Int) := by
    have hc : P.sum (fun p => signWeight (sigma[p.val]'p.isLt)) = P.sum (fun _ => (1 : Int)) :=
      Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]; rfl)
    rw [hc]; simp
  have hM : M.sum (fun p => signWeight (sigma[p.val]'p.isLt)) = -(M.card : Int) := by
    have hc : M.sum (fun p => signWeight (sigma[p.val]'p.isLt)) = M.sum (fun _ => (-1 : Int)) :=
      Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]; rfl)
    rw [hc]; simp
  rw [hP, hM] at hwd
  exact Int.ofNat_inj.mp (by linarith)

private theorem cycles_to_matrix {Q : Type} {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) (cycs : List (Prod Q (List (Fin (ocaAlphaCard n)))))
    (hlive : forall c, Membership.mem cycs c -> IsLive A c.1 /\ A.reaches c.1 c.2 c.1) :
    Exists (fun U : Fin n -> Fin n -> Nat =>
      (forall i j : Fin n, 0 < U i j ->
        i.val % 2 = 0 /\ j.val % 2 = 1 /\ i.val < j.val /\
        Exists (fun c => Membership.mem cycs c /\
          forall hl : IsLive A c.1,
            Membership.mem (sccS A (sccOf (Subtype.mk c.1 hl))) i /\
            Membership.mem (sccS A (sccOf (Subtype.mk c.1 hl))) j)) /\
      (forall i : Fin n, i.val % 2 = 0 ->
        (Finset.univ : Finset (Fin n)).sum (fun j => U i j) =
          vecX (cycs.map fun c => parikhVec c.2).sum i) /\
      (forall j : Fin n, j.val % 2 = 1 ->
        (Finset.univ : Finset (Fin n)).sum (fun i => U i j) =
          vecX (cycs.map fun c => parikhVec c.2).sum j)) := by
  induction cycs with
  | nil =>
    exact Exists.intro (fun _ _ => 0) (And.intro (fun _ _ h => False.elim (Nat.not_lt_zero 0 h))
      (And.intro (fun _ _ => by simp) (fun _ _ => by simp)))
  | cons c cs ih =>
    have hc := hlive c List.mem_cons_self
    cases claim41_balancedCone_decomp (claim31_cycle_balanced hA (q := Subtype.mk c.1 hc.1) hc.2).1 with
    | intro U1 hU1 =>
    cases ih (fun x hx => hlive x (List.mem_cons_of_mem c hx)) with | intro U2 hU2 =>
    refine Exists.intro (fun i j => U1 i j + U2 i j)
      (And.intro (fun i j hij => ?_) (And.intro (fun i hi => ?_) (fun j hj => ?_)))
    . by_cases h1 : 0 < U1 i j
      . have hs := hU1.1 i j h1
        refine And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1 (Exists.intro c
          (And.intro List.mem_cons_self (fun hl => And.intro
            (reaches_intra_scc_aSym_mem_sccS
              (q1 := Subtype.mk c.1 hl) (q2 := Subtype.mk c.1 hl) rfl hc.2 hs.2.2.2.1)
            (reaches_intra_scc_aSym_mem_sccS
              (q1 := Subtype.mk c.1 hl) (q2 := Subtype.mk c.1 hl) rfl hc.2 hs.2.2.2.2))))))
      . have h2 : 0 < U2 i j := by have := Nat.le_zero.mp (Nat.le_of_not_lt h1); linarith
        have hs := hU2.1 i j h2
        cases hs.2.2.2 with | intro c' hc' =>
        exact And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1
          (Exists.intro c' (And.intro (List.mem_cons_of_mem c hc'.1) hc'.2))))
    . rw [Finset.sum_add_distrib, hU1.2.1 i hi, hU2.2.1 i hi]; simp [List.map_cons, List.sum_cons]
    . rw [Finset.sum_add_distrib, hU1.2.2 j hj, hU2.2.2 j hj]; simp [List.map_cons, List.sum_cons]

/-- Claim 42 (Appendix F.2, single-`lambda` pure-`Nat` Hall's Marriage replacement):
picking the single multiplier `lam = Fintype.card Q + 1` avoids the false cone-subtraction step
and Birkhoff-von Neumann completely, yielding an accepting run `r` with `parikhVec r.word = vecF`
and an injective matching `matchPos` from `+` positions to `-` positions of `sigma` such that
every matched pair `(p, matchPos p)` satisfies `p < matchPos p` and lies inside `S(v)` for some
SCC `v` visited along `r`. -/
theorem claim42_hall_pairing {Q : Type} [Fintype Q] [DecidableEq Q] {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} (hA : NFAHasUniversalParikhImage n A)
    (hn_even : 2 * (n / 2) = n) (hn2 : 2 <= n)
    {F : Finset (Fin (n / 2))} {sigma : List Bool} (hdyck : IsDyck sigma) (hne : Not (sigma = []))
    (hFcard : F.card = sigma.length) (hF0 : Membership.mem F (Fin.mk 0 (by linarith)))
    (hFlast : Membership.mem F (Fin.mk (n / 2 - 1) (Nat.sub_lt (by linarith) (by decide : 0 < 1)))) :
    Exists (fun q0 : Q => Exists (fun qf : Q => Exists (fun _ : A.start q0 = true =>
      Exists (fun _ : A.accept qf = true => Nonempty { r : NFARun A q0 qf //
        parikhVec r.word = vecF hn_even F sigma hFcard (Fintype.card Q + 1) /\
        Exists (fun matchPos : Fin sigma.length -> Fin sigma.length =>
          (forall p : Fin sigma.length, sigma[p.val]'p.isLt = true ->
            sigma[(matchPos p).val]'(matchPos p).isLt = false /\ p.val < (matchPos p).val /\
            Exists (fun idx : Fin r.states.length =>
              forall hl : IsLive A (r.states[idx.val]'idx.isLt),
                Membership.mem (sccS A (sccOf (Subtype.mk _ hl))) (cfElem hn_even F sigma hFcard p) /\
                Membership.mem (sccS A (sccOf (Subtype.mk _ hl))) (cfElem hn_even F sigma hFcard (matchPos p)))) /\
          (forall p1 p2 : Fin sigma.length,
            sigma[p1.val]'p1.isLt = true -> sigma[p2.val]'p2.isLt = true ->
            matchPos p1 = matchPos p2 -> p1 = p2)) })))) := by
  classical
  let lam := Fintype.card Q + 1
  have hvec := vecF_inUniversalOCASet hn_even hn2 hdyck hne hFcard hF0 hFlast lam
  cases (hA _).mp hvec.1 with | intro w hw =>
  cases hw.1 with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
  cases hqf with | intro hstart hqf => cases hqf with | intro hreach hacc =>
  cases reaches_to_run hreach with | intro rsub =>
  let r := rsub.val
  have hr_par : parikhVec r.word = vecF hn_even F sigma hFcard lam := by rw [rsub.property]; exact hw.2
  have hr_live : forall q : Q, Membership.mem r.states q -> IsLive A q := fun q hq => by
    cases List.mem_iff_getElem.mp hq with | intro idx hidx =>
    cases r.split_at_idx idx hidx.1 with | intro ps =>
    rw [<- hidx.2]
    exact And.intro (Exists.intro q0 (And.intro hstart (Exists.intro ps.val.1.word ps.val.1.toReaches)))
      (Exists.intro qf (And.intro (Exists.intro ps.val.2.word ps.val.2.toReaches) hacc))
  cases nfaRun_cycle_decomp r with | intro spine hs => cases hs with | intro cycs hs =>
  cases hs with | intro hsp_len hs => cases hs with | intro hcycs hdecomp =>
  cases cycles_to_matrix hA cycs (fun c hc => And.intro (hr_live c.1 (hcycs c hc).1) (hcycs c hc).2) with
  | intro U hU =>
  let cf := cfElem hn_even F sigma hFcard
  let plusPos := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = true
  let minusPos := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = false
  have hrow_sum : forall p : Fin sigma.length, sigma[p.val]'p.isLt = true ->
      minusPos.sum (fun q => U (cf p) (cf q)) + vecX (parikhVec spine) (cf p) = lam := by
    intro p hp
    have hev : (cf p).val % 2 = 0 := (cfElem_even_iff hn_even F sigma hFcard p).mpr hp
    have htot := hU.2.1 (cf p) hev
    have hpar_p : vecX (parikhVec spine) (cf p) + vecX (cycs.map fun c => parikhVec c.2).sum (cf p) = lam := by
      have h1 := congrArg (fun v => vecX v (cf p)) hdecomp
      rw [hr_par, vecX_vecF, vecX_add] at h1
      have hmem : Membership.mem (cfSet hn_even F sigma hFcard) (cf p) :=
        Finset.mem_image.mpr (Exists.intro p (And.intro (Finset.mem_univ _) rfl))
      simp only [hmem, ite_true] at h1; linarith
    have hsub : (minusPos.image cf) <= Finset.univ := Finset.subset_univ _
    have hsum_eq : minusPos.sum (fun q => U (cf p) (cf q)) =
        (Finset.univ : Finset (Fin n)).sum (fun j => U (cf p) j) := by
      rw [<- Finset.sum_image (f := fun j => U (cf p) j) (fun _ _ _ _ h => cfElem_injective hn_even F sigma hFcard h)]
      refine Finset.sum_subset hsub (fun j _ hnj => ?_)
      apply Nat.le_zero.mp; apply Classical.byContradiction; intro hgt
      have hpos : 0 < U (cf p) j := Nat.lt_of_not_ge hgt
      have hj_odd := (hU.1 (cf p) j hpos).2.1
      have hj_cyc : 0 < vecX (cycs.map fun c => parikhVec c.2).sum j := by
        rw [<- hU.2.2 j hj_odd]
        exact Nat.lt_of_lt_of_le hpos (finset_single_le_sum (fun a => U a j) (Finset.mem_univ (cf p)))
      have hj_mem : Membership.mem (cfSet hn_even F sigma hFcard) j := by
        have h1 := congrArg (fun v => vecX v j) hdecomp
        rw [hr_par, vecX_vecF, vecX_add] at h1
        apply Classical.byContradiction; intro hnot
        simp only [hnot, ite_false] at h1; linarith
      cases Finset.mem_image.mp hj_mem with | intro q hq =>
      apply hnj; refine Finset.mem_image.mpr (Exists.intro q (And.intro ?_ hq.2))
      refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
      cases hb : sigma[q.val]'q.isLt
      . rfl
      . have hev_q := (cfElem_even_iff hn_even F sigma hFcard q).mpr hb
        rw [hq.2] at hev_q; rw [hj_odd] at hev_q; cases hev_q
    rw [hsum_eq, htot]; linarith
  have hcol_le : forall q : Fin sigma.length, sigma[q.val]'q.isLt = false ->
      plusPos.sum (fun p => U (cf p) (cf q)) <= lam := by
    intro q hq
    have hodd : (cf q).val % 2 = 1 := by
      have hne0 : Not ((cf q).val % 2 = 0) := fun h => by
        have := (cfElem_even_iff hn_even F sigma hFcard q).mp h; rw [hq] at this; cases this
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < 2))) (Nat.pos_of_ne_zero hne0)
    have hpar_q : vecX (cycs.map fun c => parikhVec c.2).sum (cf q) <= lam := by
      have h1 := congrArg (fun v => vecX v (cf q)) hdecomp
      rw [hr_par, vecX_vecF, vecX_add] at h1
      have hmem : Membership.mem (cfSet hn_even F sigma hFcard) (cf q) :=
        Finset.mem_image.mpr (Exists.intro q (And.intro (Finset.mem_univ _) rfl))
      simp only [hmem, ite_true] at h1; linarith
    have h1 : plusPos.sum (fun p => U (cf p) (cf q)) =
        (plusPos.image cf).sum (fun i => U i (cf q)) :=
      (Finset.sum_image (f := fun i => U i (cf q)) (fun _ _ _ _ h => cfElem_injective hn_even F sigma hFcard h)).symm
    rw [h1]
    exact le_trans (finset_sum_le_sum_of_subset (Finset.subset_univ _) _) (by rw [hU.2.2 (cf q) hodd]; exact hpar_q)
  let neigh : { p : Fin sigma.length // sigma[p.val]'p.isLt = true } -> Finset (Fin sigma.length) :=
    fun p => minusPos.filter fun q => 0 < U (cf p.val) (cf q)
  have hhall : forall S : Finset { p : Fin sigma.length // sigma[p.val]'p.isLt = true },
      S.card <= (S.biUnion neigh).card := by
    intro S
    let N := S.biUnion neigh
    have hN_sub : N <= minusPos := by
      intro q hq; cases Finset.mem_biUnion.mp hq with | intro p hp => exact (Finset.mem_filter.mp hp.2).1
    let D := S.sum fun p => N.sum fun q => U (cf p.val) (cf q)
    have hlow : D + S.sum (fun p => vecX (parikhVec spine) (cf p.val)) = S.card * lam := by
      have hstep : S.sum (fun p => (N.sum fun q => U (cf p.val) (cf q)) + vecX (parikhVec spine) (cf p.val)) =
          S.sum (fun _ => lam) := Finset.sum_congr rfl (fun p hp => by
        have hN_eq : N.sum (fun q => U (cf p.val) (cf q)) = minusPos.sum (fun q => U (cf p.val) (cf q)) :=
          Finset.sum_subset hN_sub (fun q hq hnq => Nat.le_zero.mp (Classical.byContradiction (fun hgt =>
            hnq (Finset.mem_biUnion.mpr (Exists.intro p (And.intro hp
              (Finset.mem_filter.mpr (And.intro hq (Nat.lt_of_not_ge hgt)))))))))
        rw [hN_eq, hrow_sum p.val p.property])
      rw [Finset.sum_add_distrib, finset_sum_const_nat] at hstep; exact hstep
    have hsp_lt : S.sum (fun p => vecX (parikhVec spine) (cf p.val)) < lam := by
      have h1 : S.sum (fun p => vecX (parikhVec spine) (cf p.val)) =
          (S.image fun p => cf p.val).sum (fun i => vecX (parikhVec spine) i) :=
        (Finset.sum_image (fun a _ b _ h => Subtype.ext (cfElem_injective hn_even F sigma hFcard h))).symm
      rw [h1]
      exact Nat.lt_of_le_of_lt (le_trans (finset_sum_le_sum_of_subset (Finset.subset_univ _) _)
        (sum_vecX_le_length spine)) (Nat.lt_trans hsp_len (Nat.lt_succ_self _))
    have hup : D <= N.card * lam := by
      have hswap : D = N.sum fun q => S.sum fun p => U (cf p.val) (cf q) := Finset.sum_comm
      rw [hswap, <- finset_sum_const_nat N lam]
      refine finset_sum_le_sum (fun q hq => ?_)
      have hS_eq : S.sum (fun p => U (cf p.val) (cf q)) =
          (S.image Subtype.val).sum (fun p => U (cf p) (cf q)) :=
        (Finset.sum_image (f := fun p => U (cf p) (cf q)) (fun _ _ _ _ h => Subtype.ext h)).symm
      have hS_sub : S.image Subtype.val <= plusPos := fun p hp => by
        cases Finset.mem_image.mp hp with | intro ps hps =>
        rw [<- hps.2]; exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ps.property)
      rw [hS_eq]
      exact le_trans (finset_sum_le_sum_of_subset hS_sub _) (hcol_le q (Finset.mem_filter.mp (hN_sub hq)).2)
    have hlam_pos : 0 < lam := Nat.succ_pos _
    nlinarith
  cases (Finset.all_card_le_biUnion_card_iff_exists_injective neigh).mp hhall with | intro f hf =>
  let matchPos : Fin sigma.length -> Fin sigma.length := fun p =>
    if hp : sigma[p.val]'p.isLt = true then f (Subtype.mk p hp) else p
  refine Exists.intro q0 (Exists.intro qf (Exists.intro hstart (Exists.intro hacc
    (Nonempty.intro (Subtype.mk r (And.intro hr_par (Exists.intro matchPos (And.intro ?_ ?_))))))))
  . intro p hp
    have hmp : matchPos p = f (Subtype.mk p hp) := by dsimp only [matchPos]; simp only [hp, dite_true]
    have hmem := hf.2 (Subtype.mk p hp)
    have hq_f : sigma[(matchPos p).val]'(matchPos p).isLt = false := by
      rw [hmp]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    have hpos : 0 < U (cf p) (cf (matchPos p)) := by rw [hmp]; exact (Finset.mem_filter.mp hmem).2
    have hspec := hU.1 (cf p) (cf (matchPos p)) hpos
    have hlt : p.val < (matchPos p).val := by
      rcases lt_trichotomy p.val (matchPos p).val with h1 | h2 | h3
      . exact h1
      . have heq : p = matchPos p := Fin.ext h2
        have hlt0 := hspec.2.2.1; rw [<- heq] at hlt0
        exact False.elim (lt_irrefl _ hlt0)
      . exact False.elim (lt_irrefl _ (Nat.lt_trans (cfElem_strictMono hn_even F sigma hFcard h3) hspec.2.2.1))
    refine And.intro hq_f (And.intro hlt ?_)
    cases hspec.2.2.2 with | intro c hc =>
    cases List.mem_iff_getElem.mp (hcycs c hc.1).1 with | intro idx hidx =>
    refine Exists.intro (Fin.mk idx hidx.1) (fun hl => ?_)
    have hlive_c : IsLive A c.1 := by rw [<- hidx.2]; exact hl
    have hsc : sccOf (Subtype.mk (r.states[idx]'hidx.1) hl) = sccOf (Subtype.mk c.1 hlive_c) := by
      congr 1; exact Subtype.ext hidx.2
    rw [hsc]; exact hc.2 hlive_c
  . intro p1 p2 h1 h2 heq
    dsimp only [matchPos] at heq; simp only [h1, h2, dite_true] at heq
    exact congrArg Subtype.val (hf.1 heq)

private theorem intervalCount_base_le_rightEndpoints {Q : Type} {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} (hA : NFAHasUniversalParikhImage n A)
    (hn_even : 2 * (n / 2) = n) {F : Finset (Fin (n / 2))} {sigma : List Bool}
    (hFcard : F.card = sigma.length) (v : SCC A) [DecidablePred (sccIsInternal A v)]
    (hI_sub : sccI A v <= cfSet hn_even F sigma hFcard) (E : Finset Nat) :
    let cf := cfElem hn_even F sigma hFcard
    let intPos := ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sccIsInternal A v (cf p)).image Fin.val
    let iPos := ((Finset.univ : Finset (Fin sigma.length)).filter
      fun p => Membership.mem (sccI A v) (cf p)).image Fin.val
    intervalCount (Union.union intPos (Inter.inter iPos E)) <= (sccRightEndpoints A v).card := by
  classical
  let cf := cfElem hn_even F sigma hFcard
  let intPos := ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sccIsInternal A v (cf p)).image Fin.val
  let iPos := ((Finset.univ : Finset (Fin sigma.length)).filter
    fun p => Membership.mem (sccI A v) (cf p)).image Fin.val
  let Base := Union.union intPos (Inter.inter iPos E)
  let R := Base.filter fun x => Not (Membership.mem Base (x + 1))
  have hBase_lt : forall x : Nat, Membership.mem Base x -> x < sigma.length := fun x hx => by
    rcases Finset.mem_union.mp hx with hi | hI
    . cases Finset.mem_image.mp hi with | intro p hp => rw [<- hp.2]; exact p.isLt
    . cases Finset.mem_image.mp (Finset.mem_inter.mp hI).1 with | intro p hp => rw [<- hp.2]; exact p.isLt
  have hBase_not_ext : forall (p : Fin sigma.length), Membership.mem Base p.val -> Not (sccIsExternal A v (cf p)) := by
    intro p hp hext
    rcases Finset.mem_union.mp hp with hi | hI
    . cases Finset.mem_image.mp hi with | intro q hq =>
      have hqp : q = p := Fin.ext hq.2; rw [hqp] at hq
      have h1 := (Finset.mem_filter.mp hq.1).2; linarith [h1.1, hext.1]
    . cases Finset.mem_image.mp (Finset.mem_inter.mp hI).1 with | intro q hq =>
      have hqp : q = p := Fin.ext hq.2; rw [hqp] at hq
      have htri := scc_partition_trichotomy hA v (cf p)
      rcases htri with h1 | h2 | h3
      . exact h1.2.2 hext
      . exact h2.1 (Finset.mem_filter.mp hq.1).2
      . exact h3.1 (Finset.mem_filter.mp hq.1).2
  have hnext_right : forall x : Nat, Membership.mem R x ->
      Exists (fun p : Fin sigma.length => p.val = x /\
        (Membership.mem (sccRightEndpoints A v) (cf p) \/
          Exists (fun hsucc : x + 1 < sigma.length =>
            Membership.mem (sccRightEndpoints A v) (cf (Fin.mk (x + 1) hsucc))))) := by
    intro x hx
    have hxB := (Finset.mem_filter.mp hx).1
    have hxN := (Finset.mem_filter.mp hx).2
    let p : Fin sigma.length := Fin.mk x (hBase_lt x hxB)
    refine Exists.intro p (And.intro rfl ?_)
    by_cases hr : Membership.mem (sccRightEndpoints A v) (cf p)
    . exact Or.inl hr
    . refine Or.inr ?_
      have hcut1 : sccCut A v ((cf p).val + 1) = 1 := by
        have hle := sccCut_le_one hA v ((cf p).val + 1)
        cases hc2 : sccCut A v ((cf p).val + 1) with
        | zero =>
          cases hc1 : sccCut A v (cf p).val with
          | zero => exact False.elim (hBase_not_ext p hxB (And.intro hc1 hc2))
          | succ c1 =>
            have hc1' : c1 = 0 := by have := sccCut_le_one hA v (cf p).val; linarith
            subst hc1'
            exact False.elim (hr (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hc1 hc2))))
        | succ c2 =>
          have hc20 : c2 = 0 := by linarith
          subst hc20; rfl
      have hcf_lt : (cf p).val + 1 < n := by
        apply Classical.byContradiction; intro hge
        have h0 := sccCut_of_ge A v (Nat.le_of_not_lt hge); linarith
      have hex_drop : Exists (fun u : Nat => (cf p).val + 1 <= u /\ u < n /\ sccCut A v (u + 1) = 0) := by
        have hnp : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hcf_lt
        have hsub := Nat.sub_add_cancel hnp
        exact Exists.intro (n - 1) (And.intro (by linarith) (And.intro (Nat.sub_lt hnp (by decide : 0 < 1))
          (by rw [hsub]; exact sccCut_of_ge A v le_rfl)))
      let rVal := Nat.find hex_drop
      have hrSpec : (cf p).val + 1 <= rVal /\ rVal < n /\ sccCut A v (rVal + 1) = 0 := Nat.find_spec hex_drop
      have hr_cut1 : sccCut A v rVal = 1 := by
        cases Nat.eq_or_lt_of_le hrSpec.1 with
        | inl heq => rw [<- heq]; exact hcut1
        | inr hlt =>
          have hprev : rVal - 1 < rVal := Nat.sub_lt (by linarith) (by decide : 0 < 1)
          have hsub := Nat.sub_add_cancel (by linarith : 1 <= rVal)
          have hne0 : Not (sccCut A v rVal = 0) := fun hz =>
            Nat.find_min hex_drop hprev (And.intro (by linarith) (And.intro (by linarith) (by rw [hsub]; exact hz)))
          exact le_antisymm (sccCut_le_one hA v rVal) (Nat.pos_of_ne_zero hne0)
      let rFin : Fin n := Fin.mk rVal hrSpec.2.1
      have hr_mem_R : Membership.mem (sccRightEndpoints A v) rFin :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hr_cut1 hrSpec.2.2))
      have hr_mem_cf : Membership.mem (cfSet hn_even F sigma hFcard) rFin :=
        hI_sub (Finset.mem_union_right _ hr_mem_R)
      cases Finset.mem_image.mp hr_mem_cf with | intro q hq =>
      have hpq : p.val < q.val := by
        rcases lt_trichotomy p.val q.val with h1 | h2 | h3
        . exact h1
        . have heq : p = q := Fin.ext h2
          have h1 := hrSpec.1; rw [heq] at h1; dsimp only [cf] at h1; rw [hq.2] at h1
          dsimp only [rFin] at h1; linarith
        . have hlt := cfElem_strictMono hn_even F sigma hFcard h3
          rw [hq.2] at hlt; dsimp only [rFin] at hlt; linarith
      have hsucc : x + 1 < sigma.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hpq) q.isLt
      let p1 : Fin sigma.length := Fin.mk (x + 1) hsucc
      have hp1_le : (cf p1).val <= rVal := by
        cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with
        | inl heq =>
          have hp1q : p1 = q := Fin.ext heq
          change (cf p1).val <= rVal; rw [hp1q]; dsimp only [cf]; rw [hq.2]
        | inr hlt =>
          have h1 := cfElem_strictMono hn_even F sigma hFcard (i1 := p1) (i2 := q) hlt
          rw [hq.2] at h1; exact Nat.le_of_lt h1
      have hp1_eq : cf p1 = rFin := by
        apply Fin.ext
        cases Nat.eq_or_lt_of_le hp1_le with
        | inl heq => exact heq
        | inr hlt =>
          have hp1_gt : (cf p).val + 1 <= (cf p1).val :=
            Nat.succ_le_of_lt (cfElem_strictMono hn_even F sigma hFcard (i1 := p) (i2 := p1) (Nat.lt_succ_self x))
          have hc2 : sccCut A v ((cf p1).val + 1) = 1 :=
            le_antisymm (sccCut_le_one hA v _) (Nat.pos_of_ne_zero (fun hz =>
              Nat.find_min hex_drop hlt (And.intro hp1_gt (And.intro (cf p1).isLt hz))))
          have hc1 : sccCut A v (cf p1).val = 1 := by
            cases Nat.eq_or_lt_of_le hp1_gt with
            | inl heq => rw [<- heq]; exact hcut1
            | inr hlt2 =>
              have hsub := Nat.sub_add_cancel (by linarith : 1 <= (cf p1).val)
              exact le_antisymm (sccCut_le_one hA v _) (Nat.pos_of_ne_zero (fun hz =>
                Nat.find_min hex_drop (by linarith : (cf p1).val - 1 < rVal)
                  (And.intro (by linarith) (And.intro (by linarith) (by rw [hsub]; exact hz)))))
          have hp1_in : Membership.mem Base (x + 1) :=
            Finset.mem_union_left _ (Finset.mem_image.mpr (Exists.intro p1
              (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hc1 hc2))) rfl)))
          exact False.elim (hxN hp1_in)
      exact Exists.intro hsucc (by rw [hp1_eq]; exact hr_mem_R)
  -- Use `Finset.card_le_card_of_injOn` on `R` -> `sccRightEndpoints A v`.
  by_cases hR0 : R = EmptyCollection.emptyCollection
  . change R.card <= (sccRightEndpoints A v).card; rw [hR0]; simp
  . have hneR : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
    cases hneR with | intro x0 hx0 =>
    have hnpos : 0 < n :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (cf (Fin.mk x0 (hBase_lt x0 (Finset.mem_filter.mp hx0).1))).isLt
    let g' : Nat -> Fin n := fun x =>
      if hx : x < sigma.length then
        if Membership.mem (sccRightEndpoints A v) (cf (Fin.mk x hx)) then cf (Fin.mk x hx)
        else if hx1 : x + 1 < sigma.length then cf (Fin.mk (x + 1) hx1) else Fin.mk 0 hnpos
      else Fin.mk 0 hnpos
    have hg'_spec : forall x : Nat, Membership.mem R x ->
        Membership.mem (sccRightEndpoints A v) (g' x) /\
        ((Exists (fun hx : x < sigma.length => g' x = cf (Fin.mk x hx))) \/
         (Exists (fun hx1 : x + 1 < sigma.length => g' x = cf (Fin.mk (x + 1) hx1)))) := by
      intro x hx
      cases hnext_right x hx with | intro p hp =>
      have hxlt : x < sigma.length := by rw [<- hp.1]; exact p.isLt
      have hpeq : p = Fin.mk x hxlt := Fin.ext hp.1
      rw [hpeq] at hp
      rcases hp.2 with h1 | h2
      . have hgx : g' x = cf (Fin.mk x hxlt) := by dsimp only [g']; simp only [hxlt, dite_true, h1, ite_true]
        rw [hgx]; exact And.intro h1 (Or.inl (Exists.intro hxlt rfl))
      . by_cases h1 : Membership.mem (sccRightEndpoints A v) (cf (Fin.mk x hxlt))
        . have hgx : g' x = cf (Fin.mk x hxlt) := by dsimp only [g']; simp only [hxlt, dite_true, h1, ite_true]
          rw [hgx]; exact And.intro h1 (Or.inl (Exists.intro hxlt rfl))
        . cases h2 with | intro hx1 h2 =>
          have hgx : g' x = cf (Fin.mk (x + 1) hx1) := by
            dsimp only [g']; simp only [hxlt, dite_true, h1, ite_false, hx1, dite_true]
          rw [hgx]; exact And.intro h2 (Or.inr (Exists.intro hx1 rfl))
    refine Finset.card_le_card_of_injOn g' (fun x hx => (hg'_spec x hx).1) (fun x1 hx1 x2 hx2 heq => ?_)
    have hs1 := (hg'_spec x1 hx1).2; have hs2 := (hg'_spec x2 hx2).2
    rcases hs1 with h1a | h1b <;> rcases hs2 with h2a | h2b
    . cases h1a with | intro l1 e1 => cases h2a with | intro l2 e2 =>
      rw [e1, e2] at heq; exact congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
    . cases h1a with | intro l1 e1 => cases h2b with | intro l2 e2 =>
      rw [e1, e2] at heq
      have hval : x1 = x2 + 1 := congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
      exact False.elim ((Finset.mem_filter.mp hx2).2 (by rw [<- hval]; exact (Finset.mem_filter.mp hx1).1))
    . cases h1b with | intro l1 e1 => cases h2a with | intro l2 e2 =>
      rw [e1, e2] at heq
      have hval : x1 + 1 = x2 := congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
      exact False.elim ((Finset.mem_filter.mp hx1).2 (by rw [hval]; exact (Finset.mem_filter.mp hx2).1))
    . cases h1b with | intro l1 e1 => cases h2b with | intro l2 e2 =>
      rw [e1, e2] at heq
      have hval : x1 + 1 = x2 + 1 := congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
      linarith

/-- Claim 43 (Appendix F.2, `width-IS`, repaired): for any `RS59NFA` `A` whose language has
Parikh image `U_n`, even `n >= 2`, nonempty Dyck word `sigma`, and valid chain-subset `F` of size
`sigma.length`, there exists a valid re-pairing `p_F` of `sigma` and an SCC `v` of `A` satisfying
`sccB A v <= cfSet F sigma`, `repairingWidth p_F <= (sccB A v).card`, and
`2 * repairingWidth p_F <= 3 * (sccB A v).card`. -/
theorem claim43_repairing_width_le_max_B {Q : Type} [Fintype Q] [DecidableEq Q] {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} (hA : NFAHasUniversalParikhImage n A)
    (hn_even : 2 * (n / 2) = n) (hn2 : 2 <= n)
    {F : Finset (Fin (n / 2))} {sigma : List Bool} (hdyck : IsDyck sigma) (hne : Not (sigma = []))
    (hFcard : F.card = sigma.length) (hF0 : Membership.mem F (Fin.mk 0 (by linarith)))
    (hFlast : Membership.mem F (Fin.mk (n / 2 - 1) (Nat.sub_lt (by linarith) (by decide : 0 < 1)))) :
    Exists (fun pF : Repairing sigma => Exists (fun v : SCC A =>
      sccB A v <= cfSet hn_even F sigma hFcard /\
      repairingWidth pF <= (sccB A v).card /\
      2 * repairingWidth pF <= 3 * (sccB A v).card)) := by
  classical
  cases claim42_hall_pairing hA hn_even hn2 hdyck hne hFcard hF0 hFlast with | intro q0 h0 =>
  cases h0 with | intro qf h0 => cases h0 with | intro hstart h0 =>
  cases h0 with | intro hacc h0 => cases h0 with | intro rsub =>
  let r := rsub.val
  have hr_par := rsub.property.1
  cases rsub.property.2 with | intro matchPos hm =>
  cases hm with | intro hm_prop hm_inj =>
  let cf := cfElem hn_even F sigma hFcard
  have hr_live : forall idx : Fin r.states.length, IsLive A (r.states[idx.val]'idx.isLt) := fun idx => by
    cases r.split_at_idx idx.val idx.isLt with | intro ps =>
    exact And.intro (Exists.intro q0 (And.intro hstart (Exists.intro ps.val.1.word ps.val.1.toReaches)))
      (Exists.intro qf (And.intro (Exists.intro ps.val.2.word ps.val.2.toReaches) hacc))
  let sccAt : Fin r.states.length -> SCC A := fun idx =>
    sccOf (Subtype.mk (r.states[idx.val]'idx.isLt) (hr_live idx))
  have hsccB_sub : forall idx : Fin r.states.length, sccB A (sccAt idx) <= cfSet hn_even F sigma hFcard := by
    intro idx
    cases r.split_at_idx idx.val idx.isLt with | intro ps =>
    have hsub := sccB_subset_chainVerts hA (q := Subtype.mk (r.states[idx.val]'idx.isLt) (hr_live idx))
      hstart ps.val.1.toReaches ps.val.2.toReaches hacc
    rw [<- ps.property.1, hr_par, (vecF_inUniversalOCASet hn_even hn2 hdyck hne hFcard hF0 hFlast _).2] at hsub
    exact hsub
  have hlen_r : 0 < r.states.length := by rw [r.states_length]; exact Nat.succ_pos _
  let bucket : Fin sigma.length -> Fin r.states.length := fun p =>
    if hp : sigma[p.val]'p.isLt = true then Classical.choose (hm_prop p hp).2.2 else Fin.mk 0 hlen_r
  have hbucket_spec : forall p : Fin sigma.length, sigma[p.val]'p.isLt = true ->
      Membership.mem (sccS A (sccAt (bucket p))) (cf p) /\
      Membership.mem (sccS A (sccAt (bucket p))) (cf (matchPos p)) := by
    intro p hp
    dsimp only [bucket]; simp only [hp, dite_true]
    exact Classical.choose_spec (hm_prop p hp).2.2 (hr_live _)
  let batch : Fin r.states.length -> List (Prod Nat Nat) := fun k =>
    ((List.finRange sigma.length).filter (fun p => decide (sigma[p.val]'p.isLt = true /\ bucket p = k))).map
      (fun p => (p.val, (matchPos p).val))
  let allPairs : List (Prod Nat Nat) := (List.finRange r.states.length).flatMap batch
  have hmem_batch : forall k pr, Membership.mem (batch k) pr <->
      Exists (fun p : Fin sigma.length => sigma[p.val]'p.isLt = true /\ bucket p = k /\
        pr = (p.val, (matchPos p).val)) := by
    intro k pr; simp only [batch, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact Iff.intro
      (fun h => by cases h with | intro p hp => exact Exists.intro p (And.intro hp.1.1 (And.intro hp.1.2 hp.2.symm)))
      (fun h => by cases h with | intro p hp => exact Exists.intro p (And.intro (And.intro hp.1 hp.2.1) hp.2.2.symm))
  have hmem_all : forall pr, Membership.mem allPairs pr <->
      Exists (fun p : Fin sigma.length => sigma[p.val]'p.isLt = true /\ pr = (p.val, (matchPos p).val)) := by
    intro pr; simp only [allPairs, List.mem_flatMap, List.mem_finRange, true_and, hmem_batch]
    exact Iff.intro (fun h => by cases h with | intro k hk => cases hk with | intro p hp =>
        exact Exists.intro p (And.intro hp.1 hp.2.2))
      (fun h => by cases h with | intro p hp =>
        exact Exists.intro (bucket p) (Exists.intro p (And.intro hp.1 (And.intro rfl hp.2))))
  have hsurj : forall q : Fin sigma.length, sigma[q.val]'q.isLt = false ->
      Exists (fun p : Fin sigma.length => sigma[p.val]'p.isLt = true /\ matchPos p = q) := by
    let P := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = true
    let M := (Finset.univ : Finset (Fin sigma.length)).filter fun p => sigma[p.val]'p.isLt = false
    have himg_sub : P.image matchPos <= M := fun x hx => by
      cases Finset.mem_image.mp hx with | intro p hp =>
      rw [<- hp.2]
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (hm_prop p (Finset.mem_filter.mp hp.1).2).1)
    have hcard_eq : (P.image matchPos).card = M.card := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h =>
        hm_inj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h)]
      exact isDyck_plus_eq_minus_card hdyck
    have himg_eq : P.image matchPos = M := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq hcard_eq.symm)
    intro q hq
    have hqm : Membership.mem (P.image matchPos) q := by
      rw [himg_eq]; exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hq)
    cases Finset.mem_image.mp hqm with | intro p hp =>
    exact Exists.intro p (And.intro (Finset.mem_filter.mp hp.1).2 hp.2)
  have hnodup_pairs : allPairs.Nodup := by
    refine List.nodup_flatMap.mpr (And.intro (fun k _ => ?_) ?_)
    . refine ((List.nodup_finRange sigma.length).filter _).map_on (fun a _ b _ h => ?_)
      injection h with h1 _; exact Fin.ext h1
    . refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange r.states.length)
      intro k1 k2 _ _ hne pr h1 h2
      cases (hmem_batch k1 pr).mp h1 with | intro p1 hp1 =>
      cases (hmem_batch k2 pr).mp h2 with | intro p2 hp2 =>
      rw [hp1.2.2] at hp2; injection hp2.2.2 with hpeq _
      have : p1 = p2 := Fin.ext hpeq; rw [this] at hp1
      exact hne (hp1.2.1.symm.trans hp2.2.1)
  have hnodup_flat : (allPairs.flatMap fun pr => [pr.1, pr.2]).Nodup := by
    refine List.nodup_flatMap.mpr (And.intro (fun pr hpr => ?_) ?_)
    . cases (hmem_all pr).mp hpr with | intro p hp =>
      rw [hp.2]
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact fun heq => by have := (hm_prop p hp.1).2.1; linarith
    . refine List.Pairwise.imp_of_mem ?_ hnodup_pairs
      intro pr1 pr2 h1 h2 hne x hx1 hx2
      cases (hmem_all pr1).mp h1 with | intro p1 hp1 =>
      cases (hmem_all pr2).mp h2 with | intro p2 hp2 =>
      rw [hp1.2] at hx1; rw [hp2.2] at hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with heq | heq
      . have : p1 = p2 := Fin.ext heq; exact hne (by rw [hp1.2, hp2.2, this])
      . have hval : sigma[p1.val]'p1.isLt = sigma[(matchPos p2).val]'(matchPos p2).isLt := by congr 1
        rw [hp1.1, (hm_prop p2 hp2.1).1] at hval; cases hval
      . have hval : sigma[(matchPos p1).val]'(matchPos p1).isLt = sigma[p2.val]'p2.isLt := by congr 1
        rw [(hm_prop p1 hp1.1).1, hp2.1] at hval; cases hval
      . have : p1 = p2 := hm_inj p1 p2 hp1.1 hp2.1 (Fin.ext heq)
        exact hne (by rw [hp1.2, hp2.2, this])
  let pF : Repairing sigma := {
    pairs := allPairs
    pairs_valid := fun pr hpr => by
      cases (hmem_all pr).mp hpr with | intro p hp =>
      rw [hp.2]; have hm := hm_prop p hp.1
      exact And.intro hm.2.1 (And.intro (matchPos p).isLt
        (And.intro (by rw [List.getElem?_eq_getElem p.isLt, hp.1])
          (by rw [List.getElem?_eq_getElem (matchPos p).isLt, hm.1])))
    pairs_nodup := hnodup_flat
    pairs_cover := fun i hi => by
      let fi : Fin sigma.length := Fin.mk i hi
      cases hb : sigma[i]'hi
      . cases hsurj fi hb with | intro p hp =>
        refine List.mem_flatMap.mpr (Exists.intro (p.val, (matchPos p).val) (And.intro
          ((hmem_all _).mpr (Exists.intro p (And.intro hp.1 rfl))) ?_))
        have : (matchPos p).val = i := congrArg Fin.val hp.2
        rw [this]; simp
      . refine List.mem_flatMap.mpr (Exists.intro (fi.val, (matchPos fi).val) (And.intro
          ((hmem_all _).mpr (Exists.intro fi (And.intro hb rfl))) (by simp [fi])))
  }
  let prefLen : Nat -> Nat := fun m => (((List.finRange r.states.length).take m).flatMap batch).length
  have hpref0 : prefLen 0 = 0 := rfl
  have hpref_end : prefLen r.states.length = pF.pairs.length := by
    have hle : (List.finRange r.states.length).length <= r.states.length := by simp
    simp only [prefLen, pF, allPairs, List.take_of_length_le hle]
  have hfind_k : forall t : Nat, t <= pF.pairs.length ->
      Exists (fun k : Fin r.states.length => prefLen k.val <= t /\ t <= prefLen (k.val + 1)) := by
    intro t ht
    have hex : Exists (fun m : Nat => m < r.states.length /\ t <= prefLen (m + 1)) := by
      have hsub := Nat.sub_add_cancel hlen_r
      exact Exists.intro (r.states.length - 1) (And.intro (Nat.sub_lt hlen_r (by decide : 0 < 1))
        (by rw [hsub, hpref_end]; exact ht))
    let kVal := Nat.find hex
    have hkSpec : kVal < r.states.length /\ t <= prefLen (kVal + 1) := Nat.find_spec hex
    refine Exists.intro (Fin.mk kVal hkSpec.1) (And.intro ?_ hkSpec.2)
    change prefLen kVal <= t
    cases hk : kVal with
    | zero => rw [hpref0]; exact Nat.zero_le t
    | succ k' =>
      have hlt : k' < kVal := by rw [hk]; exact Nat.lt_succ_self k'
      have hnot := Nat.find_min hex hlt
      apply Nat.le_of_lt; apply Classical.byContradiction; intro hge
      exact hnot (And.intro (Nat.lt_trans hlt hkSpec.1) (Nat.le_of_not_lt hge))
  have hall_split : forall m : Nat, allPairs =
      (((List.finRange r.states.length).take m).flatMap batch) ++
      (((List.finRange r.states.length).drop m).flatMap batch) := by
    intro m; rw [<- List.flatMap_append, List.take_append_drop]
  have htake_pref : forall (k : Fin r.states.length) (t : Nat), prefLen k.val <= t ->
      forall pr, Membership.mem (((List.finRange r.states.length).take k.val).flatMap batch) pr ->
        Membership.mem (pF.pairs.take t) pr := by
    intro k t hkt pr hpr
    have hsplit : pF.pairs = (((List.finRange r.states.length).take k.val).flatMap batch) ++
        (((List.finRange r.states.length).drop k.val).flatMap batch) := hall_split k.val
    rw [hsplit, List.take_append, List.take_of_length_le hkt]
    exact List.mem_append_left _ hpr
  have htake_sub : forall (k : Fin r.states.length) (t : Nat), t <= prefLen (k.val + 1) ->
      forall pr, Membership.mem (pF.pairs.take t) pr ->
        Membership.mem (((List.finRange r.states.length).take (k.val + 1)).flatMap batch) pr := by
    intro k t htk pr hpr
    have hsplit : pF.pairs = (((List.finRange r.states.length).take (k.val + 1)).flatMap batch) ++
        (((List.finRange r.states.length).drop (k.val + 1)).flatMap batch) := hall_split (k.val + 1)
    rw [hsplit, List.take_append_of_le_length htk] at hpr
    exact List.mem_of_mem_take hpr
  have hbound_t : forall t : Nat, t <= pF.pairs.length ->
      Exists (fun k : Fin r.states.length => intervalCount (erasedSet pF.pairs t) <= (sccB A (sccAt k)).card) := by
    intro t ht
    cases hfind_k t ht with | intro k hk =>
    refine Exists.intro k ?_
    let v := sccAt k
    let E := erasedSet pF.pairs t
    let intPos := ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sccIsInternal A v (cf p)).image Fin.val
    let iPos := ((Finset.univ : Finset (Fin sigma.length)).filter
      fun p => Membership.mem (sccI A v) (cf p)).image Fin.val
    let extPos := ((Finset.univ : Finset (Fin sigma.length)).filter fun p => sccIsExternal A v (cf p)).image Fin.val
    let Base := Union.union intPos (Inter.inter iPos E)
    let Rem := intPos \ E
    let Add := Inter.inter E extPos
    have hE_lt : forall x : Nat, Membership.mem E x -> x < sigma.length := fun x hx => by
      cases List.mem_flatMap.mp (List.mem_toFinset.mp hx) with | intro pr hpr =>
      have hv := pF.pairs_valid pr (List.mem_of_mem_take hpr.1)
      rcases List.mem_cons.mp hpr.2 with rfl | h2
      . exact Nat.lt_trans hv.1 hv.2.1
      . rw [List.mem_singleton.mp h2]; exact hv.2.1
    have hE_eq : E = Union.union (Base \ Rem) Add := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Base, Rem, Add]
      constructor
      . intro hx
        let fx : Fin sigma.length := Fin.mk x (hE_lt x hx)
        rcases scc_partition_trichotomy hA v (cf fx) with h1 | h2 | h3
        . exact Or.inl (And.intro (Or.inr (And.intro (Finset.mem_image.mpr (Exists.intro fx
            (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h1.1)) rfl))) hx))
            (fun h => h.2 hx))
        . exact Or.inl (And.intro (Or.inl (Finset.mem_image.mpr (Exists.intro fx
            (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h2.2.1)) rfl))))
            (fun h => h.2 hx))
        . exact Or.inr (And.intro hx (Finset.mem_image.mpr (Exists.intro fx
            (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h3.2.2)) rfl))))
      . intro h
        rcases h with h1 | h2
        . rcases h1.1 with hi | hI
          . apply Classical.byContradiction; intro hnx; exact h1.2 (And.intro hi hnx)
          . exact hI.2
        . exact h2.1
    have hRem_card : Rem.card <= ((sccB A v).filter (sccIsInternal A v)).card := by
      let g : Nat -> Fin n := fun x => if hx : x < sigma.length then cf (Fin.mk x hx) else cf (Fin.mk 0 (by
        have := (isDyck_endpoints hdyck hne).1; linarith))
      refine Finset.card_le_card_of_injOn g (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      . have hxI := (Finset.mem_sdiff.mp hx).1; have hnxE := (Finset.mem_sdiff.mp hx).2
        cases Finset.mem_image.mp hxI with | intro fx hfx =>
        have hfx_int := (Finset.mem_filter.mp hfx.1).2
        have hgx : g x = cf fx := by
          dsimp only [g]; have hlt : x < sigma.length := by rw [<- hfx.2]; exact fx.isLt
          simp only [hlt, dite_true]; congr 1; exact Fin.ext hfx.2.symm
        rw [hgx]; refine Finset.mem_filter.mpr (And.intro ?_ hfx_int)
        cases List.mem_flatMap.mp (pF.pairs_cover fx.val fx.isLt) with | intro pr hpr =>
        cases (hmem_all pr).mp hpr.1 with | intro p hp =>
        have hfx_in_S : Membership.mem (sccS A (sccAt (bucket p))) (cf fx) := by
          rw [hp.2] at hpr
          rcases List.mem_cons.mp hpr.2 with h1 | h2
          . rw [show fx = p from Fin.ext h1]; exact (hbucket_spec p hp.1).1
          . rw [show fx = matchPos p from Fin.ext (List.mem_singleton.mp h2)]; exact (hbucket_spec p hp.1).2
        have hge : k.val <= (bucket p).val := by
          apply Classical.byContradiction; intro hlt
          have hlt' : (bucket p).val < k.val := Nat.lt_of_not_ge hlt
          have hmem_take : Membership.mem (((List.finRange r.states.length).take k.val).flatMap batch) pr := by
            refine List.mem_flatMap.mpr (Exists.intro (bucket p) (And.intro ?_
              ((hmem_batch (bucket p) pr).mpr (Exists.intro p (And.intro hp.1 (And.intro rfl hp.2))))))
            rw [List.mem_iff_getElem]
            refine Exists.intro (bucket p).val (Exists.intro (by
              rw [List.length_take, List.length_finRange]; exact lt_min hlt' (bucket p).isLt) ?_)
            simp only [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
          exact hnxE (List.mem_toFinset.mpr (List.mem_flatMap.mpr (Exists.intro pr
            (And.intro (htake_pref k t hk.1 pr hmem_take) (by rw [<- hfx.2]; exact hpr.2)))))
        cases Nat.eq_or_lt_of_le hge with
        | inl heqk =>
          have hkeq : bucket p = k := Fin.ext heqk.symm; rw [hkeq] at hfx_in_S
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hfx_in_S))
        | inr hltk =>
          cases r.split_at_two_idx (Nat.le_of_lt hltk) (bucket p).isLt with | intro w1 hw =>
          cases hw with | intro w2 hw => cases hw with | intro w3 hw =>
          have hL := claim37_crossing_L hA (q1 := Subtype.mk _ (hr_live k)) (q2 := Subtype.mk _ (hr_live (bucket p)))
            hstart hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hacc hfx_in_S hfx_int
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
      . cases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with | intro f1 hf1 =>
        cases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with | intro f2 hf2 =>
        have hl1 : x1 < sigma.length := by rw [<- hf1.2]; exact f1.isLt
        have hl2 : x2 < sigma.length := by rw [<- hf2.2]; exact f2.isLt
        dsimp only [g] at heq; simp only [hl1, hl2, dite_true] at heq
        exact congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
    have hAdd_card : Add.card <= ((sccB A v).filter (sccIsExternal A v)).card := by
      let g : Nat -> Fin n := fun x => if hx : x < sigma.length then cf (Fin.mk x hx) else cf (Fin.mk 0 (by
        have := (isDyck_endpoints hdyck hne).1; linarith))
      refine Finset.card_le_card_of_injOn g (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      . have hxE := (Finset.mem_inter.mp hx).1; have hxExt := (Finset.mem_inter.mp hx).2
        cases Finset.mem_image.mp hxExt with | intro fx hfx =>
        have hfx_ext := (Finset.mem_filter.mp hfx.1).2
        have hgx : g x = cf fx := by
          dsimp only [g]; have hlt : x < sigma.length := by rw [<- hfx.2]; exact fx.isLt
          simp only [hlt, dite_true]; congr 1; exact Fin.ext hfx.2.symm
        rw [hgx]; refine Finset.mem_filter.mpr (And.intro ?_ hfx_ext)
        cases List.mem_flatMap.mp (List.mem_toFinset.mp hxE) with | intro pr hpr =>
        have hmem_pref := htake_sub k t hk.2 pr hpr.1
        cases List.mem_flatMap.mp hmem_pref with | intro j hj =>
        cases (hmem_batch j pr).mp hj.2 with | intro p hp =>
        have hfx_in_S : Membership.mem (sccS A (sccAt j)) (cf fx) := by
          rw [hp.2.2] at hpr; rw [<- hp.2.1]
          rcases List.mem_cons.mp hpr.2 with h1 | h2
          . rw [show fx = p from Fin.ext (hfx.2.trans h1)]; exact (hbucket_spec p hp.1).1
          . rw [show fx = matchPos p from Fin.ext (hfx.2.trans (List.mem_singleton.mp h2))]
            exact (hbucket_spec p hp.1).2
        have hj_le : j.val <= k.val := by
          cases List.mem_iff_getElem.mp hj.1 with | intro m hm =>
          have hmlt : m < k.val + 1 := by
            have := hm.1; rw [List.length_take] at this; exact lt_of_lt_of_le this (Nat.min_le_left _ _)
          have hjeq : j.val = m := by
            have := hm.2; simp only [List.getElem_take, List.getElem_finRange] at this
            exact congrArg Fin.val this.symm
          linarith
        cases Nat.eq_or_lt_of_le hj_le with
        | inl heqk =>
          have hkeq : j = k := Fin.ext heqk; rw [hkeq] at hfx_in_S
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hfx_in_S))
        | inr hltk =>
          cases r.split_at_two_idx (Nat.le_of_lt hltk) k.isLt with | intro w1 hw =>
          cases hw with | intro w2 hw => cases hw with | intro w3 hw =>
          have hR := claim37_crossing_R hA (q1 := Subtype.mk _ (hr_live j)) (q2 := Subtype.mk _ (hr_live k))
            hstart hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hacc hfx_in_S hfx_ext
          exact Finset.mem_union_right _ hR
      . cases Finset.mem_image.mp (Finset.mem_inter.mp hx1).2 with | intro f1 hf1 =>
        cases Finset.mem_image.mp (Finset.mem_inter.mp hx2).2 with | intro f2 hf2 =>
        have hl1 : x1 < sigma.length := by rw [<- hf1.2]; exact f1.isLt
        have hl2 : x2 < sigma.length := by rw [<- hf2.2]; exact f2.isLt
        dsimp only [g] at heq; simp only [hl1, hl2, dite_true] at heq
        exact congrArg Fin.val (cfElem_injective hn_even F sigma hFcard heq)
    have hbase_le : intervalCount Base <= (sccRightEndpoints A v).card :=
      intervalCount_base_le_rightEndpoints hA hn_even hFcard v
        (fun x hx => hsccB_sub k (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))) E
    have hStep1 : intervalCount E <= (sccRightEndpoints A v).card + Rem.card + Add.card := by
      rw [hE_eq]
      have h1 := intervalCount_union_le (Base \ Rem) Add
      have h2 := intervalCount_sdiff_le Base Rem
      have h3 := intervalCount_le_card Add
      linarith
    have hdisj1 : Disjoint (sccRightEndpoints A v) ((sccB A v).filter (sccIsInternal A v)) :=
      Finset.disjoint_left.mpr (fun c h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
        linarith [h1'.2, h2'.2])
    have hdisj2 : Disjoint (Union.union (sccRightEndpoints A v) ((sccB A v).filter (sccIsInternal A v)))
        ((sccB A v).filter (sccIsExternal A v)) :=
      Finset.disjoint_left.mpr (fun c h1 h2 => by
        have he := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hR | hI
        . have hR' := (Finset.mem_filter.mp hR).2; linarith [he.1, hR'.1]
        . have hI' := (Finset.mem_filter.mp hI).2; linarith [he.1, hI'.1])
    have hunion_sub : Union.union (Union.union (sccRightEndpoints A v) ((sccB A v).filter (sccIsInternal A v)))
        ((sccB A v).filter (sccIsExternal A v)) <= sccB A v := fun c hc => by
      rcases Finset.mem_union.mp hc with h1 | h2
      . rcases Finset.mem_union.mp h1 with hR | hI
        . exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hR)))
        . exact (Finset.mem_filter.mp hI).1
      . exact (Finset.mem_filter.mp h2).1
    have hcard_tot : (sccRightEndpoints A v).card + ((sccB A v).filter (sccIsInternal A v)).card +
        ((sccB A v).filter (sccIsExternal A v)).card <= (sccB A v).card := by
      have h := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h; exact h
    linarith
  have hne_idx : (Finset.univ : Finset (Fin r.states.length)).Nonempty :=
    Exists.intro (Fin.mk 0 hlen_r) (Finset.mem_univ _)
  cases Finset.exists_max_image Finset.univ (fun k : Fin r.states.length => (sccB A (sccAt k)).card) hne_idx with
  | intro kmax hkmax =>
  have hw_le : repairingWidth pF <= (sccB A (sccAt kmax)).card :=
    repairingWidth_le_of_forall (fun t ht => by
      cases hbound_t t ht with | intro k hk =>
      exact le_trans hk (hkmax.2 k (Finset.mem_univ k)))
  exact Exists.intro pF (Exists.intro (sccAt kmax)
    (And.intro (hsccB_sub kmax) (And.intro hw_le (by linarith))))

/-- Primary export for `M3b` (`Theorem 5` and `Corollary 2`): for any `RS59NFA` `A` whose language
has Parikh image `U_n`, even `n >= 2`, nonempty Dyck word `sigma`, and valid chain-subset `F` of
size `sigma.length`, there exists an SCC `v : SCC A` such that `sccB A v <= cfSet F sigma`,
`wordWidth sigma <= (sccB A v).card`, and `2 * wordWidth sigma <= 3 * (sccB A v).card`. -/
theorem claim43_exists_large_scc {Q : Type} [Fintype Q] [DecidableEq Q] {n : Nat}
    {A : RS59NFA Q (Fin (ocaAlphaCard n))} (hA : NFAHasUniversalParikhImage n A)
    (hn_even : 2 * (n / 2) = n) (hn2 : 2 <= n)
    {F : Finset (Fin (n / 2))} {sigma : List Bool} (hdyck : IsDyck sigma) (hne : Not (sigma = []))
    (hFcard : F.card = sigma.length) (hF0 : Membership.mem F (Fin.mk 0 (by linarith)))
    (hFlast : Membership.mem F (Fin.mk (n / 2 - 1) (Nat.sub_lt (by linarith) (by decide : 0 < 1)))) :
    Exists (fun v : SCC A =>
      sccB A v <= cfSet hn_even F sigma hFcard /\
      wordWidth sigma <= (sccB A v).card /\
      2 * wordWidth sigma <= 3 * (sccB A v).card) := by
  cases claim43_repairing_width_le_max_B hA hn_even hn2 hdyck hne hFcard hF0 hFlast with
  | intro pF hp => cases hp with | intro v hv =>
  have hw : wordWidth sigma <= repairingWidth pF :=
    (wordWidth_le_iff hdyck (repairingWidth pF)).mpr (Exists.intro pF le_rfl)
  exact Exists.intro v (And.intro hv.1 (And.intro (le_trans hw hv.2.1) (by linarith [hv.2.1, hv.2.2])))

end PNP.ChistikovV19OCASCCCore
