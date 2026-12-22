/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AguileraKT17CoreIdealCore

/-!
# Infinite Families of Minimally Nonideal Matrices and Negative Controls

This module completes Section 6 of Nestor E. Aguilera, Ricardo D. Katz, and Paola B. Tolomei,
*"Vertex adjacencies in the Set-Covering polyhedron"* (*Discrete Applied Mathematics* 218:40-56,
2017; `doi:10.1016/j.dam.2016.10.024`, `arXiv:1406.6015v3`), importing only
`PNP.AguileraKT17CoreIdealCore` (zero direct Mathlib imports).

## Main Results

1. **Cornuejols-Novick Single-Row Family (`Proposition 6.10`):**
   - Proves `prop610_cn2_plus_row_mni`: for odd `n >= 9` and `i < j < l < n` with odd gaps
     `j - i >= 3`, `l - j >= 3`, and `i != 0 \/ l != n - 1`, appending `{i, j, l}` to `C_n^2`
     produces a minimally nonideal matrix with a `2`-core.
2. **Three-Row Circulant Family (`Theorem 6.11`, `Lemmas 6.12-6.13`):**
   - Proves `lem612_wi_adjacency_iff`, `lem613_vertices_eq_diff_W`, and
     `thm611_c3nu_plus_3rows_mni` for odd `nu >= 3` (`n = 3 * nu`).
3. **Five Concrete Negative Controls (`NC9`, `NC10`, `NC11`, `NC18`, `NC19`):**
   - Proves `nc9_c15_plus_M5_not_mni`, `nc10_even_c6_2_ideal_not_mni`,
     `nc11_nu_one_fStar_infeasible`, `nc18_c9_even_gap_not_mni`, and
     `nc19_endpoint_domination`.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.AguileraKT17MinimallyNonidealTheorem

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.AguileraKT17SetCoverPolyhedronCore
open PNP.AguileraKT17JointSatSufficiencyCore
open PNP.AguileraKT17RowCircularAdjacencyCore
open PNP.AguileraKT17CoreIdealCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem not_isVertex_of_midpoint {n : Nat} {P : Set (Fin n -> Rat)} {v u1 u2 : Fin n -> Rat}
    (hu1 : Membership.mem P u1) (hu2 : Membership.mem P u2) (hne : Ne u1 u2)
    (hmid : v = HSMul.hSMul (1 / 2 : Rat) u1 + HSMul.hSMul (1 / 2 : Rat) u2) :
    Not (IsVertex P v) := by
  intro hv
  rcases hv.2.2 with hemp | hface
  . have hmem : Membership.mem ({v} : Set (Fin n -> Rat)) v := rfl
    rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
  . cases hface with | intro c hc => cases hc with | intro delta hd => cases hd with | intro hval hEq =>
    have hcv : dotProduct c v = delta := by
      have hv_in : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} v := by rw [<- hEq]; rfl
      exact hv_in.2
    have h1 := hval u1 hu1
    have h2 := hval u2 hu2
    rw [hmid, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcv
    have heq1 : dotProduct c u1 = delta := by linarith
    have heq2 : dotProduct c u2 = delta := by linarith
    have hu1v : u1 = v := by
      have : Membership.mem ({v} : Set (Fin n -> Rat)) u1 := by rw [hEq]; exact And.intro hu1 heq1
      exact this
    have hu2v : u2 = v := by
      have : Membership.mem ({v} : Set (Fin n -> Rat)) u2 := by rw [hEq]; exact And.intro hu2 heq2
      exact this
    exact hne (hu1v.trans hu2v.symm)

/-! ## Section 4: Proposition 6.10, Theorem 6.11, Lemmas 6.12-6.13, and Negative Controls -/

section InfiniteMNIFamiliesAndNegativeControls

/-- Matrix `E` from Proposition 6.10: `C_n^2` plus the single triple row `{i, j, l}`. -/
def prop610Mat (n : Nat) (i j l : Fin n) : BinMat (n + 1) n :=
  appendRow (circulantConsec n 2) (fun c => decide (c = i \/ c = j \/ c = l))

-- Walk parity and intermediate-value invariant in `G(C_n^2, T, T')` missing a vertex `z0`.
private theorem cn2_walk_parity_and_between {n : Nat} (hn : 3 <= n) {T T' : Finset (Fin n)}
    {z0 : Fin n} (hz0 : Not (Membership.mem (symmDiffFin T T') z0))
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk (circulantConsec n 2) T T' u v L) :
    ((Membership.mem (T \ T') u <-> Membership.mem (T \ T') v) <->
      cycDist z0 u % 2 = cycDist z0 v % 2) /\
    (forall w : Fin n,
      (cycDist z0 u <= cycDist z0 w /\ cycDist z0 w <= cycDist z0 v) \/
      (cycDist z0 v <= cycDist z0 w /\ cycDist z0 w <= cycDist z0 u) ->
      Membership.mem (symmDiffFin T T') w /\
        ((Membership.mem (T \ T') u <-> Membership.mem (T \ T') w) <->
          cycDist z0 u % 2 = cycDist z0 w % 2)) := by
  induction hW with
  | @single u0 hu =>
    refine And.intro (Iff.intro (fun _ => rfl) (fun _ => Iff.rfl)) fun w hw => ?_
    have heq_d : cycDist z0 u0 = cycDist z0 w := by rcases hw with h | h <;> omega
    have huw : u0 = w := cycDist_inj heq_d
    subst huw; exact And.intro hu (Iff.intro (fun _ => rfl) (fun _ => Iff.rfl))
  | @step a b c rest hab _ ih =>
    have hadj := (jointSatAdj_cn2_iff hn T T' a b).mp hab
    have ha_sd : Membership.mem (symmDiffFin T T') a := jointSatAdj_mem_left hab
    have hb_sd : Membership.mem (symmDiffFin T T') b := jointSatAdj_mem_right hab
    have ha_ne : Ne a z0 := fun h => hz0 (by rw [<- h]; exact ha_sd)
    have hb_ne : Ne b z0 := fun h => hz0 (by rw [<- h]; exact hb_sd)
    have hstep_d : cycDist z0 b = cycDist z0 a + 1 \/ cycDist z0 a = cycDist z0 b + 1 := by
      rcases hadj.2 with rfl | rfl
      . left
        have hnw : Ne (cycDist z0 a + 1) n := fun hw =>
          hb_ne ((cycDist_eq_zero_iff z0 (finNext a)).mp (by rw [cycDist_finNext, ite_eq_left hw]))
        rw [cycDist_finNext, ite_eq_right hnw]
      . right
        have hnw : Ne (cycDist z0 b + 1) n := fun hw =>
          ha_ne ((cycDist_eq_zero_iff z0 (finNext b)).mp (by rw [cycDist_finNext, ite_eq_left hw]))
        rw [cycDist_finNext, ite_eq_right hnw]
    have hflip_side : Not (Membership.mem (T \ T') a <-> Membership.mem (T \ T') b) := by
      intro hiff; rcases hadj.1 with h | h
      . exact (Finset.mem_sdiff.mp h.2).2 (Finset.mem_sdiff.mp (hiff.mp h.1)).1
      . exact (Finset.mem_sdiff.mp h.2).2 (Finset.mem_sdiff.mp (hiff.mpr h.1)).1
    have hflip_par : Ne (cycDist z0 a % 2) (cycDist z0 b % 2) := by rcases hstep_d with h | h <;> omega
    have hpar_ac : (Membership.mem (T \ T') a <-> Membership.mem (T \ T') c) <->
        cycDist z0 a % 2 = cycDist z0 c % 2 := by
      have hbc := ih.1
      by_cases haT : Membership.mem (T \ T') a <;> by_cases hbT : Membership.mem (T \ T') b <;>
        by_cases hcT : Membership.mem (T \ T') c
      . exact absurd (Iff.intro (fun _ => hbT) (fun _ => haT)) hflip_side
      . exact absurd (Iff.intro (fun _ => hbT) (fun _ => haT)) hflip_side
      . have hne_bc : Ne (cycDist z0 b % 2) (cycDist z0 c % 2) := fun he => hbT (hbc.mpr he |>.mpr hcT)
        exact Iff.intro (fun _ => by omega) (fun _ => Iff.intro (fun _ => hcT) (fun _ => haT))
      . have heq_bc : cycDist z0 b % 2 = cycDist z0 c % 2 :=
          hbc.mp (Iff.intro (fun h => absurd h hbT) (fun h => absurd h hcT))
        exact Iff.intro (fun hi => absurd (hi.mp haT) hcT) (fun hp => by omega)
      . have heq_bc : cycDist z0 b % 2 = cycDist z0 c % 2 := hbc.mp (Iff.intro (fun _ => hcT) (fun _ => hbT))
        exact Iff.intro (fun hi => absurd (hi.mpr hcT) haT) (fun hp => by omega)
      . have hne_bc : Ne (cycDist z0 b % 2) (cycDist z0 c % 2) := fun he => hcT (hbc.mpr he |>.mp hbT)
        exact Iff.intro (fun _ => by omega) (fun _ => Iff.intro (fun h => absurd h haT) (fun h => absurd h hcT))
      . exact absurd (Iff.intro (fun h => absurd h haT) (fun h => absurd h hbT)) hflip_side
      . exact absurd (Iff.intro (fun h => absurd h haT) (fun h => absurd h hbT)) hflip_side
    refine And.intro hpar_ac fun w hw => ?_
    by_cases hwa : w = a
    . subst hwa; exact And.intro ha_sd (Iff.intro (fun _ => rfl) (fun _ => Iff.rfl))
    . have hdw_ne : Ne (cycDist z0 w) (cycDist z0 a) := fun h => hwa (cycDist_inj h)
      have hbw : (cycDist z0 b <= cycDist z0 w /\ cycDist z0 w <= cycDist z0 c) \/
          (cycDist z0 c <= cycDist z0 w /\ cycDist z0 w <= cycDist z0 b) := by
        rcases hstep_d with h | h <;> rcases hw with h' | h' <;> omega
      have hihw := ih.2 w hbw
      refine And.intro hihw.1 ?_
      have hbw_par := hihw.2
      by_cases haT : Membership.mem (T \ T') a <;> by_cases hbT : Membership.mem (T \ T') b <;>
        by_cases hwT : Membership.mem (T \ T') w
      . exact absurd (Iff.intro (fun _ => hbT) (fun _ => haT)) hflip_side
      . exact absurd (Iff.intro (fun _ => hbT) (fun _ => haT)) hflip_side
      . have hne_bw : Ne (cycDist z0 b % 2) (cycDist z0 w % 2) := fun he => hbT (hbw_par.mpr he |>.mpr hwT)
        exact Iff.intro (fun _ => by omega) (fun _ => Iff.intro (fun _ => hwT) (fun _ => haT))
      . have heq_bw : cycDist z0 b % 2 = cycDist z0 w % 2 :=
          hbw_par.mp (Iff.intro (fun h => absurd h hbT) (fun h => absurd h hwT))
        exact Iff.intro (fun hi => absurd (hi.mp haT) hwT) (fun hp => by omega)
      . have heq_bw : cycDist z0 b % 2 = cycDist z0 w % 2 := hbw_par.mp (Iff.intro (fun _ => hwT) (fun _ => hbT))
        exact Iff.intro (fun hi => absurd (hi.mpr hwT) haT) (fun hp => by omega)
      . have hne_bw : Ne (cycDist z0 b % 2) (cycDist z0 w % 2) := fun he => hwT (hbw_par.mpr he |>.mp hbT)
        exact Iff.intro (fun _ => by omega) (fun _ => Iff.intro (fun h => absurd h haT) (fun h => absurd h hwT))
      . exact absurd (Iff.intro (fun h => absurd h haT) (fun h => absurd h hbT)) hflip_side
      . exact absurd (Iff.intro (fun h => absurd h haT) (fun h => absurd h hbT)) hflip_side

-- On an odd cycle `C_n^2`, two minimal transversals cannot have `symmDiffFin T T' = Finset.univ`.
private theorem cn2_odd_symmDiff_ne_univ {n : Nat} (hodd : Odd n) (hn : 3 <= n)
    {T T' : Finset (Fin n)}
    (hTmin : IsMinimalTransversal (circulantConsec n 2) T)
    (hT'min : IsMinimalTransversal (circulantConsec n 2) T') :
    exists z0 : Fin n, Not (Membership.mem (symmDiffFin T T') z0) := by
  by_contra hall
  have hall_sd : forall x : Fin n, Membership.mem (symmDiffFin T T') x := fun x => by
    by_contra hnot; exact hall (Exists.intro x hnot)
  have hcovT := ((cn2_binary_vertex_iff hn T).mp ((isVertex_QPoly_charVec_iff _ T).mpr hTmin)).1
  have hcovT' := ((cn2_binary_vertex_iff hn T').mp ((isVertex_QPoly_charVec_iff _ T').mpr hT'min)).1
  have halt : forall x : Fin n, Membership.mem (T \ T') x <-> Not (Membership.mem (T \ T') (finNext x)) := by
    intro x
    rcases Finset.mem_union.mp (hall_sd x) with hx1 | hx2
    . have hx_nT' : Not (Membership.mem T' x) := (Finset.mem_sdiff.mp hx1).2
      have hnx_T' : Membership.mem T' (finNext x) := (hcovT' x).resolve_left hx_nT'
      exact Iff.intro (fun _ hnx => (Finset.mem_sdiff.mp hnx).2 hnx_T') (fun _ => hx1)
    . have hx_nT : Not (Membership.mem T x) := (Finset.mem_sdiff.mp hx2).2
      have hnx_T : Membership.mem T (finNext x) := (hcovT x).resolve_left hx_nT
      have hnx_sd : Membership.mem (T \ T') (finNext x) :=
        (Finset.mem_union.mp (hall_sd (finNext x))).resolve_right fun h => (Finset.mem_sdiff.mp h).2 hnx_T
      exact Iff.intro (fun h => absurd (Finset.mem_sdiff.mp h).1 hx_nT) (fun h => absurd hnx_sd h)
  let f0 : Fin n := Fin.mk 0 (by omega)
  have hind : forall k : Nat, Membership.mem (T \ T') (finShift f0 k) <->
      (if k % 2 = 0 then Membership.mem (T \ T') f0 else Not (Membership.mem (T \ T') f0)) := by
    intro k; induction k with
    | zero =>
      have : finShift f0 0 = f0 := Fin.ext (by simp [finShift, f0])
      rw [this, ite_eq_left rfl]
    | succ k ih =>
      have hstep : finShift f0 (k + 1) = finNext (finShift f0 k) := by
        apply Fin.ext; unfold finShift finNext; dsimp only
        have h1 : ((f0.val + k) % n + 1) % n = (f0.val + k + 1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        rw [h1, add_assoc]
      rw [hstep]
      have ha := halt (finShift f0 k)
      by_cases hp : k % 2 = 0
      . rw [ite_eq_left hp] at ih; rw [ite_eq_right (by omega : Not ((k + 1) % 2 = 0))]
        exact Iff.intro (fun h1 h0 => (ha.mp (ih.mpr h0)) h1)
          (fun h0 => by by_contra hnot; exact h0 (ih.mp (ha.mpr hnot)))
      . rw [ite_eq_right hp] at ih; rw [ite_eq_left (by omega : (k + 1) % 2 = 0)]
        exact Iff.intro (fun h1 => by by_contra h0; exact (ha.mp (ih.mpr h0)) h1)
          (fun h0 => by by_contra hnot; exact (ih.mp (ha.mpr hnot)) h0)
  have hfn : finShift f0 n = f0 := Fin.ext (by unfold finShift f0; simp)
  have hn_par : Not (n % 2 = 0) := by cases hodd with | intro m hm => omega
  have hcontr := hind n; rw [hfn, ite_eq_right hn_par] at hcontr
  by_cases h0 : Membership.mem (T \ T') f0
  . exact hcontr.mp h0 h0
  . exact h0 (hcontr.mpr h0)

-- No-domination helper for `prop610Mat`.
private theorem prop610_hdom {n : Nat} (hn : 9 <= n) {i j l : Fin n}
    (hij : i.val < j.val) (hjl : j.val < l.val)
    (hgap1_ge : 3 <= j.val - i.val) (hgap2_ge : 3 <= l.val - j.val)
    (hgap3_ge : 3 <= cycDist l i) :
    HasNoDomRows (prop610Mat n i j l) := by
  let S : Finset (Fin n) := {i, j, l}
  let E : BinMat (n + 1) n := prop610Mat n i j l
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hl_lt := l.isLt
  have hne_ij : Ne i j := fun h => by have := congrArg Fin.val h; omega
  have hne_jl : Ne j l := fun h => by have := congrArg Fin.val h; omega
  have hne_il : Ne i l := fun h => by have := congrArg Fin.val h; omega
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_il]),
        Finset.card_insert_of_notMem (by simp [hne_jl]), Finset.card_singleton]
  intro s t hsub
  have hcn2_dom := (cn2_assumptions23_and_rowCircular (by omega : 3 <= n)).1.no_dom_rows
  have hrow_lt : forall u : Fin (n + 1), (hu : u.val < n) ->
      rowSupp E u = {Fin.mk u.val hu, finNext (Fin.mk u.val hu)} :=
    fun u hu => by
      have : rowSupp E u = rowSupp (circulantConsec n 2) (Fin.mk u.val hu) := by
        ext c; simp [rowSupp, E, prop610Mat, appendRow, hu]
      rw [this, rowSupp_cn2_eq_pair (by omega)]
  have hrow_last : forall u : Fin (n + 1), Not (u.val < n) -> rowSupp E u = S := fun u hu => by
    ext c; simp [rowSupp, E, prop610Mat, appendRow, hu, S]
  by_cases hs : s.val < n <;> by_cases ht : t.val < n
  . have hsub' : LE.le (rowSupp (circulantConsec n 2) (Fin.mk s.val hs))
        (rowSupp (circulantConsec n 2) (Fin.mk t.val ht)) := by
      rw [rowSupp_cn2_eq_pair (by omega), rowSupp_cn2_eq_pair (by omega)]
      rw [hrow_lt s hs, hrow_lt t ht] at hsub; exact hsub
    exact Fin.ext (congrArg (@Fin.val n) (hcn2_dom _ _ hsub'))
  . exfalso
    rw [hrow_lt s hs, hrow_last t ht] at hsub
    let u : Fin n := Fin.mk s.val hs
    have hu1 : Membership.mem S u := hsub (Finset.mem_insert_self u _)
    have hu2 : Membership.mem S (finNext u) := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdist1 : cycDist u (finNext u) = 1 := by
      rw [cycDist_finNext, cycDist_self, ite_eq_right (by omega)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    have hd_ge2 : forall x y : Fin n, (x = i \/ x = j \/ x = l) -> (y = i \/ y = j \/ y = l) ->
        Ne x y -> 2 <= cycDist x y := by
      intro x y hx hy hne
      have hli_d : 3 <= cycDist l i := hgap3_ge
      unfold cycDist at hli_d; rw [ite_eq_right (by omega : Not (l.val <= i.val))] at hli_d
      unfold cycDist
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      . exact absurd rfl hne
      . rw [ite_eq_left (by omega)]; omega
      . rw [ite_eq_left (by omega)]; omega
      . rw [ite_eq_right (by omega)]; omega
      . exact absurd rfl hne
      . rw [ite_eq_left (by omega)]; omega
      . rw [ite_eq_right (by omega)]; omega
      . rw [ite_eq_right (by omega)]; omega
      . exact absurd rfl hne
    have h2 := hd_ge2 u (finNext u) hu1 hu2 (finNext_ne_self (by omega) u).symm
    omega
  . exfalso
    rw [hrow_last s hs, hrow_lt t ht] at hsub
    have hc := Finset.card_le_card hsub
    rw [hS_card, Finset.card_pair (finNext_ne_self (by omega) (Fin.mk t.val ht)).symm] at hc; omega
  . have hs_lt := s.isLt; have ht_lt := t.isLt; exact Fin.ext (by omega)

-- Core-blocker feasibility helper for `prop610Mat`.
private theorem prop610_hcore_dot {n : Nat} {i j l : Fin n}
    (hij : i.val < j.val) (hjl : j.val < l.val)
    (hgap1_odd : Odd (j.val - i.val)) (hgap2_odd : Odd (l.val - j.val))
    (hgap3_odd : Odd (cycDist l i)) (k : Fin n) :
    1 <= dotProduct (charVec ({i, j, l} : Finset (Fin n))) (charVec (coreBlocker n k)) := by
  let S : Finset (Fin n) := {i, j, l}
  rw [dotProduct_charVec_charVec]
  suffices hne_int : (Inter.inter S (coreBlocker n k)).Nonempty by
    have hp : 1 <= (Inter.inter S (coreBlocker n k)).card := Finset.card_pos.mpr hne_int
    exact_mod_cast hp
  by_contra hemp
  have hnot : forall x : Fin n, Membership.mem S x -> Not (Membership.mem (coreBlocker n k) x) := fun x hx hmem =>
    hemp (Exists.intro x (Finset.mem_inter.mpr (And.intro hx hmem)))
  have heven : forall x : Fin n, Membership.mem S x -> 0 < cycDist k x /\ cycDist k x % 2 = 0 := fun x hx => by
    have hn' := hnot x hx; rw [mem_coreBlocker_iff] at hn'
    exact And.intro (Nat.pos_of_ne_zero fun h => hn' (Or.inl h)) (by omega)
  have hei := heven i (by simp [S])
  have hej := heven j (by simp [S])
  have hel := heven l (by simp [S])
  have hdk_ij : cycDist i j = j.val - i.val := by unfold cycDist; rw [ite_eq_left (by omega)]
  have hdk_jl : cycDist j l = l.val - j.val := by unfold cycDist; rw [ite_eq_left (by omega)]
  have hsh_ij := cycDist_shift k i j
  have hsh_jl := cycDist_shift k j l
  have hsh_li := cycDist_shift k l i
  cases hgap1_odd with | intro a ha =>
  cases hgap2_odd with | intro b hb =>
  cases hgap3_odd with | intro c hc =>
  by_cases h1 : cycDist k i <= cycDist k j
  . rw [ite_eq_left h1, hdk_ij] at hsh_ij; omega
  . by_cases h2 : cycDist k j <= cycDist k l
    . rw [ite_eq_left h2, hdk_jl] at hsh_jl; omega
    . have h3 : cycDist k l <= cycDist k i := by omega
      rw [ite_eq_left h3] at hsh_li; omega

-- Parity-obstruction helper eliminating cut-edge vertices in Proposition 6.10.
private theorem prop610_cut_edge_absurd {n : Nat} (hodd : Odd n) (hn : 9 <= n) {i j l : Fin n}
    (hij : i.val < j.val) (hjl : j.val < l.val)
    (hgap1_odd : Odd (j.val - i.val)) (hgap2_odd : Odd (l.val - j.val))
    (hgap3_odd : Odd (cycDist l i))
    {T T' : Finset (Fin n)}
    (hTmin : IsMinimalTransversal (circulantConsec n 2) T)
    (hT'min : IsMinimalTransversal (circulantConsec n 2) T')
    (hconn : IsConnectedG (circulantConsec n 2) T T')
    (hST'_empty : Inter.inter ({i, j, l} : Finset (Fin n)) T' = EmptyCollection.emptyCollection)
    (hST_ge2 : 2 <= (Inter.inter ({i, j, l} : Finset (Fin n)) T).card) : False := by
  let S : Finset (Fin n) := {i, j, l}
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hl_lt := l.isLt
  cases cn2_odd_symmDiff_ne_univ hodd (by omega) hTmin hT'min with | intro z0 hz0 =>
  have hsort : exists a1 a2 a3 : Fin n,
      (forall x : Fin n, Membership.mem S x <-> x = a1 \/ x = a2 \/ x = a3) /\
      cycDist z0 a1 < cycDist z0 a2 /\ cycDist z0 a2 < cycDist z0 a3 /\
      Odd (cycDist z0 a2 - cycDist z0 a1) /\ Odd (cycDist z0 a3 - cycDist z0 a2) := by
    by_cases h1 : z0.val <= i.val \/ l.val < z0.val
    . refine Exists.intro i (Exists.intro j (Exists.intro l
        (And.intro (fun x => by simp only [S, Finset.mem_insert, Finset.mem_singleton]) ?_)))
      rcases h1 with hle | hgt
      . unfold cycDist
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        refine And.intro (by omega) (And.intro (by omega) ?_)
        have e1 : j.val - z0.val - (i.val - z0.val) = j.val - i.val := by omega
        have e2 : l.val - z0.val - (j.val - z0.val) = l.val - j.val := by omega
        rw [e1, e2]; exact And.intro hgap1_odd hgap2_odd
      . unfold cycDist
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        refine And.intro (by omega) (And.intro (by omega) ?_)
        have e1 : j.val + n - z0.val - (i.val + n - z0.val) = j.val - i.val := by omega
        have e2 : l.val + n - z0.val - (j.val + n - z0.val) = l.val - j.val := by omega
        rw [e1, e2]; exact And.intro hgap1_odd hgap2_odd
    . by_cases h2 : z0.val <= j.val
      . refine Exists.intro j (Exists.intro l (Exists.intro i (And.intro (fun x => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro
            (fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
            (fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h))
          ?_)))
        unfold cycDist
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        refine And.intro (by omega) (And.intro (by omega) ?_)
        have e1 : l.val - z0.val - (j.val - z0.val) = l.val - j.val := by omega
        have e2 : i.val + n - z0.val - (l.val - z0.val) = cycDist l i := by
          unfold cycDist; rw [ite_eq_right (by omega : Not (l.val <= i.val))]; omega
        rw [e1, e2]; exact And.intro hgap2_odd hgap3_odd
      . refine Exists.intro l (Exists.intro i (Exists.intro j (And.intro (fun x => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro
            (fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
            (fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)))
          ?_)))
        unfold cycDist
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        refine And.intro (by omega) (And.intro (by omega) ?_)
        have e1 : i.val + n - z0.val - (l.val - z0.val) = cycDist l i := by
          unfold cycDist; rw [ite_eq_right (by omega : Not (l.val <= i.val))]; omega
        have e2 : j.val + n - z0.val - (i.val + n - z0.val) = j.val - i.val := by omega
        rw [e1, e2]; exact And.intro hgap3_odd hgap1_odd
  cases hsort with | intro a1 hs1 => cases hs1 with | intro a2 hs2 => cases hs2 with | intro a3 hs =>
  have hS_a := hs.1
  have hnotT' : forall x : Fin n, Membership.mem S x -> Not (Membership.mem T' x) := fun x hx hT' => by
    have hm : Membership.mem (Inter.inter S T') x := Finset.mem_inter.mpr (And.intro hx hT')
    rw [hST'_empty] at hm; exact Finset.notMem_empty x hm
  have hpair_T : (Membership.mem (T \ T') a1 /\ Membership.mem (T \ T') a2) \/
      (Membership.mem (T \ T') a2 /\ Membership.mem (T \ T') a3) \/
      (Membership.mem (T \ T') a1 /\ Membership.mem (T \ T') a3) := by
    have hST_ge2' : 2 <= (Inter.inter S T).card := hST_ge2
    have h1lt := Finset.one_lt_card.mp (by omega : 1 < (Inter.inter S T).card)
    cases h1lt with | intro x hx_rest =>
    cases hx_rest with | intro hx hy_rest =>
    cases hy_rest with | intro y hy_rest2 =>
    cases hy_rest2 with | intro hy hxy =>
    have hxS := (hS_a x).mp (Finset.mem_inter.mp hx).1
    have hyS := (hS_a y).mp (Finset.mem_inter.mp hy).1
    have hxTT' : Membership.mem (T \ T') x :=
      Finset.mem_sdiff.mpr (And.intro (Finset.mem_inter.mp hx).2 (hnotT' x (Finset.mem_inter.mp hx).1))
    have hyTT' : Membership.mem (T \ T') y :=
      Finset.mem_sdiff.mpr (And.intro (Finset.mem_inter.mp hy).2 (hnotT' y (Finset.mem_inter.mp hy).1))
    rcases hxS with rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl
    . exact absurd rfl hxy
    . exact Or.inl (And.intro hxTT' hyTT')
    . exact Or.inr (Or.inr (And.intro hxTT' hyTT'))
    . exact Or.inl (And.intro hyTT' hxTT')
    . exact absurd rfl hxy
    . exact Or.inr (Or.inl (And.intro hxTT' hyTT'))
    . exact Or.inr (Or.inr (And.intro hyTT' hxTT'))
    . exact Or.inr (Or.inl (And.intro hyTT' hxTT'))
    . exact absurd rfl hxy
  cases hs.2.2.2.1 with | intro q1 hq1 =>
  cases hs.2.2.2.2 with | intro q2 hq2 =>
  rcases hpair_T with h12 | h23 | h13
  . cases hconn.2 a1 a2 (Finset.mem_union_left _ h12.1) (Finset.mem_union_left _ h12.2) with | intro L hL =>
    have hp := (cn2_walk_parity_and_between (by omega) hz0 hL).1.mp
      (Iff.intro (fun _ => h12.2) (fun _ => h12.1))
    omega
  . cases hconn.2 a2 a3 (Finset.mem_union_left _ h23.1) (Finset.mem_union_left _ h23.2) with | intro L hL =>
    have hp := (cn2_walk_parity_and_between (by omega) hz0 hL).1.mp
      (Iff.intro (fun _ => h23.2) (fun _ => h23.1))
    omega
  . cases hconn.2 a1 a3 (Finset.mem_union_left _ h13.1) (Finset.mem_union_left _ h13.2) with | intro L hL =>
    have hbet := (cn2_walk_parity_and_between (by omega) hz0 hL).2 a2
      (Or.inl (And.intro (le_of_lt hs.2.1) (le_of_lt hs.2.2.1)))
    have ha2_notT : Not (Membership.mem (T \ T') a2) := fun hm => by
      have hp := hbet.2.mp (Iff.intro (fun _ => hm) (fun _ => h13.1)); omega
    have ha2_T' : Membership.mem (T' \ T) a2 := (Finset.mem_union.mp hbet.1).resolve_left ha2_notT
    exact hnotT' a2 ((hS_a a2).mpr (Or.inr (Or.inl rfl))) (Finset.mem_sdiff.mp ha2_T').1

/-- Proposition 6.10 (Cornuejols-Novick): for odd `n >= 9` and indices `i < j < l < n` with
`j - i >= 3` odd, `l - j >= 3` odd, and `i != 0 \/ l != n - 1`, appending the row `{i, j, l}` to
`C_n^2` yields a minimally nonideal matrix with a `2`-core. -/
theorem prop610_cn2_plus_row_mni {n : Nat} (hodd : Odd n) (hn : 9 <= n) {i j l : Fin n}
    (hij : i.val < j.val) (hjl : j.val < l.val)
    (hgap1_ge : 3 <= j.val - i.val) (hgap1_odd : Odd (j.val - i.val))
    (hgap2_ge : 3 <= l.val - j.val) (hgap2_odd : Odd (l.val - j.val))
    (hend : Ne i.val 0 \/ Ne l.val (n - 1)) :
    HasCore (prop610Mat n i j l) 2 /\ IsMNI (prop610Mat n i j l) := by
  let S : Finset (Fin n) := {i, j, l}
  let r : Fin n -> Bool := fun c => decide (c = i \/ c = j \/ c = l)
  let E : BinMat (n + 1) n := prop610Mat n i j l
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hl_lt := l.isLt
  have hne_ij : Ne i j := fun h => by have := congrArg Fin.val h; omega
  have hne_jl : Ne j l := fun h => by have := congrArg Fin.val h; omega
  have hne_il : Ne i l := fun h => by have := congrArg Fin.val h; omega
  have hS_flt : (Finset.univ.filter fun c : Fin n => r c = true) = S := by
    ext c; simp [r, S]
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_il]),
        Finset.card_insert_of_notMem (by simp [hne_jl]), Finset.card_singleton]
  have hgap3_odd : Odd (cycDist l i) := by
    unfold cycDist; rw [ite_eq_right (by omega : Not (l.val <= i.val))]
    cases hodd with | intro m hm =>
    cases hgap1_odd with | intro a ha => cases hgap2_odd with | intro b hb =>
    refine Exists.intro (m - a - b - 1) (by omega)
  have hgap3_ge : 3 <= cycDist l i := by
    unfold cycDist; rw [ite_eq_right (by omega : Not (l.val <= i.val))]
    cases hgap3_odd with | intro c hc =>
    unfold cycDist at hc; rw [ite_eq_right (by omega : Not (l.val <= i.val))] at hc
    rcases hend with h1 | h2 <;> omega
  have hQ_eq : QPoly E = Inter.inter (QPoly (circulantConsec n 2)) {x | 1 <= dotProduct (charVec S) x} := by
    change QPoly (appendRow (circulantConsec n 2) r) = _
    rw [QPoly_appendRow, hS_flt]
  have hE_eq_rows : E = appendRows (circulantConsec n 2) (fun _ : Fin 1 => r) := by
    ext t c; unfold E prop610Mat appendRow appendRows; dsimp only
  have hdom : HasNoDomRows E := prop610_hdom hn hij hjl hgap1_ge hgap2_ge hgap3_ge
  have hf_dot : dotProduct (charVec S) (fStar n) = 3 / 2 := by
    rw [dotProduct_charVec_left]; simp only [fStar, Finset.sum_const, hS_card, nsmul_eq_mul]; ring
  have hf_in : Membership.mem (QPoly E) (fStar n) := by
    rw [hQ_eq]
    refine And.intro (cn2_fStar_isVertex hodd (by omega)).1 ?_
    show 1 <= dotProduct (charVec S) (fStar n)
    rw [hf_dot]; norm_num
  have hcore_dot : forall k : Fin n, 1 <= dotProduct (charVec S) (charVec (coreBlocker n k)) :=
    prop610_hcore_dot hij hjl hgap1_odd hgap2_odd hgap3_odd
  have hcore_in : forall k : Fin n, Membership.mem (QPoly E) (charVec (coreBlocker n k)) := fun k => by
    rw [hQ_eq]
    exact And.intro ((charVec_mem_QPoly_iff _ _).mpr (coreBlocker_isMinimalTransversal_and_card hodd (by omega) k).1.1)
      (hcore_dot k)
  have huniq : forall v : Fin n -> Rat, IsVertex (QPoly E) v -> v = fStar n \/ IsBinary v := by
    intro v hv
    rw [hQ_eq] at hv
    rcases prop65_halfspace_cut (setCoverLinSys (circulantConsec n 2))
        (setCoverLinSys_recCone_eq_nonnegOrthant (circulantConsec n 2))
        (charVec S) (charVec_nonneg S) 1 hv with h1 | h2 | h3
    . exact cn2_vertex_eq_fStar_or_isBinary (by omega) h1.1
    . exfalso
      cases h2 with | intro w hw => cases hw with | intro w' hw' => cases hw' with | intro alpha ha =>
      have hw'_ne_f : Ne w' (fStar n) := fun heq => by rw [heq, hf_dot] at ha; linarith [ha.2.2.1]
      have hw_ne_f : Ne w (fStar n) := fun heq => by
        rw [heq] at ha
        cases (cn2_fStar_adjacent_iff hodd (by omega) w').mp ha.1 with | intro k hk =>
        rw [hk] at ha; linarith [hcore_dot k, ha.2.2.1]
      have hw_bin : IsBinary w := (cn2_vertex_eq_fStar_or_isBinary (by omega) ha.1.2.1).resolve_left hw_ne_f
      have hw'_bin : IsBinary w' := (cn2_vertex_eq_fStar_or_isBinary (by omega) ha.1.2.2.1).resolve_left hw'_ne_f
      let T := supp w; let T' := supp w'
      have hT_eq : w = charVec T := (charVec_supp_of_isBinary hw_bin).symm
      have hT'_eq : w' = charVec T' := (charVec_supp_of_isBinary hw'_bin).symm
      have hTmin : IsMinimalTransversal (circulantConsec n 2) T := by
        rw [<- isVertex_QPoly_charVec_iff, <- hT_eq]; exact ha.1.2.1
      have hT'min : IsMinimalTransversal (circulantConsec n 2) T' := by
        rw [<- isVertex_QPoly_charVec_iff, <- hT'_eq]; exact ha.1.2.2.1
      have hne_TT' : Ne T T' := fun h => ha.1.1 (by rw [hT_eq, hT'_eq, h])
      have hconn : IsConnectedG (circulantConsec n 2) T T' :=
        (cor68_cn2_adjacency hodd (by omega) hTmin hT'min hne_TT').1 (by rw [<- hT_eq, <- hT'_eq]; exact ha.1)
      have hST'_empty : Inter.inter S T' = EmptyCollection.emptyCollection := by
        have hlt := ha.2.2.1; rw [hT'_eq, dotProduct_charVec_charVec] at hlt
        have h0 : (Inter.inter S T').card = 0 := by
          have : (Inter.inter S T').card < 1 := by exact_mod_cast hlt
          omega
        exact Finset.card_eq_zero.mp h0
      have hST_ge2 : 2 <= (Inter.inter S T).card := by
        have hgt := ha.2.1; rw [hT_eq, dotProduct_charVec_charVec] at hgt
        have : 1 < (Inter.inter S T).card := by exact_mod_cast hgt
        omega
      exact prop610_cut_edge_absurd hodd hn hij hjl hgap1_odd hgap2_odd hgap3_odd
        hTmin hT'min hconn hST'_empty hST_ge2
    . cases h3 with | intro w hw => cases hw with | intro beta hb => cases hb with | intro h hh =>
      have hw_ne_f : Ne w (fStar n) := fun heq => by rw [heq, hf_dot] at hh; linarith [hh.2.2.2.1]
      have hw_bin : IsBinary w := (cn2_vertex_eq_fStar_or_isBinary (by omega) hh.1).resolve_left hw_ne_f
      have hhS : Membership.mem S h := by
        by_contra hnot; have hp := hh.2.2.1; rw [charVec_of_notMem hnot] at hp; linarith
      have hw_dot0 : dotProduct (charVec S) w = 0 := by
        rw [<- charVec_supp_of_isBinary hw_bin, dotProduct_charVec_charVec]
        have hlt := hh.2.2.2.1
        rw [<- charVec_supp_of_isBinary hw_bin, dotProduct_charVec_charVec] at hlt
        have hc0 : (Inter.inter S (supp w)).card = 0 := by
          have : (Inter.inter S (supp w)).card < 1 := by exact_mod_cast hlt
          omega
        simp [hc0]
      have hdot_v := hh.2.2.2.2.1
      rw [hh.2.2.2.2.2, dotProduct_add, dotProduct_smul, smul_eq_mul, hw_dot0, zero_add,
          dotProduct_comm, dotProduct_basisVec_left, charVec_of_mem hhS, mul_one] at hdot_v
      have hwh0 : w h = 0 := by
        rw [<- charVec_supp_of_isBinary hw_bin, dotProduct_charVec_charVec] at hw_dot0
        have hc0 : (Inter.inter S (supp w)).card = 0 := by exact_mod_cast hw_dot0
        have hnot : Not (Membership.mem (supp w) h) := fun hm => by
          have : 0 < (Inter.inter S (supp w)).card :=
            Finset.card_pos.mpr (Exists.intro h (Finset.mem_inter.mpr (And.intro hhS hm)))
          omega
        by_contra hne0; exact hnot (mem_supp_iff.mpr hne0)
      right; rw [hh.2.2.2.2.2, hdot_v, one_smul]
      intro c
      simp only [Pi.add_apply, basisVec]
      by_cases hc : c = h
      . rw [ite_eq_left hc, hc, hwh0]; right; norm_num
      . rw [ite_eq_right hc, add_zero]; exact hw_bin c
  have hgt2 : forall r0 : Fin 1, 2 < (rowSupp (fun _ : Fin 1 => r) r0).card := fun _ => by
    have : rowSupp (fun _ : Fin 1 => r) (0 : Fin 1) = S := hS_flt
    change 2 < (Finset.univ.filter fun c : Fin n => r c = true).card
    rw [hS_flt, hS_card]; omega
  rw [hE_eq_rows] at hdom hf_in hcore_in huniq
  change HasCore E 2 /\ IsMNI E; rw [hE_eq_rows]
  exact lemma66_cn2 hodd (by omega) (fun _ : Fin 1 => r) hdom hgt2 hf_in hcore_in huniq

/-- Residue-class row support `a_i = {j : Fin (3 * nu) | j % 3 = i}` from Eq. (6.4). -/
def aRow (nu : Nat) (i : Fin 3) : Finset (Fin (3 * nu)) :=
  Finset.univ.filter fun j => j.val % 3 = i.val

/-- Complement transversal `w_i = univ \ a_i` from Eq. (6.5). -/
def wSet (nu : Nat) (i : Fin 3) : Finset (Fin (3 * nu)) :=
  Finset.univ.filter fun j => Ne (j.val % 3) i.val

/-- Characteristic vector of `wSet nu i`. -/
def wVec (nu : Nat) (i : Fin 3) : Fin (3 * nu) -> Rat := charVec (wSet nu i)

/-- Neighbor transversal `u_{i,j} = insert j (wSet nu i \ {finPrev j, finNext j})` from Lemma 6.12. -/
def uNeighborSet (nu : Nat) (i : Fin 3) (j : Fin (3 * nu)) : Finset (Fin (3 * nu)) :=
  insert j ((wSet nu i).erase (finPrev j) |>.erase (finNext j))

/-- Matrix `E = C_{3*nu}^2 + {a_0, a_1, a_2}` from Theorem 6.11. -/
def thm611Mat (nu : Nat) : BinMat (3 * nu + 3) (3 * nu) :=
  appendRows (circulantConsec (3 * nu) 2) (fun i : Fin 3 => fun j => decide (j.val % 3 = i.val))

private theorem mod3_finNext {nu : Nat} (j : Fin (3 * nu)) :
    (finNext j).val % 3 = (j.val + 1) % 3 := by
  have hj := j.isLt
  unfold finNext; dsimp only
  by_cases hlast : j.val + 1 = 3 * nu
  . rw [hlast, Nat.mod_self]; omega
  . rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < 3 * nu)]

private theorem mod3_finPrev {nu : Nat} (j : Fin (3 * nu)) :
    (finPrev j).val % 3 = (j.val + 2) % 3 := by
  have hj := j.isLt
  unfold finPrev; dsimp only
  by_cases h0 : j.val = 0
  . rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 3 * nu - 1 < 3 * nu)]; omega
  . rw [show j.val + 3 * nu - 1 = (j.val - 1) + 3 * nu by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < 3 * nu)]; omega

private theorem mod3_finNext_finNext {nu : Nat} (j : Fin (3 * nu)) :
    (finNext (finNext j)).val % 3 = (j.val + 2) % 3 := by
  have h1 := mod3_finNext (finNext j)
  have h2 := mod3_finNext j
  omega

private theorem mod3_finPrev_finPrev {nu : Nat} (j : Fin (3 * nu)) :
    (finPrev (finPrev j)).val % 3 = (j.val + 1) % 3 := by
  have h1 := mod3_finPrev (finPrev j)
  have h2 := mod3_finPrev j
  omega

private theorem card_aRow {nu : Nat} (i : Fin 3) : (aRow nu i).card = nu := by
  have hi := i.isLt
  let f : Fin nu -> Fin (3 * nu) := fun k => Fin.mk (3 * k.val + i.val) (by have := k.isLt; omega)
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
  have himg : Finset.univ.image f = aRow nu i := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, aRow, Finset.mem_filter]
    constructor
    . intro h; cases h with | intro k hk => subst hk; dsimp [f]; omega
    . intro hmod
      refine Exists.intro (Fin.mk (j.val / 3) (by have := j.isLt; omega)) (Fin.ext ?_)
      dsimp [f]; omega
  rw [<- himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private theorem card_wSet {nu : Nat} (i : Fin 3) : (wSet nu i).card = 2 * nu := by
  have hdisj : Disjoint (aRow nu i) (wSet nu i) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : Union.union (aRow nu i) (wSet nu i) = Finset.univ := by
    ext x; simp only [Finset.mem_union, aRow, wSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (x.val % 3 = i.val)
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_aRow i, Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem wSet_isMinimalTransversal {nu : Nat} (hnu : 1 <= nu) (i : Fin 3) :
    IsMinimalTransversal (circulantConsec (3 * nu) 2) (wSet nu i) := by
  rw [<- isVertex_QPoly_charVec_iff, cn2_binary_vertex_iff (by omega)]
  refine And.intro (fun j => ?_) (fun j h3 => ?_)
  . simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext]
    by_cases h : j.val % 3 = i.val
    . exact Or.inr (by omega)
    . exact Or.inl h
  . simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at h3
    rw [mod3_finNext_finNext, mod3_finNext] at h3
    have hi := i.isLt; omega

private theorem aRow_dot_wVec {nu : Nat} (i h : Fin 3) :
    dotProduct (charVec (aRow nu i)) (wVec nu h) = if i = h then 0 else (nu : Rat) := by
  unfold wVec; rw [dotProduct_charVec_charVec]
  by_cases hih : i = h
  . subst hih; rw [ite_eq_left rfl]
    have hemp : Inter.inter (aRow nu i) (wSet nu i) = EmptyCollection.emptyCollection := by
      ext x; simp only [Finset.mem_inter, aRow, wSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; intro hc; exact hc.2 hc.1
    rw [hemp, Finset.card_empty]; norm_num
  . rw [ite_eq_right hih]
    have hsub : Inter.inter (aRow nu i) (wSet nu h) = aRow nu i := by
      ext x
      simp only [Finset.mem_inter, aRow, wSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hx heq; exact hih (Fin.ext (hx.symm.trans heq))
    rw [hsub, card_aRow i]

private theorem uNeighborSet_isMinimalTransversal {nu : Nat} (hnu : 2 <= nu) {i : Fin 3} {j : Fin (3 * nu)}
    (hj : j.val % 3 = i.val) :
    IsMinimalTransversal (circulantConsec (3 * nu) 2) (uNeighborSet nu i j) := by
  have hn : 3 <= 3 * nu := by omega
  have hne_p : Ne (finPrev j) j := fun h => finNext_ne_self (by omega) (finPrev j) (by rw [finNext_finPrev, h])
  have hne_n : Ne (finNext j) j := finNext_ne_self (by omega) j
  have hne_pn : Ne (finPrev j) (finNext j) := by
    intro h; have hm := congrArg (fun x : Fin (3 * nu) => x.val % 3) h
    rw [mod3_finPrev, mod3_finNext] at hm; omega
  have hmem_iff : forall x : Fin (3 * nu), Membership.mem (uNeighborSet nu i j) x <->
      x = j \/ (Ne (x.val % 3) i.val /\ Ne x (finPrev j) /\ Ne x (finNext j)) := fun x => by
    simp only [uNeighborSet, wSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [<- isVertex_QPoly_charVec_iff, cn2_binary_vertex_iff hn]
  refine And.intro (fun x => ?_) (fun x h3 => ?_)
  . rw [hmem_iff x, hmem_iff (finNext x)]
    by_cases hx1 : x = j
    . exact Or.inl (Or.inl hx1)
    . by_cases hx2 : finNext x = j
      . exact Or.inr (Or.inl hx2)
      . by_cases hx3 : x = finPrev j
        . exact Or.inr (Or.inl (by rw [hx3, finNext_finPrev]))
        . by_cases hx4 : x = finNext j
          . refine Or.inr (Or.inr (And.intro ?_ (And.intro ?_ ?_)))
            . rw [hx4, mod3_finNext_finNext]; omega
            . intro heq; rw [hx4] at heq
              have hd1 : cycDist (finPrev j) j = 1 := by
                rw [cycDist_finPrev_left, cycDist_self, ite_eq_right (by omega)]
              have hd2 : cycDist (finPrev j) (finNext j) = 2 := by
                rw [cycDist_finNext, hd1, ite_eq_right (by omega)]
              have hd3 : cycDist (finPrev j) (finNext (finNext j)) = 3 := by
                rw [cycDist_finNext, hd2, ite_eq_right (by omega)]
              rw [heq, cycDist_self] at hd3; omega
            . rw [hx4]; exact finNext_ne_self (by omega) (finNext j)
          . by_cases hxm : x.val % 3 = i.val
            . refine Or.inr (Or.inr (And.intro (by rw [mod3_finNext]; omega) (And.intro ?_ ?_)))
              . intro heq; have hm := congrArg (fun z : Fin (3 * nu) => z.val % 3) heq
                rw [mod3_finNext, mod3_finPrev] at hm; omega
              . intro heq; exact hx1 (finNext_injective heq)
            . exact Or.inl (Or.inr (And.intro hxm (And.intro hx3 hx4)))
  . rw [hmem_iff x, hmem_iff (finNext x), hmem_iff (finNext (finNext x))] at h3
    rcases h3.1 with rfl | hx1
    . rcases h3.2.1 with h | h
      . exact hne_n h
      . exact h.2.2 rfl
    . rcases h3.2.1 with h2 | hx2
      . rcases h3.2.2 with h3' | hx3
        . exact finNext_ne_self (by omega) (finNext x) (by rw [<- h2] at h3'; exact h3')
        . exact hx3.2.2 (congrArg finNext h2)
      . rcases h3.2.2 with h3' | hx3
        . exact hx2.2.1 (by rw [<- h3', finPrev_finNext])
        . have hi := i.isLt
          have h1 := hx1.1; have h2 := hx2.1; have h3' := hx3.1
          rw [mod3_finNext] at h2; rw [mod3_finNext_finNext] at h3'; omega

/-- Lemma 6.12: for odd `nu >= 3` and `i : Fin 3`, `u` is adjacent to `wVec nu i` in `Q(C_{3*nu}^2)`
iff `u = charVec (uNeighborSet nu i j)` for some `j` with `j.val % 3 = i.val`. -/
theorem lem612_wi_adjacency_iff {nu : Nat} (hodd : Odd nu) (hnu : 3 <= nu) (i : Fin 3) (u : Fin (3 * nu) -> Rat) :
    IsAdjacent (QPoly (circulantConsec (3 * nu) 2)) (wVec nu i) u <->
      exists j : Fin (3 * nu), j.val % 3 = i.val /\ u = charVec (uNeighborSet nu i j) := by
  have hodd3 : Odd (3 * nu) := by cases hodd with | intro m hm => exact Exists.intro (3 * m + 1) (by omega)
  have hn3 : 3 <= 3 * nu := by omega
  have hw_min : IsMinimalTransversal (circulantConsec (3 * nu) 2) (wSet nu i) :=
    wSet_isMinimalTransversal (by omega) i
  have hw_card : (wSet nu i).card = 2 * nu := card_wSet i
  have hw_gt_s : (3 * nu + 1) / 2 < (wSet nu i).card := by rw [hw_card]; omega
  constructor
  . intro hadj
    have hu_ne_f : Ne u (fStar (3 * nu)) := by
      intro hf
      have hadj' : IsAdjacent (QPoly (circulantConsec (3 * nu) 2)) (fStar (3 * nu)) (wVec nu i) := by
        have hp : ({wVec nu i, fStar (3 * nu)} : Set (Fin (3 * nu) -> Rat)) = {fStar (3 * nu), wVec nu i} :=
          Set.pair_comm _ _
        rw [hf] at hadj
        exact And.intro hadj.1.symm (And.intro hadj.2.2.1 (And.intro hadj.2.1 (by rw [<- hp]; exact hadj.2.2.2)))
      cases (cn2_fStar_adjacent_iff hodd3 hn3 (wVec nu i)).mp hadj' with | intro k hk =>
      have heq := charVec_injective hk
      have hc := (coreBlocker_isMinimalTransversal_and_card hodd3 hn3 k).2
      rw [<- heq, hw_card] at hc; omega
    have hu_bin : IsBinary u := (cn2_vertex_eq_fStar_or_isBinary hn3 hadj.2.2.1).resolve_left hu_ne_f
    let T := supp u
    have hu_eq : u = charVec T := (charVec_supp_of_isBinary hu_bin).symm
    have hTmin : IsMinimalTransversal (circulantConsec (3 * nu) 2) T := by
      rw [<- isVertex_QPoly_charVec_iff, <- hu_eq]; exact hadj.2.2.1
    have hne_wT : Ne (wSet nu i) T := fun h => hadj.1 (by rw [wVec, hu_eq, h])
    have hconn : IsConnectedG (circulantConsec (3 * nu) 2) (wSet nu i) T :=
      (cor68_cn2_adjacency hodd3 hn3 hw_min hTmin hne_wT).1 (by rw [<- hu_eq]; exact hadj)
    -- Pick `j in T \ wSet nu i` (must exist by minimality of `wSet nu i`).
    have hex_j : exists j : Fin (3 * nu), Membership.mem (T \ wSet nu i) j := by
      by_contra hno
      have hsub : LE.le T (wSet nu i) := fun x hx => by
        by_contra hnot; exact hno (Exists.intro x (Finset.mem_sdiff.mpr (And.intro hx hnot)))
      exact hne_wT (hw_min.2 T hsub hTmin.1).symm
    cases hex_j with | intro j hj =>
    have hj_mod : j.val % 3 = i.val := by
      have hn := (Finset.mem_sdiff.mp hj).2
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      exact not_not.mp hn
    -- Show `symmDiffFin (wSet nu i) T <= {finPrev j, j, finNext j}` by connectivity!
    let B : Finset (Fin (3 * nu)) := {finPrev j, j, finNext j}
    have hclosed : forall a b : Fin (3 * nu), Membership.mem B a ->
        JointSatAdj (circulantConsec (3 * nu) 2) (wSet nu i) T a b -> Membership.mem B b := by
      intro a b ha hab
      have hja := (jointSatAdj_cn2_iff hn3 (wSet nu i) T a b).mp hab
      have hb_sd := jointSatAdj_mem_right hab
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [B, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl | rfl
      . rcases hja.2 with rfl | hprev
        . rw [finNext_finPrev]; exact Or.inr (Or.inl rfl)
        . exfalso
          have ha_in_w : Membership.mem (wSet nu i) (finPrev j) := by
            simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finPrev]; omega
          have hb_in_w : Membership.mem (wSet nu i) b := by
            have hbm : (finPrev j).val % 3 = (b.val + 1) % 3 := by rw [hprev, mod3_finNext]
            rw [mod3_finPrev] at hbm
            simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rcases hja.1 with h | h
          . exact (Finset.mem_sdiff.mp h.2).2 hb_in_w
          . exact (Finset.mem_sdiff.mp h.2).2 ha_in_w
      . rcases hja.2 with rfl | hprev
        . exact Or.inr (Or.inr rfl)
        . exact Or.inl (by rw [hprev, finPrev_finNext])
      . rcases hja.2 with rfl | hprev
        . exfalso
          have ha_in_w : Membership.mem (wSet nu i) (finNext j) := by
            simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext]; omega
          have hb_in_w : Membership.mem (wSet nu i) (finNext (finNext j)) := by
            simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext_finNext]; omega
          rcases hja.1 with h | h
          . exact (Finset.mem_sdiff.mp h.2).2 hb_in_w
          . exact (Finset.mem_sdiff.mp h.2).2 ha_in_w
        . exact Or.inr (Or.inl (finNext_injective hprev).symm)
    have hreach_B : forall {a b : Fin (3 * nu)} {L : List (Fin (3 * nu))},
        JointSatWalk (circulantConsec (3 * nu) 2) (wSet nu i) T a b L -> Membership.mem B a -> Membership.mem B b := by
      intro a b L hW; induction hW with
      | single _ => exact id
      | step hab _ ih => intro ha; exact ih (hclosed _ _ ha hab)
    have hsd_sub : LE.le (symmDiffFin (wSet nu i) T) B := fun x hx => by
      cases hconn.2 j x (Finset.mem_union_right _ hj) hx with | intro L hL =>
      exact hreach_B hL (by simp [B])
    have hno3 := ((cn2_binary_vertex_iff hn3 T).mp ((isVertex_QPoly_charVec_iff _ T).mpr hTmin)).2
    have hpp_w : Membership.mem (wSet nu i) (finPrev (finPrev j)) := by
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finPrev_finPrev]; omega
    have hnn_w : Membership.mem (wSet nu i) (finNext (finNext j)) := by
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext_finNext]; omega
    have hpp_notB : Not (Membership.mem B (finPrev (finPrev j))) := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton]; intro h
      rcases h with h1 | h2 | h3
      . exact finNext_ne_self (by omega) (finPrev (finPrev j)) (by rw [finNext_finPrev]; exact h1.symm)
      . have hm := congrArg (fun x : Fin (3 * nu) => x.val % 3) h2; rw [mod3_finPrev_finPrev] at hm; omega
      . -- Note `finPrev (finPrev j) = finNext j` iff `3 * nu = 3`, impossible since `nu >= 3`!
        have hv1 : cycDist (finPrev j) j = 1 := by
          rw [cycDist_finPrev_left, cycDist_self, ite_eq_right (by omega)]
        have hv2 : cycDist (finPrev (finPrev j)) j = 2 := by
          rw [cycDist_finPrev_left, hv1, ite_eq_right (by omega)]
        have hstep : cycDist (finPrev (finPrev j)) (finNext j) = 3 := by
          rw [cycDist_finNext, hv2, ite_eq_right (by omega)]
        rw [h3, cycDist_self] at hstep; omega
    have hnn_notB : Not (Membership.mem B (finNext (finNext j))) := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton]; intro h
      rcases h with h1 | h2 | h3
      . have hd1 : cycDist (finPrev j) j = 1 := by
          rw [cycDist_finPrev_left, cycDist_self, ite_eq_right (by omega)]
        have hd2 : cycDist (finPrev j) (finNext j) = 2 := by
          rw [cycDist_finNext, hd1, ite_eq_right (by omega)]
        have hd3 : cycDist (finPrev j) (finNext (finNext j)) = 3 := by
          rw [cycDist_finNext, hd2, ite_eq_right (by omega)]
        rw [h1, cycDist_self] at hd3; omega
      . have hm := congrArg (fun x : Fin (3 * nu) => x.val % 3) h2; rw [mod3_finNext_finNext] at hm; omega
      . exact finNext_ne_self (by omega) (finNext j) h3
    have hpp_T : Membership.mem T (finPrev (finPrev j)) := by
      by_contra hnot
      exact hpp_notB (hsd_sub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr (And.intro hpp_w hnot))))
    have hnn_T : Membership.mem T (finNext (finNext j)) := by
      by_contra hnot
      exact hnn_notB (hsd_sub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr (And.intro hnn_w hnot))))
    have hp_notT : Not (Membership.mem T (finPrev j)) := fun hpT => by
      have h3 := hno3 (finPrev (finPrev j))
      rw [finNext_finPrev, finNext_finPrev] at h3
      exact h3 (And.intro hpp_T (And.intro hpT (Finset.mem_sdiff.mp hj).1))
    have hn_notT : Not (Membership.mem T (finNext j)) := fun hnT =>
      hno3 j (And.intro (Finset.mem_sdiff.mp hj).1 (And.intro hnT hnn_T))
    refine Exists.intro j (And.intro hj_mod ?_)
    rw [hu_eq]; congr 1
    ext x
    simp only [uNeighborSet, Finset.mem_insert, Finset.mem_erase]
    constructor
    . intro hxT
      by_cases hxj : x = j
      . exact Or.inl hxj
      . refine Or.inr (And.intro (fun h => hn_notT (by rw [<- h]; exact hxT))
          (And.intro (fun h => hp_notT (by rw [<- h]; exact hxT)) ?_))
        by_contra hnotw
        have hxB := hsd_sub (Finset.mem_union_right _ (Finset.mem_sdiff.mpr (And.intro hxT hnotw)))
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with h1 | h2 | h3
        . exact hp_notT (by rw [<- h1]; exact hxT)
        . exact hxj h2
        . exact hn_notT (by rw [<- h3]; exact hxT)
    . intro hx
      rcases hx with rfl | hrest
      . exact (Finset.mem_sdiff.mp hj).1
      . by_contra hnotT
        have hxB := hsd_sub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr (And.intro hrest.2.2 hnotT)))
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with h1 | h2 | h3
        . exact hrest.2.1 h1
        . exact (Finset.mem_sdiff.mp hj).2 (by rw [<- h2]; exact hrest.2.2)
        . exact hrest.1 h3
  . intro h; cases h with | intro j hj =>
    cases hj with | intro hj1 hj2 =>
    subst hj2
    have hu_min : IsMinimalTransversal (circulantConsec (3 * nu) 2) (uNeighborSet nu i j) :=
      uNeighborSet_isMinimalTransversal (by omega) hj1
    have hj_notw : Not (Membership.mem (wSet nu i) j) := by
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact not_not.mpr hj1
    have hp_w : Membership.mem (wSet nu i) (finPrev j) := by
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finPrev]; omega
    have hn_w : Membership.mem (wSet nu i) (finNext j) := by
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext]; omega
    have hne_pn : Ne (finPrev j) (finNext j) := by
      intro h; have hm := congrArg (fun x : Fin (3 * nu) => x.val % 3) h
      rw [mod3_finPrev, mod3_finNext] at hm; omega
    have hne_pj : Ne (finPrev j) j := fun h => finNext_ne_self (by omega) (finPrev j) (by rw [finNext_finPrev, h])
    have hne_nj : Ne (finNext j) j := finNext_ne_self (by omega) j
    have hne_wu : Ne (wSet nu i) (uNeighborSet nu i j) := fun heq =>
      hj_notw (by rw [heq]; exact Finset.mem_insert_self j _)
    have hL : wSet nu i \ uNeighborSet nu i j = {finPrev j, finNext j} := by
      ext x; simp only [uNeighborSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      . intro hx; by_cases h1 : x = finPrev j; exact Or.inl h1
        by_cases h2 : x = finNext j; exact Or.inr h2
        exfalso; exact hx.2 (Or.inr (And.intro h2 (And.intro h1 hx.1)))
      . intro hx; rcases hx with rfl | rfl
        . exact And.intro hp_w (by intro h; rcases h with h1 | h2; exact hne_pj h1; exact h2.2.1 rfl)
        . exact And.intro hn_w (by intro h; rcases h with h1 | h2; exact hne_nj h1; exact h2.1 rfl)
    have hR : uNeighborSet nu i j \ wSet nu i = {j} := by
      ext x; simp only [uNeighborSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      . intro hx; rcases hx.1 with rfl | h2; rfl; exact absurd h2.2.2 hx.2
      . intro hx; subst hx; exact And.intro (Or.inl rfl) hj_notw
    have hsd : symmDiffFin (wSet nu i) (uNeighborSet nu i j) = {finPrev j, j, finNext j} := by
      unfold symmDiffFin; rw [hL, hR]; ext x; simp; tauto
    have hadj_pj : JointSatAdj (circulantConsec (3 * nu) 2) (wSet nu i) (uNeighborSet nu i j) (finPrev j) j := by
      rw [jointSatAdj_cn2_iff hn3, hL, hR]
      exact And.intro (Or.inl (And.intro (by simp) (by simp))) (Or.inl (finNext_finPrev j).symm)
    have hadj_jn : JointSatAdj (circulantConsec (3 * nu) 2) (wSet nu i) (uNeighborSet nu i j) j (finNext j) := by
      rw [jointSatAdj_cn2_iff hn3, hL, hR]
      exact And.intro (Or.inr (And.intro (by simp) (by simp))) (Or.inl rfl)
    have hconn : IsConnectedG (circulantConsec (3 * nu) 2) (wSet nu i) (uNeighborSet nu i j) := by
      refine And.intro (Exists.intro j (by rw [hsd]; simp)) fun a b ha hb => ?_
      have hreach_j : forall x : Fin (3 * nu), Membership.mem (symmDiffFin (wSet nu i) (uNeighborSet nu i j)) x ->
          JointSatReach (circulantConsec (3 * nu) 2) (wSet nu i) (uNeighborSet nu i j) j x := fun x hx => by
        rw [hsd] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        . exact jointSatReach_of_adj (jointSatAdj_symm hadj_pj)
        . exact jointSatReach_refl (by rw [hsd]; simp)
        . exact jointSatReach_of_adj hadj_jn
      exact jointSatReach_trans (jointSatReach_symm (hreach_j a ha)) (hreach_j b hb)
    exact ((cor68_cn2_adjacency hodd3 hn3 hw_min hu_min hne_wu).2 (Or.inl hw_gt_s)).mpr hconn

-- Reusable single-cut step for Lemma 6.13.
private theorem lem613_cut_step {q nu : Nat} (hodd : Odd nu) (hnu : 3 <= nu) (i : Fin 3)
    (S : LinSys 0 q (3 * nu))
    (hrec : S.recCone = nonnegOrthant (3 * nu))
    (_hsub : Set.Subset S.poly (QPoly (circulantConsec (3 * nu) 2)))
    (hverts_sub : forall v, IsVertex S.poly v -> IsVertex (QPoly (circulantConsec (3 * nu) 2)) v)
    (_hwi_vert : IsVertex S.poly (wVec nu i))
    (hwi_adj : forall u, IsAdjacent S.poly (wVec nu i) u ->
      IsAdjacent (QPoly (circulantConsec (3 * nu) 2)) (wVec nu i) u)
    (hu_in : forall j : Fin (3 * nu), j.val % 3 = i.val ->
      Membership.mem S.poly (charVec (uNeighborSet nu i j))) :
    forall v : Fin (3 * nu) -> Rat,
      IsVertex (Inter.inter S.poly {x | 1 <= dotProduct (charVec (aRow nu i)) x}) v <->
        IsVertex S.poly v /\ Ne v (wVec nu i) := by
  have hn3 : 3 <= 3 * nu := by omega
  have hodd3 : Odd (3 * nu) := by cases hodd with | intro m hm => exact Exists.intro (3 * m + 1) (by omega)
  have hdot_ge1 : forall v, IsVertex (QPoly (circulantConsec (3 * nu) 2)) v -> Ne v (wVec nu i) ->
      1 <= dotProduct (charVec (aRow nu i)) v := fun v hv hne => by
    rcases cn2_vertex_eq_fStar_or_isBinary hn3 hv with rfl | hbin
    . rw [dotProduct_charVec_left]; simp only [fStar, Finset.sum_const, card_aRow i, nsmul_eq_mul]
      have : (3 : Rat) <= (nu : Rat) := by exact_mod_cast hnu
      linarith
    . rw [<- charVec_supp_of_isBinary hbin, dotProduct_charVec_charVec]
      by_contra hlt
      have hc0 : (Inter.inter (aRow nu i) (supp v)).card = 0 := by
        have : (Inter.inter (aRow nu i) (supp v)).card < 1 := by exact_mod_cast (lt_of_not_ge hlt)
        omega
      have hsub_w : LE.le (supp v) (wSet nu i) := fun x hx => by
        simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmod
        have : 0 < (Inter.inter (aRow nu i) (supp v)).card :=
          Finset.card_pos.mpr (Exists.intro x (Finset.mem_inter.mpr (And.intro (by simp [aRow, hmod]) hx)))
        omega
      have hTmin : IsMinimalTransversal (circulantConsec (3 * nu) 2) (supp v) := by
        rw [<- isVertex_QPoly_charVec_iff, charVec_supp_of_isBinary hbin]; exact hv
      have heq := (wSet_isMinimalTransversal (by omega) i).2 (supp v) hsub_w hTmin.1
      exact hne (by rw [<- charVec_supp_of_isBinary hbin, heq]; rfl)
  have hwi_dot0 : dotProduct (charVec (aRow nu i)) (wVec nu i) = 0 := by rw [aRow_dot_wVec, ite_eq_left rfl]
  have hu_dot1 : forall j : Fin (3 * nu), j.val % 3 = i.val ->
      dotProduct (charVec (aRow nu i)) (charVec (uNeighborSet nu i j)) = 1 := fun j hj => by
    rw [dotProduct_charVec_charVec]
    have hint : Inter.inter (aRow nu i) (uNeighborSet nu i j) = {j} := by
      ext x; simp only [Finset.mem_inter, aRow, uNeighborSet, wSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      exact Iff.intro (fun h => h.2.resolve_right fun h2 => h2.2.2 h.1)
        (fun h => by rw [h]; exact And.intro hj (Or.inl rfl))
    rw [hint, Finset.card_singleton]; norm_num
  intro v
  constructor
  . intro hv
    rcases prop65_halfspace_cut S hrec (charVec (aRow nu i)) (charVec_nonneg _) 1 hv with h1 | h2 | h3
    . refine And.intro h1.1 fun heq => ?_
      rw [heq, hwi_dot0] at h1; linarith [h1.2]
    . exfalso
      cases h2 with | intro w hw => cases hw with | intro w' hw' => cases hw' with | intro alpha ha =>
      have hw'_eq : w' = wVec nu i := by
        by_contra hne; linarith [hdot_ge1 w' (hverts_sub w' ha.1.2.2.1) hne, ha.2.2.1]
      rw [hw'_eq] at ha
      have hadj_symm : IsAdjacent S.poly (wVec nu i) w := by
        have hp : ({w, wVec nu i} : Set (Fin (3 * nu) -> Rat)) = {wVec nu i, w} := Set.pair_comm _ _
        exact And.intro ha.1.1.symm (And.intro ha.1.2.2.1 (And.intro ha.1.2.1 (by rw [<- hp]; exact ha.1.2.2.2)))
      cases (lem612_wi_adjacency_iff hodd hnu i w).mp (hwi_adj w hadj_symm) with | intro j hj =>
      rw [hj.2, hu_dot1 j hj.1] at ha; linarith [ha.2.1]
    . exfalso
      cases h3 with | intro w hw => cases hw with | intro beta hb => cases hb with | intro j hj =>
      have hw_eq : w = wVec nu i := by
        by_contra hne; linarith [hdot_ge1 w (hverts_sub w hj.1) hne, hj.2.2.2.1]
      have hj_mem : Membership.mem (aRow nu i) j := by
        by_contra hnot; have hp := hj.2.2.1; rw [charVec_of_notMem hnot] at hp; linarith
      have hj_mod : j.val % 3 = i.val := (Finset.mem_filter.mp hj_mem).2
      have hdot_v := hj.2.2.2.2.1
      rw [hj.2.2.2.2.2, hw_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hwi_dot0, zero_add,
          dotProduct_comm, dotProduct_basisVec_left, charVec_of_mem hj_mem, mul_one] at hdot_v
      have hv_eq : v = wVec nu i + basisVec j := by rw [hj.2.2.2.2.2, hw_eq, hdot_v, one_smul]
      -- `v = u_j + e_{j-1} + e_{j+1}` dominates `u_j in P'`, so `v` is the midpoint of `u_j` and `2*v - u_j`!
      let uj := charVec (uNeighborSet nu i j)
      let delta := basisVec (finPrev j) + basisVec (finNext j)
      have hv_dom : v = uj + delta := by
        ext c; rw [hv_eq]
        simp only [wVec, uj, delta, Pi.add_apply, basisVec]
        have hne_pn : Ne (finPrev j) (finNext j) := by
          intro h; have hm := congrArg (fun x : Fin (3 * nu) => x.val % 3) h
          rw [mod3_finPrev, mod3_finNext] at hm; omega
        have hne_pj : Ne (finPrev j) j := fun h => finNext_ne_self (by omega) (finPrev j) (by rw [finNext_finPrev, h])
        have hne_nj : Ne (finNext j) j := finNext_ne_self (by omega) j
        have hj_notw : Not (Membership.mem (wSet nu i) j) := by
          simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact not_not.mpr hj_mod
        have hp_w : Membership.mem (wSet nu i) (finPrev j) := by
          simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finPrev]; omega
        have hn_w : Membership.mem (wSet nu i) (finNext j) := by
          simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, mod3_finNext]; omega
        by_cases hc1 : c = j
        . subst hc1
          have hc_in_u : Membership.mem (uNeighborSet nu i c) c := Finset.mem_insert_self c _
          rw [charVec_of_notMem hj_notw, ite_eq_left rfl, charVec_of_mem hc_in_u,
              ite_eq_right hne_pj.symm, ite_eq_right hne_nj.symm]; norm_num
        . by_cases hc2 : c = finPrev j
          . subst hc2
            have hnotu : Not (Membership.mem (uNeighborSet nu i j) (finPrev j)) := by
              simp only [uNeighborSet, Finset.mem_insert, Finset.mem_erase]
              intro h; rcases h with h1 | h2; exact hc1 h1; exact h2.2.1 rfl
            rw [charVec_of_mem hp_w, ite_eq_right hc1, charVec_of_notMem hnotu,
                ite_eq_left rfl, ite_eq_right hne_pn]; norm_num
          . by_cases hc3 : c = finNext j
            . subst hc3
              have hnotu : Not (Membership.mem (uNeighborSet nu i j) (finNext j)) := by
                simp only [uNeighborSet, Finset.mem_insert, Finset.mem_erase]
                intro h; rcases h with h1 | h2; exact hc1 h1; exact h2.1 rfl
              rw [charVec_of_mem hn_w, ite_eq_right hc1, charVec_of_notMem hnotu,
                  ite_eq_right hne_pn.symm, ite_eq_left rfl]; norm_num
            . rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, add_zero, add_zero, add_zero]
              have hiff : Membership.mem (wSet nu i) c <-> Membership.mem (uNeighborSet nu i j) c := by
                simp only [uNeighborSet, Finset.mem_insert, Finset.mem_erase]; tauto
              by_cases hw_c : Membership.mem (wSet nu i) c
              . rw [charVec_of_mem hw_c, charVec_of_mem (hiff.mp hw_c)]
              . rw [charVec_of_notMem hw_c, charVec_of_notMem (fun h => hw_c (hiff.mpr h))]
      have hdelta_nn : Membership.mem (nonnegOrthant (3 * nu)) delta := fun c => by
        simp only [delta, Pi.add_apply, basisVec]
        by_cases h1 : c = finPrev j <;> by_cases h2 : c = finNext j
        . rw [ite_eq_left h1, ite_eq_left h2]; norm_num
        . rw [ite_eq_left h1, ite_eq_right h2]; norm_num
        . rw [ite_eq_right h1, ite_eq_left h2]; norm_num
        . rw [ite_eq_right h1, ite_eq_right h2]; norm_num
      have hup_S : forall x y, Membership.mem S.poly x -> Membership.mem (nonnegOrthant (3 * nu)) y ->
          Membership.mem S.poly (x + y) := fun x y hx hy => by
        have hy_rec : Membership.mem S.recCone y := by rw [hrec]; exact hy
        have hrec_eq := S.recSet_eq_recCone (Exists.intro x hx)
        have : Membership.mem (recSet S.poly) y := by rw [hrec_eq]; exact hy_rec
        simpa using this x hx 1 zero_le_one
      have huj_P' : Membership.mem (Inter.inter S.poly {x | 1 <= dotProduct (charVec (aRow nu i)) x}) uj :=
        And.intro (hu_in j hj_mod) (by show 1 <= dotProduct (charVec (aRow nu i)) uj; rw [hu_dot1 j hj_mod])
      have hv2_P' : Membership.mem (Inter.inter S.poly {x | 1 <= dotProduct (charVec (aRow nu i)) x}) (v + delta) := by
        refine And.intro (hup_S v delta hv.1.1 hdelta_nn) ?_
        have hd_ge : 0 <= dotProduct (charVec (aRow nu i)) delta :=
          Finset.sum_nonneg fun c _ => mul_nonneg (charVec_nonneg _ c) (hdelta_nn c)
        show 1 <= dotProduct (charVec (aRow nu i)) (v + delta)
        rw [dotProduct_add]; linarith [hv.1.2]
      have hne_u_v2 : Ne uj (v + delta) := fun heq => by
        have hc := congrFun heq (finPrev j)
        rw [hv_dom] at hc
        simp only [delta, Pi.add_apply, basisVec, ite_true] at hc
        have hnn : 0 <= (if finPrev j = finNext j then (1 : Rat) else 0) := by
          by_cases h : finPrev j = finNext j
          . rw [ite_eq_left h]; norm_num
          . rw [ite_eq_right h]
        linarith
      exact not_isVertex_of_midpoint huj_P' hv2_P' hne_u_v2
        (by ext c; rw [hv_dom]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) hv
  . intro h
    have hge1 := hdot_ge1 v (hverts_sub v h.1) h.2
    exact addendum_lemma31_a Set.inter_subset_left h.1 (And.intro h.1.1 hge1)

/-- Lemma 6.13: for odd `nu >= 3`, the vertices of `Q(C_{3*nu}^2 + {a_0, a_1, a_2})` are precisely
the vertices of `Q(C_{3*nu}^2)` other than `w_0, w_1, w_2`. -/
theorem lem613_vertices_eq_diff_W {nu : Nat} (hodd : Odd nu) (hnu : 3 <= nu) (v : Fin (3 * nu) -> Rat) :
    IsVertex (QPoly (thm611Mat nu)) v <->
      IsVertex (QPoly (circulantConsec (3 * nu) 2)) v /\
      Ne v (wVec nu 0) /\ Ne v (wVec nu 1) /\ Ne v (wVec nu 2) := by
  let S0 := setCoverLinSys (circulantConsec (3 * nu) 2)
  let a0 := charVec (aRow nu 0); let a1 := charVec (aRow nu 1); let a2 := charVec (aRow nu 2)
  let S1 := cutLinSys S0 a0 1
  let S2 := cutLinSys S1 a1 1
  let S3 := cutLinSys S2 a2 1
  have hrec0 : S0.recCone = nonnegOrthant (3 * nu) := setCoverLinSys_recCone_eq_nonnegOrthant _
  have hrec1 : S1.recCone = nonnegOrthant (3 * nu) :=
    cutLinSys_recCone_eq_nonnegOrthant S0 hrec0 a0 (charVec_nonneg _) 1
  have hrec2 : S2.recCone = nonnegOrthant (3 * nu) :=
    cutLinSys_recCone_eq_nonnegOrthant S1 hrec1 a1 (charVec_nonneg _) 1
  have hS3_eq : S3.poly = QPoly (thm611Mat nu) := by
    rw [cutLinSys_poly, cutLinSys_poly, cutLinSys_poly]
    ext x
    change (((Membership.mem (QPoly (circulantConsec (3 * nu) 2)) x /\
        1 <= dotProduct a0 x) /\ 1 <= dotProduct a1 x) /\ 1 <= dotProduct a2 x) <->
      Membership.mem (QPoly (thm611Mat nu)) x
    rw [mem_QPoly_iff (circulantConsec (3 * nu) 2) x, mem_QPoly_iff (thm611Mat nu) x]
    simp only [a0, a1, a2, dotProduct_charVec_left]
    constructor
    . intro h
      refine And.intro h.1.1.1.1 fun t => ?_
      by_cases ht : t.val < 3 * nu
      . have hr : rowSupp (thm611Mat nu) t = rowSupp (circulantConsec (3 * nu) 2) (Fin.mk t.val ht) := by
          ext c; simp [rowSupp, thm611Mat, appendRows, ht]
        rw [hr]; exact h.1.1.1.2 (Fin.mk t.val ht)
      . have ht_lt := t.isLt
        have hidx : t.val - 3 * nu = 0 \/ t.val - 3 * nu = 1 \/ t.val - 3 * nu = 2 := by omega
        rcases hidx with h0 | h1 | h2
        . have hr : rowSupp (thm611Mat nu) t = aRow nu 0 := by
            ext c; simp [rowSupp, thm611Mat, appendRows, ht, h0, aRow]
          rw [hr]; exact h.1.1.2
        . have hr : rowSupp (thm611Mat nu) t = aRow nu 1 := by
            ext c; simp [rowSupp, thm611Mat, appendRows, ht, h1, aRow]
          rw [hr]; exact h.1.2
        . have hr : rowSupp (thm611Mat nu) t = aRow nu 2 := by
            ext c; simp [rowSupp, thm611Mat, appendRows, ht, h2, aRow]
          rw [hr]; exact h.2
    . intro h
      have h0 : Membership.mem (QPoly (circulantConsec (3 * nu) 2)) x := by
        rw [mem_QPoly_iff]; refine And.intro h.1 fun t => ?_
        have ht := h.2 (Fin.mk t.val (by omega))
        have hr : rowSupp (thm611Mat nu) (Fin.mk t.val (by omega)) = rowSupp (circulantConsec (3 * nu) 2) t := by
          ext c; simp [rowSupp, thm611Mat, appendRows, t.isLt]
        rw [hr] at ht; exact ht
      have ha_m : forall k : Fin 3, 1 <= Finset.sum (aRow nu k) (fun j => x j) := fun k => by
        have ht := h.2 (Fin.mk (3 * nu + k.val) (by have := k.isLt; omega))
        have hnot : Not (3 * nu + k.val < 3 * nu) := by omega
        have hr : rowSupp (thm611Mat nu) (Fin.mk (3 * nu + k.val) (by have := k.isLt; omega)) = aRow nu k := by
          ext c; simp [rowSupp, thm611Mat, appendRows, hnot, aRow]
        rw [hr] at ht; exact ht
      exact And.intro (And.intro (And.intro ((mem_QPoly_iff _ _).mp h0) (ha_m 0)) (ha_m 1)) (ha_m 2)
  have hu_dot_other : forall (k i : Fin 3) (j : Fin (3 * nu)), Ne k i -> j.val % 3 = i.val ->
      1 <= dotProduct (charVec (aRow nu k)) (charVec (uNeighborSet nu i j)) := fun k i j hne hj => by
    rw [dotProduct_charVec_charVec]
    have hsub : LE.le ((aRow nu k).erase (finPrev j) |>.erase (finNext j))
        (Inter.inter (aRow nu k) (uNeighborSet nu i j)) := fun x hx => by
      have h1 := Finset.mem_erase.mp hx
      have h2 := Finset.mem_erase.mp h1.2
      have hmod : x.val % 3 = k.val := (Finset.mem_filter.mp h2.2).2
      refine Finset.mem_inter.mpr (And.intro h2.2 (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr (And.intro h1.1 (Finset.mem_erase.mpr (And.intro h2.1 ?_))))))
      simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq; exact hne (Fin.ext (hmod.symm.trans heq))
    have hc1 : nu - 2 <= ((aRow nu k).erase (finPrev j) |>.erase (finNext j)).card := by
      have ha := Finset.pred_card_le_card_erase (s := aRow nu k) (a := finPrev j)
      have hb := Finset.pred_card_le_card_erase (s := (aRow nu k).erase (finPrev j)) (a := finNext j)
      rw [card_aRow k] at ha; omega
    have hc2 := Finset.card_le_card hsub
    have hpos : 1 <= (Inter.inter (aRow nu k) (uNeighborSet nu i j)).card := by omega
    exact_mod_cast hpos
  have hw0_v : IsVertex S0.poly (wVec nu 0) :=
    (isVertex_QPoly_charVec_iff _ _).mpr (wSet_isMinimalTransversal (by omega) 0)
  have hw1_v : IsVertex S0.poly (wVec nu 1) :=
    (isVertex_QPoly_charVec_iff _ _).mpr (wSet_isMinimalTransversal (by omega) 1)
  have hw2_v : IsVertex S0.poly (wVec nu 2) :=
    (isVertex_QPoly_charVec_iff _ _).mpr (wSet_isMinimalTransversal (by omega) 2)
  have hV1 : forall x, IsVertex S1.poly x <-> IsVertex S0.poly x /\ Ne x (wVec nu 0) := fun x => by
    rw [cutLinSys_poly]
    exact lem613_cut_step hodd hnu 0 S0 hrec0 (fun _ h => h) (fun _ h => h) hw0_v (fun _ h => h)
      (fun j hj => (charVec_mem_QPoly_iff _ _).mpr (uNeighborSet_isMinimalTransversal (by omega) hj).1) x
  have hne10 : Ne (wVec nu 1) (wVec nu 0) := fun h => by
    have h0 := congrFun h (Fin.mk 0 (by omega))
    have h1 : Membership.mem (wSet nu 1) (Fin.mk 0 (by omega)) := by simp [wSet]
    have h2 : Not (Membership.mem (wSet nu 0) (Fin.mk 0 (by omega))) := by simp [wSet]
    simp only [wVec, charVec_of_mem h1, charVec_of_notMem h2] at h0; norm_num at h0
  have hne20 : Ne (wVec nu 2) (wVec nu 0) := fun h => by
    have h0 := congrFun h (Fin.mk 0 (by omega))
    have h1 : Membership.mem (wSet nu 2) (Fin.mk 0 (by omega)) := by simp [wSet]
    have h2 : Not (Membership.mem (wSet nu 0) (Fin.mk 0 (by omega))) := by simp [wSet]
    simp only [wVec, charVec_of_mem h1, charVec_of_notMem h2] at h0; norm_num at h0
  have hne21 : Ne (wVec nu 2) (wVec nu 1) := fun h => by
    have h0 := congrFun h (Fin.mk 1 (by omega))
    have h1 : Membership.mem (wSet nu 2) (Fin.mk 1 (by omega)) := by simp [wSet]
    have h2 : Not (Membership.mem (wSet nu 1) (Fin.mk 1 (by omega))) := by simp [wSet]
    simp only [wVec, charVec_of_mem h1, charVec_of_notMem h2] at h0; norm_num at h0
  have hnu_gt1 : (1 : Rat) < (nu : Rat) := by
    have h3 : (3 : Rat) <= (nu : Rat) := by exact_mod_cast hnu
    linarith
  have hV2 : forall x, IsVertex S2.poly x <-> IsVertex S1.poly x /\ Ne x (wVec nu 1) := fun x => by
    rw [cutLinSys_poly]
    refine lem613_cut_step hodd hnu 1 S1 hrec1 (by rw [cutLinSys_poly]; exact Set.inter_subset_left)
      (fun u hu => ((hV1 u).mp hu).1) ((hV1 _).mpr (And.intro hw1_v hne10)) (fun u hadj => ?_) (fun j hj => ?_) x
    . have hu1 := (hV1 u).mp hadj.2.2.1
      have ha0_w1 : 1 < dotProduct a0 (wVec nu 1) := by
        dsimp only [a0]; rw [aRow_dot_wVec, ite_eq_right (by decide)]; exact hnu_gt1
      have ha0_u : 1 <= dotProduct a0 u := by have := hadj.2.2.1.1; rw [cutLinSys_poly] at this; exact this.2
      rw [cutLinSys_poly] at hadj
      exact (isAdjacent_cut_iff_of_strict S0 a0 1 hw1_v hu1.1 ha0_w1 ha0_u).mp hadj
    . rw [cutLinSys_poly]
      exact And.intro ((charVec_mem_QPoly_iff _ _).mpr (uNeighborSet_isMinimalTransversal (by omega) hj).1)
        (hu_dot_other 0 1 j (by decide) hj)
  have hV3 : forall x, IsVertex S3.poly x <-> IsVertex S2.poly x /\ Ne x (wVec nu 2) := fun x => by
    rw [cutLinSys_poly]
    refine lem613_cut_step hodd hnu 2 S2 hrec2
      (by rw [cutLinSys_poly, cutLinSys_poly]; exact Set.inter_subset_left.trans Set.inter_subset_left)
      (fun u hu => ((hV1 u).mp ((hV2 u).mp hu).1).1)
      ((hV2 _).mpr (And.intro ((hV1 _).mpr (And.intro hw2_v hne20)) hne21))
      (fun u hadj => ?_) (fun j hj => ?_) x
    . have hu2 := (hV2 u).mp hadj.2.2.1
      have hu1 := (hV1 u).mp hu2.1
      have ha1_w2 : 1 < dotProduct a1 (wVec nu 2) := by
        dsimp only [a1]; rw [aRow_dot_wVec, ite_eq_right (by decide)]; exact hnu_gt1
      have ha1_u : 1 <= dotProduct a1 u := by have := hadj.2.2.1.1; rw [cutLinSys_poly] at this; exact this.2
      rw [cutLinSys_poly] at hadj
      have hadj1 :=
        (isAdjacent_cut_iff_of_strict S1 a1 1 ((hV1 _).mpr (And.intro hw2_v hne20)) hu2.1 ha1_w2 ha1_u).mp hadj
      have ha0_w2 : 1 < dotProduct a0 (wVec nu 2) := by
        dsimp only [a0]; rw [aRow_dot_wVec, ite_eq_right (by decide)]; exact hnu_gt1
      have ha0_u : 1 <= dotProduct a0 u := by have := hu2.1.1; rw [cutLinSys_poly] at this; exact this.2
      rw [cutLinSys_poly] at hadj1
      exact (isAdjacent_cut_iff_of_strict S0 a0 1 hw2_v hu1.1 ha0_w2 ha0_u).mp hadj1
    . rw [cutLinSys_poly, cutLinSys_poly]
      exact And.intro (And.intro
        ((charVec_mem_QPoly_iff _ _).mpr (uNeighborSet_isMinimalTransversal (by omega) hj).1)
        (hu_dot_other 0 2 j (by decide) hj))
        (hu_dot_other 1 2 j (by decide) hj)
  rw [<- hS3_eq, hV3 v, hV2 v, hV1 v]
  tauto

/-- Theorem 6.11: for odd `nu >= 3`, appending the three circulant rows `a_0, a_1, a_2` to
`C_{3*nu}^2` yields a minimally nonideal matrix with a `2`-core. -/
theorem thm611_c3nu_plus_3rows_mni {nu : Nat} (hodd : Odd nu) (hnu : 3 <= nu) :
    HasCore (thm611Mat nu) 2 /\ IsMNI (thm611Mat nu) := by
  have hodd3 : Odd (3 * nu) := by cases hodd with | intro m hm => exact Exists.intro (3 * m + 1) (by omega)
  have hn3 : 3 <= 3 * nu := by omega
  let M : BinMat 3 (3 * nu) := fun i j => decide (j.val % 3 = i.val)
  have hrowM : forall i : Fin 3, rowSupp M i = aRow nu i := fun i => by ext j; simp [rowSupp, M, aRow]
  have hdom : HasNoDomRows (thm611Mat nu) := by
    intro s t hsub
    have hcn2_dom := (cn2_assumptions23_and_rowCircular hn3).1.no_dom_rows
    by_cases hs : s.val < 3 * nu <;> by_cases ht : t.val < 3 * nu
    . have hrs : rowSupp (thm611Mat nu) s = rowSupp (circulantConsec (3 * nu) 2) (Fin.mk s.val hs) := by
        ext c; simp [rowSupp, thm611Mat, appendRows, hs]
      have hrt : rowSupp (thm611Mat nu) t = rowSupp (circulantConsec (3 * nu) 2) (Fin.mk t.val ht) := by
        ext c; simp [rowSupp, thm611Mat, appendRows, ht]
      rw [hrs, hrt] at hsub
      exact Fin.ext (congrArg (@Fin.val (3 * nu)) (hcn2_dom _ _ hsub))
    . exfalso
      let u : Fin (3 * nu) := Fin.mk s.val hs
      let k : Fin 3 := Fin.mk (t.val - 3 * nu) (by have := t.isLt; omega)
      have hrs : rowSupp (thm611Mat nu) s = {u, finNext u} := by
        have : rowSupp (thm611Mat nu) s = rowSupp (circulantConsec (3 * nu) 2) u := by
          ext c; simp [rowSupp, thm611Mat, appendRows, hs, u]
        rw [this, rowSupp_cn2_eq_pair hn3 u]
      have hrt : rowSupp (thm611Mat nu) t = aRow nu k := by
        ext c; simp [rowSupp, thm611Mat, appendRows, ht, aRow, k]
      rw [hrs, hrt] at hsub
      have h1 : u.val % 3 = k.val := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self u _))).2
      have h2 : (finNext u).val % 3 = k.val :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
      rw [mod3_finNext] at h2; omega
    . exfalso
      let k : Fin 3 := Fin.mk (s.val - 3 * nu) (by have := s.isLt; omega)
      have hrs : rowSupp (thm611Mat nu) s = aRow nu k := by
        ext c; simp [rowSupp, thm611Mat, appendRows, hs, aRow, k]
      have hrt : rowSupp (thm611Mat nu) t = {Fin.mk t.val ht, finNext (Fin.mk t.val ht)} := by
        have : rowSupp (thm611Mat nu) t = rowSupp (circulantConsec (3 * nu) 2) (Fin.mk t.val ht) := by
          ext c; simp [rowSupp, thm611Mat, appendRows, ht]
        rw [this, rowSupp_cn2_eq_pair hn3]
      rw [hrs, hrt] at hsub
      have hc := Finset.card_le_card hsub
      rw [card_aRow k, Finset.card_pair (finNext_ne_self (by omega) _).symm] at hc; omega
    . let ks : Fin 3 := Fin.mk (s.val - 3 * nu) (by have := s.isLt; omega)
      let kt : Fin 3 := Fin.mk (t.val - 3 * nu) (by have := t.isLt; omega)
      have hrs : rowSupp (thm611Mat nu) s = aRow nu ks := by
        ext c; simp [rowSupp, thm611Mat, appendRows, hs, aRow, ks]
      have hrt : rowSupp (thm611Mat nu) t = aRow nu kt := by
        ext c; simp [rowSupp, thm611Mat, appendRows, ht, aRow, kt]
      rw [hrs, hrt] at hsub
      have hm : Membership.mem (aRow nu kt) (Fin.mk ks.val (by have := ks.isLt; omega)) :=
        hsub (by simp only [aRow, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.mod_eq_of_lt ks.isLt)
      have hmod : ks.val % 3 = kt.val := (Finset.mem_filter.mp hm).2
      rw [Nat.mod_eq_of_lt ks.isLt] at hmod
      exact Fin.ext (by dsimp [ks, kt] at hmod; omega)
  have hf_in : Membership.mem (QPoly (thm611Mat nu)) (fStar (3 * nu)) := by
    have hne : forall i : Fin 3, Ne (fStar (3 * nu)) (wVec nu i) := fun i heq => by
      have h0 := congrFun heq (Fin.mk i.val (by have := i.isLt; omega))
      have hnot : Not (Membership.mem (wSet nu i) (Fin.mk i.val (by have := i.isLt; omega))) := by
        simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_eq_of_lt i.isLt]; exact not_not.mpr rfl
      simp only [wVec, charVec_of_notMem hnot, fStar] at h0; norm_num at h0
    exact ((lem613_vertices_eq_diff_W hodd hnu (fStar (3 * nu))).mpr
      (And.intro (cn2_fStar_isVertex hodd3 hn3) (And.intro (hne 0) (And.intro (hne 1) (hne 2))))).1
  have hcore_in : forall c : Fin (3 * nu), Membership.mem (QPoly (thm611Mat nu)) (charVec (coreBlocker (3 * nu) c)) :=
    fun c => by
      have hmc := coreBlocker_isMinimalTransversal_and_card hodd3 hn3 c
      have hne : forall i : Fin 3, Ne (charVec (coreBlocker (3 * nu) c)) (wVec nu i) := fun i heq => by
        have hS := charVec_injective heq
        have hc := congrArg Finset.card hS; rw [hmc.2, card_wSet i] at hc; omega
      exact ((lem613_vertices_eq_diff_W hodd hnu _).mpr
        (And.intro ((isVertex_QPoly_charVec_iff _ _).mpr hmc.1) (And.intro (hne 0) (And.intro (hne 1) (hne 2))))).1
  have huniq : forall v, IsVertex (QPoly (thm611Mat nu)) v -> v = fStar (3 * nu) \/ IsBinary v := fun v hv =>
    cn2_vertex_eq_fStar_or_isBinary hn3 ((lem613_vertices_eq_diff_W hodd hnu v).mp hv).1
  exact lemma66_cn2 hodd3 hn3 M hdom (fun i => by rw [hrowM i, card_aRow i]; omega) hf_in hcore_in huniq

/-- Negative control matrix `C_15^2 + M_5` from page 19 of Aguilera-Katz-Tolomei (2017). -/
def nc9Mat : BinMat 20 15 :=
  appendRows (circulantConsec 15 2) (fun i : Fin 5 => fun j : Fin 15 => decide (j.val % 5 = i.val))

/-- Doubled half-integral witness profile for `Q(C_15^2 + M_5)` (`nc9_witness j = nc9_double j / 2`). -/
def nc9_double : Fin 15 -> Nat :=
  ![1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1]

/-- Fractional vertex witness for `Q(C_15^2 + M_5)` and its `x_3 = 0` slice. -/
def nc9_witness : Fin 15 -> Rat := fun j => (nc9_double j : Rat) / 2

/-- Negative control `NC9`: `C_15^2 + M_5` has a fractional vertex in `Q(E)` with `x_3 = 0`, so
`sliceZero (QPoly nc9Mat) 3` is non-integral and `nc9Mat` is NOT minimally nonideal. -/
theorem nc9_c15_plus_M5_not_mni :
    IsVertex (QPoly nc9Mat) nc9_witness /\
    IsVertex (sliceZero (QPoly nc9Mat) 3) nc9_witness /\
    Not (IsIntegral nc9_witness) /\
    Not (IsMNI nc9Mat) := by
  have hfeas : Membership.mem (QPoly nc9Mat) nc9_witness :=
    halfInt_mem_QPoly_of_nat nc9Mat nc9_double (by decide)
  have hvert : IsVertex (QPoly nc9Mat) nc9_witness := by
    refine (isVertex_QPoly_iff_tight_ker nc9Mat nc9_witness).mpr (And.intro hfeas fun y hy0 hyr => ?_)
    have hy3 : y 3 = 0 := hy0 3 (by norm_num [nc9_witness, nc9_double])
    have hy11 : y 11 = 0 := hy0 11 (by norm_num [nc9_witness, nc9_double])
    have he0 : y 0 + y 1 = 0 := by
      have h := hyr 0 (halfInt_row_sum_eq_one nc9Mat nc9_double 0 (by decide))
      rw [show rowSupp nc9Mat 0 = {0, 1} by decide] at h; simpa using h
    have he2 : y 2 + y 3 = 0 := by
      have h := hyr 2 (halfInt_row_sum_eq_one nc9Mat nc9_double 2 (by decide))
      rw [show rowSupp nc9Mat 2 = {2, 3} by decide] at h; simpa using h
    have he3 : y 3 + y 4 = 0 := by
      have h := hyr 3 (halfInt_row_sum_eq_one nc9Mat nc9_double 3 (by decide))
      rw [show rowSupp nc9Mat 3 = {3, 4} by decide] at h; simpa using h
    have he5 : y 5 + y 6 = 0 := by
      have h := hyr 5 (halfInt_row_sum_eq_one nc9Mat nc9_double 5 (by decide))
      rw [show rowSupp nc9Mat 5 = {5, 6} by decide] at h; simpa using h
    have he6 : y 6 + y 7 = 0 := by
      have h := hyr 6 (halfInt_row_sum_eq_one nc9Mat nc9_double 6 (by decide))
      rw [show rowSupp nc9Mat 6 = {6, 7} by decide] at h; simpa using h
    have he7 : y 7 + y 8 = 0 := by
      have h := hyr 7 (halfInt_row_sum_eq_one nc9Mat nc9_double 7 (by decide))
      rw [show rowSupp nc9Mat 7 = {7, 8} by decide] at h; simpa using h
    have he8 : y 8 + y 9 = 0 := by
      have h := hyr 8 (halfInt_row_sum_eq_one nc9Mat nc9_double 8 (by decide))
      rw [show rowSupp nc9Mat 8 = {8, 9} by decide] at h; simpa using h
    have he10 : y 10 + y 11 = 0 := by
      have h := hyr 10 (halfInt_row_sum_eq_one nc9Mat nc9_double 10 (by decide))
      rw [show rowSupp nc9Mat 10 = {10, 11} by decide] at h; simpa using h
    have he11 : y 11 + y 12 = 0 := by
      have h := hyr 11 (halfInt_row_sum_eq_one nc9Mat nc9_double 11 (by decide))
      rw [show rowSupp nc9Mat 11 = {11, 12} by decide] at h; simpa using h
    have he13 : y 13 + y 14 = 0 := by
      have h := hyr 13 (halfInt_row_sum_eq_one nc9Mat nc9_double 13 (by decide))
      rw [show rowSupp nc9Mat 13 = {13, 14} by decide] at h; simpa using h
    have he14 : y 14 + y 0 = 0 := by
      have h := hyr 14 (halfInt_row_sum_eq_one nc9Mat nc9_double 14 (by decide))
      rw [show rowSupp nc9Mat 14 = {14, 0} by decide] at h; simpa [add_comm] using h
    have hm1 : y 1 + y 6 + y 11 = 0 := by
      have h := hyr 16 (halfInt_row_sum_eq_one nc9Mat nc9_double 16 (by decide))
      rw [show rowSupp nc9Mat 16 = {1, 6, 11} by decide] at h
      simp only [Finset.sum_insert (by decide : Not (Membership.mem ({6, 11} : Finset (Fin 15)) 1)),
        Finset.sum_pair (by decide : Ne (6 : Fin 15) 11)] at h; linarith
    have hm3 : y 3 + y 8 + y 13 = 0 := by
      have h := hyr 18 (halfInt_row_sum_eq_one nc9Mat nc9_double 18 (by decide))
      rw [show rowSupp nc9Mat 18 = {3, 8, 13} by decide] at h
      simp only [Finset.sum_insert (by decide : Not (Membership.mem ({8, 13} : Finset (Fin 15)) 3)),
        Finset.sum_pair (by decide : Ne (8 : Fin 15) 13)] at h; linarith
    ext j; simp only [Pi.zero_apply]
    match j with
    | 0 => linarith | 1 => linarith | 2 => linarith | 3 => linarith | 4 => linarith
    | 5 => linarith | 6 => linarith | 7 => linarith | 8 => linarith | 9 => linarith
    | 10 => linarith | 11 => linarith | 12 => linarith | 13 => linarith | 14 => linarith
  have hv_sl : IsVertex (sliceZero (QPoly nc9Mat) 3) nc9_witness :=
    addendum_lemma31_a Set.inter_subset_left hvert (And.intro hfeas (by norm_num [nc9_witness, nc9_double]))
  have hni : Not (IsIntegral nc9_witness) := fun hint => by
    cases hint 0 with | intro z hz =>
    have hw0 : nc9_witness 0 = 1 / 2 := by norm_num [nc9_witness, nc9_double]
    rw [hw0] at hz
    have h2 : (2 : Rat) * (z : Rat) = 1 := by linarith
    have h2i : (2 : Int) * z = 1 := by exact_mod_cast h2
    omega
  exact And.intro hvert (And.intro hv_sl (And.intro hni fun hmni => hni (hmni.2.1 3 nc9_witness hv_sl)))

/-- Negative control `NC10`: for even `n = 6` (`nu = 2`), `C_6^2` is ideal (every vertex is binary),
`f*` is NOT a vertex (midpoint of `{0, 2, 4}` and `{1, 3, 5}`), and `C_6^2` is NOT MNI. -/
theorem nc10_even_c6_2_ideal_not_mni :
    IsIdeal (circulantConsec 6 2) /\
    Not (IsVertex (QPoly (circulantConsec 6 2)) (fStar 6)) /\
    Not (IsMNI (circulantConsec 6 2)) := by
  have hnot_f : Not (IsVertex (QPoly (circulantConsec 6 2)) (fStar 6)) := by
    let u1 : Fin 6 -> Rat := charVec ({0, 2, 4} : Finset (Fin 6))
    let u2 : Fin 6 -> Rat := charVec ({1, 3, 5} : Finset (Fin 6))
    have hu1 : Membership.mem (QPoly (circulantConsec 6 2)) u1 := (charVec_mem_QPoly_iff _ _).mpr (by decide)
    have hu2 : Membership.mem (QPoly (circulantConsec 6 2)) u2 := (charVec_mem_QPoly_iff _ _).mpr (by decide)
    have hne : Ne u1 u2 := fun h => by have := congrFun h 0; norm_num [u1, u2, charVec] at this
    have hmid : fStar 6 = HSMul.hSMul (1 / 2 : Rat) u1 + HSMul.hSMul (1 / 2 : Rat) u2 := by
      ext j; match j with
      | 0 => norm_num [fStar, u1, u2, charVec]
      | 1 => norm_num [fStar, u1, u2, charVec]
      | 2 => norm_num [fStar, u1, u2, charVec]
      | 3 => norm_num [fStar, u1, u2, charVec]
      | 4 => norm_num [fStar, u1, u2, charVec]
      | 5 => norm_num [fStar, u1, u2, charVec]
    exact not_isVertex_of_midpoint hu1 hu2 hne hmid
  have hideal : IsIdeal (circulantConsec 6 2) := by
    refine isIdeal_of_isIntegralPoly (Exists.intro (onesVec 6) (onesVec_mem_QPoly (by decide))) fun v hv => ?_
    rcases cn2_vertex_eq_fStar_or_isBinary (by omega) hv with rfl | hbin
    . exact absurd hv hnot_f
    . exact isIntegral_of_isBinary hbin
  exact And.intro hideal (And.intro hnot_f fun hmni => hmni.1 hideal)

/-- Negative control `NC11`: at `nu = 1` (`n = 3`), the appended rows `a_0, a_1, a_2` have weight `1`,
forcing `f*` infeasible and dominating rows of `C_3^2`. -/
theorem nc11_nu_one_fStar_infeasible :
    Not (Membership.mem (QPoly (thm611Mat 1)) (fStar 3)) /\
    Not (HasNoDomRows (thm611Mat 1)) := by
  constructor
  . intro hm
    have h3 := ((mem_QPoly_iff (thm611Mat 1) (fStar 3)).mp hm).2 3
    have hr : rowSupp (thm611Mat 1) 3 = {0} := by decide
    rw [hr, Finset.sum_singleton] at h3; norm_num [fStar] at h3
  . intro hdom
    have hsub : LE.le (rowSupp (thm611Mat 1) 3) (rowSupp (thm611Mat 1) 0) := by decide
    have heq := hdom 3 0 hsub
    exact absurd heq (by decide)

/-- Negative control matrix `C_9^2 + {0, 2, 5}` (violating the odd-gap guard of Proposition 6.10). -/
def nc18Mat : BinMat 10 9 := prop610Mat 9 0 2 5

/-- Doubled half-integral witness profile for `Q(C_9^2 + {0, 2, 5})` (`nc18_witness j = nc18_double j / 2`). -/
def nc18_double : Fin 9 -> Nat := ![1, 2, 0, 2, 1, 1, 1, 1, 1]

/-- Fractional vertex witness for `Q(C_9^2 + {0, 2, 5})` and its `x_2 = 0` slice. -/
def nc18_witness : Fin 9 -> Rat := fun j => (nc18_double j : Rat) / 2

/-- Negative control `NC18`: violating the odd-gap guard in Proposition 6.10 (`C_9^2 + {0, 2, 5}`)
creates a fractional vertex in `Q(E)` and `sliceZero (QPoly E) 2`, so `E` is NOT MNI. -/
theorem nc18_c9_even_gap_not_mni :
    IsVertex (QPoly nc18Mat) nc18_witness /\
    IsVertex (sliceZero (QPoly nc18Mat) 2) nc18_witness /\
    Not (IsIntegral nc18_witness) /\
    Not (IsMNI nc18Mat) := by
  have hfeas : Membership.mem (QPoly nc18Mat) nc18_witness :=
    halfInt_mem_QPoly_of_nat nc18Mat nc18_double (by decide)
  have hvert : IsVertex (QPoly nc18Mat) nc18_witness := by
    refine (isVertex_QPoly_iff_tight_ker nc18Mat nc18_witness).mpr (And.intro hfeas fun y hy0 hyr => ?_)
    have hy2 : y 2 = 0 := hy0 2 (by norm_num [nc18_witness, nc18_double])
    have he1 : y 1 + y 2 = 0 := by
      have h := hyr 1 (halfInt_row_sum_eq_one nc18Mat nc18_double 1 (by decide))
      rw [show rowSupp nc18Mat 1 = {1, 2} by decide] at h; simpa using h
    have he2 : y 2 + y 3 = 0 := by
      have h := hyr 2 (halfInt_row_sum_eq_one nc18Mat nc18_double 2 (by decide))
      rw [show rowSupp nc18Mat 2 = {2, 3} by decide] at h; simpa using h
    have he4 : y 4 + y 5 = 0 := by
      have h := hyr 4 (halfInt_row_sum_eq_one nc18Mat nc18_double 4 (by decide))
      rw [show rowSupp nc18Mat 4 = {4, 5} by decide] at h; simpa using h
    have he5 : y 5 + y 6 = 0 := by
      have h := hyr 5 (halfInt_row_sum_eq_one nc18Mat nc18_double 5 (by decide))
      rw [show rowSupp nc18Mat 5 = {5, 6} by decide] at h; simpa using h
    have he6 : y 6 + y 7 = 0 := by
      have h := hyr 6 (halfInt_row_sum_eq_one nc18Mat nc18_double 6 (by decide))
      rw [show rowSupp nc18Mat 6 = {6, 7} by decide] at h; simpa using h
    have he7 : y 7 + y 8 = 0 := by
      have h := hyr 7 (halfInt_row_sum_eq_one nc18Mat nc18_double 7 (by decide))
      rw [show rowSupp nc18Mat 7 = {7, 8} by decide] at h; simpa using h
    have he8 : y 8 + y 0 = 0 := by
      have h := hyr 8 (halfInt_row_sum_eq_one nc18Mat nc18_double 8 (by decide))
      rw [show rowSupp nc18Mat 8 = {8, 0} by decide] at h; simpa [add_comm] using h
    have hm9 : y 0 + y 2 + y 5 = 0 := by
      have h := hyr 9 (halfInt_row_sum_eq_one nc18Mat nc18_double 9 (by decide))
      rw [show rowSupp nc18Mat 9 = {0, 2, 5} by decide] at h
      simp only [Finset.sum_insert (by decide : Not (Membership.mem ({2, 5} : Finset (Fin 9)) 0)),
        Finset.sum_pair (by decide : Ne (2 : Fin 9) 5)] at h; linarith
    ext j; simp only [Pi.zero_apply]
    match j with
    | 0 => linarith | 1 => linarith | 2 => linarith | 3 => linarith | 4 => linarith
    | 5 => linarith | 6 => linarith | 7 => linarith | 8 => linarith
  have hv_sl : IsVertex (sliceZero (QPoly nc18Mat) 2) nc18_witness :=
    addendum_lemma31_a Set.inter_subset_left hvert (And.intro hfeas (by norm_num [nc18_witness, nc18_double]))
  have hni : Not (IsIntegral nc18_witness) := fun hint => by
    cases hint 0 with | intro z hz =>
    have hw0 : nc18_witness 0 = 1 / 2 := by norm_num [nc18_witness, nc18_double]
    rw [hw0] at hz
    have h2 : (2 : Rat) * (z : Rat) = 1 := by linarith
    have h2i : (2 : Int) * z = 1 := by exact_mod_cast h2
    omega
  exact And.intro hvert (And.intro hv_sl (And.intro hni fun hmni => hni (hmni.2.1 2 nc18_witness hv_sl)))

/-- Negative control `NC19`: violating the endpoint guard `i != 0 \/ l != n - 1` of Proposition 6.10
causes the appended row `{0, j, n - 1}` to dominate edge `{n - 1, 0}` of `C_n^2`, violating
`HasNoDomRows`. -/
theorem nc19_endpoint_domination {n : Nat} (hn : 3 <= n) (j : Fin n) :
    Not (HasNoDomRows (prop610Mat n (Fin.mk 0 (by omega)) j (Fin.mk (n - 1) (by omega)))) := by
  intro hdom
  let first : Fin n := Fin.mk 0 (by omega)
  let last : Fin n := Fin.mk (n - 1) (by omega)
  let E := prop610Mat n first j last
  let s : Fin (n + 1) := Fin.mk (n - 1) (by omega)
  let t : Fin (n + 1) := Fin.mk n (by omega)
  have hsub : LE.le (rowSupp E s) (rowSupp E t) := by
    intro c hc
    have hcs : Membership.mem (rowSupp (circulantConsec n 2) last) c := by
      have : rowSupp E s = rowSupp (circulantConsec n 2) last := by
        ext x; simp [rowSupp, E, prop610Mat, appendRow, s, last, show n - 1 < n by omega]
      rw [<- this]; exact hc
    rw [rowSupp_cn2_eq_pair hn, Finset.mem_insert, Finset.mem_singleton] at hcs
    have hfn : finNext last = first := by
      apply Fin.ext; unfold finNext; dsimp only [last, first]
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hfn] at hcs
    simp only [mem_rowSupp_iff, E, prop610Mat, appendRow, t, show Not (n < n) by omega, dite_false, decide_eq_true_eq]
    rcases hcs with rfl | rfl
    . exact Or.inr (Or.inr rfl)
    . exact Or.inl rfl
  have heq := hdom s t hsub
  have hv := congrArg Fin.val heq
  dsimp [s, t] at hv; omega

end InfiniteMNIFamiliesAndNegativeControls

end PNP.AguileraKT17MinimallyNonidealTheorem
