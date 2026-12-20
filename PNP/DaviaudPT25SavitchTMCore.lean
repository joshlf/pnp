/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25SavitchStepCore

/-!
# Savitch's Theorem (`NPSPACE <= PSPACE`) via Iterative-Stack `MProg`

This module builds on `PNP.DaviaudPT25SavitchStepCore` to prove Savitch's theorem
(`npspace_subset_pspace`) completely inline with zero external dependencies:
1. **Abstract Savitch Reachability and Configuration Bound (Section 1):**
   - `RelPow`, `SavitchReach`, `savitchReach_iff_relPow`, `NoDupList`, `nodup_fin_length_le`,
     `relPow_short_path`, `cfgRank`, `cfgRank_inj`, and `acceptsInSpace_iff_savitchReach`.
2. **Parked-End Stack Primitives and Iterative-Stack Savitch `MProg` (Section 2):**
   - `shiftLeftBounded`, `copyChunk`, `pushChunk`, `peekChunk`, `popChunk`, `initUProg`, the
     deterministic `O(S(n)^2)` iterative-stack Savitch `MProg`, its CPS correctness proof, and
     `npspace_subset_pspace`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-! ## Section 1: Abstract Savitch Reachability and Pigeonhole Shortest-Path Bound -/

/-- Exact `k`-step relational composition `RelPow R k u v`. -/
inductive RelPow {alpha : Type} (R : alpha -> alpha -> Prop) : Nat -> alpha -> alpha -> Prop where
  | zero (u : alpha) : RelPow R 0 u u
  | succ {k : Nat} {u w v : alpha} : R u w -> RelPow R k w v -> RelPow R (k + 1) u v

/-- Additive transitivity for `RelPow`. -/
theorem RelPow.trans {alpha : Type} {R : alpha -> alpha -> Prop} {k1 k2 : Nat} {u w v : alpha}
    (h1 : RelPow R k1 u w) (h2 : RelPow R k2 w v) : RelPow R (k1 + k2) u v := by
  induction h1 with
  | zero _ => simpa only [Nat.zero_add] using h2
  | succ hr _ ih => rw [Nat.succ_add]; exact RelPow.succ hr (ih h2)

/-- Splits a `(k1 + k2)`-step `RelPow` path at intermediate step `k1`. -/
theorem RelPow.split {alpha : Type} {R : alpha -> alpha -> Prop} :
    forall (k1 k2 : Nat) {u v : alpha},
      RelPow R (k1 + k2) u v -> exists w : alpha, RelPow R k1 u w /\ RelPow R k2 w v
  | 0, _, u, _, h => by
    rw [Nat.zero_add] at h; exact Exists.intro u (And.intro (RelPow.zero u) h)
  | k1 + 1, k2, u, v, h => by
    rw [Nat.succ_add] at h
    cases h with
    | @succ _ _ w0 _ hr hrest =>
      cases RelPow.split k1 k2 hrest with
      | intro mid hmid =>
        exact Exists.intro mid (And.intro (RelPow.succ hr hmid.1) hmid.2)

/-- Recursive divide-and-conquer Savitch reachability predicate at depth `d` (`<= 2 ^ d` steps). -/
def SavitchReach {alpha : Type} (R : alpha -> alpha -> Prop) : Nat -> alpha -> alpha -> Prop
  | 0, u, v => R u v
  | d + 1, u, v => exists m : alpha, SavitchReach R d u m /\ SavitchReach R d m v

/-- Equivalence between `SavitchReach R d u v` and `<= 2 ^ d`-step `RelPow` reachability for
    any reflexive relation `R`. -/
theorem savitchReach_iff_relPow {alpha : Type} {R : alpha -> alpha -> Prop}
    (hrefl : forall x : alpha, R x x) :
    forall (d : Nat) (u v : alpha),
      SavitchReach R d u v <-> exists k : Nat, k <= 2 ^ d /\ RelPow R k u v := by
  intro d; induction d with
  | zero =>
    intro u v; dsimp only [SavitchReach]; rw [Nat.pow_zero]; constructor
    . intro h; exact Exists.intro 1 (And.intro (Nat.le_refl 1) (RelPow.succ h (RelPow.zero v)))
    . intro hex; cases hex with | intro k hk =>
      cases k with
      | zero => cases hk.2; exact hrefl u
      | succ k' =>
        have hk0 : k' = 0 := by omega
        subst hk0; cases hk.2 with | succ hr h0 => cases h0; exact hr
  | succ d ih =>
    intro u v; dsimp only [SavitchReach]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    constructor
    . intro hex; cases hex with | intro m hm =>
      cases (ih u m).mp hm.1 with | intro k1 hk1 =>
      cases (ih m v).mp hm.2 with | intro k2 hk2 =>
      exact Exists.intro (k1 + k2) (And.intro (by omega) (hk1.2.trans hk2.2))
    . intro hex; cases hex with | intro k hk =>
      by_cases hle : k <= 2 ^ d
      . have hsp := RelPow.split k 0 (by rw [Nat.add_zero]; exact hk.2)
        cases hsp with | intro m hm =>
        exact Exists.intro m (And.intro ((ih u m).mpr (Exists.intro k (And.intro hle hm.1)))
          ((ih m v).mpr (Exists.intro 0 (And.intro (Nat.zero_le _) hm.2))))
      . have hsum : 2 ^ d + (k - 2 ^ d) = k := by omega
        have hsp := RelPow.split (2 ^ d) (k - 2 ^ d) (by rw [hsum]; exact hk.2)
        cases hsp with | intro m hm =>
        exact Exists.intro m (And.intro ((ih u m).mpr (Exists.intro (2 ^ d) (And.intro (Nat.le_refl _) hm.1)))
          ((ih m v).mpr (Exists.intro (k - 2 ^ d) (And.intro (by omega) hm.2))))

/-- Duplicate-free list predicate (`0`-Mathlib). -/
inductive NoDupList {alpha : Type} : List alpha -> Prop where
  | nil : NoDupList []
  | cons {a : alpha} {l : List alpha} : Not (Membership.mem l a) -> NoDupList l -> NoDupList (a :: l)

private def dropTop {M : Nat} : List (Fin (M + 1)) -> List (Fin M)
  | [] => []
  | x :: xs => if h : x.val < M then Fin.mk x.val h :: dropTop xs else dropTop xs

private theorem mem_dropTop_iff {M : Nat} (L : List (Fin (M + 1))) (y : Fin M) :
    Membership.mem (dropTop L) y <-> Membership.mem L (Fin.mk y.val (Nat.lt_succ_of_lt y.isLt)) := by
  induction L with
  | nil => simp only [dropTop, List.not_mem_nil]
  | cons x xs ih =>
    dsimp only [dropTop]
    by_cases hx : x.val < M
    . rw [dite_left hx, List.mem_cons, List.mem_cons, ih]
      constructor
      . intro h; cases h with
        | inl heq => left; exact Fin.ext (by have := congrArg Fin.val heq; dsimp only [] at this; exact this)
        | inr hmem => right; exact hmem
      . intro h; cases h with
        | inl heq => left; exact Fin.ext (by have := congrArg Fin.val heq; dsimp only [] at this; exact this)
        | inr hmem => right; exact hmem
    . rw [dite_right hx, List.mem_cons, ih]
      constructor
      . intro hmem; exact Or.inr hmem
      . intro h; cases h with
        | inl heq => have := congrArg Fin.val heq; dsimp only [] at this; have := y.isLt; omega
        | inr hmem => exact hmem

private theorem nodup_dropTop {M : Nat} {L : List (Fin (M + 1))} (hnd : NoDupList L) :
    NoDupList (dropTop L) := by
  induction hnd with
  | nil => exact NoDupList.nil
  | @cons x xs hnot _ ih =>
    dsimp only [dropTop]
    by_cases hx : x.val < M
    . rw [dite_left hx]
      refine NoDupList.cons (fun hmem => hnot ?_) ih
      have hm := (mem_dropTop_iff xs (Fin.mk x.val hx)).mp hmem
      have hfin : Fin.mk x.val (Nat.lt_succ_of_lt hx) = x := Fin.ext rfl
      rw [hfin] at hm; exact hm
    . rw [dite_right hx]; exact ih

private theorem dropTop_length_of_not_mem {M : Nat} {L : List (Fin (M + 1))}
    (hnot : Not (Membership.mem L (Fin.mk M (Nat.lt_succ_self M)))) : (dropTop L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hlt : x.val < M := by
      by_cases h : x.val < M
      . exact h
      . have hx : x = Fin.mk M (Nat.lt_succ_self M) := Fin.ext (by dsimp only []; have := x.isLt; omega)
        exact False.elim (hnot (by rw [hx]; exact List.Mem.head xs))
    dsimp only [dropTop]; rw [dite_left hlt, List.length_cons, List.length_cons]
    exact congrArg Nat.succ (ih (fun h => hnot (List.Mem.tail x h)))

private theorem length_le_dropTop_succ {M : Nat} {L : List (Fin (M + 1))} (hnd : NoDupList L) :
    L.length <= (dropTop L).length + 1 := by
  induction hnd with
  | nil => dsimp only [dropTop, List.length_nil]; omega
  | @cons x xs hnot _ ih =>
    dsimp only [dropTop]
    by_cases hx : x.val < M
    . rw [dite_left hx, List.length_cons, List.length_cons]; omega
    . rw [dite_right hx, List.length_cons]
      have hxEq : x = Fin.mk M (Nat.lt_succ_self M) := Fin.ext (by dsimp only []; have := x.isLt; omega)
      rw [hxEq] at hnot
      rw [dropTop_length_of_not_mem hnot]; exact Nat.le_refl _

/-- Pigeonhole principle: any duplicate-free list over `Fin M` has length at most `M`. -/
theorem nodup_fin_length_le :
    forall (M : Nat) (L : List (Fin M)), NoDupList L -> L.length <= M := by
  intro M; induction M with
  | zero =>
    intro L _; cases L with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact False.elim (Nat.not_lt_zero x.val x.isLt)
  | succ M ih =>
    intro L hnd
    have h1 := length_le_dropTop_succ hnd
    have h2 := ih (dropTop L) (nodup_dropTop hnd)
    omega

private theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall x y, f x = f y -> x = y) {L : List alpha} (hnd : NoDupList L) :
    NoDupList (L.map f) := by
  induction hnd with
  | nil => exact NoDupList.nil
  | @cons a l hnot _ ih =>
    dsimp only [List.map]
    refine NoDupList.cons (fun hmem => ?_) ih
    cases List.mem_map.mp hmem with | intro b hb =>
    rw [<- hinj b a hb.2] at hnot; exact hnot hb.1

private inductive IsPath {alpha : Type} (R : alpha -> alpha -> Prop) :
    alpha -> alpha -> List alpha -> Prop where
  | single (u : alpha) : IsPath R u u [u]
  | cons {u w v : alpha} {rest : List alpha} : R u w -> IsPath R w v rest -> IsPath R u v (u :: rest)

private theorem relPow_to_isPath {alpha : Type} {R : alpha -> alpha -> Prop} {k : Nat} {u v : alpha}
    (h : RelPow R k u v) : exists L : List alpha, L.length = k + 1 /\ IsPath R u v L := by
  induction h with
  | zero u => exact Exists.intro [u] (And.intro rfl (IsPath.single u))
  | succ hr _ ih =>
    cases ih with | intro L hL =>
    exact Exists.intro (_ :: L) (And.intro (by rw [List.length_cons, hL.1]) (IsPath.cons hr hL.2))

private theorem isPath_to_relPow {alpha : Type} {R : alpha -> alpha -> Prop} {u v : alpha}
    {L : List alpha} (h : IsPath R u v L) : 1 <= L.length /\ RelPow R (L.length - 1) u v := by
  induction h with
  | single u => exact And.intro (Nat.le_refl 1) (RelPow.zero u)
  | @cons u w v rest hr _ ih =>
    rw [List.length_cons]
    have hsub : rest.length + 1 - 1 = rest.length - 1 + 1 := by have := ih.1; omega
    rw [hsub]
    exact And.intro (by omega) (RelPow.succ hr ih.2)

private theorem isPath_suffix_of_mem {alpha : Type} {R : alpha -> alpha -> Prop} {u v x : alpha}
    {L : List alpha} (hp : IsPath R u v L) (hmem : Membership.mem L x) :
    exists L' : List alpha, L'.length <= L.length /\ IsPath R x v L' := by
  induction hp with
  | single u =>
    have heq : x = u := List.mem_singleton.mp hmem
    subst heq; exact Exists.intro [x] (And.intro (Nat.le_refl 1) (IsPath.single x))
  | @cons u w v rest hr hrest ih =>
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact Exists.intro (x :: rest) (And.intro (Nat.le_refl _) (IsPath.cons hr hrest))
    | inr htail =>
      cases ih htail with | intro L' hL' =>
      exact Exists.intro L' (And.intro (by rw [List.length_cons]; omega) hL'.2)

private theorem isPath_short_nodup {alpha : Type} {R : alpha -> alpha -> Prop} :
    forall (n : Nat) {u v : alpha} {L : List alpha}, L.length <= n -> IsPath R u v L ->
      exists L' : List alpha, L'.length <= L.length /\ NoDupList L' /\ IsPath R u v L' := by
  intro n; induction n with
  | zero =>
    intro u v L hlen hp
    have hpos := (isPath_to_relPow hp).1; omega
  | succ n ih =>
    intro u v L hlen hp
    cases hp with
    | single u =>
      exact Exists.intro [u] (And.intro (Nat.le_refl 1)
        (And.intro (NoDupList.cons (by simp only [List.not_mem_nil]; exact id) NoDupList.nil) (IsPath.single u)))
    | @cons u w v rest hr hrest =>
      rw [List.length_cons] at hlen
      cases ih (by omega : rest.length <= n) hrest with | intro L1 hL1 =>
      by_cases hmem : Membership.mem L1 u
      . cases isPath_suffix_of_mem hL1.2.2 hmem with | intro L2 hL2 =>
        cases ih (by omega : L2.length <= n) hL2.2 with | intro L3 hL3 =>
        exact Exists.intro L3 (And.intro (by rw [List.length_cons]; omega) hL3.2)
      . exact Exists.intro (u :: L1) (And.intro (by rw [List.length_cons, List.length_cons]; omega)
          (And.intro (NoDupList.cons hmem hL1.2.1) (IsPath.cons hr hL1.2.2)))

/-- Any `RelPow` path over a finite domain admitting an injection into `Fin M` contracts to a
    path of length strictly less than `M` (hence at most `M`). -/
theorem relPow_short_path {alpha : Type} {R : alpha -> alpha -> Prop} {M k : Nat} {u v : alpha}
    (rank : alpha -> Fin M) (hinj : forall x y, rank x = rank y -> x = y)
    (h : RelPow R k u v) : exists k' : Nat, k' <= M /\ RelPow R k' u v := by
  cases relPow_to_isPath h with | intro L hL =>
  cases isPath_short_nodup L.length (Nat.le_refl _) hL.2 with | intro L' hL' =>
  have hndMap : NoDupList (L'.map rank) := nodup_map_inj hinj hL'.2.1
  have hlen := nodup_fin_length_le M (L'.map rank) hndMap
  rw [List.length_map] at hlen
  have hpow := isPath_to_relPow hL'.2.2
  exact Exists.intro (L'.length - 1) (And.intro (by omega) hpow.2)

/-- Canonical base-`cfgAlpha Q A` ranking of length-`S` configuration words into `Fin ((cfgAlpha Q A) ^ S)`. -/
def cfgRank {Q A : Nat} (S : Nat) (w : Fin S -> CfgSym Q A) :
    Fin ((cfgAlpha Q A) ^ S) :=
  let C := cfgAlpha Q A
  let f : Nat -> Fin (C + 1) := fun i =>
    if hi : i < S then Fin.mk (1 + (w (Fin.mk i hi)).toFin.val) (by have := (w (Fin.mk i hi)).toFin.isLt; omega)
    else Fin.mk 0 (by omega)
  have hnum : IsBaseNum C f S := And.intro
    (fun i hi => by
      rw [Nat.zero_add]; dsimp only [f]; rw [dite_left hi]
      have hlt := (w (Fin.mk i hi)).toFin.isLt; dsimp only []; omega)
    (by rw [Nat.zero_add]; dsimp only [f]; rw [dite_right (Nat.lt_irrefl S)])
  Fin.mk (baseVal C f S) (baseVal_lt hnum)

/-- Injectivity of `cfgRank`, proved directly from `baseVal_inj` and `CfgSym.ofFin_toFin`. -/
theorem cfgRank_inj {Q A : Nat} (hA : 0 < A) (S : Nat) {w1 w2 : Fin S -> CfgSym Q A}
    (heq : cfgRank S w1 = cfgRank S w2) : w1 = w2 := by
  let C := cfgAlpha Q A
  let f1 : Nat -> Fin (C + 1) := fun i =>
    if hi : i < S then Fin.mk (1 + (w1 (Fin.mk i hi)).toFin.val) (by have := (w1 (Fin.mk i hi)).toFin.isLt; omega)
    else Fin.mk 0 (by omega)
  let f2 : Nat -> Fin (C + 1) := fun i =>
    if hi : i < S then Fin.mk (1 + (w2 (Fin.mk i hi)).toFin.val) (by have := (w2 (Fin.mk i hi)).toFin.isLt; omega)
    else Fin.mk 0 (by omega)
  have h1 : IsBaseNum C f1 S := And.intro
    (fun i hi => by
      rw [Nat.zero_add]; dsimp only [f1]; rw [dite_left hi]
      have := (w1 (Fin.mk i hi)).toFin.isLt; dsimp only []; omega)
    (by rw [Nat.zero_add]; dsimp only [f1]; rw [dite_right (Nat.lt_irrefl S)])
  have h2 : IsBaseNum C f2 S := And.intro
    (fun i hi => by
      rw [Nat.zero_add]; dsimp only [f2]; rw [dite_left hi]
      have := (w2 (Fin.mk i hi)).toFin.isLt; dsimp only []; omega)
    (by rw [Nat.zero_add]; dsimp only [f2]; rw [dite_right (Nat.lt_irrefl S)])
  have hbv : baseVal C f1 S = baseVal C f2 S := congrArg Fin.val heq
  have hpt := baseVal_inj h1 h2 hbv
  funext i
  have hfi := congrArg Fin.val (hpt i.val i.isLt)
  dsimp only [f1, f2] at hfi; rw [dite_left i.isLt, dite_left i.isLt] at hfi
  have hfi' : 1 + (w1 i).toFin.val = 1 + (w2 i).toFin.val := hfi
  have htf : (w1 i).toFin = (w2 i).toFin := Fin.ext (by omega)
  have hinv := congrArg (CfgSym.ofFin hA) htf
  rw [CfgSym.ofFin_toFin hA, CfgSym.ofFin_toFin hA] at hinv; exact hinv

private theorem nat_le_two_pow : forall n : Nat, n <= 2 ^ n
  | 0 => by rw [Nat.pow_zero]; omega
  | n + 1 => by
    have ih := nat_le_two_pow n
    have hpos : 1 <= 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem cfgAlpha_pow_le_two_pow (C S : Nat) : C ^ S <= 2 ^ (C * S) := by
  have h1 : C ^ S <= (2 ^ C) ^ S := Nat.pow_le_pow_left (nat_le_two_pow C) S
  rw [<- Nat.pow_mul] at h1; exact h1

private theorem reachesInSteps_to_relPow (N : NondetTM) {S t : Nat}
    {c1 c2 : TMCfg N.numStates N.alphaSize} (h : N.ReachesInSteps S t c1 c2) :
    RelPow (SavitchStep N S) t (encCfg S c1) (encCfg S c2) := by
  induction h with
  | zero _ => exact RelPow.zero _
  | @succ t0 ca cb b hh hrest ih =>
    have hnextH : (N.step b ca).head < S := (NondetTM.reachesInSteps_heads hrest).1
    exact RelPow.succ (Or.inr (Or.inl (Exists.intro b (Exists.intro ca
      (And.intro hh (And.intro hnextH (And.intro rfl rfl))))))) ih

private theorem encCfg_step_congr_det (M : DetTM) {S : Nat}
    {c1 c2 : TMCfg M.numStates M.alphaSize} (h1 : c1.head < S)
    (heq : encCfg S c1 = encCfg S c2) :
    (M.step c1).head = (M.step c2).head /\ encCfg S (M.step c1) = encCfg S (M.step c2) := by
  have hc := (encCfg_eq_iff h1).mp heq
  have htapeH : c1.tape c1.head = c2.tape c2.head := by rw [<- hc.2.1]; exact hc.2.2 c1.head h1
  rw [M.step_eq_effTrans c1, M.step_eq_effTrans c2]; dsimp only []
  rw [htapeH, hc.1, hc.2.1]
  refine And.intro rfl ?_
  funext i; dsimp only [encCfg]
  have hwi : writeTape c1.tape c2.head (M.effTrans c2.state (c2.tape c2.head)).writeSym i.val =
      writeTape c2.tape c2.head (M.effTrans c2.state (c2.tape c2.head)).writeSym i.val := by
    by_cases hi : i.val = c2.head
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi]; exact hc.2.2 i.val i.isLt
  rw [hwi]

private theorem encCfg_step_congr (N : NondetTM) {S : Nat} (b : Bool)
    {c1 c2 : TMCfg N.numStates N.alphaSize} (h1 : c1.head < S)
    (heq : encCfg S c1 = encCfg S c2) :
    (N.step b c1).head = (N.step b c2).head /\ encCfg S (N.step b c1) = encCfg S (N.step b c2) :=
  encCfg_step_congr_det (N.branch b) h1 heq

private theorem relPow_zero_eq {alpha : Type} {R : alpha -> alpha -> Prop} {u v : alpha}
    (h : RelPow R 0 u v) : u = v := by
  cases h; rfl

private theorem relPow_sink_to_accept (N : NondetTM) {S : Nat} :
    forall (k : Nat) (c1 : TMCfg N.numStates N.alphaSize),
      c1.head < S ->
      RelPow (SavitchStep N S) k (encCfg S c1) (sinkCfg (by have := N.hAlpha; omega) S) ->
      exists cAcc : TMCfg N.numStates N.alphaSize,
        N.ReachesInSpace S c1 cAcc /\ cAcc.state = N.accept := by
  intro k; induction k with
  | zero =>
    intro c1 h1 hp
    have heq := relPow_zero_eq hp
    exact False.elim (not_validCfg_sinkCfg (Q := N.numStates)
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha)
      (by rw [<- heq]; exact encCfg_valid c1 h1))
  | succ k ih =>
    intro c1 h1 hp; cases hp with
    | @succ _ _ wMid _ hstep hrest =>
      cases hstep with
      | inl heq => rw [<- heq] at hrest; exact ih c1 h1 hrest
      | inr hr1 => cases hr1 with
        | inl htm =>
          cases htm with | intro b hb => cases hb with | intro c1' hc1' =>
          have hcong := encCfg_step_congr N b h1 hc1'.2.2.1
          have hnextH : (N.step b c1).head < S := by rw [hcong.1]; exact hc1'.2.1
          rw [hc1'.2.2.2, <- hcong.2] at hrest
          cases ih (N.step b c1) hnextH hrest with | intro cAcc hcAcc =>
          cases hcAcc.1 with | intro t ht =>
          exact Exists.intro cAcc (And.intro (Exists.intro (t + 1) (NondetTM.ReachesInSteps.succ b h1 ht)) hcAcc.2)
        | inr hacc =>
          cases hacc.2 with | intro c1' hc1' =>
          have hc := (encCfg_eq_iff h1).mp hc1'.2.2
          exact Exists.intro c1 (And.intro (Exists.intro 0 (NondetTM.ReachesInSteps.zero h1)) (hc.1.trans hc1'.2.1))

/-- Exact reduction of nondeterministic space-`S` acceptance (`1 <= S`) to Savitch reachability
    at depth `cfgAlpha N.numStates N.alphaSize * S` into the unique sink word `sinkCfg`. -/
theorem acceptsInSpace_iff_savitchReach (N : NondetTM) {S : Nat} (hS : 1 <= S) (x : List Bool) :
    N.AcceptsInSpace S x <->
      SavitchReach (SavitchStep N S) (cfgAlpha N.numStates N.alphaSize * S)
        (encCfg S (initCfg N.hAlpha N.start x)) (sinkCfg (by have := N.hAlpha; omega) S) := by
  have hA0 : 0 < N.alphaSize := by have := N.hAlpha; omega
  have hrefl : forall w, SavitchStep N S w w := fun _ => Or.inl rfl
  rw [savitchReach_iff_relPow hrefl]
  constructor
  . intro hacc; cases hacc with | intro cAcc hcAcc => cases hcAcc.1 with | intro t ht =>
    have hpath := reachesInSteps_to_relPow N ht
    have hAccH : cAcc.head < S := (NondetTM.reachesInSteps_heads ht).2
    have hToSink : SavitchStep N S (encCfg S cAcc) (sinkCfg hA0 S) :=
      Or.inr (Or.inr (And.intro rfl (Exists.intro cAcc (And.intro hAccH (And.intro hcAcc.2 rfl)))))
    have hFull := hpath.trans (RelPow.succ hToSink (RelPow.zero _))
    cases relPow_short_path (cfgRank S) (fun _ _ h => cfgRank_inj hA0 S h) hFull with
    | intro k' hk' =>
      exact Exists.intro k' (And.intro (Nat.le_trans hk'.1 (cfgAlpha_pow_le_two_pow _ S)) hk'.2)
  . intro hex; cases hex with | intro k hk =>
    exact relPow_sink_to_accept N k (initCfg N.hAlpha N.start x) (by dsimp only [initCfg]; omega) hk.2

/-! ## Section 2: Parked-End Stack Primitives, Savitch `MProg`, and `npspace_subset_pspace` -/

/-- Shifts head `tDst` left by the unary length stored on `tLim`, rewinding `tLim` to `0`. -/
def shiftLeftBounded {k alpha : Nat} (tLim tDst : Fin k) : MProg k alpha :=
  forUnary tLim (.move tDst .left)

/-- `shiftLeftBounded` is deterministic. -/
theorem shiftLeftBounded_isDet {k alpha : Nat} (tLim tDst : Fin k) :
    (shiftLeftBounded (alpha := alpha) tLim tDst).isDet = true :=
  forUnary_isDet rfl

/-- Big-step specification of `shiftLeftBounded`. -/
theorem shiftLeftBounded_eval {k alpha S n : Nat} {tLim tDst : Fin k} {st : MState k alpha}
    (hne : Not (tLim = tDst)) (hsp : st.InSpace S)
    (hhL : st.heads tLim = 0) (hn : n < S) (hge : n <= st.heads tDst)
    (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (shiftLeftBounded tLim tDst) st (st.setHead tDst (st.heads tDst - n)) := by
  let inv (i : Nat) : MState k alpha := (st.setHead tLim i).setHead tDst (st.heads tDst - i)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [Nat.sub_zero]
    have h1 : st.setHead tLim 0 = st := by rw [<- hhL, st.setHead_same tLim]
    rw [h1, st.setHead_same tDst]
  have hfor : EvalMProg S (shiftLeftBounded tLim tDst) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hspD := hsp.1 tDst
    have hm := EvalMProg.move (t := tDst) (mv := .left) hspi (by
      dsimp only [inv, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro hm (And.intro
      (by dsimp only [MState.move]; rw [ite_eq_right hne]; exact hhdi) (And.intro htpi ?_)))
    dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
    by_cases hl : t' = tLim
    . subst hl; simp only [ite_true, ite_eq_right hne]
    . by_cases hd : t' = tDst
      . subst hd; simp only [ite_true, ite_eq_right hl]; omega
      . simp only [ite_eq_right hl, ite_eq_right hd]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tLim 0 = st.setHead tDst (st.heads tDst - n) := by
    dsimp only [inv, MState.setHead]; congr 1; funext t'
    by_cases hl : t' = tLim
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hne, hhL]
    . rw [ite_eq_right hl]; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]
      . simp only [ite_eq_right hd, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

/-- Copies `n` cells starting from the current heads of `src` and `dst` guided by unary `tLim`,
    advancing both `src` and `dst` heads by `n` and rewinding `tLim` to `0`. -/
def copyChunk {k alpha : Nat} (tLim src dst : Fin k) : MProg k alpha :=
  forUnary tLim (.seq (copyCell src dst) (.seq (.move src .right) (.move dst .right)))

/-- `copyChunk` is deterministic. -/
theorem copyChunk_isDet {k alpha : Nat} (tLim src dst : Fin k) :
    (copyChunk (alpha := alpha) tLim src dst).isDet = true := by
  dsimp only [copyChunk]
  exact forUnary_isDet (by dsimp only [MProg.isDet, MProg.move]; rw [copyCell_isDet]; rfl)

/-- Big-step specification of `copyChunk`. -/
theorem copyChunk_eval {k alpha S n : Nat} {tLim src dst : Fin k} {st : MState k alpha}
    (hLS : Not (tLim = src)) (hLD : Not (tLim = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0)
    (hn : n < S) (hBS : st.heads src + n < S) (hBD : st.heads dst + n < S)
    (hu : IsUnaryLen (st.tapes tLim) n) :
    let pS := st.heads src
    let pD := st.heads dst
    EvalMProg S (copyChunk tLim src dst) st
      (((st.setHead src (pS + n)).setHead dst (pD + n)).setTape dst
        (fun i => if pD <= i /\ i < pD + n then st.tapes src (pS + (i - pD)) else st.tapes dst i)) := by
  let pS := st.heads src
  let pD := st.heads dst
  let inv (i : Nat) : MState k alpha :=
    (((st.setHead tLim i).setHead src (pS + i)).setHead dst (pD + i)).setTape dst
      (fun j => if pD <= j /\ j < pD + i then st.tapes src (pS + (j - pD)) else st.tapes dst j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [Nat.add_zero, Nat.add_zero]
    have hf : (fun j : Nat => if pD <= j /\ j < pD then st.tapes src (pS + (j - pD)) else st.tapes dst j) =
        st.tapes dst := by funext j; exact ite_eq_right (fun h => by omega)
    have h1 : st.setHead tLim 0 = st := by rw [<- hhL, st.setHead_same tLim]
    rw [hf, h1, st.setHead_same src, st.setHead_same dst, st.setTape_same dst]
  have hfor : EvalMProg S (copyChunk tLim src dst) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hc := copyCell_eval (src := src) (dst := dst) hspi
    have hsp1 := (evalMProg_inSpace hc).2
    have hmvS : applyMove (((inv i).write dst ((inv i).read src)).heads src) .right < S := by
      dsimp only [MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right hSD, ite_eq_left rfl]; omega
    have hm1 := EvalMProg.move (t := src) (mv := .right) hsp1 hmvS
    have hsp2 := (evalMProg_inSpace hm1).2
    have hmvD : applyMove ((((inv i).write dst ((inv i).read src)).move src .right).heads dst) .right < S := by
      dsimp only [MState.move, MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => hSD h.symm), ite_eq_left rfl]; omega
    have hm2 := EvalMProg.move (t := dst) (mv := .right) hsp2 hmvD
    refine Exists.intro _ (And.intro (EvalMProg.seq hc (EvalMProg.seq hm1 hm2))
      (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hLD, ite_eq_right hLS]; exact hhdi
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hLD]; exact htpi
    . have hread : (inv i).read src = st.tapes src (pS + i) := by
        dsimp only [MState.read, inv, MState.setTape, MState.setHead]
        rw [ite_eq_right hSD, ite_eq_right hSD, ite_eq_left rfl]
      rw [hread]
      dsimp only [inv, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases hl : t' = tLim
        . subst hl; simp only [ite_true, ite_eq_right hLS, ite_eq_right hLD]
        . by_cases hs : t' = src
          . subst hs; simp only [ite_true, ite_eq_right hl, ite_eq_right hSD]; omega
          . by_cases hd : t' = dst
            . subst hd; simp only [ite_true, ite_eq_right hl, ite_eq_right hs]; omega
            . simp only [ite_eq_right hl, ite_eq_right hs, ite_eq_right hd]
      . funext t'; by_cases hd : t' = dst
        . subst hd; simp only [ite_true]; funext j; by_cases hj : j = pD + i
          . rw [hj, writeTape_self, ite_eq_left (by omega)]
            have hsub : pD + i - pD = i := by omega
            rw [hsub]
          . rw [writeTape_ne _ _ hj]; by_cases hlt : pD <= j /\ j < pD + i
            . rw [ite_eq_left hlt, ite_eq_left (by omega)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hd]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tLim 0 =
      ((st.setHead src (pS + n)).setHead dst (pD + n)).setTape dst
        (fun i => if pD <= i /\ i < pD + n then st.tapes src (pS + (i - pD)) else st.tapes dst i) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1; funext t'
    by_cases hl : t' = tLim
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hLD, ite_eq_right hLS, hhL]
    . rw [ite_eq_right hl]; by_cases hd : t' = dst
      . subst hd; rw [ite_eq_left rfl, ite_eq_left rfl]
      . rw [ite_eq_right hd, ite_eq_right hd]; by_cases hs : t' = src
        . subst hs; rw [ite_eq_left rfl, ite_eq_left rfl]
        . rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

/-- Pushes `n` cells from `src[0 .. n - 1]` onto the parked end of stack tape `stk` and rewinds `src`. -/
def pushChunk {k alpha : Nat} (tLim src stk : Fin k) : MProg k alpha :=
  .seq (copyChunk tLim src stk) (rewind src)

/-- `pushChunk` is deterministic. -/
theorem pushChunk_isDet {k alpha : Nat} (tLim src stk : Fin k) :
    (pushChunk (alpha := alpha) tLim src stk).isDet = true := by
  dsimp only [pushChunk, MProg.isDet]; rw [copyChunk_isDet, rewind_isDet]; rfl

/-- Big-step specification of `pushChunk`. -/
theorem pushChunk_eval {k alpha S n : Nat} {tLim src stk : Fin k} {st : MState k alpha}
    (hLS : Not (tLim = src)) (hLK : Not (tLim = stk)) (hSK : Not (src = stk))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhS : st.heads src = 0)
    (hn : n < S) (hBound : st.heads stk + n < S) (hu : IsUnaryLen (st.tapes tLim) n) :
    let base := st.heads stk
    EvalMProg S (pushChunk tLim src stk) st
      ((st.setHead stk (base + n)).setTape stk
        (fun i => if base <= i /\ i < base + n then st.tapes src (i - base) else st.tapes stk i)) := by
  have hc := copyChunk_eval hLS hLK hSK hsp hhL hn (by rw [hhS]; omega) hBound hu
  have hr := rewind_eval (t := src) (evalMProg_inSpace hc).2
  have hend : ((((st.setHead src (st.heads src + n)).setHead stk (st.heads stk + n)).setTape stk
      (fun i => if st.heads stk <= i /\ i < st.heads stk + n
        then st.tapes src (st.heads src + (i - st.heads stk)) else st.tapes stk i)).setHead src 0) =
      (st.setHead stk (st.heads stk + n)).setTape stk
        (fun i => if st.heads stk <= i /\ i < st.heads stk + n
          then st.tapes src (i - st.heads stk) else st.tapes stk i) := by
    rw [hhS]; dsimp only [MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hs : t' = src
      . subst hs; rw [ite_eq_left rfl, ite_eq_right hSK, hhS]
      . rw [ite_eq_right hs]; by_cases hk : t' = stk
        . subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]
        . rw [ite_eq_right hk, ite_eq_right hs, ite_eq_right hk]
    . funext t'; by_cases hk : t' = stk
      . subst hk; simp only [ite_true]; funext i; by_cases h : st.heads t' <= i /\ i < st.heads t' + n
        . rw [ite_eq_left h, ite_eq_left h, Nat.zero_add]
        . rw [ite_eq_right h, ite_eq_right h]
      . simp only [ite_eq_right hk]
  rw [hend] at hr; exact EvalMProg.seq hc hr

/-- Copies the top `n`-cell frame of parked-end stack `stk` into `dst[0 .. n - 1]`, preserving
    `stk`'s head and contents and rewinding `dst` to `0`. -/
def peekChunk {k alpha : Nat} (tLim stk dst : Fin k) : MProg k alpha :=
  .seq (shiftLeftBounded tLim stk) (.seq (copyChunk tLim stk dst) (rewind dst))

/-- `peekChunk` is deterministic. -/
theorem peekChunk_isDet {k alpha : Nat} (tLim stk dst : Fin k) :
    (peekChunk (alpha := alpha) tLim stk dst).isDet = true := by
  dsimp only [peekChunk, MProg.isDet]
  rw [shiftLeftBounded_isDet, copyChunk_isDet, rewind_isDet]; rfl

/-- Big-step specification of `peekChunk`. -/
theorem peekChunk_eval {k alpha S n base : Nat} {tLim stk dst : Fin k} {st : MState k alpha}
    (hLK : Not (tLim = stk)) (hLD : Not (tLim = dst)) (hKD : Not (stk = dst))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhD : st.heads dst = 0)
    (hhK : st.heads stk = base + n) (hn : n < S) (hBound : base + n < S)
    (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (peekChunk tLim stk dst) st
      (st.setTape dst (fun i => if i < n then st.tapes stk (base + i) else st.tapes dst i)) := by
  have hsh := shiftLeftBounded_eval hLK hsp hhL hn (by rw [hhK]; omega) hu
  have hsub : st.heads stk - n = base := by rw [hhK]; omega
  rw [hsub] at hsh
  have hsp1 := (evalMProg_inSpace hsh).2
  have hc := copyChunk_eval hLK hLD hKD hsp1
    (by rw [MState.setHead_heads_ne _ _ hLK]; exact hhL) hn
    (by rw [MState.setHead_heads_self]; exact hBound)
    (by rw [MState.setHead_heads_ne _ _ (fun h => hKD h.symm)]; rw [hhD]; omega) hu
  have hr := rewind_eval (t := dst) (evalMProg_inSpace hc).2
  have hend : (((((st.setHead stk base).setHead stk ((st.setHead stk base).heads stk + n)).setHead dst
      ((st.setHead stk base).heads dst + n)).setTape dst
      (fun i => if (st.setHead stk base).heads dst <= i /\ i < (st.setHead stk base).heads dst + n
        then (st.setHead stk base).tapes stk ((st.setHead stk base).heads stk + (i - (st.setHead stk base).heads dst))
        else (st.setHead stk base).tapes dst i)).setHead dst 0) =
      st.setTape dst (fun i => if i < n then st.tapes stk (base + i) else st.tapes dst i) := by
    rw [MState.setHead_heads_self, MState.setHead_heads_ne _ _ (fun h => hKD h.symm), hhD]
    dsimp only [MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hd : t' = dst
      . subst hd; rw [ite_eq_left rfl, hhD]
      . rw [ite_eq_right hd, ite_eq_right hd]; by_cases hk : t' = stk
        . subst hk; rw [ite_eq_left rfl, hhK]
        . rw [ite_eq_right hk, ite_eq_right hk]
    . funext t'; by_cases hd : t' = dst
      . subst hd; simp only [ite_true]; funext i; by_cases hi : i < n
        . rw [ite_eq_left (by omega), ite_eq_left hi, Nat.sub_zero]
        . rw [ite_eq_right (fun h => by omega), ite_eq_right hi]
      . simp only [ite_eq_right hd]
  rw [hend] at hr; exact EvalMProg.seq hsh (EvalMProg.seq hc hr)

/-- Pops the top `n`-cell frame of parked-end stack `stk` into `dst[0 .. n - 1]`, moving `stk`
    left by `n` and rewinding `dst` to `0`. -/
def popChunk {k alpha : Nat} (tLim stk dst : Fin k) : MProg k alpha :=
  .seq (peekChunk tLim stk dst) (shiftLeftBounded tLim stk)

/-- `popChunk` is deterministic. -/
theorem popChunk_isDet {k alpha : Nat} (tLim stk dst : Fin k) :
    (popChunk (alpha := alpha) tLim stk dst).isDet = true := by
  dsimp only [popChunk, MProg.isDet]; rw [peekChunk_isDet, shiftLeftBounded_isDet]; rfl

/-- Big-step specification of `popChunk`. -/
theorem popChunk_eval {k alpha S n base : Nat} {tLim stk dst : Fin k} {st : MState k alpha}
    (hLK : Not (tLim = stk)) (hLD : Not (tLim = dst)) (hKD : Not (stk = dst))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhD : st.heads dst = 0)
    (hhK : st.heads stk = base + n) (hn : n < S) (hBound : base + n < S)
    (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (popChunk tLim stk dst) st
      ((st.setTape dst (fun i => if i < n then st.tapes stk (base + i) else st.tapes dst i)).setHead stk base) := by
  have hp := peekChunk_eval hLK hLD hKD hsp hhL hhD hhK hn hBound hu
  have hsh := shiftLeftBounded_eval hLK (evalMProg_inSpace hp).2 hhL hn
    (by dsimp only [MState.setTape]; rw [hhK]; omega)
    (by rw [MState.setTape_tapes_ne _ _ hLD]; exact hu)
  have hsub : (st.setTape dst (fun i =>
      if i < n then st.tapes stk (base + i) else st.tapes dst i)).heads stk - n = base := by
    dsimp only [MState.setTape]; rw [hhK]; omega
  rw [hsub] at hsh; exact EvalMProg.seq hp hsh

/-- Writes the initial configuration encoding `encCfg n (initCfg N.hAlpha N.start x)` onto `tU`
    as a `BaseCfgTape`, reading input `x` from `tIn` guided by unary length `n` on `tS`. -/
def initUProg {k alpha : Nat} (N : NondetTM) (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    (tIn tS tU : Fin k) : MProg k alpha :=
  have hA3 : 3 <= alpha := by
    have : 3 <= cfgAlpha N.numStates N.alphaSize := by
      dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; have := N.hAlpha; omega
    omega
  let encSym (isFirst : Bool) (a : Fin alpha) : Fin alpha :=
    let a' : Fin N.alphaSize :=
      if ha : a.val < N.alphaSize then Fin.mk a.val ha else Fin.mk 0 (by have := N.hAlpha; omega)
    let sym : CfgSym N.numStates N.alphaSize := if isFirst then .head N.start a' else .cell a'
    Fin.mk (1 + sym.toFin.val) (by have := sym.toFin.isLt; omega)
  let writeCell (isFirst : Bool) : MProg k alpha :=
    .branchSym tIn (fun a => .write tU (encSym isFirst a))
  .seq (forUnary tS (.seq (.condStart tS (writeCell true) (writeCell false))
                          (.seq (.move tIn .right) (.move tU .right))))
    (.seq (.write tU (Fin.mk 0 (by omega))) (.seq (rewind tIn) (rewind tU)))

/-- `initUProg` is deterministic. -/
theorem initUProg_isDet {k alpha : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha) (tIn tS tU : Fin k) :
    (initUProg N hAlpha tIn tS tU).isDet = true := by
  have hcell : forall f : Fin alpha -> Fin alpha,
      ((List.finRange alpha).all (fun a => (MProg.write tU (f a)).isDet)) = true := by
    intro f; rw [List.all_eq_true]; intro _ _; rfl
  have hbody : forall f1 f2 : Fin alpha -> Fin alpha,
      (MProg.seq (.condStart tS (.branchSym tIn (fun a => .write tU (f1 a)))
          (.branchSym tIn (fun a => .write tU (f2 a))))
        (.seq (.move tIn .right) (.move tU .right))).isDet = true := by
    intro f1 f2; dsimp only [MProg.isDet, MProg.move]; rw [hcell f1, hcell f2]; rfl
  dsimp only [initUProg]; dsimp only [MProg.isDet]
  rw [forUnary_isDet (hbody _ _), rewind_isDet, rewind_isDet]; rfl

/-- Big-step specification of `initUProg`. -/
theorem initUProg_eval {k alpha S n : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    {tIn tS tU : Fin k} {st : MState k alpha} (x : List Bool)
    (hIS : Not (tIn = tS)) (hIU : Not (tIn = tU)) (hSU : Not (tS = tU))
    (hsp : st.InSpace S) (hhI : st.heads tIn = 0) (hhS : st.heads tS = 0) (hhU : st.heads tU = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tS) n)
    (htIn : st.tapes tIn = initTape alpha (by
      have : 3 <= cfgAlpha N.numStates N.alphaSize := by
        dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; have := N.hAlpha; omega
      omega) x) :
    exists fU : Nat -> Fin alpha,
      EvalMProg S (initUProg N hAlpha tIn tS tU) st (st.setTape tU fU) /\
      BaseCfgTape fU (encCfg n (initCfg N.hAlpha N.start x)) := by
  have hA3 : 3 <= alpha := by
    have : 3 <= cfgAlpha N.numStates N.alphaSize := by
      dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; have := N.hAlpha; omega
    omega
  let encSym (isFirst : Bool) (a : Fin alpha) : Fin alpha :=
    let a' : Fin N.alphaSize :=
      if ha : a.val < N.alphaSize then Fin.mk a.val ha else Fin.mk 0 (by have := N.hAlpha; omega)
    let sym : CfgSym N.numStates N.alphaSize := if isFirst then .head N.start a' else .cell a'
    Fin.mk (1 + sym.toFin.val) (by have := sym.toFin.isLt; omega)
  let cellSym (j : Nat) : Fin alpha := encSym (decide (j = 0)) (st.tapes tIn j)
  let inv (i : Nat) : MState k alpha :=
    (((st.setHead tS i).setHead tIn i).setHead tU i).setTape tU
      (fun j => if j < i then cellSym j else st.tapes tU j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]
    have hf : (fun j : Nat => if j < 0 then cellSym j else st.tapes tU j) = st.tapes tU := by
      funext j; exact ite_eq_right (Nat.not_lt_zero j)
    have h1 : st.setHead tS 0 = st := by rw [<- hhS, st.setHead_same tS]
    have h2 : st.setHead tIn 0 = st := by rw [<- hhI, st.setHead_same tIn]
    rw [hf, h1, h2, <- hhU, st.setHead_same tU, st.setTape_same tU]
  let writeCell (isFirst : Bool) : MProg k alpha :=
    .branchSym tIn (fun a => .write tU (encSym isFirst a))
  have hfor : EvalMProg S (forUnary tS (.seq (.condStart tS (writeCell true) (writeCell false))
      (.seq (.move tIn .right) (.move tU .right)))) (inv 0) ((inv n).setHead tS 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhS)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hrI : (inv i).read tIn = st.tapes tIn i := by
      dsimp only [MState.read, inv, MState.setTape, MState.setHead]
      rw [ite_eq_right hIU, ite_eq_right hIU, ite_eq_left rfl]
    have hwr : EvalMProg S (.condStart tS (writeCell true) (writeCell false)) (inv i)
        ((inv i).write tU (cellSym i)) := by
      by_cases hi0 : i = 0
      . refine EvalMProg.condStartZero hspi (by rw [hhdi, hi0]) (EvalMProg.branchSym hspi ?_)
        rw [hrI]; dsimp only [cellSym]; rw [decide_eq_true hi0]; exact EvalMProg.write hspi
      . refine EvalMProg.condStartPos hspi (by rw [hhdi]; exact hi0) (EvalMProg.branchSym hspi ?_)
        rw [hrI]; dsimp only [cellSym]; rw [decide_eq_false hi0]; exact EvalMProg.write hspi
    have hsp1 := (evalMProg_inSpace hwr).2
    have hm1 := EvalMProg.move (t := tIn) (mv := .right) hsp1 (by
      dsimp only [MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right hIU, ite_eq_left rfl]; omega)
    have hm2 := EvalMProg.move (t := tU) (mv := .right) (evalMProg_inSpace hm1).2 (by
      dsimp only [MState.move, MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => hIU h.symm), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hwr (EvalMProg.seq hm1 hm2))
      (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hSU, ite_eq_right (fun h => hIS h.symm)]; exact hhdi
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hSU]; exact htpi
    . dsimp only [inv, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases hs : t' = tS
        . subst hs; have hSI : Not (t' = tIn) := fun h => hIS h.symm
          simp only [ite_true, ite_eq_right hSU, ite_eq_right hSI]
        . by_cases hi' : t' = tIn
          . subst hi'; simp only [ite_true, ite_eq_right hs, ite_eq_right hIU]
          . by_cases hu' : t' = tU
            . subst hu'; simp only [ite_true, ite_eq_right hs, ite_eq_right hi']
            . simp only [ite_eq_right hs, ite_eq_right hi', ite_eq_right hu']
      . funext t'; by_cases hu' : t' = tU
        . subst hu'; simp only [ite_true]; funext j; by_cases hj : j = i
          . rw [hj, writeTape_self, ite_eq_left (Nat.lt_succ_self i)]
          . rw [writeTape_ne _ _ hj]; by_cases hlt : j < i
            . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hu']
  rw [hinv0] at hfor
  have hwr0 := EvalMProg.write (t := tU) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hfor).2
  have hrI := rewind_eval (t := tIn) (evalMProg_inSpace hwr0).2
  have hrU := rewind_eval (t := tU) (evalMProg_inSpace hrI).2
  let fU : Nat -> Fin alpha :=
    fun j => if j < n then cellSym j else if j = n then Fin.mk 0 (by omega) else st.tapes tU j
  have hend : (((((inv n).setHead tS 0).write tU (Fin.mk 0 (by omega))).setHead tIn 0).setHead tU 0) =
      st.setTape tU fU := by
    dsimp only [inv, MState.write, MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hu' : t' = tU
      . subst hu'; rw [ite_eq_left rfl, hhU]
      . by_cases hi' : t' = tIn
        . subst hi'; rw [ite_eq_right hu', ite_eq_left rfl, hhI]
        . by_cases hs : t' = tS
          . subst hs; rw [ite_eq_right hu', ite_eq_right hi', ite_eq_left rfl, hhS]
          . simp only [ite_eq_right hu', ite_eq_right hi', ite_eq_right hs]
    . funext t'; by_cases hu' : t' = tU
      . subst hu'; simp only [ite_true]
        rw [ite_eq_right (fun h => hSU h.symm)]
        funext j; dsimp only [fU]; by_cases hj : j = n
        . rw [hj, writeTape_self, ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
        . rw [writeTape_ne _ _ hj]; by_cases hlt : j < n
          . rw [ite_eq_left hlt, ite_eq_left hlt]
          . rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hj]
      . simp only [ite_eq_right hu']
  rw [hend] at hrU
  have hcellVal : forall i : Fin n, (fU i.val).val = 1 + (encCfg n (initCfg N.hAlpha N.start x) i).toFin.val := by
    intro i; dsimp only [fU]; rw [ite_eq_left i.isLt]; dsimp only [cellSym, encSym]
    rw [htIn]
    have hlt3 := initTape_lt_three hA3 x i.val
    have hltA : (initTape alpha hA3 x i.val).val < N.alphaSize := by have := N.hAlpha; omega
    rw [dite_left hltA]
    have hsymEq : Fin.mk (initTape alpha hA3 x i.val).val hltA = initTape N.alphaSize N.hAlpha x i.val :=
      Fin.ext (initTape_val_eq hA3 N.hAlpha x i.val)
    rw [hsymEq]; dsimp only [encCfg, initCfg]
    by_cases hi0 : i.val = 0
    . rw [decide_eq_true hi0, ite_eq_left rfl, ite_eq_left hi0]
    . rw [decide_eq_false hi0, ite_eq_right (by decide), ite_eq_right hi0]
  have hbase : BaseCfgTape fU (encCfg n (initCfg N.hAlpha N.start x)) := by
    refine And.intro (And.intro (fun i hi => ?_) ?_) hcellVal
    . rw [Nat.zero_add]; rw [hcellVal (Fin.mk i hi)]
      have hlt := (encCfg n (initCfg N.hAlpha N.start x) (Fin.mk i hi)).toFin.isLt; omega
    . rw [Nat.zero_add]; dsimp only [fU]; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  refine Exists.intro fU (And.intro ?_ hbase)
  dsimp only [initUProg]
  exact EvalMProg.seq hfor (EvalMProg.seq hwr0 (EvalMProg.seq hrI hrU))

private def sIn : Fin 13 := Fin.mk 0 (by omega)
private def sS : Fin 13 := Fin.mk 1 (by omega)
private def sBase : Fin 13 := Fin.mk 2 (by omega)
private def sTmp : Fin 13 := Fin.mk 3 (by omega)
private def sU : Fin 13 := Fin.mk 4 (by omega)
private def sV : Fin 13 := Fin.mk 5 (by omega)
private def sM : Fin 13 := Fin.mk 6 (by omega)
private def sDepth : Fin 13 := Fin.mk 7 (by omega)
private def sStkU : Fin 13 := Fin.mk 8 (by omega)
private def sStkV : Fin 13 := Fin.mk 9 (by omega)
private def sStkM : Fin 13 := Fin.mk 10 (by omega)
private def sStkPh : Fin 13 := Fin.mk 11 (by omega)
private def sMode : Fin 13 := Fin.mk 12 (by omega)

private theorem fin13_ne {a b : Nat} {ha : a < 13} {hb : b < 13} (hne : Not (a = b)) :
    Not (Fin.mk a ha = Fin.mk b hb) :=
  fun h => hne (congrArg Fin.val h)

private theorem nondetTM_numStates_ge_two (N : NondetTM) : 2 <= N.numStates := by
  have h1 := N.accept.isLt; have h2 := N.reject.isLt
  have hne : Not (N.accept.val = N.reject.val) := fun h => N.hAccRej (Fin.ext h)
  omega

private theorem savitchAlpha_ge_ten (N : NondetTM) : 10 <= cfgAlpha N.numStates N.alphaSize + 1 := by
  have hQ := nondetTM_numStates_ge_two N; have hA := N.hAlpha
  dsimp only [cfgAlpha]
  have hm : 3 * 3 <= (N.numStates + 1) * N.alphaSize := Nat.mul_le_mul (by omega) hA
  omega

private def savitchPushCall (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  have h10 := savitchAlpha_ge_ten N
  .seq (pushChunk sS sU sStkU)
    (.seq (pushChunk sS sV sStkV)
      (.seq (pushChunk sS sM sStkM)
        (.seq (.write sStkPh (Fin.mk 1 (by omega)))
          (.seq (.move sStkPh .right)
            (.seq (copyBounded sS sM sV) (.write sMode (Fin.mk 2 (by omega))))))))

private def savitchStepCall (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  have h10 := savitchAlpha_ge_ten N
  .condStart sDepth
    (.seq (checkSavitchStepProg N (Nat.le_refl _) sS sU sV sBase sTmp)
      (.cond sTmp (fun a => decide (a = boolSym (by omega) true))
        (.write sMode (Fin.mk 4 (by omega)))
        (.write sMode (Fin.mk 3 (by omega)))))
    (.seq (writeBaseZero (by omega) sS sM)
      (.seq (.move sDepth .left) (savitchPushCall N)))

private def savitchStepRetTrue (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  have h10 := savitchAlpha_ge_ten N
  .condStart sStkPh (.write sMode (Fin.mk 1 (by omega)))
    (.seq (.move sStkPh .left)
      (.cond sStkPh (fun a => decide (a.val = 1))
        (.seq (.write sStkPh (Fin.mk 2 (by omega)))
          (.seq (.move sStkPh .right)
            (.seq (peekChunk sS sStkM sU)
              (.seq (peekChunk sS sStkV sV) (.write sMode (Fin.mk 2 (by omega)))))))
        (.seq (shiftLeftBounded sS sStkU)
          (.seq (shiftLeftBounded sS sStkV)
            (.seq (shiftLeftBounded sS sStkM) (.move sDepth .right))))))

private def savitchStepRetFalse (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  have h10 := savitchAlpha_ge_ten N
  .condStart sStkPh (.write sMode (Fin.mk 0 (by omega)))
    (.seq (.move sStkPh .left)
      (.seq (popChunk sS sStkU sU)
        (.seq (popChunk sS sStkV sV)
          (.seq (popChunk sS sStkM sM)
            (.seq (incBase (cfgAlpha N.numStates N.alphaSize) (by omega) sM sTmp)
              (.cond sTmp (fun a => decide (a = boolSym (by omega) true))
                (.move sDepth .right)
                (savitchPushCall N)))))))

private def savitchBody (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  .cond sMode (fun a => decide (a.val = 2)) (savitchStepCall N)
    (.cond sMode (fun a => decide (a.val = 4)) (savitchStepRetTrue N) (savitchStepRetFalse N))

/-- Main iterative-stack Savitch reachability loop over 13 tapes. -/
def savitchMainLoop (N : NondetTM) : MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  .whileSym sMode (fun a => decide (2 <= a.val)) (savitchBody N)

/-- Complete deterministic `MProg` decider simulating `N : NondetTM` in space `polyBound c d`
    via Savitch's `O(S(n)^2)` iterative-stack algorithm. -/
def savitchDeciderProg (N : NondetTM) (c d : Nat) :
    MProg 13 (cfgAlpha N.numStates N.alphaSize + 1) :=
  have h10 := savitchAlpha_ge_ten N
  .seq (computePolyUnary c d (by omega) sIn sS sBase sTmp)
    (.cond sS (fun a => decide (a.val = 0))
      (.write sMode (Fin.mk 0 (by omega)))
      (.seq (initUProg N (Nat.le_refl _) sIn sS sU)
        (.seq (writeBaseZero (by omega) sS sV)
          (.seq (writeBaseZero (by omega) sS sM)
            (.seq (repeatProg (cfgAlpha N.numStates N.alphaSize) (seek1D sS sDepth))
              (.seq (.write sMode (Fin.mk 2 (by omega))) (savitchMainLoop N)))))))

private theorem savitchPushCall_isDet (N : NondetTM) : (savitchPushCall N).isDet = true := by
  dsimp only [savitchPushCall, MProg.isDet, MProg.write, MProg.move]
  rw [pushChunk_isDet, pushChunk_isDet, pushChunk_isDet, copyBounded_isDet]; rfl

private theorem savitchBody_isDet (N : NondetTM) : (savitchBody N).isDet = true := by
  have hC : (savitchStepCall N).isDet = true := by
    dsimp only [savitchStepCall, MProg.isDet, MProg.move]
    rw [checkSavitchStepProg_isDet, MProg.cond_isDet rfl rfl, writeBaseZero_isDet, savitchPushCall_isDet]; rfl
  have hT : (savitchStepRetTrue N).isDet = true := by
    let A := cfgAlpha N.numStates N.alphaSize + 1
    have h10 : 10 <= A := savitchAlpha_ge_ten N
    have hb1 : (MProg.seq (alpha := A) (.write sStkPh (Fin.mk 2 (by omega)))
        (.seq (.move sStkPh .right) (.seq (peekChunk sS sStkM sU)
          (.seq (peekChunk sS sStkV sV) (.write sMode (Fin.mk 2 (by omega))))))).isDet = true := by
      dsimp only [MProg.isDet, MProg.write, MProg.move]; rw [peekChunk_isDet, peekChunk_isDet]; rfl
    have hb2 : (MProg.seq (alpha := A) (shiftLeftBounded sS sStkU) (.seq (shiftLeftBounded sS sStkV)
        (.seq (shiftLeftBounded sS sStkM) (.move sDepth .right)))).isDet = true := by
      dsimp only [MProg.isDet, MProg.move]
      rw [shiftLeftBounded_isDet, shiftLeftBounded_isDet, shiftLeftBounded_isDet]; rfl
    dsimp only [savitchStepRetTrue, MProg.isDet]
    rw [MProg.cond_isDet hb1 hb2]; rfl
  have hF : (savitchStepRetFalse N).isDet = true := by
    dsimp only [savitchStepRetFalse, MProg.isDet, MProg.write, MProg.move]
    rw [popChunk_isDet, popChunk_isDet, popChunk_isDet, incBase_isDet,
        MProg.cond_isDet rfl (savitchPushCall_isDet N)]; rfl
  dsimp only [savitchBody]
  exact MProg.cond_isDet hC (MProg.cond_isDet hT hF)

/-- `savitchDeciderProg` is deterministic. -/
theorem savitchDeciderProg_isDet (N : NondetTM) (c d : Nat) :
    (savitchDeciderProg N c d).isDet = true := by
  have hLoop : (savitchMainLoop N).isDet = true := savitchBody_isDet N
  have hBranch : (MProg.seq (initUProg N (Nat.le_refl _) sIn sS sU)
      (.seq (writeBaseZero (by have := savitchAlpha_ge_ten N; omega) sS sV)
        (.seq (writeBaseZero (by have := savitchAlpha_ge_ten N; omega) sS sM)
          (.seq (repeatProg (cfgAlpha N.numStates N.alphaSize) (seek1D sS sDepth))
            (.seq (.write sMode (Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega)))
              (savitchMainLoop N)))))).isDet = true := by
    dsimp only [MProg.isDet, MProg.write]
    rw [initUProg_isDet, writeBaseZero_isDet, writeBaseZero_isDet,
        repeatProg_isDet _ (seek1D_isDet _ _), hLoop]; rfl
  dsimp only [savitchDeciderProg, MProg.isDet]
  rw [computePolyUnary_isDet, MProg.cond_isDet rfl hBranch]; rfl

private structure SavStateOk (N : NondetTM) (STot n : Nat)
    (sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)) (d h : Nat)
    (st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)) : Prop where
  -- State respects the global space bound.
  hsp : st.InSpace STot
  -- Unary space tape `sS` is fixed.
  hsTape : st.tapes sS = sTape
  -- Head `sS` is rewound.
  hhS : st.heads sS = 0
  -- Head `sBase` is rewound.
  hhBase : st.heads sBase = 0
  -- Head `sTmp` is rewound.
  hhTmp : st.heads sTmp = 0
  -- Head `sU` is rewound.
  hhU : st.heads sU = 0
  -- Head `sV` is rewound.
  hhV : st.heads sV = 0
  -- Head `sM` is rewound.
  hhM : st.heads sM = 0
  -- Head `sMode` is rewound.
  hhMode : st.heads sMode = 0
  -- Blank sentinel at cell `n` of `sU`.
  hzU : (st.tapes sU n).val = 0
  -- Blank sentinel at cell `n` of `sV`.
  hzV : (st.tapes sV n).val = 0
  -- Blank sentinel at cell `n` of `sM`.
  hzM : (st.tapes sM n).val = 0
  -- Depth head parked at `d`.
  hhD : st.heads sDepth = d
  -- Source stack head parked at `h * n`.
  hhStkU : st.heads sStkU = h * n
  -- Target stack head parked at `h * n`.
  hhStkV : st.heads sStkV = h * n
  -- Midpoint stack head parked at `h * n`.
  hhStkM : st.heads sStkM = h * n
  -- Phase stack head parked at `h`.
  hhStkPh : st.heads sStkPh = h

private def StackPrefixEq {alpha : Nat} (n h : Nat) (st1 st2 : MState 13 alpha) : Prop :=
  (forall i : Nat, i < h * n ->
    st2.tapes sStkU i = st1.tapes sStkU i /\
    st2.tapes sStkV i = st1.tapes sStkV i /\
    st2.tapes sStkM i = st1.tapes sStkM i) /\
  (forall i : Nat, i < h -> st2.tapes sStkPh i = st1.tapes sStkPh i)

private theorem stackPrefixEq_refl {alpha : Nat} (n h : Nat) (st : MState 13 alpha) :
    StackPrefixEq n h st st :=
  And.intro (fun _ _ => And.intro rfl (And.intro rfl rfl)) (fun _ _ => rfl)

private theorem stackPrefixEq_trans {alpha : Nat} {n h : Nat} {s1 s2 s3 : MState 13 alpha}
    (h12 : StackPrefixEq n h s1 s2) (h23 : StackPrefixEq n h s2 s3) : StackPrefixEq n h s1 s3 :=
  And.intro (fun i hi =>
    And.intro ((h23.1 i hi).1.trans (h12.1 i hi).1)
      (And.intro ((h23.1 i hi).2.1.trans (h12.1 i hi).2.1) ((h23.1 i hi).2.2.trans (h12.1 i hi).2.2)))
    (fun i hi => (h23.2 i hi).trans (h12.2 i hi))

private theorem stackPrefixEq_mono {alpha : Nat} {n h1 h2 : Nat} {s1 s2 : MState 13 alpha}
    (hle : h1 <= h2) (h : StackPrefixEq n h2 s1 s2) : StackPrefixEq n h1 s1 s2 :=
  And.intro (fun i hi => h.1 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right n hle)))
    (fun i hi => h.2 i (Nat.lt_of_lt_of_le hi hle))

private def StackSlot {Q A alpha : Nat} (f : Nat -> Fin alpha) (base n : Nat)
    (w : Fin n -> CfgSym Q A) : Prop :=
  forall i : Fin n, (f (base + i.val)).val = 1 + (w i).toFin.val

private theorem baseCfgTape_of_slot {Q A alpha base n : Nat}
    {f dst : Nat -> Fin alpha} {w : Fin n -> CfgSym Q A}
    (hsl : StackSlot f base n w) (hz : (dst n).val = 0) :
    BaseCfgTape (fun i => if i < n then f (base + i) else dst i) w := by
  refine And.intro (And.intro (fun i hi => ?_) ?_) (fun i => ?_)
  . rw [Nat.zero_add]; dsimp only []; rw [ite_eq_left hi, hsl (Fin.mk i hi)]
    have hlt := (w (Fin.mk i hi)).toFin.isLt; omega
  . rw [Nat.zero_add]; dsimp only []; rw [ite_eq_right (Nat.lt_irrefl n)]; exact hz
  . dsimp only []; rw [ite_eq_left i.isLt]; exact hsl i

private theorem baseCfgTape_of_copy {Q A alpha n : Nat}
    {src dst : Nat -> Fin alpha} {w : Fin n -> CfgSym Q A}
    (hb : BaseCfgTape src w) (hz : (dst n).val = 0) :
    BaseCfgTape (fun i => if i < n then src i else dst i) w := by
  refine And.intro (And.intro (fun i hi => ?_) ?_) (fun i => ?_)
  . rw [Nat.zero_add]; dsimp only []; rw [ite_eq_left hi]; have := hb.1.1 i hi; rw [Nat.zero_add] at this; exact this
  . rw [Nat.zero_add]; dsimp only []; rw [ite_eq_right (Nat.lt_irrefl n)]; exact hz
  . dsimp only []; rw [ite_eq_left i.isLt]; exact hb.2 i

private theorem stackSlot_of_push {Q A alpha base n : Nat}
    {src stk : Nat -> Fin alpha} {w : Fin n -> CfgSym Q A} (hb : BaseCfgTape src w) :
    let g := fun i => if base <= i /\ i < base + n then src (i - base) else stk i
    StackSlot g base n w /\ forall i : Nat, i < base -> g i = stk i := by
  refine And.intro (fun i => ?_) (fun i hi => ?_)
  . dsimp only []; rw [ite_eq_left (by have := i.isLt; omega)]
    have hsub : base + i.val - base = i.val := by omega
    rw [hsub]; exact hb.2 i
  . dsimp only []; exact ite_eq_right (fun h => by omega)

private theorem baseVal_of_baseCfgTape {Q A alpha n : Nat}
    {f : Nat -> Fin alpha} {w : Fin n -> CfgSym Q A} (hb : BaseCfgTape f w) :
    baseVal (cfgAlpha Q A) f n = (cfgRank n w).val := by
  let C := cfgAlpha Q A
  let g : Nat -> Fin (C + 1) := fun i =>
    if hi : i < n then Fin.mk (1 + (w (Fin.mk i hi)).toFin.val) (by have := (w (Fin.mk i hi)).toFin.isLt; omega)
    else Fin.mk 0 (by omega)
  have haux : forall (m s : Nat), s + m <= n ->
      baseValFrom C f s m = baseValFrom C g s m := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro s hsm; dsimp only [baseValFrom]
      have hs : s < n := by omega
      have hfs : (f s).val = (g s).val := by
        have h1 := hb.2 (Fin.mk s hs); dsimp only [] at h1
        dsimp only [g]; rw [dite_left hs]; exact h1
      rw [hfs, ih (s + 1) (by omega)]
  exact haux n 0 (by omega)

private theorem cfgRank_sinkCfg {Q A n : Nat} (hA : 0 < A) (hA3 : 3 <= A) :
    (cfgRank n (sinkCfg (Q := Q) hA n)).val = 0 := by
  have hC : 1 <= cfgAlpha Q A := by
    dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; omega
  let f : Nat -> Fin (cfgAlpha Q A + 1) := fun i =>
    if i < n then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  have hnum : IsBaseNum (cfgAlpha Q A) f n := And.intro
    (fun i hi => by rw [Nat.zero_add]; dsimp only [f]; rw [ite_eq_left hi]; exact And.intro (Nat.le_refl 1) hC)
    (by rw [Nat.zero_add]; dsimp only [f]; rw [ite_eq_right (Nat.lt_irrefl n)])
  have hb : BaseCfgTape f (sinkCfg (Q := Q) hA n) := And.intro hnum (fun i => by
    dsimp only [f, sinkCfg, CfgSym.toFin]; rw [ite_eq_left i.isLt])
  rw [<- baseVal_of_baseCfgTape hb]
  exact (baseVal_eq_zero_iff hC hnum).mpr (fun i hi => by dsimp only [f]; rw [ite_eq_left hi])

private theorem sNe {a b : Fin 13} (h : Not (a.val = b.val)) : Not (a = b) :=
  fun he => h (congrArg Fin.val he)

private theorem setTape_heads {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (f : Nat -> Fin alpha) (t' : Fin k) : (st.setTape t f).heads t' = st.heads t' := rfl

private theorem setHead_tapes {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (p : Nat) (t' : Fin k) : (st.setHead t p).tapes t' = st.tapes t' := rfl

private theorem write_heads {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (v : Fin alpha) (t' : Fin k) : (st.write t v).heads t' = st.heads t' := rfl

private theorem move_tapes {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (mv : Move) (t' : Fin k) : (st.move t mv).tapes t' = st.tapes t' := rfl

private theorem write_tapes_self {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (v : Fin alpha) : (st.write t v).tapes t = writeTape (st.tapes t) (st.heads t) v := by
  dsimp only [MState.write]; exact ite_eq_left rfl

private theorem write_tapes_ne {k alpha : Nat} (st : MState k alpha) {t t' : Fin k}
    (v : Fin alpha) (hne : Not (t' = t)) : (st.write t v).tapes t' = st.tapes t' := by
  dsimp only [MState.write]; exact ite_eq_right hne

private theorem move_heads_self {k alpha : Nat} (st : MState k alpha) (t : Fin k) (mv : Move) :
    (st.move t mv).heads t = applyMove (st.heads t) mv := by
  dsimp only [MState.move]; exact ite_eq_left rfl

private theorem move_heads_ne {k alpha : Nat} (st : MState k alpha) {t t' : Fin k}
    (mv : Move) (hne : Not (t' = t)) : (st.move t mv).heads t' = st.heads t' := by
  dsimp only [MState.move]; exact ite_eq_right hne

private theorem read_write_self {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha) :
    (st.write t v).read t = v := by
  dsimp only [MState.read]; rw [write_heads, write_tapes_self, writeTape_self]

private theorem decide_boolSym_false_eq_true {alpha : Nat} (hA : 3 <= alpha) :
    decide (boolSym hA false = boolSym hA true) = false :=
  decide_eq_false (fun h => by
    dsimp only [boolSym] at h; rw [ite_eq_right (by decide), ite_eq_left rfl] at h
    have hv : (1 : Nat) = 2 := congrArg Fin.val h; omega)

private theorem decide_fin_val_ne {alpha a b : Nat} {ha : a < alpha} (hne : Not (a = b)) :
    decide ((Fin.mk a ha).val = b) = false :=
  decide_eq_false (by dsimp only []; exact hne)

private theorem savitchPushCall_eval (N : NondetTM) {STot n d h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    {u v m : Fin n -> CfgSym N.numStates N.alphaSize}
    (hok : SavStateOk N STot n sTape d h st) (huS : IsUnaryLen sTape n)
    (hn : n < STot) (hStkB : (h + 1) * n < STot) (hPhB : h + 1 < STot)
    (hU : BaseCfgTape (st.tapes sU) u) (hV : BaseCfgTape (st.tapes sV) v)
    (hM : BaseCfgTape (st.tapes sM) m) :
    exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
      EvalMProg STot (savitchPushCall N) st st1 /\
      SavStateOk N STot n sTape d (h + 1) st1 /\
      StackPrefixEq n h st st1 /\
      StackSlot (st1.tapes sStkU) (h * n) n u /\
      StackSlot (st1.tapes sStkV) (h * n) n v /\
      StackSlot (st1.tapes sStkM) (h * n) n m /\
      (st1.tapes sStkPh h).val = 1 /\
      BaseCfgTape (st1.tapes sU) u /\
      BaseCfgTape (st1.tapes sV) m /\
      st1.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega) := by
  have h10 := savitchAlpha_ge_ten N
  have hhn : h * n + n = (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  have hpU := pushChunk_eval (tLim := sS) (src := sU) (stk := sStkU)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
    hok.hsp hok.hhS hok.hhU hn (by rw [hok.hhStkU, hhn]; exact hStkB) (by rw [hok.hsTape]; exact huS)
  let fStkU := fun i => if st.heads sStkU <= i /\ i < st.heads sStkU + n
    then st.tapes sU (i - st.heads sStkU) else st.tapes sStkU i
  let s1 := (st.setHead sStkU (st.heads sStkU + n)).setTape sStkU fStkU
  have hs1H : forall t, Not (t = sStkU) -> s1.heads t = st.heads t := fun t ht => by
    dsimp only [s1]; rw [setTape_heads, MState.setHead_heads_ne _ _ ht]
  have hs1T : forall t, Not (t = sStkU) -> s1.tapes t = st.tapes t := fun t ht => by
    dsimp only [s1]; rw [MState.setTape_tapes_ne _ _ ht, setHead_tapes]
  have hsp1 : s1.InSpace STot := (evalMProg_inSpace hpU).2
  have hpV := pushChunk_eval (tLim := sS) (src := sV) (stk := sStkV)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) hsp1
    ((hs1H sS (sNe (by decide))).trans hok.hhS) ((hs1H sV (sNe (by decide))).trans hok.hhV) hn
    (by rw [hs1H sStkV (sNe (by decide)), hok.hhStkV, hhn]; exact hStkB)
    (by rw [hs1T sS (sNe (by decide)), hok.hsTape]; exact huS)
  let fStkV := fun i => if s1.heads sStkV <= i /\ i < s1.heads sStkV + n
    then s1.tapes sV (i - s1.heads sStkV) else s1.tapes sStkV i
  let s2 := (s1.setHead sStkV (s1.heads sStkV + n)).setTape sStkV fStkV
  have hs2H : forall t, Not (t = sStkV) -> s2.heads t = s1.heads t := fun t ht => by
    dsimp only [s2]; rw [setTape_heads, MState.setHead_heads_ne _ _ ht]
  have hs2T : forall t, Not (t = sStkV) -> s2.tapes t = s1.tapes t := fun t ht => by
    dsimp only [s2]; rw [MState.setTape_tapes_ne _ _ ht, setHead_tapes]
  have hsp2 : s2.InSpace STot := (evalMProg_inSpace hpV).2
  have hpM := pushChunk_eval (tLim := sS) (src := sM) (stk := sStkM)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) hsp2
    ((hs2H sS (sNe (by decide))).trans ((hs1H sS (sNe (by decide))).trans hok.hhS))
    ((hs2H sM (sNe (by decide))).trans ((hs1H sM (sNe (by decide))).trans hok.hhM)) hn
    (by rw [hs2H sStkM (sNe (by decide)), hs1H sStkM (sNe (by decide)), hok.hhStkM, hhn]; exact hStkB)
    (by rw [hs2T sS (sNe (by decide)), hs1T sS (sNe (by decide)), hok.hsTape]; exact huS)
  let fStkM := fun i => if s2.heads sStkM <= i /\ i < s2.heads sStkM + n
    then s2.tapes sM (i - s2.heads sStkM) else s2.tapes sStkM i
  let s3 := (s2.setHead sStkM (s2.heads sStkM + n)).setTape sStkM fStkM
  have hs3H : forall t, Not (t = sStkM) -> s3.heads t = s2.heads t := fun t ht => by
    dsimp only [s3]; rw [setTape_heads, MState.setHead_heads_ne _ _ ht]
  have hs3T : forall t, Not (t = sStkM) -> s3.tapes t = s2.tapes t := fun t ht => by
    dsimp only [s3]; rw [MState.setTape_tapes_ne _ _ ht, setHead_tapes]
  have hsp3 : s3.InSpace STot := (evalMProg_inSpace hpM).2
  have hwrPh := EvalMProg.write (t := sStkPh) (v := Fin.mk 1 (by omega)) hsp3
  let s4 := s3.write sStkPh (Fin.mk 1 (by omega))
  have hsp4 : s4.InSpace STot := (evalMProg_inSpace hwrPh).2
  have hhdPh3 : s3.heads sStkPh = h :=
    (hs3H sStkPh (sNe (by decide))).trans ((hs2H sStkPh (sNe (by decide))).trans
      ((hs1H sStkPh (sNe (by decide))).trans hok.hhStkPh))
  have hmvPh := EvalMProg.move (t := sStkPh) (mv := .right) hsp4
    (by dsimp only [s4]; rw [write_heads, hhdPh3]; exact hPhB)
  let s5 := s4.move sStkPh .right
  have hsp5 : s5.InSpace STot := (evalMProg_inSpace hmvPh).2
  have hs5H : forall t, Not (t = sStkU) -> Not (t = sStkV) -> Not (t = sStkM) -> Not (t = sStkPh) ->
      s5.heads t = st.heads t := fun t h1 h2 h3 h4 => by
    dsimp only [s5, s4]; rw [move_heads_ne _ _ h4, write_heads, hs3H t h3, hs2H t h2, hs1H t h1]
  have hs5T : forall t, Not (t = sStkU) -> Not (t = sStkV) -> Not (t = sStkM) -> Not (t = sStkPh) ->
      s5.tapes t = st.tapes t := fun t h1 h2 h3 h4 => by
    dsimp only [s5, s4]; rw [move_tapes, write_tapes_ne _ _ h4, hs3T t h3, hs2T t h2, hs1T t h1]
  have hcp := copyBounded_eval (tLim := sS) (src := sM) (dst := sV)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) hsp5
    ((hs5H sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhS)
    ((hs5H sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhM)
    ((hs5H sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhV) hn
    (by rw [hs5T sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide)), hok.hsTape]; exact huS)
  let s6 := s5.setTape sV (fun i => if i < n then s5.tapes sM i else s5.tapes sV i)
  have hwrM := EvalMProg.write (t := sMode) (v := Fin.mk 2 (by omega)) (evalMProg_inSpace hcp).2
  let s7 := s6.write sMode (Fin.mk 2 (by omega))
  have hs7H : forall t, s7.heads t = s5.heads t := fun _ => rfl
  have hs7T : forall t, Not (t = sMode) -> Not (t = sV) -> s7.tapes t = s5.tapes t := fun t hm hv => by
    dsimp only [s7, s6]; rw [write_tapes_ne _ _ hm, MState.setTape_tapes_ne _ _ hv]
  have hs7StkU : s7.tapes sStkU = fun i => if h * n <= i /\ i < h * n + n
      then st.tapes sU (i - h * n) else st.tapes sStkU i := by
    rw [hs7T sStkU (sNe (by decide)) (sNe (by decide))]; dsimp only [s5, s4]
    rw [move_tapes, write_tapes_ne _ _ (sNe (by decide)), hs3T sStkU (sNe (by decide)),
      hs2T sStkU (sNe (by decide))]; dsimp only [s1]; rw [MState.setTape_tapes_self]
    dsimp only [fStkU]; rw [hok.hhStkU]
  have hs7StkV : s7.tapes sStkV = fun i => if h * n <= i /\ i < h * n + n
      then st.tapes sV (i - h * n) else st.tapes sStkV i := by
    rw [hs7T sStkV (sNe (by decide)) (sNe (by decide))]; dsimp only [s5, s4]
    rw [move_tapes, write_tapes_ne _ _ (sNe (by decide)), hs3T sStkV (sNe (by decide))]
    dsimp only [s2]; rw [MState.setTape_tapes_self]; dsimp only [fStkV]
    rw [hs1H sStkV (sNe (by decide)), hok.hhStkV, hs1T sV (sNe (by decide)), hs1T sStkV (sNe (by decide))]
  have hs7StkM : s7.tapes sStkM = fun i => if h * n <= i /\ i < h * n + n
      then st.tapes sM (i - h * n) else st.tapes sStkM i := by
    rw [hs7T sStkM (sNe (by decide)) (sNe (by decide))]; dsimp only [s5, s4]
    rw [move_tapes, write_tapes_ne _ _ (sNe (by decide))]; dsimp only [s3]; rw [MState.setTape_tapes_self]
    dsimp only [fStkM]
    rw [hs2H sStkM (sNe (by decide)), hs1H sStkM (sNe (by decide)), hok.hhStkM,
      hs2T sM (sNe (by decide)), hs1T sM (sNe (by decide)),
      hs2T sStkM (sNe (by decide)), hs1T sStkM (sNe (by decide))]
  have hs7StkPh : s7.tapes sStkPh = writeTape (st.tapes sStkPh) h (Fin.mk 1 (by omega)) := by
    rw [hs7T sStkPh (sNe (by decide)) (sNe (by decide))]; dsimp only [s5, s4]
    rw [move_tapes, write_tapes_self, hhdPh3, hs3T sStkPh (sNe (by decide)),
      hs2T sStkPh (sNe (by decide)), hs1T sStkPh (sNe (by decide))]
  have hs7tV : s7.tapes sV = fun i => if i < n then st.tapes sM i else st.tapes sV i := by
    dsimp only [s7, s6]; rw [write_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self,
      hs5T sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
      hs5T sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]
  have hs7tU : s7.tapes sU = st.tapes sU :=
    (hs7T sU (sNe (by decide)) (sNe (by decide))).trans
      (hs5T sU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide)))
  have hSlotU := stackSlot_of_push (base := h * n) (stk := st.tapes sStkU) hU
  have hSlotV := stackSlot_of_push (base := h * n) (stk := st.tapes sStkV) hV
  have hSlotM := stackSlot_of_push (base := h * n) (stk := st.tapes sStkM) hM
  have hok7 : SavStateOk N STot n sTape d (h + 1) s7 :=
    { hsp := (evalMProg_inSpace hwrM).2
      hsTape := (hs7T sS (sNe (by decide)) (sNe (by decide))).trans
        ((hs5T sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hsTape)
      hhS := (hs7H sS).trans
        ((hs5H sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhS)
      hhBase := (hs7H sBase).trans
        ((hs5H sBase (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhBase)
      hhTmp := (hs7H sTmp).trans
        ((hs5H sTmp (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhTmp)
      hhU := (hs7H sU).trans
        ((hs5H sU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhU)
      hhV := (hs7H sV).trans
        ((hs5H sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhV)
      hhM := (hs7H sM).trans
        ((hs5H sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhM)
      hhMode := (hs7H sMode).trans
        ((hs5H sMode (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhMode)
      hzU := by rw [hs7tU]; exact hok.hzU
      hzV := by rw [hs7tV]; dsimp only []; rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzV
      hzM := by rw [hs7T sM (sNe (by decide)) (sNe (by decide)),
                    hs5T sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hok.hzM
      hhD := (hs7H sDepth).trans
        ((hs5H sDepth (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhD)
      hhStkU := by
        rw [hs7H]; dsimp only [s5, s4]; rw [move_heads_ne _ _ (sNe (by decide)), write_heads,
          hs3H sStkU (sNe (by decide)), hs2H sStkU (sNe (by decide))]
        dsimp only [s1]; rw [setTape_heads, MState.setHead_heads_self, hok.hhStkU, hhn]
      hhStkV := by
        rw [hs7H]; dsimp only [s5, s4]; rw [move_heads_ne _ _ (sNe (by decide)), write_heads,
          hs3H sStkV (sNe (by decide))]
        dsimp only [s2]; rw [setTape_heads, MState.setHead_heads_self, hs1H sStkV (sNe (by decide)), hok.hhStkV, hhn]
      hhStkM := by
        rw [hs7H]; dsimp only [s5, s4]; rw [move_heads_ne _ _ (sNe (by decide)), write_heads]
        dsimp only [s3]; rw [setTape_heads, MState.setHead_heads_self, hs2H sStkM (sNe (by decide)),
          hs1H sStkM (sNe (by decide)), hok.hhStkM, hhn]
      hhStkPh := by rw [hs7H]; dsimp only [s5, s4]; rw [move_heads_self, write_heads, hhdPh3]; rfl }
  refine Exists.intro s7 (And.intro
    (EvalMProg.seq hpU (EvalMProg.seq hpV (EvalMProg.seq hpM
      (EvalMProg.seq hwrPh (EvalMProg.seq hmvPh (EvalMProg.seq hcp hwrM))))))
    (And.intro hok7 (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (read_write_self s6 sMode _))))))))))
  . exact And.intro (fun i hi => by
      rw [hs7StkU, hs7StkV, hs7StkM]; exact And.intro (hSlotU.2 i hi) (And.intro (hSlotV.2 i hi) (hSlotM.2 i hi)))
      (fun i hi => by rw [hs7StkPh]; exact writeTape_ne _ _ (by omega))
  . rw [hs7StkU]; exact hSlotU.1
  . rw [hs7StkV]; exact hSlotV.1
  . rw [hs7StkM]; exact hSlotM.1
  . rw [hs7StkPh, writeTape_self]
  . rw [hs7tU]; exact hU
  . rw [hs7tV]; exact baseCfgTape_of_copy hM hok.hzV

private theorem savitchBody_call_zero (N : NondetTM) {STot n h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    {u v : Fin n -> CfgSym N.numStates N.alphaSize}
    (hok : SavStateOk N STot n sTape 0 h st) (huS : IsUnaryLen sTape n) (hn : n < STot)
    (hMode : st.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega))
    (hU : BaseCfgTape (st.tapes sU) u) (hV : BaseCfgTape (st.tapes sV) v) :
    exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
      EvalMProg STot (savitchBody N) st st1 /\
      SavStateOk N STot n sTape 0 h st1 /\
      StackPrefixEq n h st st1 /\
      ((SavitchStep N n u v -> st1.read sMode = Fin.mk 4 (by have := savitchAlpha_ge_ten N; omega)) /\
       (Not (SavitchStep N n u v) -> st1.read sMode = Fin.mk 3 (by have := savitchAlpha_ge_ten N; omega))) := by
  have h10 := savitchAlpha_ge_ten N
  have hA3 : 3 <= cfgAlpha N.numStates N.alphaSize + 1 := by omega
  cases checkSavitchStepProg_eval N (Nat.le_refl _) (tLim := sS) (t1 := sU) (t2 := sV) (tSt := sBase) (tRes := sTmp)
      (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
      (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
      (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
      hok.hsp hok.hhS hok.hhU hok.hhV hn (by rw [hok.hsTape]; exact huS) hU hV with
  | intro sFin hsFin =>
    let condP : Prop := u = v \/ runPass (N.branch false) n u v = .afterHead \/
      runPass (N.branch true) n u v = .afterHead \/ runAcceptSink N n u v = .sawAccept
    let s1 := (st.write sBase sFin).write sTmp (boolSym hA3 (decide condP))
    have hsp1 : s1.InSpace STot := (evalMProg_inSpace hsFin).2
    let vMode : Fin (cfgAlpha N.numStates N.alphaSize + 1) :=
      if decide condP then Fin.mk 4 (by omega) else Fin.mk 3 (by omega)
    have hcond : EvalMProg STot (.cond sTmp (fun a => decide (a = boolSym hA3 true))
        (.write sMode (Fin.mk 4 (by omega))) (.write sMode (Fin.mk 3 (by omega))))
        s1 (s1.write sMode vMode) := by
      have hr : s1.read sTmp = boolSym hA3 (decide condP) := read_write_self _ sTmp _
      cases hb : decide condP
      . dsimp only [vMode]; rw [hb, ite_eq_right (by decide)]
        exact EvalMProg.condFalse hsp1 (by rw [hr, hb]; exact decide_boolSym_false_eq_true hA3) (EvalMProg.write hsp1)
      . dsimp only [vMode]; rw [hb, ite_eq_left rfl]
        exact EvalMProg.condTrue hsp1 (by rw [hr, hb]; exact decide_eq_true rfl) (EvalMProg.write hsp1)
    let s2 := s1.write sMode vMode
    have htpO : forall t : Fin 13, Not (t = sBase) -> Not (t = sTmp) -> Not (t = sMode) ->
        s2.tapes t = st.tapes t := fun t h1 h2 h3 => by
      dsimp only [s2, s1]; rw [write_tapes_ne _ _ h3, write_tapes_ne _ _ h2, write_tapes_ne _ _ h1]
    have hok2 : SavStateOk N STot n sTape 0 h s2 :=
      { hsp := (evalMProg_inSpace hcond).2
        hsTape := (htpO sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hsTape
        hhS := hok.hhS, hhBase := hok.hhBase, hhTmp := hok.hhTmp, hhU := hok.hhU, hhV := hok.hhV
        hhM := hok.hhM, hhMode := hok.hhMode
        hzU := by rw [htpO sU (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hok.hzU
        hzV := by rw [htpO sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hok.hzV
        hzM := by rw [htpO sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hok.hzM
        hhD := hok.hhD, hhStkU := hok.hhStkU, hhStkV := hok.hhStkV, hhStkM := hok.hhStkM, hhStkPh := hok.hhStkPh }
    refine Exists.intro s2 (And.intro
      (EvalMProg.condTrue hok.hsp (by rw [hMode]; rfl)
        (EvalMProg.condStartZero hok.hsp hok.hhD (EvalMProg.seq hsFin hcond)))
      (And.intro hok2 (And.intro ?_ ?_)))
    . exact And.intro (fun i _ => by
        rw [htpO sStkU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
            htpO sStkV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
            htpO sStkM (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]
        exact And.intro rfl (And.intro rfl rfl))
        (fun i _ => by rw [htpO sStkPh (sNe (by decide)) (sNe (by decide)) (sNe (by decide))])
    . constructor
      . intro hst; rw [read_write_self]; dsimp only [vMode]
        rw [decide_eq_true ((savitchStep_iff_passes N n u v).mp hst), ite_eq_left rfl]
      . intro hnst; rw [read_write_self]; dsimp only [vMode]
        rw [decide_eq_false (fun hc => hnst ((savitchStep_iff_passes N n u v).mpr hc)), ite_eq_right (by decide)]

private theorem savitchBody_call_succ (N : NondetTM) {STot n d h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    {u v : Fin n -> CfgSym N.numStates N.alphaSize}
    (hok : SavStateOk N STot n sTape (d + 1) h st) (huS : IsUnaryLen sTape n)
    (hn : n < STot) (hStkB : (h + 1) * n < STot) (hPhB : h + 1 < STot)
    (hMode : st.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega))
    (hU : BaseCfgTape (st.tapes sU) u) (hV : BaseCfgTape (st.tapes sV) v) :
    have hA0 : 0 < N.alphaSize := Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha
    exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
      EvalMProg STot (savitchBody N) st st1 /\
      SavStateOk N STot n sTape d (h + 1) st1 /\
      StackPrefixEq n h st st1 /\
      StackSlot (st1.tapes sStkU) (h * n) n u /\
      StackSlot (st1.tapes sStkV) (h * n) n v /\
      StackSlot (st1.tapes sStkM) (h * n) n (sinkCfg (Q := N.numStates) hA0 n) /\
      (st1.tapes sStkPh h).val = 1 /\
      BaseCfgTape (st1.tapes sU) u /\
      BaseCfgTape (st1.tapes sV) (sinkCfg (Q := N.numStates) hA0 n) /\
      st1.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega) := by
  have h10 := savitchAlpha_ge_ten N
  have hA3 : 3 <= cfgAlpha N.numStates N.alphaSize + 1 := by omega
  have hwb := writeBaseZero_eval hA3 (tLen := sS) (tDst := sM) (sNe (by decide))
    hok.hsp hok.hhS hok.hhM hn (by rw [hok.hsTape]; exact huS)
  let fM := fun i => if i < n then Fin.mk 1 (by omega) else if i = n then Fin.mk 0 (by omega) else st.tapes sM i
  let s1 := st.setTape sM fM
  have hmv := EvalMProg.move (t := sDepth) (mv := .left) (evalMProg_inSpace hwb).2
    (by have := hok.hsp.1 sDepth; dsimp only [s1, applyMove]; rw [setTape_heads]; omega)
  let s2 := s1.move sDepth .left
  have hs2H : forall t, Not (t = sDepth) -> s2.heads t = st.heads t := fun t ht => by
    dsimp only [s2, s1]; rw [move_heads_ne _ _ ht, setTape_heads]
  have hs2T : forall t, Not (t = sM) -> s2.tapes t = st.tapes t := fun t ht => by
    dsimp only [s2, s1]; rw [move_tapes, MState.setTape_tapes_ne _ _ ht]
  have hok2 : SavStateOk N STot n sTape d h s2 :=
    { hsp := (evalMProg_inSpace hmv).2
      hsTape := (hs2T sS (sNe (by decide))).trans hok.hsTape
      hhS := (hs2H sS (sNe (by decide))).trans hok.hhS
      hhBase := (hs2H sBase (sNe (by decide))).trans hok.hhBase
      hhTmp := (hs2H sTmp (sNe (by decide))).trans hok.hhTmp
      hhU := (hs2H sU (sNe (by decide))).trans hok.hhU
      hhV := (hs2H sV (sNe (by decide))).trans hok.hhV
      hhM := (hs2H sM (sNe (by decide))).trans hok.hhM
      hhMode := (hs2H sMode (sNe (by decide))).trans hok.hhMode
      hzU := by rw [hs2T sU (sNe (by decide))]; exact hok.hzU
      hzV := by rw [hs2T sV (sNe (by decide))]; exact hok.hzV
      hzM := by dsimp only [s2, s1]; rw [move_tapes, MState.setTape_tapes_self]; dsimp only [fM]
                rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
      hhD := by dsimp only [s2, s1]; rw [move_heads_self, setTape_heads, hok.hhD]; rfl
      hhStkU := (hs2H sStkU (sNe (by decide))).trans hok.hhStkU
      hhStkV := (hs2H sStkV (sNe (by decide))).trans hok.hhStkV
      hhStkM := (hs2H sStkM (sNe (by decide))).trans hok.hhStkM
      hhStkPh := (hs2H sStkPh (sNe (by decide))).trans hok.hhStkPh }
  have hpre02 : StackPrefixEq n h st s2 :=
    And.intro (fun _ _ => by
      rw [hs2T sStkU (sNe (by decide)), hs2T sStkV (sNe (by decide)), hs2T sStkM (sNe (by decide))]
      exact And.intro rfl (And.intro rfl rfl))
      (fun _ _ => by rw [hs2T sStkPh (sNe (by decide))])
  have hM2 : BaseCfgTape (s2.tapes sM) (sinkCfg (Q := N.numStates)
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha) n) := by
    dsimp only [s2, s1]; rw [move_tapes, MState.setTape_tapes_self]
    exact baseCfgTape_writeBaseZero (Q := N.numStates) N.hAlpha hA3 (st.tapes sM)
  cases savitchPushCall_eval N hok2 huS hn hStkB hPhB
      (by rw [hs2T sU (sNe (by decide))]; exact hU) (by rw [hs2T sV (sNe (by decide))]; exact hV) hM2 with
  | intro st1 hst1 =>
    exact Exists.intro st1 (And.intro
      (EvalMProg.condTrue hok.hsp (by rw [hMode]; rfl)
        (EvalMProg.condStartPos hok.hsp (by rw [hok.hhD]; omega) (EvalMProg.seq hwb (EvalMProg.seq hmv hst1.1))))
      (And.intro hst1.2.1 (And.intro (stackPrefixEq_trans hpre02 hst1.2.2.1) hst1.2.2.2)))

private theorem savitchBody_retTrue_phase1 (N : NondetTM) {STot n d h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    {u v m : Fin n -> CfgSym N.numStates N.alphaSize}
    (hok : SavStateOk N STot n sTape d (h + 1) st) (huS : IsUnaryLen sTape n)
    (hn : n < STot) (hStkB : (h + 1) * n < STot) (hPhB : h + 1 < STot)
    (hMode : st.read sMode = Fin.mk 4 (by have := savitchAlpha_ge_ten N; omega))
    (hPh1 : (st.tapes sStkPh h).val = 1)
    (hSlotU : StackSlot (st.tapes sStkU) (h * n) n u)
    (hSlotV : StackSlot (st.tapes sStkV) (h * n) n v)
    (hSlotM : StackSlot (st.tapes sStkM) (h * n) n m) :
    exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
      EvalMProg STot (savitchBody N) st st1 /\
      SavStateOk N STot n sTape d (h + 1) st1 /\
      StackPrefixEq n h st st1 /\
      StackSlot (st1.tapes sStkU) (h * n) n u /\
      StackSlot (st1.tapes sStkV) (h * n) n v /\
      StackSlot (st1.tapes sStkM) (h * n) n m /\
      (st1.tapes sStkPh h).val = 2 /\
      BaseCfgTape (st1.tapes sU) m /\
      BaseCfgTape (st1.tapes sV) v /\
      st1.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega) := by
  have h10 := savitchAlpha_ge_ten N
  have hhn : h * n + n = (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  have hmL := EvalMProg.move (t := sStkPh) (mv := .left) hok.hsp
    (by rw [hok.hhStkPh]; dsimp only [applyMove]; omega)
  let s1 := st.move sStkPh .left
  have hsp1 : s1.InSpace STot := (evalMProg_inSpace hmL).2
  have hhPh1 : s1.heads sStkPh = h := by dsimp only [s1]; rw [move_heads_self, hok.hhStkPh]; rfl
  have hrPh1 : s1.read sStkPh = st.tapes sStkPh h := by dsimp only [MState.read]; rw [hhPh1]; rfl
  have hwr2 := EvalMProg.write (t := sStkPh) (v := Fin.mk 2 (by omega)) hsp1
  let s2 := s1.write sStkPh (Fin.mk 2 (by omega))
  have hmR := EvalMProg.move (t := sStkPh) (mv := .right) (evalMProg_inSpace hwr2).2
    (by rw [write_heads, hhPh1]; exact hPhB)
  let s3 := s2.move sStkPh .right
  have hs3H : forall t, Not (t = sStkPh) -> s3.heads t = st.heads t := fun t ht => by
    dsimp only [s3, s2, s1]; rw [move_heads_ne _ _ ht, write_heads, move_heads_ne _ _ ht]
  have hs3T : forall t, Not (t = sStkPh) -> s3.tapes t = st.tapes t := fun t ht => by
    dsimp only [s3, s2, s1]; rw [move_tapes, write_tapes_ne _ _ ht, move_tapes]
  have hsp3 : s3.InSpace STot := (evalMProg_inSpace hmR).2
  have hpkM := peekChunk_eval (base := h * n) (tLim := sS) (stk := sStkM) (dst := sU)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) hsp3
    ((hs3H sS (sNe (by decide))).trans hok.hhS) ((hs3H sU (sNe (by decide))).trans hok.hhU)
    (by rw [hs3H sStkM (sNe (by decide)), hok.hhStkM, hhn]) hn (by rw [hhn]; exact hStkB)
    (by rw [hs3T sS (sNe (by decide)), hok.hsTape]; exact huS)
  let s4 := s3.setTape sU (fun i => if i < n then s3.tapes sStkM (h * n + i) else s3.tapes sU i)
  have hpkV := peekChunk_eval (base := h * n) (tLim := sS) (stk := sStkV) (dst := sV)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (evalMProg_inSpace hpkM).2
    (by rw [setTape_heads, hs3H sS (sNe (by decide)), hok.hhS])
    (by rw [setTape_heads, hs3H sV (sNe (by decide)), hok.hhV])
    (by rw [setTape_heads, hs3H sStkV (sNe (by decide)), hok.hhStkV, hhn])
    hn (by rw [hhn]; exact hStkB)
    (by rw [MState.setTape_tapes_ne _ _ (sNe (by decide)), hs3T sS (sNe (by decide)), hok.hsTape]; exact huS)
  let s5 := s4.setTape sV (fun i => if i < n then s4.tapes sStkV (h * n + i) else s4.tapes sV i)
  have hwrM := EvalMProg.write (t := sMode) (v := Fin.mk 2 (by omega)) (evalMProg_inSpace hpkV).2
  let s6 := s5.write sMode (Fin.mk 2 (by omega))
  have hs6H : forall t, Not (t = sStkPh) -> s6.heads t = st.heads t := fun t ht => hs3H t ht
  have hs6T : forall t, Not (t = sStkPh) -> Not (t = sU) -> Not (t = sV) -> Not (t = sMode) ->
      s6.tapes t = st.tapes t := fun t h1 h2 h3 h4 => by
    dsimp only [s6, s5, s4]; rw [write_tapes_ne _ _ h4, MState.setTape_tapes_ne _ _ h3,
      MState.setTape_tapes_ne _ _ h2, hs3T t h1]
  have hs6Ph : s6.tapes sStkPh = writeTape (st.tapes sStkPh) h (Fin.mk 2 (by omega)) := by
    dsimp only [s6, s5, s4, s3, s2]
    rw [write_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide)),
      MState.setTape_tapes_ne _ _ (sNe (by decide)), move_tapes, write_tapes_self, hhPh1]; rfl
  have hs6U : s6.tapes sU = fun i => if i < n then st.tapes sStkM (h * n + i) else st.tapes sU i := by
    dsimp only [s6, s5, s4]; rw [write_tapes_ne _ _ (sNe (by decide)),
      MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self,
      hs3T sStkM (sNe (by decide)), hs3T sU (sNe (by decide))]
  have hs6V : s6.tapes sV = fun i => if i < n then st.tapes sStkV (h * n + i) else st.tapes sV i := by
    dsimp only [s6, s5, s4]; rw [write_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self,
      MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide)),
      hs3T sStkV (sNe (by decide)), hs3T sV (sNe (by decide))]
  have hok6 : SavStateOk N STot n sTape d (h + 1) s6 :=
    { hsp := (evalMProg_inSpace hwrM).2
      hsTape := (hs6T sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hsTape
      hhS := (hs6H sS (sNe (by decide))).trans hok.hhS
      hhBase := (hs6H sBase (sNe (by decide))).trans hok.hhBase
      hhTmp := (hs6H sTmp (sNe (by decide))).trans hok.hhTmp
      hhU := (hs6H sU (sNe (by decide))).trans hok.hhU
      hhV := (hs6H sV (sNe (by decide))).trans hok.hhV
      hhM := (hs6H sM (sNe (by decide))).trans hok.hhM
      hhMode := (hs6H sMode (sNe (by decide))).trans hok.hhMode
      hzU := by rw [hs6U]; dsimp only []; rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzU
      hzV := by rw [hs6V]; dsimp only []; rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzV
      hzM := by rw [hs6T sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hok.hzM
      hhD := (hs6H sDepth (sNe (by decide))).trans hok.hhD
      hhStkU := (hs6H sStkU (sNe (by decide))).trans hok.hhStkU
      hhStkV := (hs6H sStkV (sNe (by decide))).trans hok.hhStkV
      hhStkM := (hs6H sStkM (sNe (by decide))).trans hok.hhStkM
      hhStkPh := by dsimp only [s6, s5, s4, s3, s2]; rw [write_heads, setTape_heads, setTape_heads,
                      move_heads_self, write_heads, hhPh1]; rfl }
  refine Exists.intro s6 (And.intro
    (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
      (EvalMProg.condTrue hok.hsp (by rw [hMode]; rfl)
        (EvalMProg.condStartPos hok.hsp (by rw [hok.hhStkPh]; omega)
          (EvalMProg.seq hmL (EvalMProg.condTrue hsp1 (by rw [hrPh1, hPh1]; rfl)
            (EvalMProg.seq hwr2 (EvalMProg.seq hmR (EvalMProg.seq hpkM (EvalMProg.seq hpkV hwrM)))))))))
    (And.intro hok6 (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (read_write_self s5 sMode _))))))))))
  . exact And.intro (fun _ _ => by
      rw [hs6T sStkU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
          hs6T sStkV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
          hs6T sStkM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]
      exact And.intro rfl (And.intro rfl rfl))
      (fun i hi => by rw [hs6Ph]; exact writeTape_ne _ _ (by omega))
  . rw [hs6T sStkU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hSlotU
  . rw [hs6T sStkV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hSlotV
  . rw [hs6T sStkM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]; exact hSlotM
  . rw [hs6Ph, writeTape_self]
  . rw [hs6U]; exact baseCfgTape_of_slot hSlotM hok.hzU
  . rw [hs6V]; exact baseCfgTape_of_slot hSlotV hok.hzV

private theorem savitchBody_retTrue_phase2 (N : NondetTM) {STot n d h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    (hok : SavStateOk N STot n sTape d (h + 1) st) (huS : IsUnaryLen sTape n)
    (hn : n < STot) (hdB : d + 1 < STot)
    (hMode : st.read sMode = Fin.mk 4 (by have := savitchAlpha_ge_ten N; omega))
    (hPh2 : (st.tapes sStkPh h).val = 2) :
    exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
      EvalMProg STot (savitchBody N) st st1 /\
      SavStateOk N STot n sTape (d + 1) h st1 /\
      StackPrefixEq n h st st1 /\
      st1.read sMode = Fin.mk 4 (by have := savitchAlpha_ge_ten N; omega) := by
  have hhn : h * n + n = (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  have hmL := EvalMProg.move (t := sStkPh) (mv := .left) hok.hsp
    (by have := hok.hsp.1 sStkPh; rw [hok.hhStkPh] at this; rw [hok.hhStkPh]; dsimp only [applyMove]; omega)
  let s1 := st.move sStkPh .left
  have hsp1 : s1.InSpace STot := (evalMProg_inSpace hmL).2
  have hhPh1 : s1.heads sStkPh = h := by dsimp only [s1]; rw [move_heads_self, hok.hhStkPh]; rfl
  have hrPh1 : s1.read sStkPh = st.tapes sStkPh h := by dsimp only [MState.read]; rw [hhPh1]; rfl
  have hshU := shiftLeftBounded_eval (tLim := sS) (tDst := sStkU) (sNe (by decide)) hsp1
    (by dsimp only [s1]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS) hn
    (by dsimp only [s1]; rw [move_heads_ne _ _ (sNe (by decide)), hok.hhStkU, <- hhn]; omega)
    (by dsimp only [s1]; rw [move_tapes, hok.hsTape]; exact huS)
  let s2 := s1.setHead sStkU (s1.heads sStkU - n)
  have hshV := shiftLeftBounded_eval (tLim := sS) (tDst := sStkV) (sNe (by decide)) (evalMProg_inSpace hshU).2
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS) hn
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)),
          move_heads_ne _ _ (sNe (by decide)), hok.hhStkV, <- hhn]; omega)
    (by rw [setHead_tapes, move_tapes, hok.hsTape]; exact huS)
  let s3 := s2.setHead sStkV (s2.heads sStkV - n)
  have hshM := shiftLeftBounded_eval (tLim := sS) (tDst := sStkM) (sNe (by decide)) (evalMProg_inSpace hshV).2
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_ne _ _ (sNe (by decide)),
          move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS) hn
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_ne _ _ (sNe (by decide)),
          move_heads_ne _ _ (sNe (by decide)), hok.hhStkM, <- hhn]; omega)
    (by rw [setHead_tapes, setHead_tapes, move_tapes, hok.hsTape]; exact huS)
  let s4 := s3.setHead sStkM (s3.heads sStkM - n)
  have hhD4 : s4.heads sDepth = d := by
    dsimp only [s4, s3, s2, s1]; rw [MState.setHead_heads_ne _ _ (sNe (by decide)),
      MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_ne _ _ (sNe (by decide)),
      move_heads_ne _ _ (sNe (by decide))]; exact hok.hhD
  have hmD := EvalMProg.move (t := sDepth) (mv := .right) (evalMProg_inSpace hshM).2 (by rw [hhD4]; exact hdB)
  let s5 := s4.move sDepth .right
  have hs5H : forall t, Not (t = sDepth) -> Not (t = sStkM) -> Not (t = sStkV) ->
      Not (t = sStkU) -> Not (t = sStkPh) -> s5.heads t = st.heads t := fun t h1 h2 h3 h4 h5 => by
    dsimp only [s5, s4, s3, s2, s1]
    rw [move_heads_ne _ _ h1, MState.setHead_heads_ne _ _ h2, MState.setHead_heads_ne _ _ h3,
      MState.setHead_heads_ne _ _ h4, move_heads_ne _ _ h5]
  have hok5 : SavStateOk N STot n sTape (d + 1) h s5 :=
    { hsp := (evalMProg_inSpace hmD).2, hsTape := hok.hsTape
      hhS := (hs5H sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhS
      hhBase := (hs5H sBase (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhBase
      hhTmp := (hs5H sTmp (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhTmp
      hhU := (hs5H sU (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhU
      hhV := (hs5H sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhV
      hhM := (hs5H sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhM
      hhMode := (hs5H sMode (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        (sNe (by decide)) (sNe (by decide))).trans hok.hhMode
      hzU := hok.hzU, hzV := hok.hzV, hzM := hok.hzM
      hhD := by dsimp only [s5]; rw [move_heads_self, hhD4]; rfl
      hhStkU := by dsimp only [s5, s4, s3, s2, s1]; rw [move_heads_ne _ _ (sNe (by decide)),
                     MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_ne _ _ (sNe (by decide)),
                     MState.setHead_heads_self, move_heads_ne _ _ (sNe (by decide)), hok.hhStkU, <- hhn]; omega
      hhStkV := by dsimp only [s5, s4, s3, s2, s1]; rw [move_heads_ne _ _ (sNe (by decide)),
                     MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_self,
                     MState.setHead_heads_ne _ _ (sNe (by decide)),
                     move_heads_ne _ _ (sNe (by decide)), hok.hhStkV, <- hhn]; omega
      hhStkM := by dsimp only [s5, s4, s3, s2, s1]; rw [move_heads_ne _ _ (sNe (by decide)),
                     MState.setHead_heads_self, MState.setHead_heads_ne _ _ (sNe (by decide)),
                     MState.setHead_heads_ne _ _ (sNe (by decide)),
                     move_heads_ne _ _ (sNe (by decide)), hok.hhStkM, <- hhn]; omega
      hhStkPh := by dsimp only [s5, s4, s3, s2]; rw [move_heads_ne _ _ (sNe (by decide)),
                      MState.setHead_heads_ne _ _ (sNe (by decide)), MState.setHead_heads_ne _ _ (sNe (by decide)),
                      MState.setHead_heads_ne _ _ (sNe (by decide)), hhPh1] }
  refine Exists.intro s5 (And.intro
    (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
      (EvalMProg.condTrue hok.hsp (by rw [hMode]; rfl)
        (EvalMProg.condStartPos hok.hsp (by rw [hok.hhStkPh]; omega)
          (EvalMProg.seq hmL (EvalMProg.condFalse hsp1 (by rw [hrPh1, hPh2]; decide)
            (EvalMProg.seq hshU (EvalMProg.seq hshV (EvalMProg.seq hshM hmD))))))))
    (And.intro hok5 (And.intro (stackPrefixEq_refl n h st) ?_)))
  dsimp only [MState.read]; rw [hok5.hhMode, <- hok.hhMode]; exact hMode

private theorem savitchBody_retFalse_pop (N : NondetTM) {STot n d h : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    {st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)}
    {u v m : Fin n -> CfgSym N.numStates N.alphaSize}
    (hok : SavStateOk N STot n sTape d (h + 1) st) (huS : IsUnaryLen sTape n)
    (hn : n < STot) (hStkB : (h + 1) * n < STot) (hPhB : h + 1 < STot) (hdB : d + 1 < STot)
    (hMode : st.read sMode = Fin.mk 3 (by have := savitchAlpha_ge_ten N; omega))
    (hSlotU : StackSlot (st.tapes sStkU) (h * n) n u)
    (hSlotV : StackSlot (st.tapes sStkV) (h * n) n v)
    (hSlotM : StackSlot (st.tapes sStkM) (h * n) n m) :
    ((cfgRank n m).val + 1 = (cfgAlpha N.numStates N.alphaSize) ^ n ->
      exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
        EvalMProg STot (savitchBody N) st st1 /\
        SavStateOk N STot n sTape (d + 1) h st1 /\
        StackPrefixEq n h st st1 /\
        st1.read sMode = Fin.mk 3 (by have := savitchAlpha_ge_ten N; omega)) /\
    (Not ((cfgRank n m).val + 1 = (cfgAlpha N.numStates N.alphaSize) ^ n) ->
      exists m' : Fin n -> CfgSym N.numStates N.alphaSize,
        exists st1 : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
          (cfgRank n m').val = (cfgRank n m).val + 1 /\
          EvalMProg STot (savitchBody N) st st1 /\
          SavStateOk N STot n sTape d (h + 1) st1 /\
          StackPrefixEq n h st st1 /\
          StackSlot (st1.tapes sStkU) (h * n) n u /\
          StackSlot (st1.tapes sStkV) (h * n) n v /\
          StackSlot (st1.tapes sStkM) (h * n) n m' /\
          (st1.tapes sStkPh h).val = 1 /\
          BaseCfgTape (st1.tapes sU) u /\
          BaseCfgTape (st1.tapes sV) m' /\
          st1.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega)) := by
  have h10 := savitchAlpha_ge_ten N
  have hA3 : 3 <= cfgAlpha N.numStates N.alphaSize + 1 := by omega
  have hA0 : 0 < N.alphaSize := Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha
  have hC1 : 1 <= cfgAlpha N.numStates N.alphaSize := by
    dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; have := N.hAlpha; omega
  have hhn : h * n + n = (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  have hmL := EvalMProg.move (t := sStkPh) (mv := .left) hok.hsp
    (by have := hok.hsp.1 sStkPh; rw [hok.hhStkPh] at this; rw [hok.hhStkPh]; dsimp only [applyMove]; omega)
  let s1 := st.move sStkPh .left
  have hhPh1 : s1.heads sStkPh = h := by dsimp only [s1]; rw [move_heads_self, hok.hhStkPh]; rfl
  have hpU := popChunk_eval (base := h * n) (tLim := sS) (stk := sStkU) (dst := sU)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (evalMProg_inSpace hmL).2
    (by rw [move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS)
    (by rw [move_heads_ne _ _ (sNe (by decide))]; exact hok.hhU)
    (by rw [move_heads_ne _ _ (sNe (by decide)), hok.hhStkU, hhn])
    hn (by rw [hhn]; exact hStkB) (by rw [move_tapes, hok.hsTape]; exact huS)
  let s2 := (s1.setTape sU (fun i => if i < n then s1.tapes sStkU (h * n + i) else s1.tapes sU i)).setHead sStkU (h * n)
  have hpV := popChunk_eval (base := h * n) (tLim := sS) (stk := sStkV) (dst := sV)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (evalMProg_inSpace hpU).2
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS)
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide))]; exact hok.hhV)
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide)), hok.hhStkV, hhn])
    hn (by rw [hhn]; exact hStkB)
    (by rw [setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)), move_tapes, hok.hsTape]; exact huS)
  let s3 := (s2.setTape sV (fun i => if i < n then s2.tapes sStkV (h * n + i) else s2.tapes sV i)).setHead sStkV (h * n)
  have hpM := popChunk_eval (base := h * n) (tLim := sS) (stk := sStkM) (dst := sM)
    (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (evalMProg_inSpace hpV).2
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide))]; exact hok.hhS)
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide))]; exact hok.hhM)
    (by rw [MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
          move_heads_ne _ _ (sNe (by decide)), hok.hhStkM, hhn])
    hn (by rw [hhn]; exact hStkB)
    (by rw [setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)),
          setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)), move_tapes, hok.hsTape]; exact huS)
  let s4 := (s3.setTape sM (fun i => if i < n then s3.tapes sStkM (h * n + i) else s3.tapes sM i)).setHead sStkM (h * n)
  have hs4H : forall t, Not (t = sStkM) -> Not (t = sStkV) -> Not (t = sStkU) -> Not (t = sStkPh) ->
      s4.heads t = st.heads t := fun t h1 h2 h3 h4 => by
    dsimp only [s4, s3, s2, s1]
    rw [MState.setHead_heads_ne _ _ h1, setTape_heads, MState.setHead_heads_ne _ _ h2, setTape_heads,
      MState.setHead_heads_ne _ _ h3, setTape_heads, move_heads_ne _ _ h4]
  have hs4T : forall t, Not (t = sM) -> Not (t = sV) -> Not (t = sU) -> s4.tapes t = st.tapes t :=
    fun t h1 h2 h3 => by
      dsimp only [s4, s3, s2, s1]
      rw [setHead_tapes, MState.setTape_tapes_ne _ _ h1, setHead_tapes, MState.setTape_tapes_ne _ _ h2,
        setHead_tapes, MState.setTape_tapes_ne _ _ h3, move_tapes]
  have hs4tU : s4.tapes sU = fun i => if i < n then st.tapes sStkU (h * n + i) else st.tapes sU i := by
    dsimp only [s4, s3, s2, s1]; rw [setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)),
      setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)), setHead_tapes, MState.setTape_tapes_self]; rfl
  have hs4tV : s4.tapes sV = fun i => if i < n then st.tapes sStkV (h * n + i) else st.tapes sV i := by
    dsimp only [s4, s3, s2, s1]; rw [setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)),
      setHead_tapes, MState.setTape_tapes_self, setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)),
      setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide))]; rfl
  have hs4tM : s4.tapes sM = fun i => if i < n then st.tapes sStkM (h * n + i) else st.tapes sM i := by
    dsimp only [s4, s3, s2, s1]; rw [setHead_tapes, MState.setTape_tapes_self, setHead_tapes,
      MState.setTape_tapes_ne _ _ (sNe (by decide)), setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)),
      setHead_tapes, MState.setTape_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
      MState.setTape_tapes_ne _ _ (sNe (by decide))]; rfl
  have hbU4 : BaseCfgTape (s4.tapes sU) u := by rw [hs4tU]; exact baseCfgTape_of_slot hSlotU hok.hzU
  have hbV4 : BaseCfgTape (s4.tapes sV) v := by rw [hs4tV]; exact baseCfgTape_of_slot hSlotV hok.hzV
  have hbM4 : BaseCfgTape (s4.tapes sM) m := by rw [hs4tM]; exact baseCfgTape_of_slot hSlotM hok.hzM
  cases incBase_eval (B := cfgAlpha N.numStates N.alphaSize) hA3 hC1 (Nat.le_refl _) (t := sM) (tOv := sTmp)
      (sNe (by decide)) (evalMProg_inSpace hpM).2
      ((hs4H sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhM)
      hn hbM4.1 with
  | intro fM' hfM' =>
    have hbvEq : baseVal (cfgAlpha N.numStates N.alphaSize) (s4.tapes sM) n = (cfgRank n m).val :=
      baseVal_of_baseCfgTape hbM4
    let s5 := (s4.setTape sM fM').write sTmp
      (boolSym hA3 (decide (baseVal (cfgAlpha N.numStates N.alphaSize) (s4.tapes sM) n + 1 =
        (cfgAlpha N.numStates N.alphaSize) ^ n)))
    have hsp5 : s5.InSpace STot := (evalMProg_inSpace hfM'.1).2
    have hs5T : forall t, Not (t = sTmp) -> Not (t = sM) -> s5.tapes t = s4.tapes t := fun t ht hm => by
      dsimp only [s5]; rw [write_tapes_ne _ _ ht, MState.setTape_tapes_ne _ _ hm]
    have hok5 : SavStateOk N STot n sTape d h s5 :=
      { hsp := hsp5
        hsTape := (hs5T sS (sNe (by decide)) (sNe (by decide))).trans
          ((hs4T sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hsTape)
        hhS := (hs4H sS (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhS
        hhBase := (hs4H sBase (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhBase
        hhTmp := (hs4H sTmp (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhTmp
        hhU := (hs4H sU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhU
        hhV := (hs4H sV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhV
        hhM := (hs4H sM (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhM
        hhMode := (hs4H sMode (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhMode
        hzU := by rw [hs5T sU (sNe (by decide)) (sNe (by decide)), hs4tU]; dsimp only []
                  rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzU
        hzV := by rw [hs5T sV (sNe (by decide)) (sNe (by decide)), hs4tV]; dsimp only []
                  rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzV
        hzM := by dsimp only [s5]; rw [write_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self,
                    hfM'.2.2.1 n (Nat.le_refl n), hs4tM]; dsimp only []
                  rw [ite_eq_right (Nat.lt_irrefl n)]; exact hok.hzM
        hhD := (hs4H sDepth (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))).trans hok.hhD
        hhStkU := by dsimp only [s5, s4, s3, s2]; rw [write_heads, setTape_heads,
                       MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
                       MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads, MState.setHead_heads_self]
        hhStkV := by dsimp only [s5, s4, s3]; rw [write_heads, setTape_heads,
                       MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads, MState.setHead_heads_self]
        hhStkM := by dsimp only [s5, s4]; rw [write_heads, setTape_heads, MState.setHead_heads_self]
        hhStkPh := by dsimp only [s5, s4, s3, s2]; rw [write_heads, setTape_heads,
                        MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
                        MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads,
                        MState.setHead_heads_ne _ _ (sNe (by decide)), setTape_heads, hhPh1] }
    have hpre05 : StackPrefixEq n h st s5 :=
      And.intro (fun _ _ => by
        rw [hs5T sStkU (sNe (by decide)) (sNe (by decide)), hs5T sStkV (sNe (by decide)) (sNe (by decide)),
            hs5T sStkM (sNe (by decide)) (sNe (by decide)),
            hs4T sStkU (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
            hs4T sStkV (sNe (by decide)) (sNe (by decide)) (sNe (by decide)),
            hs4T sStkM (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]
        exact And.intro rfl (And.intro rfl rfl))
        (fun _ _ => by
          rw [hs5T sStkPh (sNe (by decide)) (sNe (by decide)),
              hs4T sStkPh (sNe (by decide)) (sNe (by decide)) (sNe (by decide))])
    have hrOv : s5.read sTmp = boolSym hA3 (decide ((cfgRank n m).val + 1 =
        (cfgAlpha N.numStates N.alphaSize) ^ n)) := by rw [read_write_self, hbvEq]
    constructor
    . intro hov
      have hmD := EvalMProg.move (t := sDepth) (mv := .right) hsp5 (by rw [hok5.hhD]; exact hdB)
      let s6 := s5.move sDepth .right
      have hok6 : SavStateOk N STot n sTape (d + 1) h s6 :=
        { hsp := (evalMProg_inSpace hmD).2, hsTape := hok5.hsTape
          hhS := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhS
          hhBase := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhBase
          hhTmp := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhTmp
          hhU := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhU
          hhV := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhV
          hhM := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhM
          hhMode := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhMode
          hzU := hok5.hzU, hzV := hok5.hzV, hzM := hok5.hzM
          hhD := by dsimp only [s6]; rw [move_heads_self, hok5.hhD]; rfl
          hhStkU := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhStkU
          hhStkV := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhStkV
          hhStkM := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhStkM
          hhStkPh := by dsimp only [s6]; rw [move_heads_ne _ _ (sNe (by decide))]; exact hok5.hhStkPh }
      refine Exists.intro s6 (And.intro
        (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
          (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
            (EvalMProg.condStartPos hok.hsp (by rw [hok.hhStkPh]; omega)
              (EvalMProg.seq hmL (EvalMProg.seq hpU (EvalMProg.seq hpV (EvalMProg.seq hpM
                (EvalMProg.seq hfM'.1 (EvalMProg.condTrue hsp5 (by rw [hrOv, decide_eq_true hov]; rfl) hmD)))))))))
        (And.intro hok6 (And.intro hpre05 ?_)))
      dsimp only [MState.read]; rw [hok6.hhMode]; dsimp only [s6]
      rw [move_tapes, hs5T sMode (sNe (by decide)) (sNe (by decide)),
        hs4T sMode (sNe (by decide)) (sNe (by decide)) (sNe (by decide)), <- hok.hhMode]; exact hMode
    . intro hnov
      let m' := decTapeCfg N.numStates N.alphaSize hA0 n fM'
      have hbM' : BaseCfgTape fM' m' := baseCfgTape_decTapeCfg hA0 hfM'.2.1
      have hrk' : (cfgRank n m').val = (cfgRank n m).val + 1 := by
        rw [<- baseVal_of_baseCfgTape hbM']
        have h4 := hfM'.2.2.2; rw [hbvEq, ite_eq_right hnov] at h4; exact h4
      cases savitchPushCall_eval N hok5 huS hn hStkB hPhB
          (by rw [hs5T sU (sNe (by decide)) (sNe (by decide))]; exact hbU4)
          (by rw [hs5T sV (sNe (by decide)) (sNe (by decide))]; exact hbV4)
          (by dsimp only [s5]; rw [write_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self]; exact hbM') with
      | intro st1 hst1 =>
        exact Exists.intro m' (Exists.intro st1 (And.intro hrk' (And.intro
          (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
            (EvalMProg.condFalse hok.hsp (by rw [hMode]; exact decide_fin_val_ne (by decide))
              (EvalMProg.condStartPos hok.hsp (by rw [hok.hhStkPh]; omega)
                (EvalMProg.seq hmL (EvalMProg.seq hpU (EvalMProg.seq hpV (EvalMProg.seq hpM
                  (EvalMProg.seq hfM'.1 (EvalMProg.condFalse hsp5
                    (by rw [hrOv, decide_eq_false hnov]; exact decide_boolSym_false_eq_true hA3) hst1.1)))))))))
          (And.intro hst1.2.1 (And.intro (stackPrefixEq_trans hpre05 hst1.2.2.1) hst1.2.2.2)))))

private theorem savitch_cps (N : NondetTM) {STot n : Nat}
    {sTape : Nat -> Fin (cfgAlpha N.numStates N.alphaSize + 1)}
    (huS : IsUnaryLen sTape n) (hn : n < STot) :
    forall (d h : Nat) (st : MState 13 (cfgAlpha N.numStates N.alphaSize + 1))
      (u v : Fin n -> CfgSym N.numStates N.alphaSize),
      SavStateOk N STot n sTape d h st ->
      (h + d) * n < STot -> h + d < STot ->
      st.read sMode = Fin.mk 2 (by have := savitchAlpha_ge_ten N; omega) ->
      BaseCfgTape (st.tapes sU) u -> BaseCfgTape (st.tapes sV) v ->
      exists stRet : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
        SavStateOk N STot n sTape d h stRet /\
        StackPrefixEq n h st stRet /\
        ((SavitchReach (SavitchStep N n) d u v ->
            stRet.read sMode = Fin.mk 4 (by have := savitchAlpha_ge_ten N; omega)) /\
         (Not (SavitchReach (SavitchStep N n) d u v) ->
            stRet.read sMode = Fin.mk 3 (by have := savitchAlpha_ge_ten N; omega))) /\
        (forall stFinal, EvalMProg STot (savitchMainLoop N) stRet stFinal ->
          EvalMProg STot (savitchMainLoop N) st stFinal) := by
  have h10 := savitchAlpha_ge_ten N
  have hA0 : 0 < N.alphaSize := Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha
  intro d; induction d with
  | zero =>
    intro h st u v hok _ _ hMode hU hV
    cases savitchBody_call_zero N hok huS hn hMode hU hV with | intro st1 hst1 =>
    refine Exists.intro st1 (And.intro hst1.2.1 (And.intro hst1.2.2.1 (And.intro hst1.2.2.2 ?_)))
    intro stFinal hTail
    exact EvalMProg.whileSymStep hok.hsp (by rw [hMode]; exact decide_eq_true (by dsimp only []; omega)) hst1.1 hTail
  | succ d ih =>
    intro h st u v hok hStkTot hPhTot hMode hU hV
    have hStk1 : (h + 1) * n < STot := by
      have hle : (h + 1) * n <= (h + (d + 1)) * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hPh1 : h + 1 < STot := by omega
    have hD1 : d + 1 < STot := by omega
    have hMidLoop : forall (rem : Nat) (m : Fin n -> CfgSym N.numStates N.alphaSize)
        (stCur : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)),
        (cfgRank n m).val + rem = (cfgAlpha N.numStates N.alphaSize) ^ n ->
        SavStateOk N STot n sTape d (h + 1) stCur ->
        StackSlot (stCur.tapes sStkU) (h * n) n u ->
        StackSlot (stCur.tapes sStkV) (h * n) n v ->
        StackSlot (stCur.tapes sStkM) (h * n) n m ->
        (stCur.tapes sStkPh h).val = 1 ->
        BaseCfgTape (stCur.tapes sU) u -> BaseCfgTape (stCur.tapes sV) m ->
        stCur.read sMode = Fin.mk 2 (by omega) ->
        (forall m0, (cfgRank n m0).val < (cfgRank n m).val ->
          Not (SavitchReach (SavitchStep N n) d u m0 /\ SavitchReach (SavitchStep N n) d m0 v)) ->
        exists stRet : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
          SavStateOk N STot n sTape (d + 1) h stRet /\
          StackPrefixEq n h stCur stRet /\
          ((SavitchReach (SavitchStep N n) (d + 1) u v -> stRet.read sMode = Fin.mk 4 (by omega)) /\
           (Not (SavitchReach (SavitchStep N n) (d + 1) u v) -> stRet.read sMode = Fin.mk 3 (by omega))) /\
          (forall stFinal, EvalMProg STot (savitchMainLoop N) stRet stFinal ->
            EvalMProg STot (savitchMainLoop N) stCur stFinal) := by
      intro rem; induction rem with
      | zero => intro m _ hrem; have := (cfgRank n m).isLt; omega
      | succ rem ihRem =>
        intro m stCur hrem hokC hSlU hSlV hSlM hPhC hUC hVC hMC hNoPrev
        have hAdv : forall (stF : MState 13 (cfgAlpha N.numStates N.alphaSize + 1)),
            SavStateOk N STot n sTape d (h + 1) stF ->
            StackPrefixEq n h stCur stF ->
            StackSlot (stF.tapes sStkU) (h * n) n u ->
            StackSlot (stF.tapes sStkV) (h * n) n v ->
            StackSlot (stF.tapes sStkM) (h * n) n m ->
            stF.read sMode = Fin.mk 3 (by omega) ->
            Not (SavitchReach (SavitchStep N n) d u m /\ SavitchReach (SavitchStep N n) d m v) ->
            (forall stFinal, EvalMProg STot (savitchMainLoop N) stF stFinal ->
              EvalMProg STot (savitchMainLoop N) stCur stFinal) ->
            exists stRet : MState 13 (cfgAlpha N.numStates N.alphaSize + 1),
              SavStateOk N STot n sTape (d + 1) h stRet /\
              StackPrefixEq n h stCur stRet /\
              ((SavitchReach (SavitchStep N n) (d + 1) u v -> stRet.read sMode = Fin.mk 4 (by omega)) /\
               (Not (SavitchReach (SavitchStep N n) (d + 1) u v) -> stRet.read sMode = Fin.mk 3 (by omega))) /\
              (forall stFinal, EvalMProg STot (savitchMainLoop N) stRet stFinal ->
                EvalMProg STot (savitchMainLoop N) stCur stFinal) := by
          intro stF hokF hPreF hSlUF hSlVF hSlMF hMF hNotM hContF
          have hPop := savitchBody_retFalse_pop N hokF huS hn hStk1 hPh1 hD1 hMF hSlUF hSlVF hSlMF
          by_cases hov : (cfgRank n m).val + 1 = (cfgAlpha N.numStates N.alphaSize) ^ n
          . cases hPop.1 hov with | intro stEnd hEnd =>
            have hNoAll : Not (SavitchReach (SavitchStep N n) (d + 1) u v) := by
              intro hex; cases hex with | intro m0 hm0 =>
              have hlt0 := (cfgRank n m0).isLt
              by_cases hlt : (cfgRank n m0).val < (cfgRank n m).val
              . exact hNoPrev m0 hlt hm0
              . have heq : m0 = m := cfgRank_inj hA0 n (Fin.ext (by omega))
                rw [heq] at hm0; exact hNotM hm0
            refine Exists.intro stEnd (And.intro hEnd.2.1 (And.intro (stackPrefixEq_trans hPreF hEnd.2.2.1)
              (And.intro (And.intro (fun hy => False.elim (hNoAll hy)) (fun _ => hEnd.2.2.2)) ?_)))
            intro stFinal hTail
            exact hContF stFinal (EvalMProg.whileSymStep hokF.hsp
              (by rw [hMF]; exact decide_eq_true (by dsimp only []; omega)) hEnd.1 hTail)
          . cases hPop.2 hov with | intro m' hm' => cases hm' with | intro stNext hNext =>
            have hNoPrev' : forall m0, (cfgRank n m0).val < (cfgRank n m').val ->
                Not (SavitchReach (SavitchStep N n) d u m0 /\ SavitchReach (SavitchStep N n) d m0 v) := by
              intro m0 hlt0; rw [hNext.1] at hlt0
              by_cases hlt : (cfgRank n m0).val < (cfgRank n m).val
              . exact hNoPrev m0 hlt
              . have heq : m0 = m := cfgRank_inj hA0 n (Fin.ext (by omega))
                rw [heq]; exact hNotM
            cases ihRem m' stNext (by rw [hNext.1]; omega) hNext.2.2.1
                hNext.2.2.2.2.1 hNext.2.2.2.2.2.1 hNext.2.2.2.2.2.2.1
                hNext.2.2.2.2.2.2.2.1 hNext.2.2.2.2.2.2.2.2.1 hNext.2.2.2.2.2.2.2.2.2.1
                hNext.2.2.2.2.2.2.2.2.2.2 hNoPrev' with | intro stRet hRet =>
            refine Exists.intro stRet (And.intro hRet.1
              (And.intro (stackPrefixEq_trans (stackPrefixEq_trans hPreF hNext.2.2.2.1) hRet.2.1)
                (And.intro hRet.2.2.1 ?_)))
            intro stFinal hTail
            exact hContF stFinal (EvalMProg.whileSymStep hokF.hsp
              (by rw [hMF]; exact decide_eq_true (by dsimp only []; omega)) hNext.2.1 (hRet.2.2.2 stFinal hTail))
        have hSubStk : ((h + 1) + d) * n < STot := by
          have : (h + 1) + d = h + (d + 1) := by omega
          rw [this]; exact hStkTot
        cases ih (h + 1) stCur u m hokC hSubStk (by omega) hMC hUC hVC with | intro st1 hst1 =>
        have hSlU1 : StackSlot (st1.tapes sStkU) (h * n) n u := fun i => by
          have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
          rw [(hst1.2.1.1 _ hi).1]; exact hSlU i
        have hSlV1 : StackSlot (st1.tapes sStkV) (h * n) n v := fun i => by
          have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
          rw [(hst1.2.1.1 _ hi).2.1]; exact hSlV i
        have hSlM1 : StackSlot (st1.tapes sStkM) (h * n) n m := fun i => by
          have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
          rw [(hst1.2.1.1 _ hi).2.2]; exact hSlM i
        have hPh1' : (st1.tapes sStkPh h).val = 1 := by
          rw [hst1.2.1.2 h (Nat.lt_succ_self h)]; exact hPhC
        by_cases hrL : SavitchReach (SavitchStep N n) d u m
        . have hM1 : st1.read sMode = Fin.mk 4 (by omega) := hst1.2.2.1.1 hrL
          cases savitchBody_retTrue_phase1 N hst1.1 huS hn hStk1 hPh1 hM1 hPh1' hSlU1 hSlV1 hSlM1 with
          | intro st2 hst2 =>
            cases ih (h + 1) st2 m v hst2.2.1 hSubStk (by omega)
                hst2.2.2.2.2.2.2.2.2.2 hst2.2.2.2.2.2.2.2.1 hst2.2.2.2.2.2.2.2.2.1 with
            | intro st3 hst3 =>
              have hSlU3 : StackSlot (st3.tapes sStkU) (h * n) n u := fun i => by
                have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
                rw [(hst3.2.1.1 _ hi).1]; exact hst2.2.2.2.1 i
              have hSlV3 : StackSlot (st3.tapes sStkV) (h * n) n v := fun i => by
                have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
                rw [(hst3.2.1.1 _ hi).2.1]; exact hst2.2.2.2.2.1 i
              have hSlM3 : StackSlot (st3.tapes sStkM) (h * n) n m := fun i => by
                have hi : h * n + i.val < (h + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; have := i.isLt; omega
                rw [(hst3.2.1.1 _ hi).2.2]; exact hst2.2.2.2.2.2.1 i
              have hPh3 : (st3.tapes sStkPh h).val = 2 := by
                rw [hst3.2.1.2 h (Nat.lt_succ_self h)]; exact hst2.2.2.2.2.2.2.1
              have hPre03 : StackPrefixEq n h stCur st3 :=
                stackPrefixEq_trans (stackPrefixEq_mono (Nat.le_succ h) hst1.2.1)
                  (stackPrefixEq_trans hst2.2.2.1 (stackPrefixEq_mono (Nat.le_succ h) hst3.2.1))
              have hCont3 : forall stFinal, EvalMProg STot (savitchMainLoop N) st3 stFinal ->
                  EvalMProg STot (savitchMainLoop N) stCur stFinal := fun stFinal hT =>
                hst1.2.2.2 stFinal (EvalMProg.whileSymStep hst1.1.hsp
                  (by rw [hM1]; exact decide_eq_true (by dsimp only []; omega)) hst2.1 (hst3.2.2.2 stFinal hT))
              by_cases hrR : SavitchReach (SavitchStep N n) d m v
              . have hM3 : st3.read sMode = Fin.mk 4 (by omega) := hst3.2.2.1.1 hrR
                cases savitchBody_retTrue_phase2 N hst3.1 huS hn hD1 hM3 hPh3 with | intro st4 hst4 =>
                have hrYes : SavitchReach (SavitchStep N n) (d + 1) u v := Exists.intro m (And.intro hrL hrR)
                refine Exists.intro st4 (And.intro hst4.2.1 (And.intro (stackPrefixEq_trans hPre03 hst4.2.2.1)
                  (And.intro (And.intro (fun _ => hst4.2.2.2) (fun hno => False.elim (hno hrYes))) ?_)))
                intro stFinal hT
                exact hCont3 stFinal (EvalMProg.whileSymStep hst3.1.hsp
                  (by rw [hM3]; exact decide_eq_true (by dsimp only []; omega)) hst4.1 hT)
              . have hM3 : st3.read sMode = Fin.mk 3 (by omega) := hst3.2.2.1.2 hrR
                exact hAdv st3 hst3.1 hPre03 hSlU3 hSlV3 hSlM3 hM3 (fun hc => hrR hc.2) hCont3
        . have hM1 : st1.read sMode = Fin.mk 3 (by omega) := hst1.2.2.1.2 hrL
          exact hAdv st1 hst1.1 (stackPrefixEq_mono (Nat.le_succ h) hst1.2.1) hSlU1 hSlV1 hSlM1 hM1
            (fun hc => hrL hc.1) hst1.2.2.2
    cases savitchBody_call_succ N hok huS hn hStk1 hPh1 hMode hU hV with | intro st1 hst1 =>
    have hrk0 : (cfgRank n (sinkCfg (Q := N.numStates) hA0 n)).val = 0 := cfgRank_sinkCfg hA0 N.hAlpha
    cases hMidLoop ((cfgAlpha N.numStates N.alphaSize) ^ n) (sinkCfg hA0 n) st1
        (by rw [hrk0, Nat.zero_add]) hst1.2.1 hst1.2.2.2.1 hst1.2.2.2.2.1 hst1.2.2.2.2.2.1
        hst1.2.2.2.2.2.2.1 hst1.2.2.2.2.2.2.2.1 hst1.2.2.2.2.2.2.2.2.1 hst1.2.2.2.2.2.2.2.2.2
        (fun m0 hlt => by rw [hrk0] at hlt; omega) with
    | intro stRet hRet =>
      refine Exists.intro stRet (And.intro hRet.1
        (And.intro (stackPrefixEq_trans hst1.2.2.1 hRet.2.1) (And.intro hRet.2.2.1 ?_)))
      intro stFinal hTail
      exact EvalMProg.whileSymStep hok.hsp
        (by rw [hMode]; exact decide_eq_true (by dsimp only []; omega)) hst1.1 (hRet.2.2.2 stFinal hTail)

private theorem seekDepthMul_eval {k alpha S n : Nat} (C : Nat) {tS tD : Fin k}
    {st : MState k alpha} (hne : Not (tS = tD)) (hsp : st.InSpace S)
    (hhS : st.heads tS = 0) (hhD : st.heads tD = 0) (hn : n < S) (hBound : C * n < S)
    (hu : IsUnaryLen (st.tapes tS) n) :
    EvalMProg S (repeatProg C (seek1D tS tD)) st (st.setHead tD (C * n)) := by
  have hR := repeatProg_eval (S := S) (p := seek1D tS tD) (R := fun i s => s = st.setHead tD (i * n))
    C hsp (by rw [Nat.zero_mul, <- hhD, st.setHead_same]) (fun i s hi hs hEq => by
      subst hEq
      have hmul : (i + 1) * n <= C * n := Nat.mul_le_mul_right n hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hsk := seek1D_eval (S := S) (n := n) hne hs
        (by rw [MState.setHead_heads_ne _ _ hne]; exact hhS) hn hu
        (by rw [MState.setHead_heads_self]; omega)
      rw [MState.setHead_heads_self, MState.setHead_setHead] at hsk
      have harith : i * n + n = (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      rw [harith] at hsk
      exact Exists.intro _ (And.intro hsk rfl))
  cases hR with | intro stN hN => rw [hN.2] at hN; exact hN.1

private theorem savitch_space_poly {C : Nat} (hC : 1 <= C) (c d n : Nat) :
    let S := polyBound c d n
    let STot := polyBound (C * (4 * c * c) + 2) (Nat.max (2 * d) 1) n
    n + 1 <= STot /\ S < STot /\ C * (S * S) < STot := by
  let S := polyBound c d n
  let c' := C * (4 * c * c) + 2
  let d' := Nat.max (2 * d) 1
  have hsq : S * S <= polyBound (4 * c * c) (2 * d) n := polyBound_sq_le c d n
  have hmul : C * (S * S) <= C * polyBound (4 * c * c) (2 * d) n := Nat.mul_le_mul_left C hsq
  have hCpb : C * polyBound (4 * c * c) (2 * d) n = polyBound (C * (4 * c * c)) (2 * d) n := by
    dsimp only [polyBound]; rw [Nat.mul_add, <- Nat.mul_assoc]
  have hle1 : polyBound (C * (4 * c * c)) (2 * d) n <= polyBound (C * (4 * c * c)) d' n :=
    polyBound_le_of_exp (Nat.le_max_left (2 * d) 1)
  have hle2 : n + 1 <= polyBound 1 d' n :=
    Nat.le_trans (polyBound_ge_succ (Nat.le_refl 1) (Nat.le_refl 1))
      (polyBound_le_of_exp (Nat.le_max_right (2 * d) 1))
  have hle3 : 1 <= polyBound 1 d' n := by dsimp only [polyBound]; omega
  have hsum : polyBound (C * (4 * c * c)) d' n + polyBound 1 d' n + polyBound 1 d' n =
      polyBound c' d' n := by
    dsimp only [polyBound, c']
    have hmulAdd : (C * (4 * c * c) + 2) * (n + 1) ^ d' =
        C * (4 * c * c) * (n + 1) ^ d' + (n + 1) ^ d' + (n + 1) ^ d' := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_assoc]
    rw [hmulAdd, Nat.one_mul]; omega
  have hSlt : S < polyBound c' d' n := by
    by_cases hS0 : S = 0
    . omega
    . have hS1 : S <= S * S := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left S (by omega : 1 <= S)
      have hSC : S * S <= C * (S * S) := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (S * S) hC
      omega
  change n + 1 <= polyBound c' d' n /\ S < polyBound c' d' n /\ C * (S * S) < polyBound c' d' n
  exact And.intro (by omega) (And.intro hSlt (by omega))

/-- Savitch's Theorem (`NPSPACE <= PSPACE`): every binary language decided by a nondeterministic
    polynomial-space Turing machine is decided by a deterministic polynomial-space Turing machine
    using `O(S(n)^2)` space via iterative-stack midpoint search. -/
theorem npspace_subset_pspace {L : Lang} (hL : InNPSPACE L) : InPSPACE L := by
  cases hL with | intro N h1 => cases h1 with | intro c h2 => cases h2 with | intro d hAcc =>
  have h10 := savitchAlpha_ge_ten N
  have hA3 : 3 <= cfgAlpha N.numStates N.alphaSize + 1 := by omega
  have hA0 : 0 < N.alphaSize := Nat.lt_of_lt_of_le (by decide : 0 < 3) N.hAlpha
  let C := cfgAlpha N.numStates N.alphaSize
  let alpha := C + 1
  have hC3 : 3 <= C := by dsimp only [C, cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; have := N.hAlpha; omega
  refine inPSPACE_of_MProg (k := 13) (alpha := alpha)
    (c := C * (4 * c * c) + 2) (d := Nat.max (2 * d) 1)
    (by omega) hA3 (savitchDeciderProg N c d) (savitchDeciderProg_isDet N c d)
    sMode (fun a => decide (a.val = 1)) L ?_
  intro x
  let S := polyBound c d x.length
  let STot := polyBound (C * (4 * c * c) + 2) (Nat.max (2 * d) 1) x.length
  have hBnd := savitch_space_poly (by omega : 1 <= C) c d x.length
  have hSlt : S < STot := hBnd.2.1
  have hSqLt : C * (S * S) < STot := hBnd.2.2
  let st0 := initMState (k := 13) (by omega) hA3 x
  have hsp0 : st0.InSpace STot := initMState_inSpace _ hA3 x (by omega) (by omega)
  have huIn : IsUnaryLen (st0.tapes sIn) x.length := by
    dsimp only [st0, initMState, sIn]; rw [ite_eq_left rfl]; exact isUnaryLen_initTape hA3 x
  cases computePolyUnary_eval (S := STot) (c := c) (d := d) (n := x.length) hA3
      (tIn := sIn) (tOut := sS) (tBase := sBase) (tTmp := sTmp)
      (sNe (by decide)) (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
      hsp0 rfl rfl rfl rfl huIn hSlt with | intro st1 hst1 =>
  have hsp1 : st1.InSpace STot := (evalMProg_inSpace hst1.1).2
  have huS : IsUnaryLen (st1.tapes sS) S := hst1.2.1
  have hhd1 : forall t, st1.heads t = 0 := fun t => hst1.2.2.1 t
  have htp1 : forall t, Not (t = sS) -> Not (t = sBase) -> Not (t = sTmp) -> st1.tapes t = st0.tapes t :=
    hst1.2.2.2
  by_cases hS0 : S = 0
  . have hreadS0 : (st1.read sS).val = 0 := by
      dsimp only [MState.read]; rw [hhd1 sS]
      have h0 : st1.tapes sS 0 = st1.tapes sS S := congrArg (st1.tapes sS) hS0.symm
      rw [h0]; exact huS.2
    have hwr0 := EvalMProg.write (t := sMode) (v := Fin.mk 0 (by omega)) hsp1
    have hcond := EvalMProg.condTrue (t := sS) (pred := fun a => decide (a.val = 0))
      (pF := .seq (initUProg N (Nat.le_refl _) sIn sS sU)
        (.seq (writeBaseZero hA3 sS sV) (.seq (writeBaseZero hA3 sS sM)
          (.seq (repeatProg C (seek1D sS sDepth))
            (.seq (.write sMode (Fin.mk 2 (by omega))) (savitchMainLoop N))))))
      hsp1 (decide_eq_true hreadS0) hwr0
    refine Exists.intro (st1.write sMode (Fin.mk 0 (by omega))) (And.intro (EvalMProg.seq hst1.1 hcond) ?_)
    rw [read_write_self, decide_fin_val_ne (by decide)]
    constructor
    . intro hf; cases hf
    . intro hLx
      cases (hAcc x).mp hLx with | intro cAcc hcAcc => cases hcAcc.1 with | intro t ht =>
      have hh0 := (NondetTM.reachesInSteps_heads ht).1
      have : S = polyBound c d x.length := rfl
      omega
  . have hSpos : 1 <= S := by omega
    have hreadSpos : Not ((st1.read sS).val = 0) := by
      dsimp only [MState.read]; rw [hhd1 sS]; exact huS.1 0 (by omega)
    have htIn1 : st1.tapes sIn = initTape alpha hA3 x := by
      rw [htp1 sIn (sNe (by decide)) (sNe (by decide)) (sNe (by decide))]
      dsimp only [st0, initMState, sIn]; rw [ite_eq_left rfl]
    cases initUProg_eval N (Nat.le_refl _) (tIn := sIn) (tS := sS) (tU := sU) x
        (sNe (by decide)) (sNe (by decide)) (sNe (by decide))
        hsp1 (hhd1 sIn) (hhd1 sS) (hhd1 sU) hSlt huS htIn1 with | intro fU hfU =>
    let st2 := st1.setTape sU fU
    have hwbV := writeBaseZero_eval hA3 (tLen := sS) (tDst := sV) (sNe (by decide))
      (evalMProg_inSpace hfU.1).2 (hhd1 sS) (hhd1 sV) hSlt
      (by rw [MState.setTape_tapes_ne _ _ (sNe (by decide))]; exact huS)
    let fV := fun i => if i < S then Fin.mk 1 (by omega) else if i = S then Fin.mk 0 (by omega) else st2.tapes sV i
    let st3 := st2.setTape sV fV
    have hwbM := writeBaseZero_eval hA3 (tLen := sS) (tDst := sM) (sNe (by decide))
      (evalMProg_inSpace hwbV).2 (hhd1 sS) (hhd1 sM) hSlt
      (by rw [MState.setTape_tapes_ne _ _ (sNe (by decide)),
            MState.setTape_tapes_ne _ _ (sNe (by decide))]; exact huS)
    let fM := fun i => if i < S then Fin.mk 1 (by omega) else if i = S then Fin.mk 0 (by omega) else st3.tapes sM i
    let st4 := st3.setTape sM fM
    have hCSlt : C * S < STot := by
      have h1 : S <= S * S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left S hSpos
      have h2 : C * S <= C * (S * S) := Nat.mul_le_mul_left C h1
      omega
    have hskD := seekDepthMul_eval (tS := sS) (tD := sDepth) C (sNe (by decide))
      (evalMProg_inSpace hwbM).2 (hhd1 sS) (hhd1 sDepth) hSlt hCSlt
      (by rw [MState.setTape_tapes_ne _ _ (sNe (by decide)),
            MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide))]; exact huS)
    let st5 := st4.setHead sDepth (C * S)
    have hwr2 := EvalMProg.write (t := sMode) (v := Fin.mk 2 (by omega)) (evalMProg_inSpace hskD).2
    let st6 := st5.write sMode (Fin.mk 2 (by omega))
    have hok6 : SavStateOk N STot S (st1.tapes sS) (C * S) 0 st6 :=
      { hsp := (evalMProg_inSpace hwr2).2
        hsTape := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
                       MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide)),
                       MState.setTape_tapes_ne _ _ (sNe (by decide))]
        hhS := by dsimp only [st6, st5, st4, st3, st2]
                  rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                    setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sS
        hhBase := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                       setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sBase
        hhTmp := by dsimp only [st6, st5, st4, st3, st2]
                    rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                      setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sTmp
        hhU := by dsimp only [st6, st5, st4, st3, st2]
                  rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                    setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sU
        hhV := by dsimp only [st6, st5, st4, st3, st2]
                  rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                    setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sV
        hhM := by dsimp only [st6, st5, st4, st3, st2]
                  rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                    setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sM
        hhMode := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                       setTape_heads, setTape_heads, setTape_heads]; exact hhd1 sMode
        hzU := by dsimp only [st6, st5, st4, st3, st2]
                  rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
                    MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide)),
                    MState.setTape_tapes_self]; have := hfU.2.1.2; rw [Nat.zero_add] at this; exact this
        hzV := by dsimp only [st6, st5, st4, st3]
                  rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
                    MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self]
                  dsimp only [fV]; rw [ite_eq_right (Nat.lt_irrefl S), ite_eq_left rfl]
        hzM := by dsimp only [st6, st5, st4]
                  rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes, MState.setTape_tapes_self]
                  dsimp only [fM]; rw [ite_eq_right (Nat.lt_irrefl S), ite_eq_left rfl]
        hhD := by dsimp only [st6, st5]; rw [write_heads, MState.setHead_heads_self]
        hhStkU := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                       setTape_heads, setTape_heads, setTape_heads, hhd1 sStkU, Nat.zero_mul]
        hhStkV := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                       setTape_heads, setTape_heads, setTape_heads, hhd1 sStkV, Nat.zero_mul]
        hhStkM := by dsimp only [st6, st5, st4, st3, st2]
                     rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                       setTape_heads, setTape_heads, setTape_heads, hhd1 sStkM, Nat.zero_mul]
        hhStkPh := by dsimp only [st6, st5, st4, st3, st2]
                      rw [write_heads, MState.setHead_heads_ne _ _ (sNe (by decide)),
                        setTape_heads, setTape_heads, setTape_heads, hhd1 sStkPh] }
    have hU6 : BaseCfgTape (st6.tapes sU) (encCfg S (initCfg N.hAlpha N.start x)) := by
      dsimp only [st6, st5, st4, st3, st2]
      rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
        MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_ne _ _ (sNe (by decide)),
        MState.setTape_tapes_self]; exact hfU.2
    have hV6 : BaseCfgTape (st6.tapes sV) (sinkCfg (Q := N.numStates) hA0 S) := by
      dsimp only [st6, st5, st4, st3]
      rw [write_tapes_ne _ _ (sNe (by decide)), setHead_tapes,
        MState.setTape_tapes_ne _ _ (sNe (by decide)), MState.setTape_tapes_self]
      exact baseCfgTape_writeBaseZero (Q := N.numStates) N.hAlpha hA3 (st2.tapes sV)
    have hCS_S : (0 + C * S) * S < STot := by rw [Nat.zero_add, Nat.mul_assoc]; exact hSqLt
    cases savitch_cps N huS hSlt (C * S) 0 st6 (encCfg S (initCfg N.hAlpha N.start x)) (sinkCfg hA0 S)
        hok6 hCS_S (by rw [Nat.zero_add]; exact hCSlt) (read_write_self st5 sMode _) hU6 hV6 with
    | intro stRet hRet =>
      let RGoal : Prop := SavitchReach (SavitchStep N S) (C * S)
        (encCfg S (initCfg N.hAlpha N.start x)) (sinkCfg hA0 S)
      have hIffL : RGoal <-> L x :=
        (acceptsInSpace_iff_savitchReach N hSpos x).symm.trans (hAcc x).symm
      by_cases hR : RGoal
      . have hMR : stRet.read sMode = Fin.mk 4 (by omega) := hRet.2.2.1.1 hR
        have hStepFin : EvalMProg STot (savitchBody N) stRet (stRet.write sMode (Fin.mk 1 (by omega))) :=
          EvalMProg.condFalse hRet.1.hsp (by rw [hMR]; exact decide_fin_val_ne (by decide))
            (EvalMProg.condTrue hRet.1.hsp (by rw [hMR]; rfl)
              (EvalMProg.condStartZero hRet.1.hsp hRet.1.hhStkPh (EvalMProg.write hRet.1.hsp)))
        have hDone := EvalMProg.whileSymDone (t := sMode) (pred := fun a => decide (2 <= a.val))
          (body := savitchBody N) (evalMProg_inSpace hStepFin).2
          (by rw [read_write_self]; exact decide_eq_false (by dsimp only []; omega))
        have hLoop := hRet.2.2.2 _ (EvalMProg.whileSymStep hRet.1.hsp
          (by rw [hMR]; exact decide_eq_true (by dsimp only []; omega)) hStepFin hDone)
        have hBranch := EvalMProg.seq hfU.1 (EvalMProg.seq hwbV (EvalMProg.seq hwbM
          (EvalMProg.seq hskD (EvalMProg.seq hwr2 hLoop))))
        have hFull := EvalMProg.seq hst1.1 (EvalMProg.condFalse (t := sS)
          (pred := fun a => decide (a.val = 0)) (pT := .write sMode (Fin.mk 0 (by omega)))
          hsp1 (decide_eq_false hreadSpos) hBranch)
        refine Exists.intro (stRet.write sMode (Fin.mk 1 (by omega))) (And.intro hFull ?_)
        rw [read_write_self]
        exact Iff.intro (fun _ => hIffL.mp hR) (fun _ => rfl)
      . have hMR : stRet.read sMode = Fin.mk 3 (by omega) := hRet.2.2.1.2 hR
        have hStepFin : EvalMProg STot (savitchBody N) stRet (stRet.write sMode (Fin.mk 0 (by omega))) :=
          EvalMProg.condFalse hRet.1.hsp (by rw [hMR]; exact decide_fin_val_ne (by decide))
            (EvalMProg.condFalse hRet.1.hsp (by rw [hMR]; exact decide_fin_val_ne (by decide))
              (EvalMProg.condStartZero hRet.1.hsp hRet.1.hhStkPh (EvalMProg.write hRet.1.hsp)))
        have hDone := EvalMProg.whileSymDone (t := sMode) (pred := fun a => decide (2 <= a.val))
          (body := savitchBody N) (evalMProg_inSpace hStepFin).2
          (by rw [read_write_self]; exact decide_eq_false (by dsimp only []; omega))
        have hLoop := hRet.2.2.2 _ (EvalMProg.whileSymStep hRet.1.hsp
          (by rw [hMR]; exact decide_eq_true (by dsimp only []; omega)) hStepFin hDone)
        have hBranch := EvalMProg.seq hfU.1 (EvalMProg.seq hwbV (EvalMProg.seq hwbM
          (EvalMProg.seq hskD (EvalMProg.seq hwr2 hLoop))))
        have hFull := EvalMProg.seq hst1.1 (EvalMProg.condFalse (t := sS)
          (pred := fun a => decide (a.val = 0)) (pT := .write sMode (Fin.mk 0 (by omega)))
          hsp1 (decide_eq_false hreadSpos) hBranch)
        refine Exists.intro (stRet.write sMode (Fin.mk 0 (by omega))) (And.intro hFull ?_)
        rw [read_write_self, decide_fin_val_ne (by decide)]
        exact Iff.intro (fun hf => by cases hf) (fun hLx => False.elim (hR (hIffL.mpr hLx)))

end PNP.DaviaudPT25
