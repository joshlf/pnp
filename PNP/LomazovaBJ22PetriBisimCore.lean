/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LomazovaBJ22MultisetOrderCore
import PNP.Huet80AbstractRewritingCore

/-!
# Labeled Petri Nets, Resource Bisimilarity, Stratification, and Separation Witnesses

This module formalizes labeled Petri nets, bisimulation equivalence (`~`), resource similarity
(`approx`), resource bisimilarity (`simeq`), stratified equivalences (`~_i`, `simeq_i`),
equivalence levels (`eqLev`), communication-free congruence, and all four concrete Petri net
examples (`Fig. 1-4`) from Irina A. Lomazova, Vladimir A. Bashkin, and Petr Jancar,
*"Resource Bisimilarity in Petri Nets is Decidable"* (*Fundamenta Informaticae* **186**(1-4):175-194,
2022, `doi:10.46298/fi.8781`, `doi:10.3233/FI-222125`, `arXiv:2101.07711v8`):

1. **Labeled Petri Nets and ARS Firing Semantics (`Section 1`):**
   - `PetriNet d k Act`, firing relation `fires`, computable `fireStep`, Huet ARS bridge
     `netARS` / `NetReachable`, and contextual augmentation identity `ctxFireResult`.
2. **Bisimulation, Stratified `~_i`, and Resource Similarity (`Prop 2` / `Prop 3.2`, `Section 2`):**
   - `TransferProp`, `IsBisimulation`, `Bisimilar` (`~`), `StratBisim` (`~_i`), and
     `bisimilar_iff_forall_stratBisim` via finite-transition antitone pigeonhole.
   - `ResourceSimilar` (`approx`) proved to be the largest congruence included in `~`.
3. **Resource Bisimilarity, Stratified `simeq_i`, and `eqLev` (`Prop 3, 4` / `Prop 3.5, 3.7`):**
   - `ResourceTransferProp`, `IsResourceBisim`, `ResourceBisimilar` (`simeq`), congruence and
     maximality (`simeq <= approx <= ~`), decidable `StratResBisim` (`simeq_i`), and `eqLev`
     triangle property.
4. **Communication-Free Congruence & `Fig. 1-4` Witnesses (`Theorem 1` / `Thm 3.8`):**
   - Full proof that `Bisimilar` is a congruence when `|pre(t)| <= 1` (`simeq = approx = ~`),
     plus concrete witnesses for `Fig. 1` (buying goods), `Fig. 2` (`approx != ~`), `Fig. 3`
     (`simeq != approx` with `eqLev = 1`), and `Fig. 4` (communication-free stratified basis).
-/

set_option autoImplicit false

namespace PNP.LomazovaBJ22

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Labeled Petri Nets, Firing Semantics, and ARS Bridge -/

/-- A labeled Place/Transition Petri net with `d` places, `k` transitions, and labels in `Act`. -/
structure PetriNet (d k : Nat) (Act : Type) where
  -- Preset multiset `pre(t)` for each transition `t : Fin k`.
  pre : Fin k -> MS d
  -- Postset multiset `post(t)` for each transition `t : Fin k`.
  post : Fin k -> MS d
  -- Action label `l(t)` for each transition `t : Fin k`.
  label : Fin k -> Act

/-- Result marking `(m - pre(t)) + post(t)` after firing `t` in `m`. -/
def fireResult {d k : Nat} {Act : Type} (N : PetriNet d k Act) (m : MS d) (t : Fin k) : MS d :=
  msAdd (msSub m (N.pre t)) (N.post t)

/-- Transition `t` fires from marking `m` to `m'` (`m -t-> m'`). -/
def fires {d k : Nat} {Act : Type} (N : PetriNet d k Act) (m : MS d) (t : Fin k)
    (m' : MS d) : Prop :=
  msLe (N.pre t) m /\ m' = fireResult N m t

/-- Computable decidability of `fires N m t m'`. -/
instance instDecidableFires {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (m : MS d) (t : Fin k) (m' : MS d) : Decidable (fires N m t m') :=
  inferInstanceAs (Decidable (msLe (N.pre t) m /\ m' = fireResult N m t))

/-- Computable one-step firing function returning `some m'` iff `t` is enabled in `m`. -/
def fireStep {d k : Nat} {Act : Type} (N : PetriNet d k Act) (m : MS d) (t : Fin k) :
    Option (MS d) :=
  if msLeB (N.pre t) m then some (fireResult N m t) else none

/-- Characterization of `fireStep N m t = some m'`. -/
theorem fireStep_eq_some_iff {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (m : MS d) (t : Fin k) (m' : MS d) :
    fireStep N m t = some m' <-> fires N m t m' := by
  simp only [fireStep, fires, msLeB]
  by_cases h : msLe (N.pre t) m
  . simp [h, eq_comm]
  . simp [h]

/-- Adding context `w` to an enabled transition firing preserves firing and shifts result by `w`. -/
theorem fires_add_right {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {m m' : MS d} {t : Fin k} (w : MS d) (hf : fires N m t m') :
    fires N (msAdd m w) t (msAdd m' w) := by
  refine And.intro (msLe_trans hf.1 (msLe_add_right m w)) ?_
  rw [hf.2]
  apply msExt
  intro p
  have hp := hf.1 p
  simp only [fireResult, msAdd, msSub]
  omega

/-- Underlying unlabeled Abstract Reduction System (`ARS`) of a Petri net `N`. -/
def netARS {d k : Nat} {Act : Type} (N : PetriNet d k Act) : ARS (MS d) :=
  fun m m' => Exists fun t : Fin k => fires N m t m'

/-- Reflexive-transitive reachability `m ->* m'` in `N` via `Huet80.RedStar`. -/
abbrev NetReachable {d k : Nat} {Act : Type} (N : PetriNet d k Act) : MS d -> MS d -> Prop :=
  RedStar (netARS N)

/-- A single firing `fires N m t m'` yields a `NetReachable` step. -/
theorem netReachable_of_fires {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {m m' : MS d} {t : Fin k} (hf : fires N m t m') : NetReachable N m m' :=
  RedStar.single (Exists.intro t hf)

/-- Contextual firing `r + (pre(t) - r) -t-> m'` always holds and equals `fireResult N r t`. -/
theorem fires_ctx_self {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (r : MS d) (t : Fin k) :
    fires N (msAdd r (msSub (N.pre t) r)) t (fireResult N r t) := by
  refine And.intro (msLe_add_sub_self r (N.pre t)) ?_
  simp only [fireResult, msAdd_sub_self_sub]

/-- Any `fires N (r + (pre(t) - r)) t r'` forces `r' = fireResult N r t`. -/
theorem fires_ctx_self_eq {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {r r' : MS d} {t : Fin k} (hf : fires N (msAdd r (msSub (N.pre t) r)) t r') :
    r' = fireResult N r t := by
  rw [hf.2]
  simp only [fireResult, msAdd_sub_self_sub]

/-- When `pre(t) <= r`, contextual firing specializes to ordinary firing `fires N r t`. -/
theorem fires_ctx_of_le {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {r r' : MS d} {t : Fin k} (hle : msLe (N.pre t) r) (hf : fires N r t r') :
    fires N (msAdd r (msSub (N.pre t) r)) t r' := by
  have hsub : msSub (N.pre t) r = msZero d := msExt fun p => by
    have hp := hle p
    simp only [msSub, msZero]
    omega
  rw [hsub, msAdd_zero]
  exact hf

/-! ## Section 2: Standard Bisimulation, Stratified `~_i`, and Resource Similarity -/

/-- Standard transfer property of `R` w.r.t. `R'` on markings of `N`. -/
def TransferProp {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (R R' : MS d -> MS d -> Prop) : Prop :=
  forall m1 m2 : MS d, R m1 m2 -> forall t : Fin k, forall m1' : MS d,
    fires N m1 t m1' ->
    Exists fun u : Fin k => Exists fun m2' : MS d =>
      N.label u = N.label t /\ fires N m2 u m2' /\ R' m1' m2'

/-- A relation `R` is a bisimulation if both `R` and `R^-1` have the transfer property. -/
def IsBisimulation {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (R : MS d -> MS d -> Prop) : Prop :=
  TransferProp N R R /\ TransferProp N (fun x y => R y x) (fun x y => R y x)

/-- Two markings `m1, m2` are bisimilar (`m1 ~ m2`) if related by some bisimulation. -/
def Bisimilar {d k : Nat} {Act : Type} (N : PetriNet d k Act) (m1 m2 : MS d) : Prop :=
  Exists fun R : MS d -> MS d -> Prop => IsBisimulation N R /\ R m1 m2

/-- Reflexivity of `Bisimilar`. -/
theorem bisimilar_refl {d k : Nat} {Act : Type} (N : PetriNet d k Act) (m : MS d) :
    Bisimilar N m m := by
  refine Exists.intro Eq (And.intro ?_ rfl)
  constructor
  . intro m1 m2 heq t m1' hf
    rw [heq] at hf
    exact Exists.intro t (Exists.intro m1' (And.intro rfl (And.intro hf rfl)))
  . intro m1 m2 heq t m1' hf
    rw [<- heq] at hf
    exact Exists.intro t (Exists.intro m1' (And.intro rfl (And.intro hf rfl)))

/-- Symmetry of `Bisimilar`. -/
theorem bisimilar_symm {d k : Nat} {Act : Type} {N : PetriNet d k Act} {m1 m2 : MS d}
    (h : Bisimilar N m1 m2) : Bisimilar N m2 m1 := by
  match h with
  | Exists.intro R (And.intro hR h12) =>
    exact Exists.intro (fun x y => R y x) (And.intro (And.intro hR.2 hR.1) h12)

/-- Transitivity of `Bisimilar`. -/
theorem bisimilar_trans {d k : Nat} {Act : Type} {N : PetriNet d k Act} {m1 m2 m3 : MS d}
    (h12 : Bisimilar N m1 m2) (h23 : Bisimilar N m2 m3) : Bisimilar N m1 m3 := by
  let R : MS d -> MS d -> Prop := fun x z => Exists fun y => Bisimilar N x y /\ Bisimilar N y z
  refine Exists.intro R (And.intro ?_ (Exists.intro m2 (And.intro h12 h23)))
  have htr : TransferProp N R R := by
    intro x z hxz t x' hfx
    match hxz with
    | Exists.intro y (And.intro hxy hyz) =>
      match hxy with
      | Exists.intro R1 (And.intro hR1 hR1xy) =>
        match hR1.1 x y hR1xy t x' hfx with
        | Exists.intro u (Exists.intro y' (And.intro hlu (And.intro hfy hR1'))) =>
          match hyz with
          | Exists.intro R2 (And.intro hR2 hR2yz) =>
            match hR2.1 y z hR2yz u y' hfy with
            | Exists.intro v (Exists.intro z' (And.intro hlv (And.intro hfz hR2'))) =>
              refine Exists.intro v (Exists.intro z' (And.intro (hlv.trans hlu) (And.intro hfz ?_)))
              exact Exists.intro y' (And.intro
                (Exists.intro R1 (And.intro hR1 hR1'))
                (Exists.intro R2 (And.intro hR2 hR2')))
  refine And.intro htr ?_
  intro z x hzx t z' hfz
  match hzx with
  | Exists.intro y (And.intro hxy hyz) =>
    match hyz with
    | Exists.intro R2 (And.intro hR2 hR2yz) =>
      match hR2.2 z y hR2yz t z' hfz with
      | Exists.intro u (Exists.intro y' (And.intro hlu (And.intro hfy hR2'))) =>
        match hxy with
        | Exists.intro R1 (And.intro hR1 hR1xy) =>
          match hR1.2 y x hR1xy u y' hfy with
          | Exists.intro v (Exists.intro x' (And.intro hlv (And.intro hfx hR1'))) =>
            refine Exists.intro v (Exists.intro x' (And.intro (hlv.trans hlu) (And.intro hfx ?_)))
            exact Exists.intro y' (And.intro
              (Exists.intro R1 (And.intro hR1 hR1'))
              (Exists.intro R2 (And.intro hR2 hR2')))

/-- `Bisimilar N` is itself a bisimulation (the largest bisimulation). -/
theorem bisimilar_isBisimulation {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    IsBisimulation N (Bisimilar N) := by
  have htr : TransferProp N (Bisimilar N) (Bisimilar N) := by
    intro m1 m2 hm t m1' hf
    match hm with
    | Exists.intro R (And.intro hR hR12) =>
      match hR.1 m1 m2 hR12 t m1' hf with
      | Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu hR'))) =>
        exact Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu (Exists.intro R (And.intro hR hR')))))
  refine And.intro htr ?_
  intro m2 m1 h21 t m2' hf
  match htr m2 m1 (bisimilar_symm h21) t m2' hf with
  | Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu hb))) =>
    exact Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu (bisimilar_symm hb))))

/-- Stratified bisimilarity relations `~_i` on `MS d`. -/
def StratBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act) : Nat -> MS d -> MS d -> Prop
  | 0, _, _ => True
  | i + 1, m1, m2 =>
      (forall t : Fin k, forall m1' : MS d, fires N m1 t m1' ->
        Exists fun u : Fin k => Exists fun m2' : MS d =>
          N.label u = N.label t /\ fires N m2 u m2' /\ StratBisim N i m1' m2') /\
      (forall t : Fin k, forall m2' : MS d, fires N m2 t m2' ->
        Exists fun u : Fin k => Exists fun m1' : MS d =>
          N.label u = N.label t /\ fires N m1 u m1' /\ StratBisim N i m2' m1')

/-- Reflexivity of `StratBisim N i`. -/
theorem stratBisim_refl {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> (m : MS d) -> StratBisim N i m m
  | 0, _ => trivial
  | i + 1, m => by
      constructor
      . intro t m' hf
        exact Exists.intro t (Exists.intro m' (And.intro rfl (And.intro hf (stratBisim_refl N i m'))))
      . intro t m' hf
        exact Exists.intro t (Exists.intro m' (And.intro rfl (And.intro hf (stratBisim_refl N i m'))))

/-- Symmetry of `StratBisim N i`. -/
theorem stratBisim_symm {d k : Nat} {Act : Type} {N : PetriNet d k Act} :
    (i : Nat) -> {m1 m2 : MS d} -> StratBisim N i m1 m2 -> StratBisim N i m2 m1
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => And.intro h.2 h.1

/-- Antitonicity of `StratBisim N i` in `i`: `~_{i+1} <= ~_i`. -/
theorem stratBisim_succ_le {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> {m1 m2 : MS d} -> StratBisim N (i + 1) m1 m2 -> StratBisim N i m1 m2
  | 0, _, _, _ => trivial
  | i + 1, _, _, h => by
      constructor
      . intro t m1' hf
        match h.1 t m1' hf with
        | Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu hrec))) =>
          exact Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu (stratBisim_succ_le N i hrec))))
      . intro t m2' hf
        match h.2 t m2' hf with
        | Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu hrec))) =>
          exact Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu (stratBisim_succ_le N i hrec))))

/-- General antitonicity: `i <= j -> StratBisim N j m1 m2 -> StratBisim N i m1 m2`. -/
theorem stratBisim_antitone {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {i j : Nat} (hle : i <= j) {m1 m2 : MS d} (h : StratBisim N j m1 m2) :
    StratBisim N i m1 m2 := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      rw [hi]
      exact h
  | succ j ih =>
      by_cases hij : i = j + 1
      . rw [hij]; exact h
      . exact ih (by omega) (stratBisim_succ_le N j h)

/-- Finite-list antitone pigeonhole principle used for `~ = Intersect ~_i` and `simeq = Intersect simeq_i`. -/
theorem antitone_list_pigeonhole {A : Type} (L : List A) (P : Nat -> A -> Prop)
    (hant : forall i j : Nat, forall a : A, i <= j -> P j a -> P i a)
    (hex : forall i : Nat, Exists fun a : A => Membership.mem L a /\ P i a) :
    Exists fun a : A => Membership.mem L a /\ forall i : Nat, P i a := by
  induction L with
  | nil =>
      match hex 0 with
      | Exists.intro a (And.intro ha _) => simp at ha
  | cons x rest ih =>
      by_cases hx : forall i : Nat, P i x
      . exact Exists.intro x (And.intro List.mem_cons_self hx)
      . have hnot : Exists fun k : Nat => Not (P k x) :=
          Classical.byContradiction fun hnone => hx fun i =>
            Classical.byContradiction fun hni => hnone (Exists.intro i hni)
        match hnot with
        | Exists.intro k hnk =>
          have hrest : forall i : Nat, Exists fun a : A => Membership.mem rest a /\ P i a := by
            intro i
            match hex (i + k) with
            | Exists.intro a (And.intro ha hPa) =>
              rcases List.mem_cons.mp ha with rfl | harest
              . exact False.elim (hnk (hant k (i + k) a (Nat.le_add_left k i) hPa))
              . exact Exists.intro a (And.intro harest (hant i (i + k) a (Nat.le_add_right i k) hPa))
          match ih hrest with
          | Exists.intro a (And.intro ha hall) =>
            exact Exists.intro a (And.intro (List.mem_cons_of_mem x ha) hall)

/-- Standard bisimilarity coincides with the intersection of all stratified `StratBisim N i`. -/
theorem bisimilar_iff_forall_stratBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (m1 m2 : MS d) :
    Bisimilar N m1 m2 <-> forall i : Nat, StratBisim N i m1 m2 := by
  constructor
  . intro hb i
    induction i generalizing m1 m2 with
    | zero => exact trivial
    | succ i ih =>
        have hbisim := bisimilar_isBisimulation N
        constructor
        . intro t m1' hf
          match hbisim.1 m1 m2 hb t m1' hf with
          | Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu hb'))) =>
            exact Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu (ih m1' m2' hb'))))
        . intro t m2' hf
          match hbisim.2 m2 m1 hb t m2' hf with
          | Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu hb'))) =>
            exact Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu (ih m2' m1' (bisimilar_symm hb')))))
  . intro hall
    let R : MS d -> MS d -> Prop := fun x y => forall i : Nat, StratBisim N i x y
    refine Exists.intro R (And.intro ?_ hall)
    have htr : TransferProp N R R := by
      intro x y hxy t x' hf
      let P : Nat -> Fin k -> Prop := fun i u =>
        N.label u = N.label t /\ fires N y u (fireResult N y u) /\
        StratBisim N i x' (fireResult N y u)
      have hex : forall i : Nat, Exists fun u : Fin k => Membership.mem (List.finRange k) u /\ P i u := by
        intro i
        match (hxy (i + 1)).1 t x' hf with
        | Exists.intro u (Exists.intro y' (And.intro hlu (And.intro hfu hs))) =>
          have hy' : y' = fireResult N y u := hfu.2
          rw [hy'] at hfu hs
          exact Exists.intro u (And.intro (List.mem_finRange u) (And.intro hlu (And.intro hfu hs)))
      have hant : forall i j : Nat, forall u : Fin k, i <= j -> P j u -> P i u := by
        intro i j u hij hPj
        exact And.intro hPj.1 (And.intro hPj.2.1 (stratBisim_antitone hij hPj.2.2))
      match antitone_list_pigeonhole (List.finRange k) P hant hex with
      | Exists.intro u (And.intro _ hallu) =>
        exact Exists.intro u (Exists.intro (fireResult N y u)
          (And.intro (hallu 0).1 (And.intro (hallu 0).2.1 (fun i => (hallu i).2.2))))
    refine And.intro htr ?_
    intro y x hyx t y' hf
    have hyx' : R y x := fun i => stratBisim_symm i (hyx i)
    match htr y x hyx' t y' hf with
    | Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu hx'))) =>
      exact Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu (fun i => stratBisim_symm i (hx' i)))))

/-- Boolean decision function for `StratBisim N i m1 m2` when `[DecidableEq Act]`. -/
def stratBisimB {d k : Nat} {Act : Type} [DecidableEq Act] (N : PetriNet d k Act) :
    Nat -> MS d -> MS d -> Bool
  | 0, _, _ => true
  | i + 1, m1, m2 =>
      (List.finRange k).all (fun t =>
        !(msLeB (N.pre t) m1) ||
          (List.finRange k).any (fun u =>
            decide (N.label u = N.label t) &&
            msLeB (N.pre u) m2 &&
            stratBisimB N i (fireResult N m1 t) (fireResult N m2 u))) &&
      (List.finRange k).all (fun t =>
        !(msLeB (N.pre t) m2) ||
          (List.finRange k).any (fun u =>
            decide (N.label u = N.label t) &&
            msLeB (N.pre u) m1 &&
            stratBisimB N i (fireResult N m2 t) (fireResult N m1 u)))

/-- Equivalence between `stratBisimB` and `StratBisim`. -/
theorem stratBisimB_eq_true_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) :
    (i : Nat) -> (m1 m2 : MS d) -> (stratBisimB N i m1 m2 = true <-> StratBisim N i m1 m2)
  | 0, _, _ => by simp [stratBisimB, StratBisim]
  | i + 1, m1, m2 => by
      simp only [stratBisimB, StratBisim, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        msLeB_eq_true_iff, List.mem_finRange, true_and, true_implies]
      have ih := stratBisimB_eq_true_iff N i
      constructor
      . intro h
        refine And.intro ?_ ?_
        . intro t m1' hf
          rcases h.1 t with hdis | hmatch
          . have hf0 : msLe (N.pre t) m1 := hf.1
            have hfalse : msLeB (N.pre t) m1 = true := msLeB_eq_true_iff.mpr hf0
            rw [hdis] at hfalse
            contradiction
          . match hmatch with
            | Exists.intro u (And.intro (And.intro hlu hpreu) hrec) =>
              refine Exists.intro u (Exists.intro (fireResult N m2 u) ?_)
              refine And.intro hlu (And.intro (And.intro hpreu rfl) ?_)
              rw [hf.2]
              exact (ih (fireResult N m1 t) (fireResult N m2 u)).mp hrec
        . intro t m2' hf
          rcases h.2 t with hdis | hmatch
          . have hf0 : msLe (N.pre t) m2 := hf.1
            have hfalse : msLeB (N.pre t) m2 = true := msLeB_eq_true_iff.mpr hf0
            rw [hdis] at hfalse
            contradiction
          . match hmatch with
            | Exists.intro u (And.intro (And.intro hlu hpreu) hrec) =>
              refine Exists.intro u (Exists.intro (fireResult N m1 u) ?_)
              refine And.intro hlu (And.intro (And.intro hpreu rfl) ?_)
              rw [hf.2]
              exact (ih (fireResult N m2 t) (fireResult N m1 u)).mp hrec
      . intro h
        refine And.intro ?_ ?_
        . intro t
          by_cases hpre : msLe (N.pre t) m1
          . right
            match h.1 t (fireResult N m1 t) (And.intro hpre rfl) with
            | Exists.intro u (Exists.intro m2' (And.intro hlu (And.intro hfu hrec))) =>
              refine Exists.intro u (And.intro (And.intro hlu hfu.1) ?_)
              rw [hfu.2] at hrec
              exact (ih (fireResult N m1 t) (fireResult N m2 u)).mpr hrec
          . left
            cases hb : msLeB (N.pre t) m1
            . rfl
            . exact False.elim (hpre (msLeB_eq_true_iff.mp hb))
        . intro t
          by_cases hpre : msLe (N.pre t) m2
          . right
            match h.2 t (fireResult N m2 t) (And.intro hpre rfl) with
            | Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu hrec))) =>
              refine Exists.intro u (And.intro (And.intro hlu hfu.1) ?_)
              rw [hfu.2] at hrec
              exact (ih (fireResult N m2 t) (fireResult N m1 u)).mpr hrec
          . left
            cases hb : msLeB (N.pre t) m2
            . rfl
            . exact False.elim (hpre (msLeB_eq_true_iff.mp hb))

/-- Computable decidability of `StratBisim N i m1 m2`. -/
instance instDecidableStratBisim {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (i : Nat) (m1 m2 : MS d) : Decidable (StratBisim N i m1 m2) :=
  decidable_of_iff (stratBisimB N i m1 m2 = true) (stratBisimB_eq_true_iff N i m1 m2)

/-- Resource similarity (`r approx s`): `(r + w) ~ (s + w)` for every context `w : MS d`. -/
def ResourceSimilar {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) : Prop :=
  forall w : MS d, Bisimilar N (msAdd r w) (msAdd s w)

/-- Reflexivity of `ResourceSimilar`. -/
theorem resourceSimilar_refl {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r : MS d) :
    ResourceSimilar N r r := fun w => bisimilar_refl N (msAdd r w)

/-- Symmetry of `ResourceSimilar`. -/
theorem resourceSimilar_symm {d k : Nat} {Act : Type} {N : PetriNet d k Act} {r s : MS d}
    (h : ResourceSimilar N r s) : ResourceSimilar N s r := fun w => bisimilar_symm (h w)

/-- Transitivity of `ResourceSimilar`. -/
theorem resourceSimilar_trans {d k : Nat} {Act : Type} {N : PetriNet d k Act} {r s t : MS d}
    (h1 : ResourceSimilar N r s) (h2 : ResourceSimilar N s t) : ResourceSimilar N r t :=
  fun w => bisimilar_trans (h1 w) (h2 w)

/-- `ResourceSimilar` is a congruence on `MS d`. -/
theorem resourceSimilar_isCongruence {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    IsMSCongruence (ResourceSimilar N) where
  refl := resourceSimilar_refl N
  symm := resourceSimilar_symm
  trans := resourceSimilar_trans
  add_compat := fun w h w' => by
    rw [msAdd_assoc, msAdd_assoc]
    exact h (msAdd w w')

/-- `Prop 2` (`Prop 3.2`): `ResourceSimilar` is the largest congruence included in `Bisimilar`. -/
theorem prop3_2_resourceSimilar_largest_congruence {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (forall r s : MS d, ResourceSimilar N r s -> Bisimilar N r s) /\
    (forall rho : MS d -> MS d -> Prop, IsMSCongruence rho ->
      (forall r s : MS d, rho r s -> Bisimilar N r s) ->
      forall r s : MS d, rho r s -> ResourceSimilar N r s) := by
  constructor
  . intro r s h
    have h0 := h (msZero d)
    rw [msAdd_zero, msAdd_zero] at h0
    exact h0
  . intro rho hcong hsub r s hrs w
    exact hsub (msAdd r w) (msAdd s w) (hcong.add_compat w hrs)

/-! ## Section 3: Resource Bisimilarity, Stratified `simeq_i`, and `eqLev` (`Prop 3, 4`) -/

/-- Resource transfer property of `R` w.r.t. `R'`: contextual augmentation by `pre(t) - r`. -/
def ResourceTransferProp {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (R R' : MS d -> MS d -> Prop) : Prop :=
  forall r s : MS d, R r s -> forall t : Fin k, forall r' : MS d,
    fires N (msAdd r (msSub (N.pre t) r)) t r' ->
    Exists fun u : Fin k => Exists fun s' : MS d =>
      N.label u = N.label t /\ fires N (msAdd s (msSub (N.pre t) r)) u s' /\ R' r' s'

/-- Every relation with `ResourceTransferProp` also has `TransferProp`. -/
theorem transferProp_of_resourceTransferProp {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {R R' : MS d -> MS d -> Prop} (h : ResourceTransferProp N R R') :
    TransferProp N R R' := by
  intro r s hrs t r' hf
  have hctx := fires_ctx_of_le hf.1 hf
  match h r s hrs t r' hctx with
  | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hR'))) =>
    have hsub : msSub (N.pre t) r = msZero d := msExt fun p => by
      have hp := hf.1 p
      simp only [msSub, msZero]
      omega
    rw [hsub, msAdd_zero] at hfu
    exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hR')))

/-- A relation `R` is a resource bisimulation iff `R` and `R^-1` have `ResourceTransferProp`. -/
def IsResourceBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    (R : MS d -> MS d -> Prop) : Prop :=
  ResourceTransferProp N R R /\ ResourceTransferProp N (fun x y => R y x) (fun x y => R y x)

/-- Resource bisimilarity (`r simeq s`): union of all resource bisimulations. -/
def ResourceBisimilar {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) : Prop :=
  Exists fun R : MS d -> MS d -> Prop => IsResourceBisim N R /\ R r s

/-- Reflexivity of `ResourceBisimilar`. -/
theorem resourceBisimilar_refl {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r : MS d) :
    ResourceBisimilar N r r := by
  refine Exists.intro Eq (And.intro ?_ rfl)
  constructor
  . intro r s heq t r' hf
    rw [heq] at hf
    rw [heq]
    exact Exists.intro t (Exists.intro r' (And.intro rfl (And.intro hf rfl)))
  . intro r s heq t r' hf
    rw [<- heq] at hf
    rw [<- heq]
    exact Exists.intro t (Exists.intro r' (And.intro rfl (And.intro hf rfl)))

/-- Symmetry of `ResourceBisimilar`. -/
theorem resourceBisimilar_symm {d k : Nat} {Act : Type} {N : PetriNet d k Act} {r s : MS d}
    (h : ResourceBisimilar N r s) : ResourceBisimilar N s r := by
  match h with
  | Exists.intro R (And.intro hR hrs) =>
    exact Exists.intro (fun x y => R y x) (And.intro (And.intro hR.2 hR.1) hrs)

/-- `ResourceBisimilar N` is itself a resource bisimulation (the largest one). -/
theorem resourceBisimilar_isResourceBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    IsResourceBisim N (ResourceBisimilar N) := by
  have htr : ResourceTransferProp N (ResourceBisimilar N) (ResourceBisimilar N) := by
    intro r s hrs t r' hf
    match hrs with
    | Exists.intro R (And.intro hR hRrs) =>
      match hR.1 r s hRrs t r' hf with
      | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hR'))) =>
        exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (Exists.intro R (And.intro hR hR')))))
  refine And.intro htr ?_
  intro s r hsr t s' hf
  match htr s r (resourceBisimilar_symm hsr) t s' hf with
  | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hr'))) =>
    exact Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu (resourceBisimilar_symm hr'))))

/-- `ResourceBisimilar` implies `Bisimilar` (`simeq <= ~`). -/
theorem resourceBisimilar_sub_bisimilar {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {r s : MS d} (h : ResourceBisimilar N r s) : Bisimilar N r s := by
  match h with
  | Exists.intro R (And.intro hR hrs) =>
    exact Exists.intro R (And.intro
      (And.intro (transferProp_of_resourceTransferProp hR.1)
        (transferProp_of_resourceTransferProp hR.2)) hrs)

/-- Congruence compatibility of `ResourceBisimilar` under `msAdd` (`Prop 3.5(1)`). -/
theorem resourceBisimilar_add_compat {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    (w : MS d) {r s : MS d} (h : ResourceBisimilar N r s) :
    ResourceBisimilar N (msAdd r w) (msAdd s w) := by
  let R : MS d -> MS d -> Prop := fun x y =>
    Exists fun r0 => Exists fun s0 => Exists fun w0 =>
      ResourceBisimilar N r0 s0 /\ x = msAdd r0 w0 /\ y = msAdd s0 w0
  refine Exists.intro R (And.intro ?_ (Exists.intro r (Exists.intro s (Exists.intro w
    (And.intro h (And.intro rfl rfl))))))
  have htr : ResourceTransferProp N R R := by
    intro x y hxy t x' hf
    match hxy with
    | Exists.intro r0 (Exists.intro s0 (Exists.intro w0 (And.intro hrs0 (And.intro hx hy)))) =>
      subst hx
      subst hy
      let w' := msSub w0 (msSub (N.pre t) r0)
      have hsplit : msAdd (msAdd r0 w0) (msSub (N.pre t) (msAdd r0 w0)) =
          msAdd (msAdd r0 (msSub (N.pre t) r0)) w' := by
        rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
      have hsplit_s : msAdd (msAdd s0 w0) (msSub (N.pre t) (msAdd r0 w0)) =
          msAdd (msAdd s0 (msSub (N.pre t) r0)) w' := by
        rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
      rw [hsplit] at hf
      rw [hsplit_s]
      have hctx := fires_ctx_self N r0 t
      have hrb := resourceBisimilar_isResourceBisim N
      match hrb.1 r0 s0 hrs0 t (fireResult N r0 t) hctx with
      | Exists.intro u (Exists.intro s'' (And.intro hlu (And.intro hfs hrs''))) =>
        have hfctx_add : fires N (msAdd (msAdd r0 (msSub (N.pre t) r0)) w') t
            (msAdd (fireResult N r0 t) w') := fires_add_right w' hctx
        have hx' : x' = msAdd (fireResult N r0 t) w' := hf.2.trans hfctx_add.2.symm
        refine Exists.intro u (Exists.intro (msAdd s'' w')
          (And.intro hlu (And.intro (fires_add_right w' hfs) ?_)))
        exact Exists.intro (fireResult N r0 t) (Exists.intro s'' (Exists.intro w'
          (And.intro hrs'' (And.intro hx' rfl))))
  refine And.intro htr ?_
  intro y x hyx t y' hf
  match hyx with
  | Exists.intro r0 (Exists.intro s0 (Exists.intro w0 (And.intro hrs0 (And.intro hx hy)))) =>
    have hxy' : R (msAdd s0 w0) (msAdd r0 w0) :=
      Exists.intro s0 (Exists.intro r0 (Exists.intro w0
        (And.intro (resourceBisimilar_symm hrs0) (And.intro rfl rfl))))
    subst hx
    subst hy
    match htr (msAdd s0 w0) (msAdd r0 w0) hxy' t y' hf with
    | Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu hR'))) =>
      match hR' with
      | Exists.intro a (Exists.intro b (Exists.intro w' (And.intro hab (And.intro ha hb)))) =>
        exact Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu
          (Exists.intro b (Exists.intro a (Exists.intro w'
            (And.intro (resourceBisimilar_symm hab) (And.intro hb ha))))))))

/-- Transitivity of `ResourceBisimilar` (`Prop 3.5(2)`). -/
theorem resourceBisimilar_trans {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {r1 r2 r3 : MS d} (h12 : ResourceBisimilar N r1 r2) (h23 : ResourceBisimilar N r2 r3) :
    ResourceBisimilar N r1 r3 := by
  let R : MS d -> MS d -> Prop := fun x z =>
    Exists fun y => ResourceBisimilar N x y /\ ResourceBisimilar N y z
  refine Exists.intro R (And.intro ?_ (Exists.intro r2 (And.intro h12 h23)))
  have htr : ResourceTransferProp N R R := by
    intro x z hxz t x' hf
    match hxz with
    | Exists.intro y (And.intro hxy hyz) =>
      have hrb := resourceBisimilar_isResourceBisim N
      match hrb.1 x y hxy t x' hf with
      | Exists.intro u (Exists.intro y' (And.intro hlu (And.intro hfy hxy'))) =>
        have hcong : ResourceBisimilar N (msAdd y (msSub (N.pre t) x)) (msAdd z (msSub (N.pre t) x)) :=
          resourceBisimilar_add_compat (msSub (N.pre t) x) hyz
        have hfy_ctx := fires_ctx_of_le hfy.1 hfy
        match hrb.1 (msAdd y (msSub (N.pre t) x)) (msAdd z (msSub (N.pre t) x)) hcong u y' hfy_ctx with
        | Exists.intro v (Exists.intro z' (And.intro hlv (And.intro hfz hyz'))) =>
          have hsub : msSub (N.pre u) (msAdd y (msSub (N.pre t) x)) = msZero d := msExt fun p => by
            have hp := hfy.1 p
            simp only [msSub, msZero]
            omega
          rw [hsub, msAdd_zero] at hfz
          exact Exists.intro v (Exists.intro z'
            (And.intro (hlv.trans hlu) (And.intro hfz (Exists.intro y' (And.intro hxy' hyz')))))
  refine And.intro htr ?_
  intro z x hzx t z' hf
  match hzx with
  | Exists.intro y (And.intro hxy hyz) =>
    have hx' : R z x := Exists.intro y (And.intro (resourceBisimilar_symm hyz) (resourceBisimilar_symm hxy))
    match htr z x hx' t z' hf with
    | Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfx hR'))) =>
      match hR' with
      | Exists.intro y' (And.intro hy1 hy2) =>
        exact Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfx
          (Exists.intro y' (And.intro (resourceBisimilar_symm hy2) (resourceBisimilar_symm hy1))))))

/-- `ResourceBisimilar` is a congruence on `MS d`. -/
theorem resourceBisimilar_isCongruence {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    IsMSCongruence (ResourceBisimilar N) where
  refl := resourceBisimilar_refl N
  symm := resourceBisimilar_symm
  trans := resourceBisimilar_trans
  add_compat := fun w h => resourceBisimilar_add_compat w h

/-- `Prop 3` (`Prop 3.5`): `ResourceBisimilar` is the largest congruence included in `~` that
    is also a bisimulation (`simeq <= approx <= ~`). -/
theorem prop3_5_resourceBisimilar_largest {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (forall r s : MS d, ResourceBisimilar N r s -> ResourceSimilar N r s) /\
    (forall rho : MS d -> MS d -> Prop, IsMSCongruence rho -> IsBisimulation N rho ->
      forall r s : MS d, rho r s -> ResourceBisimilar N r s) := by
  constructor
  . intro r s hrs w
    exact resourceBisimilar_sub_bisimilar (resourceBisimilar_add_compat w hrs)
  . intro rho hcong hbisim r s hrs
    refine Exists.intro rho (And.intro ?_ hrs)
    constructor
    . intro x y hxy t x' hf
      exact hbisim.1 (msAdd x (msSub (N.pre t) x)) (msAdd y (msSub (N.pre t) x))
        (hcong.add_compat (msSub (N.pre t) x) hxy) t x' hf
    . intro y x hyx t y' hf
      exact hbisim.2 (msAdd y (msSub (N.pre t) y)) (msAdd x (msSub (N.pre t) y))
        (hcong.add_compat (msSub (N.pre t) y) hyx) t y' hf

/-- Stratified resource bisimilarity relations `simeq_i` on `MS d`. -/
def StratResBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    Nat -> MS d -> MS d -> Prop
  | 0, _, _ => True
  | i + 1, r, s =>
      (forall t : Fin k, forall r' : MS d,
        fires N (msAdd r (msSub (N.pre t) r)) t r' ->
        Exists fun u : Fin k => Exists fun s' : MS d =>
          N.label u = N.label t /\ fires N (msAdd s (msSub (N.pre t) r)) u s' /\
          StratResBisim N i r' s') /\
      (forall t : Fin k, forall s' : MS d,
        fires N (msAdd s (msSub (N.pre t) s)) t s' ->
        Exists fun u : Fin k => Exists fun r' : MS d =>
          N.label u = N.label t /\ fires N (msAdd r (msSub (N.pre t) s)) u r' /\
          StratResBisim N i s' r')

/-- Boolean decider for `StratResBisim N i r s`. -/
def stratResBisimB {d k : Nat} {Act : Type} [DecidableEq Act] (N : PetriNet d k Act) :
    Nat -> MS d -> MS d -> Bool
  | 0, _, _ => true
  | i + 1, r, s =>
      (List.finRange k).all (fun t =>
        (List.finRange k).any (fun u =>
          decide (N.label u = N.label t) &&
          msLeB (N.pre u) (msAdd s (msSub (N.pre t) r)) &&
          stratResBisimB N i (fireResult N r t)
            (fireResult N (msAdd s (msSub (N.pre t) r)) u))) &&
      (List.finRange k).all (fun t =>
        (List.finRange k).any (fun u =>
          decide (N.label u = N.label t) &&
          msLeB (N.pre u) (msAdd r (msSub (N.pre t) s)) &&
          stratResBisimB N i (fireResult N s t)
            (fireResult N (msAdd r (msSub (N.pre t) s)) u)))

/-- Equivalence between `stratResBisimB` and `StratResBisim`. -/
theorem stratResBisimB_eq_true_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) :
    (i : Nat) -> (r s : MS d) -> (stratResBisimB N i r s = true <-> StratResBisim N i r s)
  | 0, _, _ => by simp [stratResBisimB, StratResBisim]
  | i + 1, r, s => by
      simp only [stratResBisimB, StratResBisim, Bool.and_eq_true, List.all_eq_true,
        List.any_eq_true, decide_eq_true_eq, msLeB_eq_true_iff,
        List.mem_finRange, true_and, true_implies]
      have ih := stratResBisimB_eq_true_iff N i
      constructor
      . intro h
        refine And.intro ?_ ?_
        . intro t r' hf
          match h.1 t with
          | Exists.intro u (And.intro (And.intro hlu hpreu) hrec) =>
            have hr' : r' = fireResult N r t := fires_ctx_self_eq hf
            rw [hr']
            refine Exists.intro u (Exists.intro (fireResult N (msAdd s (msSub (N.pre t) r)) u) ?_)
            exact And.intro hlu (And.intro (And.intro hpreu rfl) ((ih _ _).mp hrec))
        . intro t s' hf
          match h.2 t with
          | Exists.intro u (And.intro (And.intro hlu hpreu) hrec) =>
            have hs' : s' = fireResult N s t := fires_ctx_self_eq hf
            rw [hs']
            refine Exists.intro u (Exists.intro (fireResult N (msAdd r (msSub (N.pre t) s)) u) ?_)
            exact And.intro hlu (And.intro (And.intro hpreu rfl) ((ih _ _).mp hrec))
      . intro h
        refine And.intro ?_ ?_
        . intro t
          match h.1 t (fireResult N r t) (fires_ctx_self N r t) with
          | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hrec))) =>
            refine Exists.intro u (And.intro (And.intro hlu hfu.1) ?_)
            rw [hfu.2] at hrec
            exact (ih _ _).mpr hrec
        . intro t
          match h.2 t (fireResult N s t) (fires_ctx_self N s t) with
          | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hrec))) =>
            refine Exists.intro u (And.intro (And.intro hlu hfu.1) ?_)
            rw [hfu.2] at hrec
            exact (ih _ _).mpr hrec

/-- Computable decidability of `StratResBisim N i r s`. -/
instance instDecidableStratResBisim {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (i : Nat) (r s : MS d) : Decidable (StratResBisim N i r s) :=
  decidable_of_iff (stratResBisimB N i r s = true) (stratResBisimB_eq_true_iff N i r s)

/-- Reflexivity of `StratResBisim N i`. -/
theorem stratResBisim_refl {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> (r : MS d) -> StratResBisim N i r r
  | 0, _ => trivial
  | i + 1, r => by
      constructor
      . intro t r' hf
        exact Exists.intro t (Exists.intro r' (And.intro rfl (And.intro hf (stratResBisim_refl N i r'))))
      . intro t r' hf
        exact Exists.intro t (Exists.intro r' (And.intro rfl (And.intro hf (stratResBisim_refl N i r'))))

/-- Symmetry of `StratResBisim N i`. -/
theorem stratResBisim_symm {d k : Nat} {Act : Type} {N : PetriNet d k Act} :
    (i : Nat) -> {r s : MS d} -> StratResBisim N i r s -> StratResBisim N i s r
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => And.intro h.2 h.1

/-- Congruence compatibility `StratResBisim N i r s -> StratResBisim N i (r + w) (s + w)`. -/
theorem stratResBisim_add_compat {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> (w : MS d) -> {r s : MS d} ->
      StratResBisim N i r s -> StratResBisim N i (msAdd r w) (msAdd s w)
  | 0, _, _, _, _ => trivial
  | i + 1, w, r, s, h => by
      have ih := stratResBisim_add_compat N i
      constructor
      . intro t x' hf
        let w' := msSub w (msSub (N.pre t) r)
        have hsplit : msAdd (msAdd r w) (msSub (N.pre t) (msAdd r w)) =
            msAdd (msAdd r (msSub (N.pre t) r)) w' := by
          rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
        have hsplit_s : msAdd (msAdd s w) (msSub (N.pre t) (msAdd r w)) =
            msAdd (msAdd s (msSub (N.pre t) r)) w' := by
          rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
        rw [hsplit] at hf
        rw [hsplit_s]
        have hctx := fires_ctx_self N r t
        match h.1 t (fireResult N r t) hctx with
        | Exists.intro u (Exists.intro s'' (And.intro hlu (And.intro hfs hrs''))) =>
          have hfctx_add : fires N (msAdd (msAdd r (msSub (N.pre t) r)) w') t
              (msAdd (fireResult N r t) w') := fires_add_right w' hctx
          have hx' : x' = msAdd (fireResult N r t) w' := hf.2.trans hfctx_add.2.symm
          rw [hx']
          exact Exists.intro u (Exists.intro (msAdd s'' w')
            (And.intro hlu (And.intro (fires_add_right w' hfs) (ih w' hrs''))))
      . intro t y' hf
        let w' := msSub w (msSub (N.pre t) s)
        have hsplit : msAdd (msAdd s w) (msSub (N.pre t) (msAdd s w)) =
            msAdd (msAdd s (msSub (N.pre t) s)) w' := by
          rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
        have hsplit_r : msAdd (msAdd r w) (msSub (N.pre t) (msAdd s w)) =
            msAdd (msAdd r (msSub (N.pre t) s)) w' := by
          rw [msAdd_assoc, msCongruence_ctx_split, <- msAdd_assoc]
        rw [hsplit] at hf
        rw [hsplit_r]
        have hctx := fires_ctx_self N s t
        match h.2 t (fireResult N s t) hctx with
        | Exists.intro u (Exists.intro r'' (And.intro hlu (And.intro hfr hsr''))) =>
          have hfctx_add : fires N (msAdd (msAdd s (msSub (N.pre t) s)) w') t
              (msAdd (fireResult N s t) w') := fires_add_right w' hctx
          have hy' : y' = msAdd (fireResult N s t) w' := hf.2.trans hfctx_add.2.symm
          rw [hy']
          exact Exists.intro u (Exists.intro (msAdd r'' w')
            (And.intro hlu (And.intro (fires_add_right w' hfr) (ih w' hsr''))))

/-- Transitivity of `StratResBisim N i`. -/
theorem stratResBisim_trans {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> {r1 r2 r3 : MS d} ->
      StratResBisim N i r1 r2 -> StratResBisim N i r2 r3 -> StratResBisim N i r1 r3
  | 0, _, _, _, _, _ => trivial
  | i + 1, r1, r2, r3, h12, h23 => by
      constructor
      . intro t r1' hf
        match h12.1 t r1' hf with
        | Exists.intro u (Exists.intro r2' (And.intro hlu (And.intro hfu h12'))) =>
          have hcong := stratResBisim_add_compat N (i + 1) (msSub (N.pre t) r1) h23
          have hfu_ctx := fires_ctx_of_le hfu.1 hfu
          match hcong.1 u r2' hfu_ctx with
          | Exists.intro v (Exists.intro r3' (And.intro hlv (And.intro hfv h23'))) =>
            have hsub : msSub (N.pre u) (msAdd r2 (msSub (N.pre t) r1)) = msZero d := msExt fun p => by
              have hp := hfu.1 p
              simp only [msSub, msZero]
              omega
            rw [hsub, msAdd_zero] at hfv
            exact Exists.intro v (Exists.intro r3'
              (And.intro (hlv.trans hlu) (And.intro hfv (stratResBisim_trans N i h12' h23'))))
      . intro t r3' hf
        have h32 := stratResBisim_symm (i + 1) h23
        have h21 := stratResBisim_symm (i + 1) h12
        match h32.1 t r3' hf with
        | Exists.intro u (Exists.intro r2' (And.intro hlu (And.intro hfu h32'))) =>
          have hcong := stratResBisim_add_compat N (i + 1) (msSub (N.pre t) r3) h21
          have hfu_ctx := fires_ctx_of_le hfu.1 hfu
          match hcong.1 u r2' hfu_ctx with
          | Exists.intro v (Exists.intro r1' (And.intro hlv (And.intro hfv h21'))) =>
            have hsub : msSub (N.pre u) (msAdd r2 (msSub (N.pre t) r3)) = msZero d := msExt fun p => by
              have hp := hfu.1 p
              simp only [msSub, msZero]
              omega
            rw [hsub, msAdd_zero] at hfv
            exact Exists.intro v (Exists.intro r1'
              (And.intro (hlv.trans hlu) (And.intro hfv (stratResBisim_trans N i h32' h21'))))

/-- `Prop 4(1)` (`Prop 3.7(1)`): every `StratResBisim N i` is a congruence on `MS d`. -/
theorem prop3_7_stratResBisim_isCongruence {d k : Nat} {Act : Type}
    (N : PetriNet d k Act) (i : Nat) : IsMSCongruence (StratResBisim N i) where
  refl := stratResBisim_refl N i
  symm := stratResBisim_symm i
  trans := stratResBisim_trans N i
  add_compat := fun w h => stratResBisim_add_compat N i w h

/-- Antitonicity `StratResBisim N (i + 1) r s -> StratResBisim N i r s`. -/
theorem stratResBisim_succ_le {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (i : Nat) -> {r s : MS d} -> StratResBisim N (i + 1) r s -> StratResBisim N i r s
  | 0, _, _, _ => trivial
  | i + 1, _, _, h => by
      constructor
      . intro t r' hf
        match h.1 t r' hf with
        | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hrec))) =>
          exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (stratResBisim_succ_le N i hrec))))
      . intro t s' hf
        match h.2 t s' hf with
        | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hrec))) =>
          exact Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu (stratResBisim_succ_le N i hrec))))

/-- General antitonicity: `i <= j -> StratResBisim N j r s -> StratResBisim N i r s`. -/
theorem stratResBisim_antitone {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {i j : Nat} (hle : i <= j) {r s : MS d} (h : StratResBisim N j r s) :
    StratResBisim N i r s := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      rw [hi]
      exact h
  | succ j ih =>
      by_cases hij : i = j + 1
      . rw [hij]; exact h
      . exact ih (by omega) (stratResBisim_succ_le N j h)

/-- `Prop 4(2)` (`Prop 3.7(2)`): `ResourceBisimilar` coincides with `Intersect_i StratResBisim N i`. -/
theorem prop3_7_resourceBisimilar_iff_forall_strat {d k : Nat} {Act : Type}
    (N : PetriNet d k Act) (r s : MS d) :
    ResourceBisimilar N r s <-> forall i : Nat, StratResBisim N i r s := by
  constructor
  . intro hrs i
    induction i generalizing r s with
    | zero => exact trivial
    | succ i ih =>
        have hrb := resourceBisimilar_isResourceBisim N
        constructor
        . intro t r' hf
          match hrb.1 r s hrs t r' hf with
          | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hrec))) =>
            exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (ih r' s' hrec))))
        . intro t s' hf
          match hrb.2 s r hrs t s' hf with
          | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hrec))) =>
            exact Exists.intro u (Exists.intro r'
              (And.intro hlu (And.intro hfu (ih s' r' (resourceBisimilar_symm hrec)))))
  . intro hall
    let R : MS d -> MS d -> Prop := fun x y => forall i : Nat, StratResBisim N i x y
    refine Exists.intro R (And.intro ?_ hall)
    have htr : ResourceTransferProp N R R := by
      intro x y hxy t x' hf
      let P : Nat -> Fin k -> Prop := fun i u =>
        let ctx := msAdd y (msSub (N.pre t) x)
        N.label u = N.label t /\ fires N ctx u (fireResult N ctx u) /\
        StratResBisim N i x' (fireResult N ctx u)
      have hex : forall i : Nat, Exists fun u : Fin k => Membership.mem (List.finRange k) u /\ P i u := by
        intro i
        match (hxy (i + 1)).1 t x' hf with
        | Exists.intro u (Exists.intro y' (And.intro hlu (And.intro hfu hs))) =>
          have hy' : y' = fireResult N (msAdd y (msSub (N.pre t) x)) u := hfu.2
          rw [hy'] at hfu hs
          exact Exists.intro u (And.intro (List.mem_finRange u) (And.intro hlu (And.intro hfu hs)))
      have hant : forall i j : Nat, forall u : Fin k, i <= j -> P j u -> P i u := by
        intro i j u hij hPj
        exact And.intro hPj.1 (And.intro hPj.2.1 (stratResBisim_antitone hij hPj.2.2))
      match antitone_list_pigeonhole (List.finRange k) P hant hex with
      | Exists.intro u (And.intro _ hallu) =>
        exact Exists.intro u (Exists.intro (fireResult N (msAdd y (msSub (N.pre t) x)) u)
          (And.intro (hallu 0).1 (And.intro (hallu 0).2.1 (fun i => (hallu i).2.2))))
    refine And.intro htr ?_
    intro y x hyx t y' hf
    have hyx' : R y x := fun i => stratResBisim_symm i (hyx i)
    match htr y x hyx' t y' hf with
    | Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu hx'))) =>
      exact Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfu (fun i => stratResBisim_symm i (hx' i)))))

/-- Equivalence level value in `Nat` union `{omega}`. -/
inductive EqLevVal : Type where
  | finite : Nat -> EqLevVal
  | omega : EqLevVal
  deriving DecidableEq

/-- Strict order on `EqLevVal`: `finite i < finite j` iff `i < j`, and `finite i < omega`. -/
def EqLevVal.lt : EqLevVal -> EqLevVal -> Prop
  | EqLevVal.finite i, EqLevVal.finite j => i < j
  | EqLevVal.finite _, EqLevVal.omega => True
  | EqLevVal.omega, _ => False

/-- Specification predicate for `eqLev(r, s) = v`. -/
def IsEqLev {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) :
    EqLevVal -> Prop
  | EqLevVal.finite i => StratResBisim N i r s /\ Not (StratResBisim N (i + 1) r s)
  | EqLevVal.omega => forall i : Nat, StratResBisim N i r s

/-- `IsEqLev` is deterministic (at most one `EqLevVal` matches `(r, s)`). -/
theorem isEqLev_unique {d k : Nat} {Act : Type} {N : PetriNet d k Act} {r s : MS d}
    {v1 v2 : EqLevVal} (h1 : IsEqLev N r s v1) (h2 : IsEqLev N r s v2) : v1 = v2 := by
  cases v1 with
  | omega =>
      cases v2 with
      | omega => rfl
      | finite j => exact False.elim (h2.2 (h1 (j + 1)))
  | finite i =>
      cases v2 with
      | omega => exact False.elim (h1.2 (h2 (i + 1)))
      | finite j =>
          by_cases hij : i = j
          . rw [hij]
          . by_cases hlt : i < j
            . exact False.elim (h1.2 (stratResBisim_antitone hlt h2.1))
            . have hgt : j < i := by omega
              exact False.elim (h2.2 (stratResBisim_antitone hgt h1.1))

/-- Every pair `(r, s)` admits an equivalence level `v : EqLevVal`. -/
theorem exists_isEqLev {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) :
    Exists fun v : EqLevVal => IsEqLev N r s v := by
  by_cases hall : forall i : Nat, StratResBisim N i r s
  . exact Exists.intro EqLevVal.omega hall
  . have hnot : Exists fun n : Nat => Not (StratResBisim N n r s) :=
      Classical.byContradiction fun hnone => hall fun n =>
        Classical.byContradiction fun hn => hnone (Exists.intro n hn)
    match hnot with
    | Exists.intro n hn =>
      have hmin : (m : Nat) -> Not (StratResBisim N m r s) ->
          Exists fun i : Nat => StratResBisim N i r s /\ Not (StratResBisim N (i + 1) r s) := by
        intro m
        induction m with
        | zero => intro hz; exact False.elim (hz trivial)
        | succ m ih =>
            intro hnm
            by_cases hm : StratResBisim N m r s
            . exact Exists.intro m (And.intro hm hnm)
            . exact ih hm
      match hmin n hn with
      | Exists.intro i hi => exact Exists.intro (EqLevVal.finite i) hi

/-- Classical selector for `eqLev(r, s)`. -/
noncomputable def eqLev {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) :
    EqLevVal :=
  Classical.choose (exists_isEqLev N r s)

/-- `eqLev N r s` satisfies `IsEqLev N r s`. -/
theorem eqLev_spec {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) :
    IsEqLev N r s (eqLev N r s) :=
  Classical.choose_spec (exists_isEqLev N r s)

/-- `eqLev N r s = omega` iff `ResourceBisimilar N r s`. -/
theorem eqLev_eq_omega_iff {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d) :
    eqLev N r s = EqLevVal.omega <-> ResourceBisimilar N r s := by
  rw [prop3_7_resourceBisimilar_iff_forall_strat]
  constructor
  . intro h
    have hs := eqLev_spec N r s
    rw [h] at hs
    exact hs
  . intro hall
    exact isEqLev_unique (eqLev_spec N r s) hall

/-- Choice-free `StratResBisim` triangle lemma: if `r simeq_i s`, `not (r simeq_{i+1} s)`,
    and `s simeq_{i+1} s'`, then `r simeq_i s'` and `not (r simeq_{i+1} s')`. -/
theorem stratResBisim_triangle {d k : Nat} {Act : Type} {N : PetriNet d k Act} {i : Nat}
    {r s s' : MS d} (h0 : StratResBisim N i r s) (h1 : Not (StratResBisim N (i + 1) r s))
    (h2 : StratResBisim N (i + 1) s s') :
    StratResBisim N i r s' /\ Not (StratResBisim N (i + 1) r s') := by
  refine And.intro (stratResBisim_trans N i h0 (stratResBisim_succ_le N i h2)) ?_
  intro h13
  exact h1 (stratResBisim_trans N (i + 1) h13 (stratResBisim_symm (i + 1) h2))

/-- `Prop 4(3)` (`Prop 3.7(3)`): if `eqLev(r, s) < eqLev(s, s')`, then `eqLev(r, s') = eqLev(r, s)`. -/
theorem prop3_7_eqLev_triangle {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    {r s s' : MS d} (hlt : EqLevVal.lt (eqLev N r s) (eqLev N s s')) :
    eqLev N r s' = eqLev N r s := by
  have hrs := eqLev_spec N r s
  have hss := eqLev_spec N s s'
  cases h1 : eqLev N r s with
  | omega =>
      rw [h1] at hlt
      exact False.elim hlt
  | finite i =>
      rw [h1] at hrs hlt
      cases h2 : eqLev N s s' with
      | omega =>
          rw [h2] at hss
          have htri := stratResBisim_triangle hrs.1 hrs.2 (hss (i + 1))
          exact isEqLev_unique (eqLev_spec N r s') htri
      | finite j =>
          rw [h2] at hss hlt
          have hij : i + 1 <= j := hlt
          have htri := stratResBisim_triangle hrs.1 hrs.2 (stratResBisim_antitone hij hss.1)
          exact isEqLev_unique (eqLev_spec N r s') htri

/-! ## Section 4: `Theorem 1` (`Thm 3.8`) & Concrete `Fig. 1-4` Witnesses -/

/-- `Theorem 1(1)` (`Thm 3.8(1)`): `simeq <= approx <= ~`. -/
theorem thm3_8_1_hierarchy {d k : Nat} {Act : Type} (N : PetriNet d k Act) :
    (forall r s : MS d, ResourceBisimilar N r s -> ResourceSimilar N r s) /\
    (forall r s : MS d, ResourceSimilar N r s -> Bisimilar N r s) :=
  And.intro (prop3_5_resourceBisimilar_largest N).1 (prop3_2_resourceSimilar_largest_congruence N).1

/-- Communication-free Petri net predicate: every transition has at most `1` input token. -/
def IsCommFree {d k : Nat} {Act : Type} (N : PetriNet d k Act) : Prop :=
  forall t : Fin k, msCard (N.pre t) <= 1

/-- In a communication-free net, every preset is either `msZero d` or `msSingle p`. -/
theorem commFree_pre_zero_or_single {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    (hcf : IsCommFree N) (t : Fin k) :
    N.pre t = msZero d \/ Exists fun p : Fin d => N.pre t = msSingle p := by
  have hle := hcf t
  by_cases hc : msCard (N.pre t) = 0
  . exact Or.inl (msCard_eq_zero_iff.mp hc)
  . have hc1 : msCard (N.pre t) = 1 := by omega
    have hnz : Exists fun p : Fin d => 1 <= N.pre t p := by
      refine Classical.byContradiction fun hnone => ?_
      have h0 : forall p : Fin d, N.pre t p = 0 := fun p =>
        Classical.byContradiction fun hp => hnone (Exists.intro p (by omega))
      have heq0 : N.pre t = msZero d := msExt h0
      rw [heq0, msCard_zero] at hc1
      omega
    match hnz with
    | Exists.intro p hp =>
      right
      have hle_single : msLe (msSingle p) (N.pre t) := fun q => by
        by_cases hqp : q = p
        . subst hqp; simp [msSingle]; exact hp
        . simp [msSingle, hqp]
      refine Exists.intro p (Classical.byContradiction fun hne => ?_)
      have hlt := msCard_lt_of_le_ne hle_single (fun heq => hne heq.symm)
      rw [msCard_single, hc1] at hlt
      omega

/-- `Theorem 1(4)` (`Thm 3.8(4)`): For communication-free Petri nets, `Bisimilar` is a congruence. -/
theorem thm3_8_4_commFree_bisimilar_isCongruence {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    (hcf : IsCommFree N) : IsMSCongruence (Bisimilar N) where
  refl := bisimilar_refl N
  symm := fun h => bisimilar_symm h
  trans := bisimilar_trans
  add_compat := fun {r s} w hrs => by
    let R : MS d -> MS d -> Prop := fun x y =>
      Exists fun a => Exists fun b => Exists fun c =>
        Bisimilar N a b /\ x = msAdd a c /\ y = msAdd b c
    refine Exists.intro R (And.intro ?_ (Exists.intro r (Exists.intro s (Exists.intro w
      (And.intro hrs (And.intro rfl rfl))))))
    have htr : TransferProp N R R := by
      intro x y hxy t x' hf
      match hxy with
      | Exists.intro a (Exists.intro b (Exists.intro c (And.intro hab (And.intro hx hy)))) =>
        subst hx
        subst hy
        have hbisim := bisimilar_isBisimulation N
        rcases commFree_pre_zero_or_single hcf t with hzero | hsingle
        . have hpre_a : msLe (N.pre t) a := by rw [hzero]; exact msZero_le a
          have hfa : fires N a t (fireResult N a t) := And.intro hpre_a rfl
          match hbisim.1 a b hab t (fireResult N a t) hfa with
          | Exists.intro u (Exists.intro b' (And.intro hlu (And.intro hfb hab'))) =>
            have hfu : fires N (msAdd b c) u (msAdd b' c) := fires_add_right c hfb
            have hx' : x' = msAdd (fireResult N a t) c := by
              rw [hf.2]
              apply msExt
              intro p
              have hp := hpre_a p
              simp only [fireResult, msAdd, msSub]
              omega
            rw [hx']
            exact Exists.intro u (Exists.intro (msAdd b' c) (And.intro hlu (And.intro hfu
              (Exists.intro (fireResult N a t) (Exists.intro b' (Exists.intro c
                (And.intro hab' (And.intro rfl rfl))))))))
        . match hsingle with
          | Exists.intro p hpre =>
            have hsum : 1 <= a p + c p := by
              have hp := hf.1 p
              rw [hpre] at hp
              simp [msSingle, msAdd] at hp
              exact hp
            by_cases ha1 : 1 <= a p
            . have hpre_a : msLe (N.pre t) a := fun q => by
                rw [hpre]
                by_cases hqp : q = p
                . subst hqp; simp [msSingle]; exact ha1
                . simp [msSingle, hqp]
              have hfa : fires N a t (fireResult N a t) := And.intro hpre_a rfl
              match hbisim.1 a b hab t (fireResult N a t) hfa with
              | Exists.intro u (Exists.intro b' (And.intro hlu (And.intro hfb hab'))) =>
                have hfu : fires N (msAdd b c) u (msAdd b' c) := fires_add_right c hfb
                have hx' : x' = msAdd (fireResult N a t) c := by
                  rw [hf.2]
                  apply msExt
                  intro q
                  have hq := hpre_a q
                  simp only [fireResult, msAdd, msSub]
                  omega
                rw [hx']
                exact Exists.intro u (Exists.intro (msAdd b' c) (And.intro hlu (And.intro hfu
                  (Exists.intro (fireResult N a t) (Exists.intro b' (Exists.intro c
                    (And.intro hab' (And.intro rfl rfl))))))))
            . have hc1 : 1 <= c p := by omega
              have hpre_c : msLe (N.pre t) c := fun q => by
                rw [hpre]
                by_cases hqp : q = p
                . subst hqp; simp [msSingle]; exact hc1
                . simp [msSingle, hqp]
              let c' := fireResult N c t
              have hfc : fires N c t c' := And.intro hpre_c rfl
              have hfb : fires N (msAdd b c) t (msAdd b c') := by
                rw [msAdd_comm b c, msAdd_comm b c']
                exact fires_add_right b hfc
              have hx' : x' = msAdd a c' := by
                rw [hf.2]
                apply msExt
                intro q
                have hq := hpre_c q
                simp only [c', fireResult, msAdd, msSub]
                omega
              rw [hx']
              exact Exists.intro t (Exists.intro (msAdd b c') (And.intro rfl (And.intro hfb
                (Exists.intro a (Exists.intro b (Exists.intro c'
                  (And.intro hab (And.intro rfl rfl))))))))
    refine And.intro htr ?_
    intro y x hyx t y' hf
    match hyx with
    | Exists.intro a (Exists.intro b (Exists.intro c (And.intro hab (And.intro hx hy)))) =>
      have hsym : R (msAdd b c) (msAdd a c) :=
        Exists.intro b (Exists.intro a (Exists.intro c
          (And.intro (bisimilar_symm hab) (And.intro rfl rfl))))
      subst hx
      subst hy
      match htr (msAdd b c) (msAdd a c) hsym t y' hf with
      | Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfx hR'))) =>
        match hR' with
        | Exists.intro a' (Exists.intro b' (Exists.intro c' (And.intro hab' (And.intro ha hb)))) =>
          exact Exists.intro u (Exists.intro x' (And.intro hlu (And.intro hfx
            (Exists.intro b' (Exists.intro a' (Exists.intro c'
              (And.intro (bisimilar_symm hab') (And.intro hb ha))))))))

/-- `Theorem 1(4)` (`Thm 3.8(4)`): For communication-free Petri nets, `simeq = approx = ~`. -/
theorem thm3_8_4_commFree_all_equiv {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    (hcf : IsCommFree N) (r s : MS d) :
    (ResourceBisimilar N r s <-> ResourceSimilar N r s) /\
    (ResourceSimilar N r s <-> Bisimilar N r s) := by
  have h1 := thm3_8_1_hierarchy N
  have hcong := thm3_8_4_commFree_bisimilar_isCongruence hcf
  have hbis_sub_res : Bisimilar N r s -> ResourceBisimilar N r s :=
    (prop3_5_resourceBisimilar_largest N).2 (Bisimilar N) hcong (bisimilar_isBisimulation N) r s
  constructor
  . constructor
    . exact h1.1 r s
    . intro hrs; exact hbis_sub_res (h1.2 r s hrs)
  . constructor
    . exact h1.2 r s
    . intro hb; exact (prop3_2_resourceSimilar_largest_congruence N).2 (Bisimilar N) hcong (fun _ _ h => h) r s hb

/-- Helper constructor for 2-place multisets. -/
def vec2 (a b : Nat) : MS 2 := fun i =>
  match i.val with
  | 0 => a
  | _ => b

/-- Helper constructor for 3-place multisets. -/
def vec3 (a b c : Nat) : MS 3 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

/-- Helper constructor for 4-place multisets. -/
def vec4 (a b c e : Nat) : MS 4 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => e

/-- Helper constructor for 6-place multisets. -/
def vec6 (a b c e f g : Nat) : MS 6 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e
  | 4 => f
  | _ => g

/-- Evaluation of `vec6` at coordinate `0`. -/
@[simp] theorem vec6_0 (a b c e f g : Nat) : vec6 a b c e f g 0 = a := rfl
/-- Evaluation of `vec6` at coordinate `1`. -/
@[simp] theorem vec6_1 (a b c e f g : Nat) : vec6 a b c e f g 1 = b := rfl
/-- Evaluation of `vec6` at coordinate `2`. -/
@[simp] theorem vec6_2 (a b c e f g : Nat) : vec6 a b c e f g 2 = c := rfl
/-- Evaluation of `vec6` at coordinate `3`. -/
@[simp] theorem vec6_3 (a b c e f g : Nat) : vec6 a b c e f g 3 = e := rfl
/-- Evaluation of `vec6` at coordinate `4`. -/
@[simp] theorem vec6_4 (a b c e f g : Nat) : vec6 a b c e f g 4 = f := rfl
/-- Evaluation of `vec6` at coordinate `5`. -/
@[simp] theorem vec6_5 (a b c e f g : Nat) : vec6 a b c e f g 5 = g := rfl

/-- Helper extensionality check on `MS 2`. -/
theorem ms2_ext_eq {r s : MS 2} (h0 : r 0 = s 0) (h1 : r 1 = s 1) : r = s := by
  apply msExt
  intro i
  match i with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1

/-- Helper extensionality check on `MS 4`. -/
theorem ms4_ext_eq {r s : MS 4} (h0 : r 0 = s 0) (h1 : r 1 = s 1)
    (h2 : r 2 = s 2) (h3 : r 3 = s 3) : r = s := by
  apply msExt
  intro i
  match i with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3

/-- Helper extensionality check on `MS 6`. -/
theorem ms6_ext_eq {r s : MS 6} (h0 : r 0 = s 0) (h1 : r 1 = s 1)
    (h2 : r 2 = s 2) (h3 : r 3 = s 3) (h4 : r 4 = s 4) (h5 : r 5 = s 5) : r = s := by
  apply msExt
  intro i
  match i with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3
  | Fin.mk 4 _ => exact h4
  | Fin.mk 5 _ => exact h5

/-- Helper componentwise inclusion check on `MS 2`. -/
theorem ms2_le_of {a b : MS 2} (h0 : a 0 <= b 0) (h1 : a 1 <= b 1) : msLe a b := by
  intro p
  match p with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1

/-- Helper componentwise inclusion check on `MS 4`. -/
theorem ms4_le_of {a b : MS 4} (h0 : a 0 <= b 0) (h1 : a 1 <= b 1)
    (h2 : a 2 <= b 2) (h3 : a 3 <= b 3) : msLe a b := by
  intro p
  match p with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3

/-- Helper componentwise inclusion check on `MS 6`. -/
theorem ms6_le_of {a b : MS 6} (h0 : a 0 <= b 0) (h1 : a 1 <= b 1)
    (h2 : a 2 <= b 2) (h3 : a 3 <= b 3) (h4 : a 4 <= b 4) (h5 : a 5 <= b 5) : msLe a b := by
  intro p
  match p with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3
  | Fin.mk 4 _ => exact h4
  | Fin.mk 5 _ => exact h5

/-- `Fig. 1` Petri net ("Buying goods for 20 cents"): places `10cent`, `Shop`, `5cent`, `Bought`. -/
def fig1BuyingNet : PetriNet 4 3 Nat where
  pre := fun t =>
    match t.val with
    | 0 => vec4 2 1 0 0
    | 1 => vec4 1 1 2 0
    | _ => vec4 0 1 4 0
  post := fun _ => vec4 0 0 0 1
  label := fun _ => 0

/-- Witness for `Fig. 1`: one 10-cent coin is resource bisimilar to two 5-cent coins. -/
theorem fig1_resourceBisimilar_10cent_two5cent :
    ResourceBisimilar fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0) := by
  let R : MS 4 -> MS 4 -> Prop := fun r s =>
    r = s \/ Exists fun m : Nat =>
      (r = vec4 1 0 0 m /\ s = vec4 0 0 2 m) \/ (r = vec4 0 0 2 m /\ s = vec4 1 0 0 m)
  have hsym : forall x y : MS 4, R x y -> R y x := by
    intro x y h
    rcases h with rfl | hex
    . exact Or.inl rfl
    . match hex with
      | Exists.intro m (Or.inl hp) => exact Or.inr (Exists.intro m (Or.inr (And.intro hp.2 hp.1)))
      | Exists.intro m (Or.inr hp) => exact Or.inr (Exists.intro m (Or.inl (And.intro hp.2 hp.1)))
  have htr : ResourceTransferProp fig1BuyingNet R R := by
    intro r s hrs t r' hf
    rcases hrs with rfl | hex
    . exact Exists.intro t (Exists.intro r' (And.intro rfl (And.intro hf (Or.inl rfl))))
    . have hr' := fires_ctx_self_eq hf
      subst hr'
      match hex with
      | Exists.intro m hcase =>
        rcases hcase with hp | hp
        . have hr : r = vec4 1 0 0 m := hp.1
          have hs : s = vec4 0 0 2 m := hp.2
          subst hr; subst hs
          match t with
          | Fin.mk tv htv =>
            match tv with
          | 0 =>
              refine Exists.intro (Fin.mk 1 (by omega)) (Exists.intro (vec4 0 0 0 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | 1 =>
              refine Exists.intro (Fin.mk 2 (by omega)) (Exists.intro (vec4 0 0 0 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | 2 =>
              refine Exists.intro (Fin.mk 2 (by omega)) (Exists.intro (vec4 0 0 2 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) ?_)
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . right
                refine Exists.intro (m + 1) (Or.inl (And.intro ?_ rfl))
                apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | _ + 3 => exact False.elim (by omega)
        . have hr : r = vec4 0 0 2 m := hp.1
          have hs : s = vec4 1 0 0 m := hp.2
          subst hr; subst hs
          match t with
          | Fin.mk tv htv =>
            match tv with
          | 0 =>
              refine Exists.intro (Fin.mk 0 (by omega)) (Exists.intro (vec4 1 0 0 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) ?_)
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . right
                refine Exists.intro (m + 1) (Or.inr (And.intro ?_ rfl))
                apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | 1 =>
              refine Exists.intro (Fin.mk 0 (by omega)) (Exists.intro (vec4 0 0 0 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | 2 =>
              refine Exists.intro (Fin.mk 1 (by omega)) (Exists.intro (vec4 0 0 0 (m + 1)) ?_)
              refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
              . apply ms4_le_of <;> simp [fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
              . apply ms4_ext_eq <;> simp [fireResult, fig1BuyingNet, vec4, msAdd, msSub]
          | _ + 3 => exact False.elim (by omega)
  refine Exists.intro R (And.intro (And.intro htr ?_) ?_)
  . intro s r hrs t s' hf
    match htr s r (hsym r s hrs) t s' hf with
    | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hr'))) =>
      exact Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu (hsym _ _ hr'))))
  . exact Or.inr (Exists.intro 0 (Or.inl (And.intro rfl rfl)))

/-- `Fig. 2` Petri net separating `approx` and `~`: places `X`, `Y`; actions `0=a`, `1=b`. -/
def fig2RSimNotBisimNet : PetriNet 2 3 Nat where
  pre := fun t =>
    match t.val with
    | 0 => vec2 1 0
    | 1 => vec2 2 0
    | _ => vec2 0 1
  post := fun _ => vec2 0 0
  label := fun t =>
    match t.val with
    | 0 => 0
    | 1 => 1
    | _ => 0

/-- Witness for `Fig. 2`: `{X} ~ {Y}`. -/
theorem fig2_bisimilar_X_Y : Bisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1) := by
  let R : MS 2 -> MS 2 -> Prop := fun r s =>
    r = s \/ (r = vec2 1 0 /\ s = vec2 0 1) \/ (r = vec2 0 1 /\ s = vec2 1 0)
  have hsym : forall x y, R x y -> R y x := by
    intro x y h
    rcases h with rfl | hp | hp
    . exact Or.inl rfl
    . exact Or.inr (Or.inr (And.intro hp.2 hp.1))
    . exact Or.inr (Or.inl (And.intro hp.2 hp.1))
  have htr : TransferProp fig2RSimNotBisimNet R R := by
    intro m1 m2 hm t m1' hf
    rcases hm with rfl | hp | hp
    . exact Exists.intro t (Exists.intro m1' (And.intro rfl (And.intro hf (Or.inl rfl))))
    . have hm1 : m1 = vec2 1 0 := hp.1
      have hm2 : m2 = vec2 0 1 := hp.2
      subst hm1; subst hm2
      match t with
      | Fin.mk 0 _ =>
          refine Exists.intro (Fin.mk 2 (by omega)) (Exists.intro (vec2 0 0) ?_)
          refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
          . apply ms2_le_of <;> simp [fig2RSimNotBisimNet, vec2]
          . apply ms2_ext_eq <;> simp [fireResult, fig2RSimNotBisimNet, vec2, msAdd, msSub]
          . rw [hf.2]; apply ms2_ext_eq <;> simp [fireResult, fig2RSimNotBisimNet, vec2, msAdd, msSub]
      | Fin.mk 1 _ =>
          exfalso
          have h0 := hf.1 0
          simp [fig2RSimNotBisimNet, vec2] at h0
      | Fin.mk 2 _ =>
          exfalso
          have h1 := hf.1 1
          simp [fig2RSimNotBisimNet, vec2] at h1
    . have hm1 : m1 = vec2 0 1 := hp.1
      have hm2 : m2 = vec2 1 0 := hp.2
      subst hm1; subst hm2
      match t with
      | Fin.mk 0 _ =>
          exfalso
          have h0 := hf.1 0
          simp [fig2RSimNotBisimNet, vec2] at h0
      | Fin.mk 1 _ =>
          exfalso
          have h0 := hf.1 0
          simp [fig2RSimNotBisimNet, vec2] at h0
      | Fin.mk 2 _ =>
          refine Exists.intro (Fin.mk 0 (by omega)) (Exists.intro (vec2 0 0) ?_)
          refine And.intro rfl (And.intro (And.intro ?_ ?_) (Or.inl ?_))
          . apply ms2_le_of <;> simp [fig2RSimNotBisimNet, vec2]
          . apply ms2_ext_eq <;> simp [fireResult, fig2RSimNotBisimNet, vec2, msAdd, msSub]
          . rw [hf.2]; apply ms2_ext_eq <;> simp [fireResult, fig2RSimNotBisimNet, vec2, msAdd, msSub]
  refine Exists.intro R (And.intro (And.intro htr ?_) (Or.inr (Or.inl (And.intro rfl rfl))))
  intro m2 m1 hm t m2' hf
  match htr m2 m1 (hsym m1 m2 hm) t m2' hf with
  | Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu hR'))) =>
    exact Exists.intro u (Exists.intro m1' (And.intro hlu (And.intro hfu (hsym _ _ hR'))))

/-- Witness for `Fig. 2`: `{X}` and `{Y}` are not resource similar under context `{X}`. -/
theorem fig2_not_resourceSimilar_X_Y :
    Not (ResourceSimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) := by
  intro hrs
  have hbis := hrs (vec2 1 0)
  have hs1 := (bisimilar_iff_forall_stratBisim fig2RSimNotBisimNet _ _).mp hbis 1
  have hf : fires fig2RSimNotBisimNet (msAdd (vec2 1 0) (vec2 1 0)) (Fin.mk 1 (by omega)) (vec2 0 0) := by
    refine And.intro ?_ ?_
    . apply ms2_le_of <;> simp [fig2RSimNotBisimNet, vec2, msAdd]
    . apply ms2_ext_eq <;> simp [fireResult, fig2RSimNotBisimNet, vec2, msAdd, msSub]
  match hs1.1 (Fin.mk 1 (by omega)) (vec2 0 0) hf with
  | Exists.intro u (Exists.intro _ (And.intro hlu (And.intro hfu _))) =>
    match u with
    | Fin.mk 0 _ => simp [fig2RSimNotBisimNet] at hlu
    | Fin.mk 1 _ =>
        have h0 := hfu.1 0
        simp [fig2RSimNotBisimNet, vec2, msAdd] at h0
    | Fin.mk 2 _ => simp [fig2RSimNotBisimNet] at hlu

/-- `Theorem 1(2)` (`Thm 3.8(2)`): there exists a labeled Petri net with `approx != ~`. -/
theorem thm3_8_2_exists_rsim_ne_bisim :
    Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
      Exists fun r : MS d => Exists fun s : MS d =>
        Bisimilar N r s /\ Not (ResourceSimilar N r s) :=
  Exists.intro 2 (Exists.intro 3 (Exists.intro fig2RSimNotBisimNet
    (Exists.intro (vec2 1 0) (Exists.intro (vec2 0 1)
      (And.intro fig2_bisimilar_X_Y fig2_not_resourceSimilar_X_Y)))))

/-- `Fig. 3` Petri net separating `simeq` and `approx`: places `X1, X2, X3, Z, Y1, Y2`;
    actions `0 = a`, `1 = b`. -/
def fig3RSimNotResBisimNet : PetriNet 6 8 Nat where
  pre := fun t =>
    match t.val with
    | 0 => vec6 1 0 0 0 0 0
    | 1 => vec6 1 0 0 0 0 0
    | 2 => vec6 0 1 0 0 0 0
    | 3 => vec6 1 0 0 0 0 0
    | 4 => vec6 0 0 1 1 0 0
    | 5 => vec6 0 0 0 0 1 0
    | 6 => vec6 0 0 0 0 1 0
    | _ => vec6 0 0 0 0 0 1
  post := fun t =>
    match t.val with
    | 1 => vec6 0 1 0 0 0 0
    | 3 => vec6 0 0 1 0 0 0
    | 6 => vec6 0 0 0 0 0 1
    | _ => vec6 0 0 0 0 0 0
  label := fun t =>
    match t.val with
    | 2 => 1
    | 4 => 1
    | 7 => 1
    | _ => 0

/-- Bisimulation Condition 1 from `Theorem 1(3)` (`Fig. 3`). -/
def fig3Cond1 (r s : MS 6) : Prop :=
  r 0 = s 0 + 1 /\ s 4 = r 4 + 1 /\
    r 1 = s 1 /\ r 2 = s 2 /\ r 3 = s 3 /\ r 5 = s 5

/-- Bisimulation Condition 2 from `Theorem 1(3)` (`Fig. 3`). -/
def fig3Cond2 (r s : MS 6) : Prop :=
  r 0 = s 0 /\ r 4 = s 4 /\
    r 1 + min (r 2) (r 3) + r 5 = s 1 + min (s 2) (s 3) + s 5

/-- Symmetric bisimulation relation proving `{X1} approx {Y1}` in `Fig. 3`. -/
def fig3BisimRel (r s : MS 6) : Prop :=
  fig3Cond1 r s \/ fig3Cond1 s r \/ fig3Cond2 r s

/-- Preset simplification lemmas for `fig3RSimNotResBisimNet`. -/
@[simp] theorem fig3_pre_0 : fig3RSimNotResBisimNet.pre 0 = vec6 1 0 0 0 0 0 := rfl
/-- Preset simplification for `t = 1`. -/
@[simp] theorem fig3_pre_1 : fig3RSimNotResBisimNet.pre 1 = vec6 1 0 0 0 0 0 := rfl
/-- Preset simplification for `t = 2`. -/
@[simp] theorem fig3_pre_2 : fig3RSimNotResBisimNet.pre 2 = vec6 0 1 0 0 0 0 := rfl
/-- Preset simplification for `t = 3`. -/
@[simp] theorem fig3_pre_3 : fig3RSimNotResBisimNet.pre 3 = vec6 1 0 0 0 0 0 := rfl
/-- Preset simplification for `t = 4`. -/
@[simp] theorem fig3_pre_4 : fig3RSimNotResBisimNet.pre 4 = vec6 0 0 1 1 0 0 := rfl
/-- Preset simplification for `t = 5`. -/
@[simp] theorem fig3_pre_5 : fig3RSimNotResBisimNet.pre 5 = vec6 0 0 0 0 1 0 := rfl
/-- Preset simplification for `t = 6`. -/
@[simp] theorem fig3_pre_6 : fig3RSimNotResBisimNet.pre 6 = vec6 0 0 0 0 1 0 := rfl
/-- Preset simplification for `t = 7`. -/
@[simp] theorem fig3_pre_7 : fig3RSimNotResBisimNet.pre 7 = vec6 0 0 0 0 0 1 := rfl
/-- Postset simplification for `t = 0`. -/
@[simp] theorem fig3_post_0 : fig3RSimNotResBisimNet.post 0 = vec6 0 0 0 0 0 0 := rfl
/-- Postset simplification for `t = 1`. -/
@[simp] theorem fig3_post_1 : fig3RSimNotResBisimNet.post 1 = vec6 0 1 0 0 0 0 := rfl
/-- Postset simplification for `t = 2`. -/
@[simp] theorem fig3_post_2 : fig3RSimNotResBisimNet.post 2 = vec6 0 0 0 0 0 0 := rfl
/-- Postset simplification for `t = 3`. -/
@[simp] theorem fig3_post_3 : fig3RSimNotResBisimNet.post 3 = vec6 0 0 1 0 0 0 := rfl
/-- Postset simplification for `t = 4`. -/
@[simp] theorem fig3_post_4 : fig3RSimNotResBisimNet.post 4 = vec6 0 0 0 0 0 0 := rfl
/-- Postset simplification for `t = 5`. -/
@[simp] theorem fig3_post_5 : fig3RSimNotResBisimNet.post 5 = vec6 0 0 0 0 0 0 := rfl
/-- Postset simplification for `t = 6`. -/
@[simp] theorem fig3_post_6 : fig3RSimNotResBisimNet.post 6 = vec6 0 0 0 0 0 1 := rfl
/-- Postset simplification for `t = 7`. -/
@[simp] theorem fig3_post_7 : fig3RSimNotResBisimNet.post 7 = vec6 0 0 0 0 0 0 := rfl
/-- Label simplification for `fig3RSimNotResBisimNet`. -/
@[simp] theorem fig3_label_vals :
    fig3RSimNotResBisimNet.label 0 = 0 /\ fig3RSimNotResBisimNet.label 1 = 0 /\
    fig3RSimNotResBisimNet.label 2 = 1 /\ fig3RSimNotResBisimNet.label 3 = 0 /\
    fig3RSimNotResBisimNet.label 4 = 1 /\ fig3RSimNotResBisimNet.label 5 = 0 /\
    fig3RSimNotResBisimNet.label 6 = 0 /\ fig3RSimNotResBisimNet.label 7 = 1 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

/-- Firing helper for `t = 0, 1, 3` (`X1`). -/
theorem fig3_fire_X1 (s : MS 6) (u : Fin 8) (hu : fig3RSimNotResBisimNet.pre u = vec6 1 0 0 0 0 0)
    (hs0 : 1 <= s 0) : fires fig3RSimNotResBisimNet s u (fireResult fig3RSimNotResBisimNet s u) := by
  refine And.intro ?_ rfl
  rw [hu]
  exact ms6_le_of hs0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

/-- Firing helper for `t = 2` (`X2`). -/
theorem fig3_fire_X2 (s : MS 6) (hs1 : 1 <= s 1) :
    fires fig3RSimNotResBisimNet s 2 (fireResult fig3RSimNotResBisimNet s 2) :=
  And.intro (ms6_le_of (Nat.zero_le _) hs1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) rfl

/-- Firing helper for `t = 4` (`X3 + Z`). -/
theorem fig3_fire_X3Z (s : MS 6) (hs2 : 1 <= s 2) (hs3 : 1 <= s 3) :
    fires fig3RSimNotResBisimNet s 4 (fireResult fig3RSimNotResBisimNet s 4) :=
  And.intro (ms6_le_of (Nat.zero_le _) (Nat.zero_le _) hs2 hs3 (Nat.zero_le _) (Nat.zero_le _)) rfl

/-- Firing helper for `t = 5, 6` (`Y1`). -/
theorem fig3_fire_Y1 (s : MS 6) (u : Fin 8) (hu : fig3RSimNotResBisimNet.pre u = vec6 0 0 0 0 1 0)
    (hs4 : 1 <= s 4) : fires fig3RSimNotResBisimNet s u (fireResult fig3RSimNotResBisimNet s u) := by
  refine And.intro ?_ rfl
  rw [hu]
  exact ms6_le_of (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hs4 (Nat.zero_le _)

/-- Firing helper for `t = 7` (`Y2`). -/
theorem fig3_fire_Y2 (s : MS 6) (hs5 : 1 <= s 5) :
    fires fig3RSimNotResBisimNet s 7 (fireResult fig3RSimNotResBisimNet s 7) :=
  And.intro (ms6_le_of (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hs5) rfl

/-- Shared helper for `b`-transitions in `fig3Cond2`. -/
theorem fig3_cond2_b_step (r' s : MS 6) (h0 : r' 0 = s 0) (h4 : r' 4 = s 4)
    (hsum : r' 1 + min (r' 2) (r' 3) + r' 5 + 1 = s 1 + min (s 2) (s 3) + s 5) :
    Exists fun u : Fin 8 => Exists fun s' : MS 6 =>
      fig3RSimNotResBisimNet.label u = 1 /\
      fires fig3RSimNotResBisimNet s u s' /\ fig3Cond2 r' s' := by
  by_cases hs1 : 1 <= s 1
  . refine Exists.intro 2 (Exists.intro (fireResult fig3RSimNotResBisimNet s 2)
      (And.intro rfl (And.intro (fig3_fire_X2 s hs1) ?_)))
    refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  . by_cases hs5 : 1 <= s 5
    . refine Exists.intro 7 (Exists.intro (fireResult fig3RSimNotResBisimNet s 7)
        (And.intro rfl (And.intro (fig3_fire_Y2 s hs5) ?_)))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
    . have hs2 : 1 <= s 2 := by omega
      have hs3 : 1 <= s 3 := by omega
      refine Exists.intro 4 (Exists.intro (fireResult fig3RSimNotResBisimNet s 4)
        (And.intro rfl (And.intro (fig3_fire_X3Z s hs2 hs3) ?_)))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega

/-- Transfer property under `fig3Cond1 r s`. -/
theorem fig3_cond1_transfer {r s : MS 6} (hc1 : fig3Cond1 r s) (t : Fin 8)
    (hpre : msLe (fig3RSimNotResBisimNet.pre t) r) :
    Exists fun u : Fin 8 => Exists fun s' : MS 6 =>
      fig3RSimNotResBisimNet.label u = fig3RSimNotResBisimNet.label t /\
      fires fig3RSimNotResBisimNet s u s' /\
      fig3BisimRel (fireResult fig3RSimNotResBisimNet r t) s' := by
  have hr0 := hc1.1; have hs4 := hc1.2.1; have h1 := hc1.2.2.1
  have h2 := hc1.2.2.2.1; have h3 := hc1.2.2.2.2.1; have h5 := hc1.2.2.2.2.2
  match htv : t.val with
  | 0 =>
      have ht : t = 0 := Fin.ext htv; subst ht
      by_cases hs0 : 1 <= s 0
      . refine Exists.intro 0 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 0 fig3_pre_0 hs0) (Or.inl ?_))))
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
          simp [fireResult, msAdd, msSub] <;> omega
      . have hr0eq : r 0 = 1 := by have := hpre 0; simp at this; omega
        have hs4p : 1 <= s 4 := by omega
        refine Exists.intro 5 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_Y1 s 5 fig3_pre_5 hs4p) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 1 =>
      have ht : t = 1 := Fin.ext htv; subst ht
      by_cases hs0 : 1 <= s 0
      . refine Exists.intro 1 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 1 fig3_pre_1 hs0) (Or.inl ?_))))
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
          simp [fireResult, msAdd, msSub] <;> omega
      . have hr0eq : r 0 = 1 := by have := hpre 0; simp at this; omega
        have hs4p : 1 <= s 4 := by omega
        refine Exists.intro 6 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_Y1 s 6 fig3_pre_6 hs4p) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 2 =>
      have ht : t = 2 := Fin.ext htv; subst ht
      have hs1 : 1 <= s 1 := by have := hpre 1; simp at this; omega
      refine Exists.intro 2 (Exists.intro _ (And.intro rfl (And.intro (fig3_fire_X2 s hs1) (Or.inl ?_))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 3 =>
      have ht : t = 3 := Fin.ext htv; subst ht
      by_cases hs0 : 1 <= s 0
      . refine Exists.intro 3 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 3 fig3_pre_3 hs0) (Or.inl ?_))))
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
          simp [fireResult, msAdd, msSub] <;> omega
      . have hr0eq : r 0 = 1 := by have := hpre 0; simp at this; omega
        have hs4p : 1 <= s 4 := by omega
        by_cases hlt : r 2 < r 3
        . refine Exists.intro 6 (Exists.intro _
            (And.intro rfl (And.intro (fig3_fire_Y1 s 6 fig3_pre_6 hs4p) (Or.inr (Or.inr ?_)))))
          refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
        . refine Exists.intro 5 (Exists.intro _
            (And.intro rfl (And.intro (fig3_fire_Y1 s 5 fig3_pre_5 hs4p) (Or.inr (Or.inr ?_)))))
          refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 4 =>
      have ht : t = 4 := Fin.ext htv; subst ht
      have hs2 : 1 <= s 2 := by have := hpre 2; simp at this; omega
      have hs3 : 1 <= s 3 := by have := hpre 3; simp at this; omega
      refine Exists.intro 4 (Exists.intro _ (And.intro rfl (And.intro (fig3_fire_X3Z s hs2 hs3) (Or.inl ?_))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 5 =>
      have ht : t = 5 := Fin.ext htv; subst ht
      have hr4p : 1 <= r 4 := by have := hpre 4; simp at this; exact this
      have hs4p : 1 <= s 4 := by omega
      refine Exists.intro 5 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_Y1 s 5 fig3_pre_5 hs4p) (Or.inl ?_))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 6 =>
      have ht : t = 6 := Fin.ext htv; subst ht
      have hr4p : 1 <= r 4 := by have := hpre 4; simp at this; exact this
      have hs4p : 1 <= s 4 := by omega
      refine Exists.intro 6 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_Y1 s 6 fig3_pre_6 hs4p) (Or.inl ?_))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 7 =>
      have ht : t = 7 := Fin.ext htv; subst ht
      have hs5 : 1 <= s 5 := by have := hpre 5; simp at this; omega
      refine Exists.intro 7 (Exists.intro _ (And.intro rfl (And.intro (fig3_fire_Y2 s hs5) (Or.inl ?_))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | _ + 8 => exact False.elim (by have := t.isLt; omega)

/-- Transfer property under symmetric `fig3Cond1 s r`. -/
theorem fig3_cond1_symm_transfer {r s : MS 6} (hc1 : fig3Cond1 s r) (t : Fin 8)
    (hpre : msLe (fig3RSimNotResBisimNet.pre t) r) :
    Exists fun u : Fin 8 => Exists fun s' : MS 6 =>
      fig3RSimNotResBisimNet.label u = fig3RSimNotResBisimNet.label t /\
      fires fig3RSimNotResBisimNet s u s' /\
      fig3BisimRel (fireResult fig3RSimNotResBisimNet r t) s' := by
  have hs0 := hc1.1; have hr4 := hc1.2.1; have h1 := hc1.2.2.1
  have h2 := hc1.2.2.2.1; have h3 := hc1.2.2.2.2.1; have h5 := hc1.2.2.2.2.2
  match htv : t.val with
  | 0 =>
      have ht : t = 0 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0p : 1 <= s 0 := by omega
      refine Exists.intro 0 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X1 s 0 fig3_pre_0 hs0p) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 1 =>
      have ht : t = 1 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0p : 1 <= s 0 := by omega
      refine Exists.intro 1 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X1 s 1 fig3_pre_1 hs0p) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 2 =>
      have ht : t = 2 := Fin.ext htv; subst ht
      have hs1 : 1 <= s 1 := by have := hpre 1; simp at this; omega
      refine Exists.intro 2 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X2 s hs1) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 3 =>
      have ht : t = 3 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0p : 1 <= s 0 := by omega
      refine Exists.intro 3 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X1 s 3 fig3_pre_3 hs0p) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 4 =>
      have ht : t = 4 := Fin.ext htv; subst ht
      have hs2 : 1 <= s 2 := by have := hpre 2; simp at this; omega
      have hs3 : 1 <= s 3 := by have := hpre 3; simp at this; omega
      refine Exists.intro 4 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X3Z s hs2 hs3) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | 5 =>
      have ht : t = 5 := Fin.ext htv; subst ht
      by_cases hs4 : 1 <= s 4
      . refine Exists.intro 5 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_Y1 s 5 fig3_pre_5 hs4) (Or.inr (Or.inl ?_)))))
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
          simp [fireResult, msAdd, msSub] <;> omega
      . have hr4eq : r 4 = 1 := by have := hpre 4; simp at this; omega
        have hs0p : 1 <= s 0 := by omega
        refine Exists.intro 0 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 0 fig3_pre_0 hs0p) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 6 =>
      have ht : t = 6 := Fin.ext htv; subst ht
      by_cases hs4 : 1 <= s 4
      . refine Exists.intro 6 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_Y1 s 6 fig3_pre_6 hs4) (Or.inr (Or.inl ?_)))))
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
          simp [fireResult, msAdd, msSub] <;> omega
      . have hr4eq : r 4 = 1 := by have := hpre 4; simp at this; omega
        have hs0p : 1 <= s 0 := by omega
        refine Exists.intro 1 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 1 fig3_pre_1 hs0p) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 7 =>
      have ht : t = 7 := Fin.ext htv; subst ht
      have hs5 : 1 <= s 5 := by have := hpre 5; simp at this; omega
      refine Exists.intro 7 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_Y2 s hs5) (Or.inr (Or.inl ?_)))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
        simp [fireResult, msAdd, msSub] <;> omega
  | _ + 8 => exact False.elim (by have := t.isLt; omega)

/-- Transfer property under `fig3Cond2 r s`. -/
theorem fig3_cond2_transfer {r s : MS 6} (hc2 : fig3Cond2 r s) (t : Fin 8)
    (hpre : msLe (fig3RSimNotResBisimNet.pre t) r) :
    Exists fun u : Fin 8 => Exists fun s' : MS 6 =>
      fig3RSimNotResBisimNet.label u = fig3RSimNotResBisimNet.label t /\
      fires fig3RSimNotResBisimNet s u s' /\
      fig3BisimRel (fireResult fig3RSimNotResBisimNet r t) s' := by
  have h0 := hc2.1; have h4 := hc2.2.1; have hsum := hc2.2.2
  match htv : t.val with
  | 0 =>
      have ht : t = 0 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0 : 1 <= s 0 := by omega
      refine Exists.intro 0 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X1 s 0 fig3_pre_0 hs0) (Or.inr (Or.inr ?_)))))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 1 =>
      have ht : t = 1 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0 : 1 <= s 0 := by omega
      refine Exists.intro 1 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_X1 s 1 fig3_pre_1 hs0) (Or.inr (Or.inr ?_)))))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 3 =>
      have ht : t = 3 := Fin.ext htv; subst ht
      have hr0 : 1 <= r 0 := by have := hpre 0; simp at this; exact this
      have hs0 : 1 <= s 0 := by omega
      by_cases hlt : r 2 < r 3
      . refine Exists.intro 1 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 1 fig3_pre_1 hs0) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
      . refine Exists.intro 0 (Exists.intro _
          (And.intro rfl (And.intro (fig3_fire_X1 s 0 fig3_pre_0 hs0) (Or.inr (Or.inr ?_)))))
        refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 5 =>
      have ht : t = 5 := Fin.ext htv; subst ht
      have hr4 : 1 <= r 4 := by have := hpre 4; simp at this; exact this
      have hs4 : 1 <= s 4 := by omega
      refine Exists.intro 5 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_Y1 s 5 fig3_pre_5 hs4) (Or.inr (Or.inr ?_)))))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 6 =>
      have ht : t = 6 := Fin.ext htv; subst ht
      have hr4 : 1 <= r 4 := by have := hpre 4; simp at this; exact this
      have hs4 : 1 <= s 4 := by omega
      refine Exists.intro 6 (Exists.intro _
        (And.intro rfl (And.intro (fig3_fire_Y1 s 6 fig3_pre_6 hs4) (Or.inr (Or.inr ?_)))))
      refine And.intro ?_ (And.intro ?_ ?_) <;> simp [fireResult, msAdd, msSub] <;> omega
  | 2 =>
      have ht : t = 2 := Fin.ext htv; subst ht
      have hr1 : 1 <= r 1 := by have := hpre 1; simp at this; exact this
      match fig3_cond2_b_step (fireResult fig3RSimNotResBisimNet r 2) s
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega) with
      | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hc2'))) =>
        exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (Or.inr (Or.inr hc2')))))
  | 4 =>
      have ht : t = 4 := Fin.ext htv; subst ht
      have hr2 : 1 <= r 2 := by have := hpre 2; simp at this; exact this
      have hr3 : 1 <= r 3 := by have := hpre 3; simp at this; exact this
      match fig3_cond2_b_step (fireResult fig3RSimNotResBisimNet r 4) s
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega) with
      | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hc2'))) =>
        exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (Or.inr (Or.inr hc2')))))
  | 7 =>
      have ht : t = 7 := Fin.ext htv; subst ht
      have hr5 : 1 <= r 5 := by have := hpre 5; simp at this; exact this
      match fig3_cond2_b_step (fireResult fig3RSimNotResBisimNet r 7) s
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega)
          (by simp [fireResult, msAdd, msSub]; omega) with
      | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu hc2'))) =>
        exact Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfu (Or.inr (Or.inr hc2')))))
  | _ + 8 => exact False.elim (by have := t.isLt; omega)

/-- Witness for `Fig. 3`: `{X1} approx {Y1}` in `fig3RSimNotResBisimNet`. -/
theorem fig3_resourceSimilar_X1_Y1 :
    ResourceSimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) := by
  have hsym : forall r s : MS 6, fig3BisimRel r s -> fig3BisimRel s r := by
    intro r s h
    rcases h with hc1 | hc1s | hc2
    . exact Or.inr (Or.inl hc1)
    . exact Or.inl hc1s
    . refine Or.inr (Or.inr (And.intro hc2.1.symm (And.intro hc2.2.1.symm hc2.2.2.symm)))
  have htr : TransferProp fig3RSimNotResBisimNet fig3BisimRel fig3BisimRel := by
    intro r s hrs t r' hf
    rw [hf.2]
    rcases hrs with hc1 | hc1s | hc2
    . exact fig3_cond1_transfer hc1 t hf.1
    . exact fig3_cond1_symm_transfer hc1s t hf.1
    . exact fig3_cond2_transfer hc2 t hf.1
  have hbis : IsBisimulation fig3RSimNotResBisimNet fig3BisimRel := by
    refine And.intro htr ?_
    intro s r hsr t s' hf
    match htr s r (hsym r s hsr) t s' hf with
    | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu hr'))) =>
      exact Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfu (hsym _ _ hr'))))
  intro w
  refine Exists.intro fig3BisimRel (And.intro hbis (Or.inl ?_))
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
    simp [msAdd] <;> omega

/-- Witness for `Fig. 3`: `{X1} simeq_1 {Y1}`. -/
theorem fig3_stratResBisim1_X1_Y1 :
    StratResBisim fig3RSimNotResBisimNet 1 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) :=
  (stratResBisimB_eq_true_iff fig3RSimNotResBisimNet 1 _ _).mp (by decide)

/-- Witness for `Fig. 3`: `{X1}` and `{Y1}` are not `2`-stratified resource bisimilar. -/
theorem fig3_not_stratResBisim2_X1_Y1 :
    Not (StratResBisim fig3RSimNotResBisimNet 2 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) := by
  intro h
  have hb := (stratResBisimB_eq_true_iff fig3RSimNotResBisimNet 2 _ _).mpr h
  contradiction

/-- Witness for `Fig. 3`: `{X1}` and `{Y1}` are not resource bisimilar (`eqLev = 1`). -/
theorem fig3_not_resourceBisimilar_X1_Y1 :
    Not (ResourceBisimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) := by
  intro h
  exact fig3_not_stratResBisim2_X1_Y1
    ((prop3_7_resourceBisimilar_iff_forall_strat fig3RSimNotResBisimNet _ _).mp h 2)

/-- `Theorem 1(3)` (`Thm 3.8(3)`): there exists a labeled Petri net with `simeq != approx`. -/
theorem thm3_8_3_exists_rbisim_ne_rsim :
    Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
      Exists fun r : MS d => Exists fun s : MS d =>
        ResourceSimilar N r s /\ Not (ResourceBisimilar N r s) :=
  Exists.intro 6 (Exists.intro 8 (Exists.intro fig3RSimNotResBisimNet
    (Exists.intro (vec6 1 0 0 0 0 0) (Exists.intro (vec6 0 0 0 0 1 0)
      (And.intro fig3_resourceSimilar_X1_Y1 fig3_not_resourceBisimilar_X1_Y1)))))

/-- `Fig. 4` communication-free Petri net (`Example 2`): places `X, Y, Z`; actions `0=a, 1=b`. -/
def fig4CommFreeNet : PetriNet 3 4 Nat where
  pre := fun t =>
    match t.val with
    | 0 => vec3 1 0 0
    | 1 => vec3 0 1 0
    | 2 => vec3 0 0 1
    | _ => vec3 0 0 1
  post := fun _ => vec3 0 0 0
  label := fun t =>
    match t.val with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | _ => 1

/-- `Fig. 4` is a communication-free Petri net (`|pre(t)| <= 1`). -/
theorem fig4_isCommFree : IsCommFree fig4CommFreeNet := by
  intro t
  match t with
  | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk 3 _ =>
      simp [fig4CommFreeNet, msCard, sumFin, vec3]

/-- Stratified basis contrast on `Fig. 4`: `{Z} simeq_1 {Z, Z}` holds while `{Z} simeq_2 {Z, Z}` fails. -/
theorem fig4_stratResBisim1_vs_2_contrast :
    StratResBisim fig4CommFreeNet 1 (vec3 0 0 1) (vec3 0 0 2) /\
    Not (StratResBisim fig4CommFreeNet 2 (vec3 0 0 1) (vec3 0 0 2)) := by
  constructor
  . exact (stratResBisimB_eq_true_iff fig4CommFreeNet 1 _ _).mp (by decide)
  . intro h
    have hb := (stratResBisimB_eq_true_iff fig4CommFreeNet 2 _ _).mpr h
    contradiction

end PNP.LomazovaBJ22

