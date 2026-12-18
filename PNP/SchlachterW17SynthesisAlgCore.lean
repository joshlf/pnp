/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchlachterW17PetriRegionsCore
import PNP.SchlachterW17HyperMTSCore

/-!
# k-Bounded Petri Net Synthesis Algorithm from Hyper-MTS (`Algorithm 1`, `Lemmas 15-19`)

This module formalizes the goal-oriented `k`-bounded Petri net synthesis algorithm (`RealiseMTS`)
of Schlachter and Wimmel (CONCUR 2017, LIPIcs Vol. 85 Art. 6, Sections 5-6) together with
its termination, soundness, completeness, and decidability theorems:

1. Constructive `isKBoundedB` reflection and choice-free injective `relCard` monotonicity.
2. Fast BFS/relaxation unique deterministic homomorphism finder `findDetHom` (`Lemma 2`).
3. Unimplemented hyper-must obligation extractor `unimplementedMust` and state-edge extension
   `addStateEdge` / `expandMTS` preserving total reachability (`Algorithm 1`, lines 4-8, 12-19).
4. Over-approximation branching `pnApprox` using `SN_k` (`Theorem 11`) and minimal expansions
   (`minExpansions`), plus fuel-bounded `recurseFuel` and total `realiseMTS`.
5. Explicit constructive `(Nat, Nat)` lexicographic measure (`algMeasurePair` / `algMeasureNat`)
   proving `Lemmas 15-18` (with explicit `k`-boundedness hypothesis in `Lemma 18`) and
   `Corollary 19`.
-/

set_option autoImplicit false

namespace PNP.SchlachterW17

open PNP.Huet80AbstractRewritingCore
open PNP.LomazovaBJ22
open Net

/-! ## Section 1: Constructive Helpers, `isKBoundedB`, and Choice-Free `relCard` Bounds -/

/-- Exhaustive enumeration of all boolean functions `Fin n -> Bool`. -/
def allBoolFuns : (n : Nat) -> List (Fin n -> Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      let prev := allBoolFuns n
      (prev.map (fun g => Fin.cases false g)) ++ (prev.map (fun g => Fin.cases true g))

/-- Length of `allBoolFuns n` is `2 ^ n`. -/
theorem allBoolFuns_length (n : Nat) : (allBoolFuns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [allBoolFuns, List.length_append, List.length_map, ih]
      rw [Nat.pow_succ, Nat.mul_two]

/-- Every boolean function `f : Fin n -> Bool` appears in `allBoolFuns n`. -/
theorem mem_allBoolFuns : (n : Nat) -> (f : Fin n -> Bool) -> Membership.mem (allBoolFuns n) f
  | 0, f => by
      simp only [allBoolFuns, List.mem_singleton]
      exact funext fun i => Fin.elim0 i
  | n + 1, f => by
      have heq : f = Fin.cases (f 0) (fun i => f i.succ) :=
        funext fun i => by cases i using Fin.cases <;> rfl
      have htail := mem_allBoolFuns n (fun i => f i.succ)
      simp only [allBoolFuns, List.mem_append, List.mem_map]
      cases h0 : f 0 with
      | false =>
          refine Or.inl (Exists.intro (fun i => f i.succ) (And.intro htail ?_))
          rw [<- h0]; exact heq.symm
      | true =>
          refine Or.inr (Exists.intro (fun i => f i.succ) (And.intro htail ?_))
          rw [<- h0]; exact heq.symm

/-- Constant-length `flatMap` length identity. -/
theorem list_flatMap_length_const {alpha beta : Type} (xs : List alpha) (f : alpha -> List beta)
    (c : Nat) (h : forall x, Membership.mem xs x -> (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx := h x (List.mem_cons_self)
      have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hx, hrest]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Explicit closed-form count of `allProfiles k numAct`. -/
def allProfilesCount (k numAct : Nat) : Nat :=
  (k + 1) * ((k + 2) * (k + 1)) ^ numAct

/-- Exact length of `allArcMaps k numAct`. -/
theorem allArcMaps_length (k numAct : Nat) :
    (allArcMaps k numAct).length = ((k + 2) * (k + 1)) ^ numAct := by
  induction numAct with
  | zero => rfl
  | succ n ih =>
      unfold allArcMaps
      rw [list_flatMap_length_const (List.finRange (k + 2)) _ ((k + 1) * (((k + 2) * (k + 1)) ^ n))]
      . rw [List.length_finRange, <- Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (((k + 2) * (k + 1)) ^ n)]
      . intro pr _
        rw [list_flatMap_length_const (List.finRange (k + 1)) _ (((k + 2) * (k + 1)) ^ n)]
        . rw [List.length_finRange]
        . intro po _; rw [List.length_map, ih]

/-- Exact length of `allProfiles k numAct` equals `allProfilesCount k numAct`. -/
theorem allProfiles_length (k numAct : Nat) :
    (allProfiles k numAct).length = allProfilesCount k numAct := by
  unfold allProfiles allProfilesCount
  rw [list_flatMap_length_const (List.finRange (k + 1)) _ (((k + 2) * (k + 1)) ^ numAct)]
  . rw [List.length_finRange]
  . intro iv _; rw [List.length_map, allArcMaps_length]

/-- Option-propagating `flatMap` over a list, returning `none` if any branch returns `none`. -/
def flatMapOption {alpha beta : Type} (f : alpha -> Option (List beta)) :
    List alpha -> Option (List beta)
  | [] => some []
  | x :: xs =>
      match f x, flatMapOption f xs with
      | some ys, some zs => some (ys ++ zs)
      | _, _ => none

/-- Membership specification when `flatMapOption` succeeds with `some out`. -/
theorem mem_flatMapOption {alpha beta : Type} (f : alpha -> Option (List beta))
    (xs : List alpha) {out : List beta} (hsome : flatMapOption f xs = some out) (y : beta) :
    Membership.mem out y <->
      Exists fun x => Membership.mem xs x /\ Exists fun ys => f x = some ys /\ Membership.mem ys y := by
  induction xs generalizing out with
  | nil =>
      simp only [flatMapOption, Option.some.injEq] at hsome
      subst hsome
      exact Iff.intro (fun hy => by cases hy) (fun h => by cases h with | intro _ hx => cases hx.1)
  | cons x rest ih =>
      simp only [flatMapOption] at hsome
      cases hx : f x with
      | none => rw [hx] at hsome; simp at hsome
      | some ys =>
          rw [hx] at hsome
          cases hr : flatMapOption f rest with
          | none => rw [hr] at hsome; simp at hsome
          | some zs =>
              rw [hr] at hsome
              simp only [Option.some.injEq] at hsome
              subst hsome
              rw [List.mem_append, ih hr]
              constructor
              . intro hmem
                cases hmem with
                | inl hy => exact Exists.intro x (And.intro (List.mem_cons_self)
                    (Exists.intro ys (And.intro hx hy)))
                | inr hz =>
                    cases hz with | intro w hw =>
                      exact Exists.intro w (And.intro (List.mem_cons_of_mem x hw.1) hw.2)
              . intro hex
                cases hex with | intro w hw =>
                  cases hw.2 with | intro ws hws =>
                    cases List.mem_cons.mp hw.1 with
                    | inl hweq =>
                        subst hweq; rw [hx] at hws; simp only [Option.some.injEq] at hws
                        exact Or.inl (by rw [hws.1]; exact hws.2)
                    | inr hwrest =>
                        exact Or.inr (Exists.intro w (And.intro hwrest (Exists.intro ws hws)))

/-- Monotonicity of `flatMapOption` under pointwise agreement on `some` branches. -/
theorem flatMapOption_mono {alpha beta : Type} (f g : alpha -> Option (List beta))
    (xs : List alpha)
    (hmono : forall x ys, Membership.mem xs x -> f x = some ys -> g x = some ys)
    {out : List beta} (hsome : flatMapOption f xs = some out) :
    flatMapOption g xs = some out := by
  induction xs generalizing out with
  | nil => exact hsome
  | cons x rest ih =>
      simp only [flatMapOption] at hsome
      cases hx : f x with
      | none => rw [hx] at hsome; simp at hsome
      | some ys =>
          rw [hx] at hsome
          cases hr : flatMapOption f rest with
          | none => rw [hr] at hsome; simp at hsome
          | some zs =>
              rw [hr] at hsome; simp only [Option.some.injEq] at hsome; subst hsome
              have hgx := hmono x ys (List.mem_cons_self) hx
              have hgr := ih (fun w ws hw => hmono w ws (List.mem_cons_of_mem x hw)) hr
              simp only [flatMapOption, hgx, hgr]

/-- Existence of a `some` result for `flatMapOption` when every branch succeeds. -/
theorem flatMapOption_exists_some {alpha beta : Type} (f : alpha -> Option (List beta))
    (xs : List alpha) (hall : forall x, Membership.mem xs x -> Exists fun ys => f x = some ys) :
    Exists fun out => flatMapOption f xs = some out := by
  induction xs with
  | nil => exact Exists.intro [] rfl
  | cons x rest ih =>
      cases hall x (List.mem_cons_self) with | intro ys hys =>
        cases ih (fun w hw => hall w (List.mem_cons_of_mem x hw)) with | intro zs hzs =>
          exact Exists.intro (ys ++ zs) (by simp only [flatMapOption, hys, hzs])

/-- Remove every occurrence of `x` from `xs` using decidable equality (choice-free). -/
def eraseAll {alpha : Type} [DecidableEq alpha] (x : alpha) (xs : List alpha) : List alpha :=
  xs.filter (fun y => !decide (y = x))

/-- Membership iff for `eraseAll`. -/
theorem mem_eraseAll_iff {alpha : Type} [DecidableEq alpha] (x z : alpha) (xs : List alpha) :
    Membership.mem (eraseAll x xs) z <-> Membership.mem xs z /\ Not (z = x) := by
  unfold eraseAll
  rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Removing an existing element from a list strictly shrinks its length. -/
theorem length_eraseAll_lt {alpha : Type} [DecidableEq alpha] {x : alpha} {xs : List alpha}
    (hm : Membership.mem xs x) : (eraseAll x xs).length < xs.length := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
      unfold eraseAll
      simp only [List.filter_cons, Bool.not_eq_true']
      cases hy : decide (y = x) with
      | true =>
          simp only [List.length_cons]
          exact Nat.lt_succ_of_le (List.Sublist.length_le List.filter_sublist)
      | false =>
          have hxy : Not (y = x) := fun h => by rw [decide_eq_true h] at hy; cases hy
          cases List.mem_cons.mp hm with
          | inl heq => exact False.elim (hxy heq.symm)
          | inr hys =>
              simp only [ite_true, List.length_cons]
              exact Nat.succ_lt_succ (ih hys)

/-- Choice-free subset cardinality inequality for duplicate-free lists. -/
theorem nodup_length_le_subset_choiceFree {alpha : Type} [DecidableEq alpha]
    (xs ys : List alpha) (hnd : xs.Nodup)
    (hsub : forall x, Membership.mem xs x -> Membership.mem ys x) :
    xs.length <= ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hx_in_ys := hsub x (List.mem_cons_self)
      have hrest_sub : forall z, Membership.mem rest z -> Membership.mem (eraseAll x ys) z :=
        fun z hz =>
          (mem_eraseAll_iff x z ys).mpr (And.intro (hsub z (List.mem_cons_of_mem x hz))
            (fun hzx => hnd_cons.1 (by rw [<- hzx]; exact hz)))
      have hle := ih (eraseAll x ys) hnd_cons.2 hrest_sub
      exact Nat.le_trans (Nat.succ_le_succ hle) (length_eraseAll_lt hx_in_ys)

/-- Under a left-invertible map `f : Fin nA -> Fin nC`, `relCard` does not decrease along `imageRel f`. -/
theorem relCard_le_imageRel_of_leftInv {nA nC nM : Nat}
    (f : Fin nA -> Fin nC) (g : Fin nC -> Fin nA) (hleft : forall q, g (f q) = q)
    (R : StateRel nA nM) :
    relCard nA nM R <= relCard nC nM (imageRel f R) := by
  let mapped := (canonRel nA nM R).map (fun p => (f p.1, p.2))
  have hnodup_all : (allStatePairs nA nM).Nodup := by
    unfold allStatePairs
    clear mapped
    have hnd : forall (qs : List (Fin nA)), qs.Nodup ->
        (qs.flatMap (fun q => (List.finRange nM).map (fun s => (q, s)))).Nodup := by
      intro qs hqs
      induction qs with
      | nil => simp
      | cons q rest ih =>
          have hqsc := List.nodup_cons.mp hqs
          rw [List.flatMap_cons, List.nodup_append]
          refine And.intro ?_ (And.intro (ih hqsc.2) ?_)
          . exact nodup_map_inj (fun s1 s2 h => (Prod.mk.inj h).2) (List.nodup_finRange nM)
          . intro a ha b hb heq
            rw [List.mem_map] at ha
            rw [List.mem_flatMap] at hb
            cases ha with | intro s1 hs1 => cases hb with | intro q2 hq2 =>
              have hq2m := hq2.2
              rw [List.mem_map] at hq2m
              cases hq2m with | intro s2 hs2 =>
                subst heq
                have h1 := congrArg Prod.fst (hs1.2.trans hs2.2.symm)
                dsimp only at h1
                rw [h1] at hqsc
                exact hqsc.1 hq2.1
    exact hnd (List.finRange nA) (List.nodup_finRange nA)
  have hnodup_canon : (canonRel nA nM R).Nodup := by
    unfold canonRel; exact hnodup_all.filter _
  have hnodup_mapped : mapped.Nodup := by
    refine nodup_map_inj (f := fun p : Prod (Fin nA) (Fin nM) => (f p.1, p.2))
      (fun p1 p2 heq => ?_) hnodup_canon
    have hf1 := congrArg g (Prod.mk.inj heq).1
    rw [hleft p1.1, hleft p2.1] at hf1
    exact Prod.ext hf1 (Prod.mk.inj heq).2
  have hsub : forall p, Membership.mem mapped p -> Membership.mem (canonRel nC nM (imageRel f R)) p := by
    intro p hp
    rw [List.mem_map] at hp
    cases hp with | intro p0 hp0 =>
      have hm0 := (mem_canonRel_iff nA nM R p0).mp hp0.1
      rw [<- hp0.2]
      exact (mem_canonRel_iff nC nM (imageRel f R) (f p0.1, p0.2)).mpr
        ((mem_imageRel_iff f R (f p0.1) p0.2).mpr (Exists.intro p0.1 (And.intro rfl hm0)))
  have hle := nodup_length_le_subset_choiceFree mapped (canonRel nC nM (imageRel f R)) hnodup_mapped hsub
  simpa [mapped, relCard] using hle

/-- Strict `relCard` increase under a left-invertible embedding and a fresh target pair. -/
theorem relCard_lt_of_leftInv_newPair {nA nC nM : Nat}
    {f : Fin nA -> Fin nC} (g : Fin nC -> Fin nA) (hleft : forall q, g (f q) = q)
    {R_A : StateRel nA nM} {R_C : StateRel nC nM}
    (hsub : RelSubset (imageRel f R_A) R_C)
    (hnew : Exists fun p : Prod (Fin nC) (Fin nM) =>
      Membership.mem R_C p /\ Not (Membership.mem (imageRel f R_A) p)) :
    relCard nA nM R_A < relCard nC nM R_C := by
  have hle := relCard_le_imageRel_of_leftInv f g hleft R_A
  have hstrict : RelStrictSub (imageRel f R_A) R_C := And.intro hsub (fun hback => by
    cases hnew with | intro p hp => exact hp.2 (hback p.1 p.2 hp.1))
  exact Nat.lt_of_le_of_lt hle (relCard_lt_of_strictSub hstrict)

/-- Constructive boolean decision test for `N.IsKBounded k`. -/
def Net.isKBoundedB {P numAct : Nat} (N : Net P numAct) (k : Nat) : Bool :=
  match bfsMarkings N k ((k + 1) ^ P + 1) with
  | none => false
  | some ms =>
      ms.all (fun m => (List.finRange numAct).all (fun t =>
        !N.enabledB m t || isBoundedMarkingB P k (N.fireResult m t)))

/-- Exact boolean reflection for `Net.isKBoundedB N k = true <-> N.IsKBounded k`. -/
theorem Net.isKBoundedB_eq_true_iff {P numAct : Nat} (N : Net P numAct) (k : Nat) :
    N.isKBoundedB k = true <-> N.IsKBounded k := by
  constructor
  . intro hb
    unfold Net.isKBoundedB at hb
    cases hm : bfsMarkings N k ((k + 1) ^ P + 1) with
    | none => rw [hm] at hb; simp at hb
    | some ms =>
        rw [hm] at hb
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
        unfold bfsMarkings isBoundedMarkingB at hm
        cases hinit : decide (IsBoundedMarking P k N.init) with
        | false => rw [hinit] at hm; simp at hm
        | true =>
            rw [hinit] at hm; simp only [ite_true] at hm
            have hinv := bfsLoop_sound N k ((k + 1) ^ P + 1) [N.init] [N.init]
              (bfsInv_base N k (of_decide_eq_true hinit)) hm
            have hcov : forall M : MS P, N.Reachable M -> Membership.mem ms M := fun M hM => by
              induction hM with
              | refl =>
                  cases hinv.head_init with | intro rest hrest =>
                    rw [hrest]; exact List.mem_cons_self
              | @tail M1 M2 _ hs ih =>
                  cases hs with | intro t ht =>
                    have hall := hb M1 ih t (List.mem_finRange t)
                    cases hen : N.enabledB M1 t with
                    | false =>
                        have het := (N.enabledB_eq_true_iff M1 t).mpr ht.1
                        rw [het] at hen; cases hen
                    | true =>
                        have hbm : IsBoundedMarking P k (N.fireResult M1 t) := by
                          cases hall with
                          | inl hf => rw [hen] at hf; cases hf
                          | inr hok => exact of_decide_eq_true hok
                        rw [ht.2]
                        exact hinv.expanded_closed M1 ih (fun hnot => by cases hnot) t ht.1 hbm
            intro M hM p
            exact (hinv.all_valid M (hcov M hM)).2 p
  . intro hkb
    have hinv := bfsExactList_inv N k hkb
    have hinitB : IsBoundedMarking P k N.init := fun p => hkb N.init (RedStar.refl N.init) p
    have hlt : (k + 1) ^ P < ([N.init] : List (MS P)).length + ((k + 1) ^ P + 1) := by
      simp only [List.length_singleton]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ 1)
    cases bfsLoop_terminates N k ((k + 1) ^ P + 1) [N.init] [N.init]
        (bfsInv_base N k hinitB) hlt with
    | intro ms hms =>
        have hsound := bfsLoop_sound N k ((k + 1) ^ P + 1) [N.init] [N.init]
          (bfsInv_base N k hinitB) hms
        have hbm : bfsMarkings N k ((k + 1) ^ P + 1) = some ms := by
          unfold bfsMarkings isBoundedMarkingB; rw [decide_eq_true hinitB]; simp [hms]
        unfold Net.isKBoundedB
        rw [hbm]
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro m hm t _
        cases hen : N.enabledB m t with
        | false => exact Or.inl rfl
        | true =>
            have hreach : N.Reachable (N.fireResult m t) :=
              RedStar.tail (hsound.all_valid m hm).1
                (Exists.intro t (And.intro ((N.enabledB_eq_true_iff m t).mp hen) rfl))
            exact Or.inr (decide_eq_true (fun p => hkb _ hreach p))

/-- Build a reachability graph from a marking list when non-empty. -/
def rgOfNetList {P numAct : Nat} (N : Net P numAct) (ms : List (MS P)) : FinLTS numAct :=
  match h : ms.length with
  | 0 => trivialLTS numAct
  | _ + 1 => buildRGFromList N ms (by rw [h]; exact Nat.zero_lt_succ _)

/-- Computable `k`-bounded reachability graph builder without `IsKBounded` proof dependency. -/
def rgOfNetRaw {P numAct : Nat} (N : Net P numAct) (k : Nat) : FinLTS numAct :=
  match bfsMarkings N k ((k + 1) ^ P + 1) with
  | none => trivialLTS numAct
  | some ms => rgOfNetList N ms

/-- Whenever `N` is `k`-bounded, `rgOfNetRaw N k` is isomorphic to `rgOfNet N k hkb`. -/
theorem rgOfNetRaw_iso_rgOfNet {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (hkb : N.IsKBounded k) : FinLTS.LTSIso (rgOfNetRaw N k) (Net.rgOfNet N k hkb) := by
  have hinitB : IsBoundedMarking P k N.init := fun p => hkb N.init (RedStar.refl N.init) p
  have hlt : (k + 1) ^ P < ([N.init] : List (MS P)).length + ((k + 1) ^ P + 1) := by
    simp only [List.length_singleton]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ 1)
  cases bfsLoop_terminates N k ((k + 1) ^ P + 1) [N.init] [N.init]
      (bfsInv_base N k hinitB) hlt with
  | intro ms hms =>
      have hsound := bfsLoop_sound N k ((k + 1) ^ P + 1) [N.init] [N.init]
        (bfsInv_base N k hinitB) hms
      have hbm : bfsMarkings N k ((k + 1) ^ P + 1) = some ms := by
        unfold bfsMarkings isBoundedMarkingB; rw [decide_eq_true hinitB]; simp [hms]
      cases hsound.head_init with | intro rest hrest =>
        have hlen : 0 < ms.length := by rw [hrest]; exact Nat.zero_lt_succ _
        have heq_raw : rgOfNetRaw N k = rgOfNetList N ms := by
          unfold rgOfNetRaw; rw [hbm]
        rw [heq_raw]
        have hrg1 : Exists fun mark : Fin (rgOfNetList N ms).numStates -> MS P =>
            IsReachGraph N (rgOfNetList N ms) mark := by
          cases hm : ms with
          | nil => rw [hm] at hlen; cases hlen
          | cons m0 mrest =>
              have hcons : rgOfNetList N (m0 :: mrest) =
                  buildRGFromList N (m0 :: mrest) (by simp) := by
                unfold rgOfNetList; rfl
              rw [hcons]
              exact Exists.intro _ (buildRGFromList_isReachGraph hkb (by rw [<- hm]; exact hsound) (by simp))
        cases hrg1 with | intro mark hmark => exact isReachGraph_unique_iso hmark (Net.rgOfNet_isReachGraph N k hkb)

/-- Upper bound on the state count of `Net.rgOfNet N k hkb` for any `P`-place `k`-bounded net. -/
theorem rgOfNet_numStates_le {P numAct : Nat} (N : Net P numAct) (k : Nat)
    (hkb : N.IsKBounded k) : (Net.rgOfNet N k hkb).numStates <= (k + 1) ^ P := by
  have hinv := bfsExactList_inv N k hkb
  have heq : (Net.rgOfNet N k hkb).numStates = (bfsExactList N k).length := rfl
  rw [heq]
  have hle := nodup_length_le_subset_choiceFree (bfsExactList N k) (allBoundedMarkings P k) hinv.nodup
    (fun m hm => mem_allBoundedMarkings (hinv.all_valid m hm).2)
  rw [allBoundedMarkings_length] at hle
  exact hle

/-! ## Section 2: Unique Deterministic Homomorphism Finder (`findDetHom`) -/

/-- Computable boolean check for `FinLTS.LTSHom A B f`. -/
def isLTSHomB {numAct : Nat} (A B : FinLTS numAct) (f : Fin A.numStates -> Fin B.numStates) : Bool :=
  decide (f A.init = B.init) &&
    (List.finRange A.numStates).all (fun q =>
      (List.finRange numAct).all (fun a =>
        (List.finRange A.numStates).all (fun q' =>
          !A.edge q a q' || B.edge (f q) a (f q'))))

/-- Boolean reflection for `isLTSHomB A B f = true <-> FinLTS.LTSHom A B f`. -/
theorem isLTSHomB_eq_true_iff {numAct : Nat} (A B : FinLTS numAct)
    (f : Fin A.numStates -> Fin B.numStates) :
    isLTSHomB A B f = true <-> FinLTS.LTSHom A B f := by
  unfold isLTSHomB FinLTS.LTSHom
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  . intro h
    refine And.intro h.1 (fun q a q' hs => ?_)
    cases h.2 q (List.mem_finRange q) a (List.mem_finRange a) q' (List.mem_finRange q') with
    | inl hf => have hst : A.edge q a q' = true := hs; rw [hst] at hf; cases hf
    | inr hok => exact hok
  . intro h
    refine And.intro h.1 (fun q _ a _ q' _ => ?_)
    cases hed : A.edge q a q' with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h.2 q a q' hed)

/-- One relaxation step extending partial assignment `assign` along edges of `A` into `B`. -/
def relaxHomStep {numAct : Nat} (A B : FinLTS numAct)
    (assign : Fin A.numStates -> Option (Fin B.numStates)) :
    Fin A.numStates -> Option (Fin B.numStates) :=
  fun q' =>
    match assign q' with
    | some b' => some b'
    | none =>
        (List.finRange A.numStates).findSome? (fun q =>
          match assign q with
          | none => none
          | some b =>
              (List.finRange numAct).findSome? (fun a =>
                if A.edge q a q' then
                  (List.finRange B.numStates).find? (fun b' => B.edge b a b')
                else none))

/-- Iterate a step function `n` times from an initial value. -/
def iterN {alpha : Type} (f : alpha -> alpha) : Nat -> alpha -> alpha
  | 0, x => x
  | n + 1, x => f (iterN f n x)

/-- Fast BFS/relaxation algorithm computing a homomorphism `A -> B` when `A` is totally
reachable and `B` is deterministic (`Lemma 2`). -/
def findDetHom {numAct : Nat} (A B : FinLTS numAct) :
    Option (Fin A.numStates -> Fin B.numStates) :=
  let assign0 : Fin A.numStates -> Option (Fin B.numStates) :=
    fun q => if decide (q = A.init) then some B.init else none
  let finalAssign := iterN (relaxHomStep A B) A.numStates assign0
  if (List.finRange A.numStates).all (fun q => (finalAssign q).isSome) then
    let f : Fin A.numStates -> Fin B.numStates := fun q => (finalAssign q).getD B.init
    if isLTSHomB A B f then some f else none
  else none

/-- Soundness of `findDetHom`: any returned map is an LTS homomorphism `A -> B`. -/
theorem findDetHom_sound {numAct : Nat} {A B : FinLTS numAct}
    {f : Fin A.numStates -> Fin B.numStates} (hsome : findDetHom A B = some f) :
    FinLTS.LTSHom A B f := by
  unfold findDetHom at hsome
  dsimp only at hsome
  cases hall : (List.finRange A.numStates).all
      (fun q => (iterN (relaxHomStep A B) A.numStates
        (fun q0 => if decide (q0 = A.init) then some B.init else none) q).isSome) with
  | false => rw [hall] at hsome; simp at hsome
  | true =>
      rw [hall] at hsome; simp only [ite_true] at hsome
      cases hhom : isLTSHomB A B _ with
      | false => rw [hhom] at hsome; simp at hsome
      | true =>
          rw [hhom] at hsome; simp only [ite_true, Option.some.injEq] at hsome
          subst hsome
          exact (isLTSHomB_eq_true_iff A B _).mp hhom

/-- Completeness of `findDetHom`: when `A` is totally reachable, `B` is deterministic, and `f0` is
a homomorphism `A -> B`, `findDetHom A B` returns `some f0`. -/
theorem findDetHom_complete {numAct : Nat} {A B : FinLTS numAct}
    (hAtr : A.TotallyReachable) (hBdet : B.Deterministic)
    {f0 : Fin A.numStates -> Fin B.numStates} (hf0 : FinLTS.LTSHom A B f0) :
    findDetHom A B = some f0 := by
  let assign0 : Fin A.numStates -> Option (Fin B.numStates) :=
    fun q => if decide (q = A.init) then some B.init else none
  have step_inv : forall (assign : Fin A.numStates -> Option (Fin B.numStates)),
      (forall q b, assign q = some b -> b = f0 q) ->
      forall q' b', relaxHomStep A B assign q' = some b' -> b' = f0 q' := by
    intro assign hinv q' b' hstep
    unfold relaxHomStep at hstep
    cases hcur : assign q' with
    | some v => rw [hcur] at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact hinv q' v hcur
    | none =>
        rw [hcur] at hstep
        have hq := list_findSome?_some_mem hstep
        cases hq with | intro q hq_spec =>
          have hq_res := hq_spec.2
          cases hq_val : assign q with
          | none => rw [hq_val] at hq_res; simp at hq_res
          | some b =>
              rw [hq_val] at hq_res
              have hb_eq : b = f0 q := hinv q b hq_val
              have ha := list_findSome?_some_mem hq_res
              cases ha with | intro a ha_spec =>
                have ha_res := ha_spec.2
                cases hed : A.edge q a q' with
                | false => rw [hed] at ha_res; simp at ha_res
                | true =>
                    rw [hed] at ha_res
                    have hpred := (list_find?_some_mem_pred ha_res).2
                    have hb1 : B.Step (f0 q) a b' := by rw [<- hb_eq]; exact hpred
                    have hb2 : B.Step (f0 q) a (f0 q') := hf0.2 q a q' hed
                    exact hBdet (f0 q) a b' (f0 q') hb1 hb2
  have step_reach : forall (n : Nat) (assign : Fin A.numStates -> Option (Fin B.numStates)),
      (forall q b, assign q = some b -> b = f0 q) ->
      (forall q, FinLTS.reachN A n q = true -> assign q = some (f0 q)) ->
      forall q', FinLTS.reachN A (n + 1) q' = true -> relaxHomStep A B assign q' = some (f0 q') := by
    intro n assign hinv hreach q' hnext
    simp only [FinLTS.reachN, FinLTS.reachStep, Bool.or_eq_true, list_any_eq_true_iff, Bool.and_eq_true] at hnext
    cases hnext with
    | inl hold =>
        unfold relaxHomStep
        rw [hreach q' hold]
    | inr hex =>
        cases hex with | intro q hq =>
          cases hq.2.2 with | intro a ha =>
            have hq_val := hreach q hq.2.1
            have hstep_inv := step_inv assign hinv q'
            unfold relaxHomStep
            cases hcur : assign q' with
            | some v => exact congrArg some (hinv q' v hcur)
            | none =>
                cases hfs : (List.finRange A.numStates).findSome? (fun q1 =>
                    match assign q1 with
                    | none => none
                    | some b =>
                        (List.finRange numAct).findSome? (fun a1 =>
                          if A.edge q1 a1 q' then
                            (List.finRange B.numStates).find? (fun b' => B.edge b a1 b')
                          else none)) with
                | some b' => exact congrArg some (hstep_inv b' (by simp [relaxHomStep, hcur, hfs]))
                | none =>
                    exfalso
                    have hq_none := list_findSome?_eq_none hfs q (List.mem_finRange q)
                    rw [hq_val] at hq_none
                    have ha_none := list_findSome?_eq_none hq_none a (List.mem_finRange a)
                    have hed : A.edge q a q' = true := ha.2
                    rw [hed] at ha_none; simp only [ite_true] at ha_none
                    have hb_bad := List.find?_eq_none.mp ha_none (f0 q') (List.mem_finRange (f0 q'))
                    have hstB : B.edge (f0 q) a (f0 q') = true := hf0.2 q a q' ha.2
                    rw [hstB] at hb_bad; exact hb_bad rfl
  have hinv_iter : forall n,
      (forall q b, iterN (relaxHomStep A B) n assign0 q = some b -> b = f0 q) /\
      (forall q, FinLTS.reachN A n q = true -> iterN (relaxHomStep A B) n assign0 q = some (f0 q)) := by
    intro n
    induction n with
    | zero =>
        refine And.intro ?_ ?_
        . intro q b hq
          dsimp only [iterN, assign0] at hq
          cases hd : decide (q = A.init) with
          | false => rw [hd] at hq; simp at hq
          | true =>
              rw [hd] at hq; simp only [ite_true, Option.some.injEq] at hq
              have hqi : q = A.init := of_decide_eq_true hd
              rw [hqi, hf0.1]; exact hq.symm
        . intro q hq
          simp only [FinLTS.reachN, decide_eq_true_eq] at hq
          dsimp only [iterN, assign0]
          rw [hq, decide_eq_true rfl]; simp only [ite_true]; exact congrArg some hf0.1.symm
    | succ k ih =>
        refine And.intro (fun q b hq => ?_) (fun q hq => ?_)
        . exact step_inv _ ih.1 q b hq
        . exact step_reach k _ ih.1 ih.2 q hq
  have hfinal : forall q, iterN (relaxHomStep A B) A.numStates assign0 q = some (f0 q) :=
    fun q => (hinv_iter A.numStates).2 q ((FinLTS.totallyReachable_iff_reachN A).mp hAtr q)
  have hsome_all : (List.finRange A.numStates).all
      (fun q => (iterN (relaxHomStep A B) A.numStates assign0 q).isSome) = true := by
    rw [List.all_eq_true]; intro q _; rw [hfinal q]; rfl
  have hfun_eq : (fun q => (iterN (relaxHomStep A B) A.numStates assign0 q).getD B.init) = f0 :=
    funext fun q => by rw [hfinal q]; rfl
  have hhom_true : isLTSHomB A B f0 = true := (isLTSHomB_eq_true_iff A B f0).mpr hf0
  unfold findDetHom
  change (if (List.finRange A.numStates).all
      (fun q => (iterN (relaxHomStep A B) A.numStates assign0 q).isSome) then
    let f := fun q => (iterN (relaxHomStep A B) A.numStates assign0 q).getD B.init
    if isLTSHomB A B f then some f else none
    else none) = some f0
  rw [hsome_all]; simp only [ite_true, hfun_eq, hhom_true]

/-! ## Section 3: Unimplemented Must Obligations, `Expand`, and `PNApprox` (`Algorithm 1`) -/

/-- Type of a must-hyper-edge obligation `(q, D)` attached to state `q : Fin nA`. -/
abbrev MustOblig (nA numAct nM : Nat) : Type :=
  Prod (Fin nA) (List (Prod (Fin numAct) (Fin nM)))

/-- Extract all unimplemented hyper-must obligations `m` (`Algorithm 1`, lines 5-8). -/
def unimplementedMust {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) : List (MustOblig A.numStates numAct M.numStates) :=
  (canonRel A.numStates M.numStates R).flatMap (fun qs =>
    ((M.mustEdges qs.2).filter (fun D =>
      !(D.any (fun p =>
        (List.finRange A.numStates).any (fun q' =>
          A.edge qs.1 p.1 q' && hasRelPair R q' p.2))))).map (fun D => (qs.1, D)))

/-- Emptiness of `unimplementedMust A M R` is equivalent to `MustSatisfied A M R`. -/
theorem unimplementedMust_eq_nil_iff {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates) :
    unimplementedMust A M R = [] <-> MustSatisfied A M R := by
  have hmem : forall oblig, Membership.mem (unimplementedMust A M R) oblig <->
      Exists fun s => Membership.mem R (oblig.1, s) /\ M.Must s oblig.2 /\
        forall p q', Membership.mem oblig.2 p -> A.Step oblig.1 p.1 q' -> Not (Membership.mem R (q', p.2)) := by
    intro oblig
    unfold unimplementedMust
    rw [List.mem_flatMap]
    constructor
    . intro h
      cases h with | intro qs hqs =>
        rw [List.mem_map] at hqs
        cases hqs.2 with | intro D hD =>
          rw [List.mem_filter, Bool.not_eq_true'] at hD
          have hmemR := (mem_canonRel_iff A.numStates M.numStates R qs).mp hqs.1
          have heq : (qs.1, D) = oblig := hD.2
          cases heq
          refine Exists.intro qs.2 (And.intro hmemR (And.intro hD.1.1 (fun p q' hp hst hmemR' => ?_)))
          have ht : D.any (fun p0 => (List.finRange A.numStates).any
              (fun q1 => A.edge qs.1 p0.1 q1 && hasRelPair R q1 p0.2)) = true :=
            (list_any_eq_true_iff _ _).mpr (Exists.intro p (And.intro hp
              ((list_any_eq_true_iff _ _).mpr (Exists.intro q' (And.intro (List.mem_finRange q')
                ((Bool.and_eq_true _ _).mpr (And.intro hst ((hasRelPair_eq_true_iff R q' p.2).mpr hmemR'))))))))
          rw [ht] at hD; cases hD.1.2
    . intro h
      cases h with | intro s hs =>
        refine Exists.intro (oblig.1, s) (And.intro ((mem_canonRel_iff _ _ R _).mpr hs.1) ?_)
        rw [List.mem_map]
        refine Exists.intro oblig.2 (And.intro (List.mem_filter.mpr (And.intro hs.2.1 ?_)) rfl)
        rw [Bool.not_eq_true']
        cases hbad : oblig.2.any (fun p0 => (List.finRange A.numStates).any
            (fun q1 => A.edge oblig.1 p0.1 q1 && hasRelPair R q1 p0.2)) with
        | false => rfl
        | true =>
            exfalso
            cases (list_any_eq_true_iff _ _).mp hbad with | intro p hp =>
              cases (list_any_eq_true_iff _ _).mp hp.2 with | intro q' hq' =>
                have hst := (Bool.and_eq_true _ _).mp hq'.2
                exact hs.2.2 p q' hp.1 hst.1 ((hasRelPair_eq_true_iff R q' p.2).mp hst.2)
  constructor
  . intro hnil q s D hR hMust
    cases hex : D.any (fun p => (List.finRange A.numStates).any
        (fun q' => A.edge q p.1 q' && hasRelPair R q' p.2)) with
    | true =>
        cases (list_any_eq_true_iff _ _).mp hex with | intro p hp =>
          cases (list_any_eq_true_iff _ _).mp hp.2 with | intro q' hq' =>
            have hst := (Bool.and_eq_true _ _).mp hq'.2
            exact Exists.intro p (And.intro hp.1 (Exists.intro q'
              (And.intro hst.1 ((hasRelPair_eq_true_iff R q' p.2).mp hst.2))))
    | false =>
        exfalso
        have hin := (hmem (q, D)).mpr (Exists.intro s (And.intro hR (And.intro hMust (fun p q' hp hst hmR => by
          have ht : D.any (fun p0 => (List.finRange A.numStates).any
              (fun q1 => A.edge q p0.1 q1 && hasRelPair R q1 p0.2)) = true :=
            (list_any_eq_true_iff _ _).mpr (Exists.intro p (And.intro hp
              ((list_any_eq_true_iff _ _).mpr (Exists.intro q' (And.intro (List.mem_finRange q')
                ((Bool.and_eq_true _ _).mpr (And.intro hst ((hasRelPair_eq_true_iff R q' p.2).mpr hmR))))))))
          rw [ht] at hex; cases hex))))
        rw [hnil] at hin; cases hin
  . intro hsat
    cases hu : unimplementedMust A M R with
    | nil => rfl
    | cons oblig _ =>
        exfalso
        have hin := (hmem oblig).mp (by rw [hu]; exact List.mem_cons_self)
        cases hin with | intro s hs =>
          cases hsat oblig.1 s oblig.2 hs.1 hs.2.1 with | intro p hp =>
            cases hp.2 with | intro q' hq' => exact hs.2.2 p q' hp.1 hq'.1 hq'.2

/-- Membership specification extracted from `unimplementedMust A M R`. -/
theorem mem_unimplementedMust_spec {numAct : Nat} {A : FinLTS numAct} {M : HMTS numAct}
    {R : StateRel A.numStates M.numStates} {oblig : MustOblig A.numStates numAct M.numStates}
    (hm : Membership.mem (unimplementedMust A M R) oblig) :
    Exists fun s => Membership.mem R (oblig.1, s) /\ M.Must s oblig.2 /\
      forall p q', Membership.mem oblig.2 p -> A.Step oblig.1 p.1 q' -> Not (Membership.mem R (q', p.2)) := by
  unfold unimplementedMust at hm
  rw [List.mem_flatMap] at hm
  cases hm with | intro qs hqs =>
    rw [List.mem_map] at hqs
    cases hqs.2 with | intro D hD =>
      rw [List.mem_filter, Bool.not_eq_true'] at hD
      have hmemR := (mem_canonRel_iff A.numStates M.numStates R qs).mp hqs.1
      have heq : (qs.1, D) = oblig := hD.2
      cases heq
      refine Exists.intro qs.2 (And.intro hmemR (And.intro hD.1.1 (fun p q' hp hst hmR => ?_)))
      have ht : D.any (fun p0 => (List.finRange A.numStates).any
          (fun q1 => A.edge qs.1 p0.1 q1 && hasRelPair R q1 p0.2)) = true :=
        (list_any_eq_true_iff _ _).mpr (Exists.intro p (And.intro hp
          ((list_any_eq_true_iff _ _).mpr (Exists.intro q' (And.intro (List.mem_finRange q')
            ((Bool.and_eq_true _ _).mpr (And.intro hst ((hasRelPair_eq_true_iff R q' p.2).mpr hmR))))))))
      rw [ht] at hD; cases hD.1.2

/-- Add one fresh sink state `Fin.last A.numStates` with single incoming edge `(q.castSucc, a, last)`. -/
def addStateEdge {numAct : Nat} (A : FinLTS numAct) (q : Fin A.numStates) (a : Fin numAct) :
    FinLTS numAct where
  numStates := A.numStates + 1
  init := A.init.castSucc
  edge x act y :=
    Fin.lastCases
      (fun _ _ => false)
      (fun x0 act' y' =>
        Fin.lastCases
          (decide (x0 = q) && decide (act' = a))
          (fun y0 => A.edge x0 act' y0)
          y')
      x act y

/-- Canonical embedding `Fin.castSucc` is an LTS homomorphism `A -> addStateEdge A q a`. -/
theorem addStateEdge_castHom {numAct : Nat} (A : FinLTS numAct) (q : Fin A.numStates)
    (a : Fin numAct) : FinLTS.LTSHom A (addStateEdge A q a) Fin.castSucc := by
  refine And.intro rfl (fun x act y hs => ?_)
  dsimp only [FinLTS.Step, addStateEdge]
  rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact hs

/-- The newly added edge `(q.castSucc, a, Fin.last A.numStates)` holds in `addStateEdge A q a`. -/
theorem addStateEdge_newStep {numAct : Nat} (A : FinLTS numAct) (q : Fin A.numStates)
    (a : Fin numAct) :
    (addStateEdge A q a).Step q.castSucc a (Fin.last A.numStates) := by
  dsimp only [FinLTS.Step, addStateEdge]
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]
  simp

/-- Adding a reachable edge preserves total reachability. -/
theorem addStateEdge_totallyReachable {numAct : Nat} (A : FinLTS numAct) (q : Fin A.numStates)
    (a : Fin numAct) (hAtr : A.TotallyReachable) : (addStateEdge A q a).TotallyReachable := by
  have hlift : forall x : Fin A.numStates,
      (addStateEdge A q a).Reachable A.init.castSucc x.castSucc := fun x => by
    induction hAtr x with
    | refl => exact RedStar.refl _
    | tail _ hstep ih =>
        cases hstep with | intro act ha =>
          exact RedStar.tail ih (Exists.intro act ((addStateEdge_castHom A q a).2 _ act _ ha))
  intro y
  cases y using Fin.lastCases with
  | last =>
      exact RedStar.tail (hlift q) (Exists.intro a (addStateEdge_newStep A q a))
  | cast i => exact hlift i

/-- Extending a homomorphism `f : A -> B` by mapping the fresh state to `b_new`. -/
theorem addStateEdge_extendHom {numAct : Nat} {A B : FinLTS numAct} {q : Fin A.numStates}
    {a : Fin numAct} {f : Fin A.numStates -> Fin B.numStates} (hf : FinLTS.LTSHom A B f)
    {b_new : Fin B.numStates} (hstep : B.Step (f q) a b_new) :
    FinLTS.LTSHom (addStateEdge A q a) B (Fin.lastCases b_new f) := by
  refine And.intro (by dsimp only [addStateEdge]; rw [Fin.lastCases_castSucc]; exact hf.1) ?_
  intro x act y hed
  dsimp only [FinLTS.Step, addStateEdge] at hed
  cases x using Fin.lastCases with
  | last =>
      rw [Fin.lastCases_last] at hed; cases hed
  | cast x0 =>
      rw [Fin.lastCases_castSucc] at hed
      cases y using Fin.lastCases with
      | last =>
          rw [Fin.lastCases_last] at hed
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hed
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hed.1, hed.2]
          exact hstep
      | cast y0 =>
          rw [Fin.lastCases_castSucc] at hed
          simp only [Fin.lastCases_castSucc]
          exact hf.2 x0 act y0 hed

/-- Intermediate candidate maintained during `Expand` over an original `(A, R_A)`. -/
structure ExpandCand (numAct nA nM : Nat) where
  -- Current expanded LTS.
  lts : FinLTS numAct
  -- Current relation between `lts` states and `M` states.
  rel : StateRel lts.numStates nM
  -- Homomorphism embedding the original `nA` states into `lts`.
  emb : Fin nA -> Fin lts.numStates

/-- Single expansion step resolving one must-hyper-edge obligation `(q, D)`. -/
def expandStep {numAct nA : Nat} (M : HMTS numAct) (oblig : MustOblig nA numAct M.numStates)
    (cand : ExpandCand numAct nA M.numStates) : List (ExpandCand numAct nA M.numStates) :=
  oblig.2.map (fun br =>
    let lts' := addStateEdge cand.lts (cand.emb oblig.1) br.1
    let rCast := cand.rel.map (fun p => (p.1.castSucc, p.2))
    let rel' := relInsert rCast (Fin.last cand.lts.numStates, br.2)
    ExpandCand.mk lts' rel' (fun i => (cand.emb i).castSucc))

/-- Iterative expansion across a list of unimplemented obligations. -/
def expandLoop {numAct nA : Nat} (M : HMTS numAct) :
    List (MustOblig nA numAct M.numStates) -> List (ExpandCand numAct nA M.numStates) ->
    List (ExpandCand numAct nA M.numStates)
  | [], acc => acc
  | oblig :: rest, acc => expandLoop M rest (acc.flatMap (expandStep M oblig))

/-- Top-level `Expand(A, R_A, m)` (`Algorithm 1`, lines 12-19). -/
def expandMTS {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R : StateRel A.numStates M.numStates)
    (ms : List (MustOblig A.numStates numAct M.numStates)) :
    List (ExpandCand numAct A.numStates M.numStates) :=
  expandLoop M ms [ExpandCand.mk A R id]

/-- Loop invariant for `expandLoop`: total reachability, homomorphism, extended `R_A`, and
resolution of all previously processed obligations. -/
structure ExpandLoopInv {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R_A : StateRel A.numStates M.numStates)
    (done : List (MustOblig A.numStates numAct M.numStates))
    (cand : ExpandCand numAct A.numStates M.numStates) : Prop where
  tr : cand.lts.TotallyReachable
  hom : FinLTS.LTSHom A cand.lts cand.emb
  ext : RelSubset (imageRel cand.emb R_A) cand.rel
  solved : forall oblig, Membership.mem done oblig ->
    Exists fun br => Membership.mem oblig.2 br /\
      Exists fun q' => cand.lts.Step (cand.emb oblig.1) br.1 q' /\ Membership.mem cand.rel (q', br.2)

/-- Preservation of `ExpandLoopInv` across one `expandStep`. -/
theorem expandStep_preserves {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R_A : StateRel A.numStates M.numStates)
    (done : List (MustOblig A.numStates numAct M.numStates))
    (oblig : MustOblig A.numStates numAct M.numStates)
    (cand cand' : ExpandCand numAct A.numStates M.numStates)
    (hinv : ExpandLoopInv A M R_A done cand)
    (hmem : Membership.mem (expandStep M oblig cand) cand') :
    ExpandLoopInv A M R_A (oblig :: done) cand' := by
  unfold expandStep at hmem
  rw [List.mem_map] at hmem
  cases hmem with | intro br hbr =>
    have hce := hbr.2.symm
    subst hce
    have hcastHom := addStateEdge_castHom cand.lts (cand.emb oblig.1) br.1
    refine ExpandLoopInv.mk
      (addStateEdge_totallyReachable cand.lts (cand.emb oblig.1) br.1 hinv.tr)
      (And.intro (by dsimp only [addStateEdge]; exact congrArg Fin.castSucc hinv.hom.1)
        (fun x act y hs => hcastHom.2 (cand.emb x) act (cand.emb y) (hinv.hom.2 x act y hs))) ?_ ?_
    . intro q' s' hq'
      cases (mem_imageRel_iff (fun i => (cand.emb i).castSucc) R_A q' s').mp hq' with
      | intro q0 hq0 =>
          have hmem_cand : Membership.mem cand.rel (cand.emb q0, s') :=
            hinv.ext (cand.emb q0) s'
              ((mem_imageRel_iff cand.emb R_A (cand.emb q0) s').mpr
                (Exists.intro q0 (And.intro rfl hq0.2)))
          have hmem_cast : Membership.mem (cand.rel.map (fun p => (p.1.castSucc, p.2)))
              ((cand.emb q0).castSucc, s') :=
            List.mem_map.mpr (Exists.intro (cand.emb q0, s') (And.intro hmem_cand rfl))
          rw [<- hq0.1]
          exact relSubset_relInsert _ _ _ _ hmem_cast
    . intro ob hob
      cases List.mem_cons.mp hob with
      | inl heq =>
          subst heq
          refine Exists.intro br (And.intro hbr.1 (Exists.intro (Fin.last cand.lts.numStates)
            (And.intro (addStateEdge_newStep cand.lts (cand.emb ob.1) br.1) ?_)))
          exact (mem_relInsert_iff _ _ _).mpr (Or.inl rfl)
      | inr hdone =>
          cases hinv.solved ob hdone with | intro br0 hbr0 =>
            cases hbr0.2 with | intro q' hq' =>
              refine Exists.intro br0 (And.intro hbr0.1 (Exists.intro q'.castSucc
                (And.intro (hcastHom.2 (cand.emb ob.1) br0.1 q' hq'.1) ?_)))
              exact relSubset_relInsert _ _ _ _
                (List.mem_map.mpr (Exists.intro (q', br0.2) (And.intro hq'.2 rfl)))

/-- Soundness of `expandMTS`: every output satisfies `ExpandLoopInv` for all obligations in `ms`. -/
theorem expandMTS_sound {numAct : Nat} (A : FinLTS numAct) (M : HMTS numAct)
    (R_A : StateRel A.numStates M.numStates) (hAtr : A.TotallyReachable)
    (ms : List (MustOblig A.numStates numAct M.numStates))
    (cand : ExpandCand numAct A.numStates M.numStates)
    (hmem : Membership.mem (expandMTS A M R_A ms) cand) :
    ExpandLoopInv A M R_A ms cand := by
  have hgen : forall (rem done : List (MustOblig A.numStates numAct M.numStates))
      (acc : List (ExpandCand numAct A.numStates M.numStates)),
      (forall c, Membership.mem acc c -> ExpandLoopInv A M R_A done c) ->
      forall c', Membership.mem (expandLoop M rem acc) c' ->
        Exists fun perm => (forall ob, Membership.mem (rem ++ done) ob -> Membership.mem perm ob) /\
          ExpandLoopInv A M R_A perm c' := by
    intro rem
    induction rem with
    | nil =>
        intro done acc hacc c' hc'
        exact Exists.intro done (And.intro (fun _ h => h) (hacc c' hc'))
    | cons ob rest ih =>
        intro done acc hacc c' hc'
        unfold expandLoop at hc'
        have hstep_all : forall c2, Membership.mem (acc.flatMap (expandStep M ob)) c2 ->
            ExpandLoopInv A M R_A (ob :: done) c2 := by
          intro c2 hc2
          rw [List.mem_flatMap] at hc2
          cases hc2 with | intro c1 hc1 =>
            exact expandStep_preserves A M R_A done ob c1 c2 (hacc c1 hc1.1) hc1.2
        cases ih (ob :: done) (acc.flatMap (expandStep M ob)) hstep_all c' hc' with
        | intro perm hperm =>
            refine Exists.intro perm (And.intro (fun x hx => hperm.1 x ?_) hperm.2)
            rw [List.mem_append] at hx
            cases hx with
            | inl hxr =>
                cases List.mem_cons.mp hxr with
                | inl heq => subst heq; exact List.mem_append.mpr (Or.inr (List.mem_cons_self))
                | inr hrest => exact List.mem_append.mpr (Or.inl hrest)
            | inr hxd => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem ob hxd))
  have hbase : forall c, Membership.mem [ExpandCand.mk A R_A id] c -> ExpandLoopInv A M R_A [] c := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ExpandLoopInv.mk hAtr (FinLTS.ltsHom_id A) (fun q s hm => by
      cases (mem_imageRel_iff id R_A q s).mp hm with | intro q0 hq0 =>
        rw [<- hq0.1]; exact hq0.2) (fun _ h => by cases h)
  cases hgen ms [] [ExpandCand.mk A R_A id] hbase cand hmem with
  | intro perm hperm =>
      exact ExpandLoopInv.mk hperm.2.tr hperm.2.hom hperm.2.ext
        (fun ob hob => hperm.2.solved ob (hperm.1 ob (List.mem_append.mpr (Or.inl hob))))

/-- Completeness of `expandMTS` (`Lemma 18`, part 1): any `(A, R_A) <= (RG, R_N)` where `RG |= M`
survives in `expandMTS A M R_A ms`. -/
theorem expandMTS_complete {numAct : Nat} (A RG : FinLTS numAct) (M : HMTS numAct)
    (R_A : StateRel A.numStates M.numStates) (R_N : StateRel RG.numStates M.numStates)
    (himpl : IsImplRel RG M R_N)
    (f0 : Fin A.numStates -> Fin RG.numStates) (hf0 : FinLTS.LTSHom A RG f0)
    (hsub0 : RelSubset (imageRel f0 R_A) R_N)
    (ms : List (MustOblig A.numStates numAct M.numStates))
    (hms_valid : forall ob, Membership.mem ms ob ->
      Exists fun s => Membership.mem R_A (ob.1, s) /\ M.Must s ob.2) :
    Exists fun cand : ExpandCand numAct A.numStates M.numStates =>
      Membership.mem (expandMTS A M R_A ms) cand /\
      Exists fun fB : Fin cand.lts.numStates -> Fin RG.numStates =>
        FinLTS.LTSHom cand.lts RG fB /\ RelSubset (imageRel fB cand.rel) R_N := by
  have hgen : forall (rem : List (MustOblig A.numStates numAct M.numStates))
      (acc : List (ExpandCand numAct A.numStates M.numStates)),
      (forall ob, Membership.mem rem ob -> Exists fun s => Membership.mem R_A (ob.1, s) /\ M.Must s ob.2) ->
      (Exists fun c => Membership.mem acc c /\
        Exists fun f : Fin c.lts.numStates -> Fin RG.numStates =>
          FinLTS.LTSHom c.lts RG f /\ RelSubset (imageRel f c.rel) R_N /\
          (forall q, f (c.emb q) = f0 q)) ->
      Exists fun cand => Membership.mem (expandLoop M rem acc) cand /\
        Exists fun fB : Fin cand.lts.numStates -> Fin RG.numStates =>
          FinLTS.LTSHom cand.lts RG fB /\ RelSubset (imageRel fB cand.rel) R_N := by
    intro rem
    induction rem with
    | nil =>
        intro acc _ hex
        cases hex with | intro c hc => cases hc.2 with | intro f hf =>
          exact Exists.intro c (And.intro hc.1 (Exists.intro f (And.intro hf.1 hf.2.1)))
    | cons ob rest ih =>
        intro acc hrem hex
        apply ih (acc.flatMap (expandStep M ob)) (fun o ho => hrem o (List.mem_cons_of_mem ob ho))
        cases hex with | intro c hc => cases hc.2 with | intro f hf =>
          cases hrem ob (List.mem_cons_self) with | intro s hs =>
            have hRN_s : Membership.mem R_N (f0 ob.1, s) :=
              hsub0 (f0 ob.1) s ((mem_imageRel_iff f0 R_A (f0 ob.1) s).mpr (Exists.intro ob.1 (And.intro rfl hs.1)))
            cases himpl.2 (f0 ob.1) s ob.2 hRN_s hs.2 with | intro br hbr =>
              cases hbr.2 with | intro m' hm' =>
                let c' := ExpandCand.mk
                  (addStateEdge c.lts (c.emb ob.1) br.1)
                  (relInsert (c.rel.map (fun p => (p.1.castSucc, p.2))) (Fin.last c.lts.numStates, br.2))
                  (fun i => (c.emb i).castSucc)
                have hc'_mem : Membership.mem (acc.flatMap (expandStep M ob)) c' := by
                  rw [List.mem_flatMap]
                  exact Exists.intro c (And.intro hc.1 (List.mem_map.mpr (Exists.intro br (And.intro hbr.1 rfl))))
                have hstep_f : RG.Step (f (c.emb ob.1)) br.1 m' := by
                  rw [hf.2.2 ob.1]; exact hm'.1
                let f' : Fin c'.lts.numStates -> Fin RG.numStates := Fin.lastCases m' f
                refine Exists.intro c' (And.intro hc'_mem (Exists.intro f' (And.intro
                  (addStateEdge_extendHom hf.1 hstep_f) (And.intro ?_ ?_))))
                . intro qrg s' hqrg
                  cases (mem_imageRel_iff f' c'.rel qrg s').mp hqrg with | intro q' hq' =>
                    cases (mem_relInsert_iff _ _ _).mp hq'.2 with
                    | inl heq =>
                        have hfq : q' = Fin.last c.lts.numStates := congrArg Prod.fst heq
                        have hsq : s' = br.2 := congrArg Prod.snd heq
                        rw [<- hq'.1, hfq, hsq]
                        dsimp only [c', f']; rw [Fin.lastCases_last]
                        exact hm'.2
                    | inr hold =>
                        rw [List.mem_map] at hold
                        cases hold with | intro p hp =>
                          have hfq : q' = p.1.castSucc := congrArg Prod.fst hp.2.symm
                          have hsq : s' = p.2 := congrArg Prod.snd hp.2.symm
                          rw [<- hq'.1, hfq, hsq]
                          dsimp only [c', f']; rw [Fin.lastCases_castSucc]
                          exact hf.2.1 (f p.1) p.2
                            ((mem_imageRel_iff f c.rel (f p.1) p.2).mpr (Exists.intro p.1 (And.intro rfl hp.1)))
                . intro q
                  dsimp only [c', f']; rw [Fin.lastCases_castSucc]; exact hf.2.2 q
  refine hgen ms [ExpandCand.mk A R_A id] hms_valid ?_
  exact Exists.intro (ExpandCand.mk A R_A id)
    (And.intro (List.mem_singleton_self _) (Exists.intro f0 (And.intro hf0 (And.intro hsub0 (fun _ => rfl)))))

/-- Candidate pair `(A, R_A)` produced by `PNApprox` / `RealiseMTS`. -/
abbrev SynthCand (numAct nM : Nat) : Type :=
  Sigma fun A : FinLTS numAct => StateRel A.numStates nM

/-- `PNApprox(k, B, R_B, M)` (`Algorithm 1`, lines 20-26): compute `C = RG(SN_k(B))`,
unique homomorphism `f : B -> C`, and minimal expansion relations above `f(R_B)`. -/
def pnApprox {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (B : FinLTS numAct) (R_B : StateRel B.numStates M.numStates) :
    List (SynthCand numAct M.numStates) :=
  let C := Net.rgOfNet (snNet B k) k (lem10_sn_kBounded B hk)
  match findDetHom B C with
  | none => []
  | some f => (minExpansions C M (imageRel f R_B)).map (fun R_C => Sigma.mk C R_C)

/-- Soundness of `pnApprox`: when `B` is totally reachable, every output `(C, R_C)` comes from
`C = RG(SN_k(B))`, is `k`-bounded solvable, totally reachable, deterministic, is an expansion
relation extending `f(R_B)`, and satisfies `B <= C` via `findDetHom`. -/
theorem pnApprox_sound {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {B : FinLTS numAct} {R_B : StateRel B.numStates M.numStates}
    {cand : SynthCand numAct M.numStates} (hm : Membership.mem (pnApprox k hk M B R_B) cand) :
    Exists fun f : Fin B.numStates -> Fin cand.1.numStates =>
      FinLTS.LTSHom B cand.1 f /\
      RelSubset (imageRel f R_B) cand.2 /\
      IsKBoundedSolvable cand.1 k /\
      cand.1.TotallyReachable /\
      cand.1.Deterministic /\
      IsExpansionRel cand.1 M cand.2 /\
      cand.1.numStates <= (k + 1) ^ allProfilesCount k numAct := by
  unfold pnApprox at hm
  dsimp only at hm
  cases hhom : findDetHom B (Net.rgOfNet (snNet B k) k (lem10_sn_kBounded B hk)) with
  | none => rw [hhom] at hm; simp at hm
  | some f =>
      rw [hhom] at hm
      simp only [List.mem_map] at hm
      cases hm with | intro R_C hRC =>
        let hsn := lem10_sn_kBounded B hk
        let C := Net.rgOfNet (snNet B k) k hsn
        have heqc : Sigma.mk C R_C = cand := hRC.2
        cases heqc
        have hf_hom := findDetHom_sound hhom
        have hmin := minExpansions_sound C M (imageRel f R_B) R_C hRC.1
        have hrgC := Net.rgOfNet_isReachGraph (snNet B k) k hsn
        have hprop := lem5_rg_properties hrgC
        have hsolv : IsKBoundedSolvable C k :=
          Exists.intro _ (Exists.intro (snNet B k) (Exists.intro hsn
            (Exists.intro id (Exists.intro id (And.intro (FinLTS.ltsHom_id C)
              (And.intro (FinLTS.ltsHom_id C) (And.intro (fun _ => rfl) (fun _ => rfl))))))))
        have hst : C.numStates <= (k + 1) ^ allProfilesCount k numAct := by
          cases lem6_finite_kBounded_rgs hk (snNet B k) hsn with | intro mask hmask =>
            cases hmask with | intro hkb' hiso =>
              rw [FinLTS.ltsIso_numStates_eq hiso, <- allProfiles_length k numAct]
              exact rgOfNet_numStates_le (netOfMask k numAct mask) k hkb'
        exact Exists.intro f (And.intro hf_hom (And.intro hmin.2
          (And.intro hsolv (And.intro hprop.1 (And.intro hprop.2 (And.intro hmin.1 hst))))))

/-! ## Section 4: `recurseFuel`, `realiseMTS`, and Constructive `(Nat, Nat)` Termination (`Lemma 15`) -/

/-- Fuel-bounded recursive synthesis core (`Algorithm 1`, lines 4-11). -/
def recurseFuel {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct) :
    Nat -> (A : FinLTS numAct) -> StateRel A.numStates M.numStates ->
    Option (List (SynthCand numAct M.numStates))
  | 0, _, _ => none
  | fuel + 1, A, R_A =>
      let m := unimplementedMust A M R_A
      if m.isEmpty then some [Sigma.mk A R_A]
      else
        flatMapOption (fun ec =>
          flatMapOption (fun cr => recurseFuel k hk M fuel cr.1 cr.2)
            (pnApprox k hk M ec.lts ec.rel))
          (expandMTS A M R_A m)

/-- Monotonicity of `recurseFuel` with respect to increasing `fuel`. -/
theorem recurseFuel_mono {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {f1 f2 : Nat} (hle : f1 <= f2)
    {A : FinLTS numAct} {R_A : StateRel A.numStates M.numStates}
    {out : List (SynthCand numAct M.numStates)}
    (hsome : recurseFuel k hk M f1 A R_A = some out) :
    recurseFuel k hk M f2 A R_A = some out := by
  induction f1 generalizing f2 A R_A out with
  | zero => simp [recurseFuel] at hsome
  | succ n1 ih =>
      cases f2 with
      | zero => exact False.elim (Nat.not_lt_zero _ hle)
      | succ n2 =>
          have hle' := Nat.le_of_succ_le_succ hle
          simp only [recurseFuel] at hsome; simp only [recurseFuel]
          cases hm : (unimplementedMust A M R_A).isEmpty with
          | true =>
              rw [hm] at hsome; simp only [ite_true] at hsome; simp only [ite_true]; exact hsome
          | false =>
              rw [hm] at hsome
              simp only [Bool.false_eq_true, ite_false] at hsome
              simp only [Bool.false_eq_true, ite_false]
              refine flatMapOption_mono _ _ (expandMTS A M R_A (unimplementedMust A M R_A))
                (fun ec res _ hres => ?_) hsome
              exact flatMapOption_mono _ _ (pnApprox k hk M ec.lts ec.rel)
                (fun cr cres _ hcres => ih hle' hcres) hres

/-- Any two terminating runs of `recurseFuel` from the same state agree identically. -/
theorem recurseFuel_agree_of_some {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {f1 f2 : Nat} {A : FinLTS numAct} {R_A : StateRel A.numStates M.numStates}
    {out1 out2 : List (SynthCand numAct M.numStates)}
    (h1 : recurseFuel k hk M f1 A R_A = some out1)
    (h2 : recurseFuel k hk M f2 A R_A = some out2) : out1 = out2 := by
  have hm1 := recurseFuel_mono k hk M (Nat.le_max_left f1 f2) h1
  have hm2 := recurseFuel_mono k hk M (Nat.le_max_right f1 f2) h2
  rw [hm1] at hm2
  exact Option.some.inj hm2

/-- Helper predicate testing if mask `mask`'s canonical net is `k`-bounded and embeds `A`. -/
def maskAboveB (k numAct : Nat) (A : FinLTS numAct)
    (mask : Fin (allProfiles k numAct).length -> Bool) : Bool :=
  (netOfMask k numAct mask).isKBoundedB k &&
    decide (FinLTS.LTSLeq A (rgOfNetRaw (netOfMask k numAct mask) k))

/-- First measure component: number of `k`-bounded canonical reachability graphs above `A`. -/
def aboveMaskCount (k numAct : Nat) (A : FinLTS numAct) : Nat :=
  ((allBoolFuns (allProfiles k numAct).length).filter (maskAboveB k numAct A)).length

/-- Upper bound `aboveMaskCount k numAct A <= 2 ^ allProfilesCount k numAct`. -/
theorem aboveMaskCount_le (k numAct : Nat) (A : FinLTS numAct) :
    aboveMaskCount k numAct A <= 2 ^ allProfilesCount k numAct := by
  unfold aboveMaskCount
  have hle : ((allBoolFuns (allProfiles k numAct).length).filter (maskAboveB k numAct A)).length <=
      (allBoolFuns (allProfiles k numAct).length).length :=
    List.Sublist.length_le List.filter_sublist
  rw [allBoolFuns_length] at hle
  rw [<- allProfiles_length k numAct]
  exact hle

/-- Upper bound on the second lexicographic measure coordinate across all reachable `C`. -/
def maxRemBound (k numAct nM : Nat) : Nat :=
  (k + 1) ^ allProfilesCount k numAct * nM

/-- Lexicographic `(Nat, Nat)` measure pair for `Lemma 15`. -/
def algMeasurePair {numAct : Nat} (k : Nat) (M : HMTS numAct) (A : FinLTS numAct)
    (R_A : StateRel A.numStates M.numStates) : Prod Nat Nat :=
  (aboveMaskCount k numAct A, A.numStates * M.numStates - relCard A.numStates M.numStates R_A)

/-- Flattened constructive `Nat` measure bounded linearly by `maxRemBound`. -/
def algMeasureNat {numAct : Nat} (k : Nat) (M : HMTS numAct) (A : FinLTS numAct)
    (R_A : StateRel A.numStates M.numStates) : Nat :=
  (algMeasurePair k M A R_A).1 * (maxRemBound k numAct M.numStates + 1) +
    (algMeasurePair k M A R_A).2

/-- Computable global fuel bound guaranteed to cover every valid run of `recurseFuel`. -/
def maxFuel {numAct : Nat} (k : Nat) (M : HMTS numAct) : Nat :=
  2 ^ allProfilesCount k numAct * (maxRemBound k numAct M.numStates + 1) +
    maxRemBound k numAct M.numStates + 1

/-- Invariant maintained across every recursive call of `recurseFuel`. -/
structure AlgStateInv {numAct : Nat} (k : Nat) (M : HMTS numAct) (A : FinLTS numAct)
    (R_A : StateRel A.numStates M.numStates) : Prop where
  solv : IsKBoundedSolvable A k
  tr : A.TotallyReachable
  det : A.Deterministic
  exp : IsExpansionRel A M R_A
  st_le : A.numStates <= (k + 1) ^ allProfilesCount k numAct

/-- Monotonicity of `aboveMaskCount` under `A <= C` (`aboveMaskCount C <= aboveMaskCount A`),
and strict decrease when `Not (C <= A)` and `A` is `k`-bounded solvable (`Lemma 15`). -/
theorem aboveMaskCount_le_and_lt {numAct : Nat} (k : Nat) (hk : 0 < k)
    {A C : FinLTS numAct} (hsolvA : IsKBoundedSolvable A k) (hAC : FinLTS.LTSLeq A C) :
    aboveMaskCount k numAct C <= aboveMaskCount k numAct A /\
    (Not (FinLTS.LTSLeq C A) -> aboveMaskCount k numAct C < aboveMaskCount k numAct A) := by
  have hsub : forall mask, Membership.mem (allBoolFuns (allProfiles k numAct).length) mask ->
      maskAboveB k numAct C mask = true -> maskAboveB k numAct A mask = true := by
    intro mask _ hm
    unfold maskAboveB at hm; unfold maskAboveB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact And.intro hm.1 (FinLTS.ltsLeq_trans hAC hm.2)
  have hres := list_filter_length_le_and_lt (maskAboveB k numAct C) (maskAboveB k numAct A)
    (allBoolFuns (allProfiles k numAct).length) hsub
  refine And.intro hres.1 (fun hnot => hres.2 ?_)
  cases hsolvA with | intro P hP => cases hP with | intro N_A hNA => cases hNA with | intro hkb_A hiso_A =>
    cases lem6_finite_kBounded_rgs hk N_A hkb_A with | intro mask hmask =>
      cases hmask with | intro hkb_mask hiso_mask =>
        have hiso_raw := rgOfNetRaw_iso_rgOfNet (netOfMask k numAct mask) k hkb_mask
        have hiso_C := FinLTS.ltsIso_trans hiso_A (FinLTS.ltsIso_trans hiso_mask (FinLTS.ltsIso_symm hiso_raw))
        cases hiso_C with | intro f hf => cases hf with | intro g hg =>
          have hA_mask : FinLTS.LTSLeq A (rgOfNetRaw (netOfMask k numAct mask) k) := Exists.intro f hg.1
          have hmask_A : FinLTS.LTSLeq (rgOfNetRaw (netOfMask k numAct mask) k) A := Exists.intro g hg.2.1
          refine Exists.intro mask (And.intro (mem_allBoolFuns _ mask) (And.intro ?_ ?_))
          . unfold maskAboveB
            cases hca : decide (FinLTS.LTSLeq C (rgOfNetRaw (netOfMask k numAct mask) k)) with
            | false => simp
            | true =>
                exact False.elim (hnot (FinLTS.ltsLeq_trans (of_decide_eq_true hca) hmask_A))
          . unfold maskAboveB
            rw [Bool.and_eq_true, decide_eq_true_eq]
            exact And.intro ((Net.isKBoundedB_eq_true_iff _ k).mpr hkb_mask) hA_mask

/-- Equality of `aboveMaskCount` when `A <= C` and `C <= A`. -/
theorem aboveMaskCount_eq_of_equiv {numAct : Nat} (k : Nat) (hk : 0 < k)
    {A C : FinLTS numAct} (hsolvA : IsKBoundedSolvable A k) (hsolvC : IsKBoundedSolvable C k)
    (hAC : FinLTS.LTSLeq A C) (hCA : FinLTS.LTSLeq C A) :
    aboveMaskCount k numAct C = aboveMaskCount k numAct A :=
  Nat.le_antisymm (aboveMaskCount_le_and_lt k hk hsolvA hAC).1
    (aboveMaskCount_le_and_lt k hk hsolvC hCA).1

/-- Core step decrease for `Lemma 15`: every recursive step strictly decreases `algMeasurePair`
lexicographically and strictly decreases `algMeasureNat`. -/
theorem lem15_measure_strict_decrease {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {A : FinLTS numAct} {R_A : StateRel A.numStates M.numStates}
    (hinv : AlgStateInv k M A R_A)
    (hne : Not (unimplementedMust A M R_A = []))
    {ec : ExpandCand numAct A.numStates M.numStates}
    (hec : Membership.mem (expandMTS A M R_A (unimplementedMust A M R_A)) ec)
    {cr : SynthCand numAct M.numStates}
    (hcr : Membership.mem (pnApprox k hk M ec.lts ec.rel) cr) :
    AlgStateInv k M cr.1 cr.2 /\
    (aboveMaskCount k numAct cr.1 < aboveMaskCount k numAct A \/
      (aboveMaskCount k numAct cr.1 = aboveMaskCount k numAct A /\
       (algMeasurePair k M cr.1 cr.2).2 < (algMeasurePair k M A R_A).2)) /\
    algMeasureNat k M cr.1 cr.2 < algMeasureNat k M A R_A := by
  have hexp_sound := expandMTS_sound A M R_A hinv.tr (unimplementedMust A M R_A) ec hec
  have hpn := pnApprox_sound k hk M hcr
  cases hpn with | intro fBC hfBC =>
    have hinvC : AlgStateInv k M cr.1 cr.2 :=
      AlgStateInv.mk hfBC.2.2.1 hfBC.2.2.2.1 hfBC.2.2.2.2.1 hfBC.2.2.2.2.2.1 hfBC.2.2.2.2.2.2
    let g : Fin A.numStates -> Fin cr.1.numStates := fun q => fBC (ec.emb q)
    have hg_hom : FinLTS.LTSHom A cr.1 g := FinLTS.ltsHom_comp hexp_sound.hom hfBC.1
    have hAC : FinLTS.LTSLeq A cr.1 := Exists.intro g hg_hom
    have hsub_g : RelSubset (imageRel g R_A) cr.2 := by
      intro qC s hqC
      cases (mem_imageRel_iff g R_A qC s).mp hqC with | intro q0 hq0 =>
        have hmem_ec : Membership.mem ec.rel (ec.emb q0, s) :=
          hexp_sound.ext (ec.emb q0) s
            ((mem_imageRel_iff ec.emb R_A (ec.emb q0) s).mpr (Exists.intro q0 (And.intro rfl hq0.2)))
        rw [<- hq0.1]
        exact hfBC.2.1 (fBC (ec.emb q0)) s
          ((mem_imageRel_iff fBC ec.rel (fBC (ec.emb q0)) s).mpr
            (Exists.intro (ec.emb q0) (And.intro rfl hmem_ec)))
    have hdec : aboveMaskCount k numAct cr.1 < aboveMaskCount k numAct A \/
        (aboveMaskCount k numAct cr.1 = aboveMaskCount k numAct A /\
         (algMeasurePair k M cr.1 cr.2).2 < (algMeasurePair k M A R_A).2) := by
      cases hCA : decide (FinLTS.LTSLeq cr.1 A) with
      | false =>
          exact Or.inl ((aboveMaskCount_le_and_lt k hk hinv.solv hAC).2 (of_decide_eq_false hCA))
      | true =>
          have hleCA : FinLTS.LTSLeq cr.1 A := of_decide_eq_true hCA
          have heqCount := aboveMaskCount_eq_of_equiv k hk hinv.solv hinvC.solv hAC hleCA
          have hiso := FinLTS.lem3_lts_antisymm_iso hinv.tr hinv.det hinvC.tr hinvC.det hAC hleCA
          cases hiso with | intro _ h1 => cases h1 with | intro fCA h2 =>
            have hfCA_hom : FinLTS.LTSHom cr.1 A fCA := h2.2.1
            have hleft : forall q, fCA (g q) = q :=
              FinLTS.lem2_ltsHom_unique hinv.tr hinv.det (FinLTS.ltsHom_comp hg_hom hfCA_hom) (FinLTS.ltsHom_id A)
            have hst_eq : A.numStates = cr.1.numStates :=
              FinLTS.ltsIso_numStates_eq (FinLTS.lem3_lts_antisymm_iso hinv.tr hinv.det hinvC.tr hinvC.det hAC hleCA)
            cases hm : unimplementedMust A M R_A with
            | nil => exact False.elim (hne hm)
            | cons ob rest =>
                have hob_mem : Membership.mem (unimplementedMust A M R_A) ob := by
                  rw [hm]; exact List.mem_cons_self
                have hob_spec := mem_unimplementedMust_spec hob_mem
                cases hexp_sound.solved ob hob_mem with | intro br hbr =>
                  cases hbr.2 with | intro q_new hq_new =>
                    have hmem_C : Membership.mem cr.2 (fBC q_new, br.2) :=
                      hfBC.2.1 (fBC q_new) br.2
                        ((mem_imageRel_iff fBC ec.rel (fBC q_new) br.2).mpr
                          (Exists.intro q_new (And.intro rfl hq_new.2)))
                    have hnot_img : Not (Membership.mem (imageRel g R_A) (fBC q_new, br.2)) := by
                      intro himg
                      cases (mem_imageRel_iff g R_A (fBC q_new) br.2).mp himg with | intro q' hq' =>
                        have hstC : cr.1.Step (g ob.1) br.1 (g q') := by
                          rw [hq'.1]; exact hfBC.1.2 (ec.emb ob.1) br.1 q_new hq_new.1
                        have hstA : A.Step (fCA (g ob.1)) br.1 (fCA (g q')) := hfCA_hom.2 (g ob.1) br.1 (g q') hstC
                        rw [hleft ob.1, hleft q'] at hstA
                        cases hob_spec with | intro _ hs =>
                          exact hs.2.2 br q' hbr.1 hstA hq'.2
                    have hcard_lt := relCard_lt_of_leftInv_newPair fCA hleft hsub_g
                      (Exists.intro (fBC q_new, br.2) (And.intro hmem_C hnot_img))
                    have hprod_le : relCard cr.1.numStates M.numStates cr.2 <= cr.1.numStates * M.numStates :=
                      relCard_le_prod cr.1.numStates M.numStates cr.2
                    have hsub_lt : cr.1.numStates * M.numStates - relCard cr.1.numStates M.numStates cr.2 <
                        A.numStates * M.numStates - relCard A.numStates M.numStates R_A := by
                      have hprod : A.numStates * M.numStates = cr.1.numStates * M.numStates :=
                        congrArg (fun n => n * M.numStates) hst_eq
                      rw [hprod]
                      exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hcard_lt hprod_le) hcard_lt
                    exact Or.inr (And.intro heqCount hsub_lt)
    have hnat_lt : algMeasureNat k M cr.1 cr.2 < algMeasureNat k M A R_A := by
      unfold algMeasureNat algMeasurePair
      dsimp only
      cases hdec with
      | inl hlt1 =>
          have hsubC : cr.1.numStates * M.numStates - relCard cr.1.numStates M.numStates cr.2 <=
              maxRemBound k numAct M.numStates :=
            Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right M.numStates hinvC.st_le)
          have h1 : aboveMaskCount k numAct cr.1 * (maxRemBound k numAct M.numStates + 1) +
              (cr.1.numStates * M.numStates - relCard cr.1.numStates M.numStates cr.2) <
              (aboveMaskCount k numAct cr.1 + 1) * (maxRemBound k numAct M.numStates + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left (Nat.lt_succ_of_le hsubC) _
          have h2 : (aboveMaskCount k numAct cr.1 + 1) * (maxRemBound k numAct M.numStates + 1) <=
              aboveMaskCount k numAct A * (maxRemBound k numAct M.numStates + 1) :=
            Nat.mul_le_mul_right _ hlt1
          exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
      | inr heq2 =>
          rw [heq2.1]
          exact Nat.add_lt_add_left heq2.2 _
    exact And.intro hinvC (And.intro hdec hnat_lt)

/-- Upper bound `algMeasureNat k M A R_A < maxFuel k M` under `AlgStateInv`. -/
theorem algMeasureNat_lt_maxFuel {numAct : Nat} (k : Nat) (M : HMTS numAct)
    {A : FinLTS numAct} {R_A : StateRel A.numStates M.numStates} (hinv : AlgStateInv k M A R_A) :
    algMeasureNat k M A R_A < maxFuel k M := by
  unfold algMeasureNat algMeasurePair maxFuel
  dsimp only
  have h1 := Nat.mul_le_mul_right (maxRemBound k numAct M.numStates + 1)
    (aboveMaskCount_le k numAct A)
  have h2 : A.numStates * M.numStates - relCard A.numStates M.numStates R_A <=
      maxRemBound k numAct M.numStates :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right M.numStates hinv.st_le)
  exact Nat.lt_succ_of_le (Nat.add_le_add h1 h2)

/-- Termination of `recurseFuel` whenever `algMeasureNat k M A R_A < fuel` (`Lemma 15`). -/
theorem lem15_recurseFuel_terminates {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (fuel : Nat) (A : FinLTS numAct) (R_A : StateRel A.numStates M.numStates)
    (hinv : AlgStateInv k M A R_A) (hlt : algMeasureNat k M A R_A < fuel) :
    Exists fun res => recurseFuel k hk M fuel A R_A = some res := by
  induction fuel generalizing A R_A with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ f ih =>
      simp only [recurseFuel]
      cases hm : (unimplementedMust A M R_A).isEmpty with
      | true => exact Exists.intro [Sigma.mk A R_A] rfl
      | false =>
          have hne : Not (unimplementedMust A M R_A = []) := fun hemp => by rw [hemp] at hm; cases hm
          refine flatMapOption_exists_some _ (expandMTS A M R_A (unimplementedMust A M R_A)) (fun ec hec => ?_)
          refine flatMapOption_exists_some _ (pnApprox k hk M ec.lts ec.rel) (fun cr hcr => ?_)
          have hstep := lem15_measure_strict_decrease k hk M hinv hne hec hcr
          exact ih cr.1 cr.2 hstep.1 (Nat.lt_of_lt_of_le hstep.2.2 (Nat.le_of_lt_succ hlt))

/-- Fuel-parameterized `RealiseMTS(k, M)` (`Algorithm 1`, lines 1-3). -/
def realiseMTSFuel? {numAct : Nat} (k : Nat) (hk : 0 < k) (fuel : Nat) (M : HMTS numAct) :
    Option (List (SynthCand numAct M.numStates)) :=
  flatMapOption
    (fun s0 => recurseFuel k hk M fuel (trivialLTS numAct) [((trivialLTS numAct).init, s0)])
    M.initList

/-- Every initial state in `M.initList` satisfies `AlgStateInv` at the root `trivialLTS`. -/
theorem root_algStateInv {numAct : Nat} (k : Nat) (M : HMTS numAct)
    {s0 : Fin M.numStates} (hs0 : Membership.mem M.initList s0) :
    AlgStateInv k M (trivialLTS numAct) [((trivialLTS numAct).init, s0)] := by
  have htr : (trivialLTS numAct).TotallyReachable := fun q => by
    have heq : q = (trivialLTS numAct).init :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ q.isLt))
    rw [heq]; exact RedStar.refl _
  have hdet : (trivialLTS numAct).Deterministic := fun q a q1 q2 hs1 _ => by cases hs1
  have hsolv : IsKBoundedSolvable (trivialLTS numAct) k := by
    cases (trivialBlockingNet_kBounded_and_solves numAct k).2 with | intro hkb hiso =>
      exact Exists.intro 1 (Exists.intro (trivialBlockingNet numAct) (Exists.intro hkb hiso))
  have hexp : IsExpansionRel (trivialLTS numAct) M [((trivialLTS numAct).init, s0)] := by
    refine And.intro ?_ (fun q s a q' _ hst => by cases hst)
    exact Exists.intro s0 (And.intro ((M.mem_initList_iff s0).mp hs0) (List.mem_singleton_self _))
  have hst : (trivialLTS numAct).numStates <= (k + 1) ^ allProfilesCount k numAct := by
    change 1 <= (k + 1) ^ allProfilesCount k numAct
    exact Nat.one_le_pow _ _ (Nat.zero_lt_succ k)
  exact AlgStateInv.mk hsolv htr hdet hexp hst

/-- Total computable `RealiseMTS(k, M)` guaranteed to terminate by `Lemma 15`. -/
def realiseMTS {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct) :
    List (SynthCand numAct M.numStates) :=
  (realiseMTSFuel? k hk (maxFuel k M) M).getD []

/-- `realiseMTSFuel?` at `maxFuel k M` always succeeds and equals `some (realiseMTS k hk M)`. -/
theorem realiseMTSFuel?_maxFuel_eq {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct) :
    realiseMTSFuel? k hk (maxFuel k M) M = some (realiseMTS k hk M) := by
  have hex : Exists fun out => realiseMTSFuel? k hk (maxFuel k M) M = some out := by
    refine flatMapOption_exists_some _ M.initList (fun s0 hs0 => ?_)
    have hinv := root_algStateInv k M hs0
    exact lem15_recurseFuel_terminates k hk M (maxFuel k M)
      (trivialLTS numAct) [((trivialLTS numAct).init, s0)] hinv (algMeasureNat_lt_maxFuel k M hinv)
  cases hex with | intro out hout =>
    unfold realiseMTS
    rw [hout]
    rfl

/-- Fast bounded execution bridge: any `some res` from `realiseMTSFuel?` with smaller `fuel`
proves `realiseMTS k hk M = res`. -/
theorem realiseMTS_eq_of_fuel_some {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {fuel : Nat} {res : List (SynthCand numAct M.numStates)}
    (hsome : realiseMTSFuel? k hk fuel M = some res) :
    realiseMTS k hk M = res := by
  have hmax := realiseMTSFuel?_maxFuel_eq k hk M
  unfold realiseMTSFuel? at hsome hmax
  have hagree : flatMapOption
      (fun s0 => recurseFuel k hk M (max fuel (maxFuel k M)) (trivialLTS numAct)
        [((trivialLTS numAct).init, s0)])
      M.initList = some res :=
    flatMapOption_mono _ _ M.initList (fun s0 out _ hout =>
      recurseFuel_mono k hk M (Nat.le_max_left fuel (maxFuel k M)) hout) hsome
  have hagree2 : flatMapOption
      (fun s0 => recurseFuel k hk M (max fuel (maxFuel k M)) (trivialLTS numAct)
        [((trivialLTS numAct).init, s0)])
      M.initList = some (realiseMTS k hk M) :=
    flatMapOption_mono _ _ M.initList (fun s0 out _ hout =>
      recurseFuel_mono k hk M (Nat.le_max_right fuel (maxFuel k M)) hout) hmax
  rw [hagree] at hagree2
  exact (Option.some.inj hagree2).symm

/-! ## Section 5: Soundness (`Lemma 16`), Preorder (`Definition 17`), Completeness (`Lemma 18`),
and Decidability (`Corollary 19`) -/

/-- Soundness invariant along `recurseFuel`: every candidate returned is `k`-bounded solvable
and implements `M` via the accompanying relation. -/
theorem recurseFuel_sound {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (fuel : Nat) (A : FinLTS numAct) (R_A : StateRel A.numStates M.numStates)
    (hsolv : IsKBoundedSolvable A k) (hexp : IsExpansionRel A M R_A)
    {out : List (SynthCand numAct M.numStates)}
    (hsome : recurseFuel k hk M fuel A R_A = some out)
    {cand : SynthCand numAct M.numStates} (hm : Membership.mem out cand) :
    IsKBoundedSolvable cand.1 k /\ IsImplRel cand.1 M cand.2 := by
  induction fuel generalizing A R_A out with
  | zero => simp [recurseFuel] at hsome
  | succ n ih =>
      simp only [recurseFuel] at hsome
      cases hem : (unimplementedMust A M R_A).isEmpty with
      | true =>
          rw [hem] at hsome; simp only [ite_true, Option.some.injEq] at hsome
          subst hsome; simp only [List.mem_singleton] at hm; subst hm
          have hnil : unimplementedMust A M R_A = [] := by
            cases hm0 : unimplementedMust A M R_A with
            | nil => rfl
            | cons _ _ => rw [hm0] at hem; cases hem
          exact And.intro hsolv (And.intro hexp ((unimplementedMust_eq_nil_iff A M R_A).mp hnil))
      | false =>
          rw [hem] at hsome; simp only [Bool.false_eq_true, ite_false] at hsome
          cases (mem_flatMapOption _ _ hsome cand).mp hm with | intro ec hec =>
            cases hec.2 with | intro out_ec hout_ec =>
              cases (mem_flatMapOption _ _ hout_ec.1 cand).mp hout_ec.2 with | intro cr hcr =>
                cases hcr.2 with | intro out_cr hout_cr =>
                  have hpn := pnApprox_sound k hk M hcr.1
                  cases hpn with | intro f hf =>
                    exact ih cr.1 cr.2 hf.2.2.1 hf.2.2.2.2.2.1 hout_cr.1 hout_cr.2

/-- **Lemma 16 (Soundness of `RealiseMTS`):** Every `(A, R_A) in RealiseMTS(k, M)` is solvable by a
`k`-bounded Petri net and satisfies `A |= M` via `R_A`. -/
theorem lem16_soundness {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    {cand : SynthCand numAct M.numStates} (hm : Membership.mem (realiseMTS k hk M) cand) :
    IsKBoundedSolvable cand.1 k /\ IsImplRel cand.1 M cand.2 /\ Implements cand.1 M := by
  have hmax := realiseMTSFuel?_maxFuel_eq k hk M
  unfold realiseMTSFuel? at hmax
  cases (mem_flatMapOption _ M.initList hmax cand).mp hm with | intro s0 hs0 =>
    cases hs0.2 with | intro out hout =>
      have hinv := root_algStateInv k M hs0.1
      have hres := recurseFuel_sound k hk M (maxFuel k M) (trivialLTS numAct)
        [((trivialLTS numAct).init, s0)] hinv.solv hinv.exp hout.1 hout.2
      exact And.intro hres.1 (And.intro hres.2 (Exists.intro cand.2 hres.2))

/-- **Definition 17 (Enriched LTS Preorder):** `(A, R_A) <= (B, R_B)` holds when some LTS
homomorphism `f : A -> B` maps `R_A` into `R_B` (`f(R_A) <= R_B`). -/
def EnrichedLTSLeq {numAct nM : Nat} (A : FinLTS numAct) (R_A : StateRel A.numStates nM)
    (B : FinLTS numAct) (R_B : StateRel B.numStates nM) : Prop :=
  Exists fun f : Fin A.numStates -> Fin B.numStates =>
    FinLTS.LTSHom A B f /\ RelSubset (imageRel f R_A) R_B

/-- Reflexivity of `EnrichedLTSLeq`. -/
theorem enrichedLTSLeq_refl {numAct nM : Nat} (A : FinLTS numAct)
    (R_A : StateRel A.numStates nM) : EnrichedLTSLeq A R_A A R_A :=
  Exists.intro id (And.intro (FinLTS.ltsHom_id A) (fun q s hm => by
    cases (mem_imageRel_iff id R_A q s).mp hm with | intro q0 hq0 =>
      rw [<- hq0.1]; exact hq0.2))

/-- Transitivity of `EnrichedLTSLeq`. -/
theorem enrichedLTSLeq_trans {numAct nM : Nat} {A B C : FinLTS numAct}
    {R_A : StateRel A.numStates nM} {R_B : StateRel B.numStates nM}
    {R_C : StateRel C.numStates nM}
    (hAB : EnrichedLTSLeq A R_A B R_B) (hBC : EnrichedLTSLeq B R_B C R_C) :
    EnrichedLTSLeq A R_A C R_C := by
  cases hAB with | intro f hf => cases hBC with | intro g hg =>
    refine Exists.intro (fun q => g (f q)) (And.intro (FinLTS.ltsHom_comp hf.1 hg.1) ?_)
    intro qC s hqC
    cases (mem_imageRel_iff (fun q => g (f q)) R_A qC s).mp hqC with | intro qA hqA =>
      have hB : Membership.mem R_B (f qA, s) :=
        hf.2 (f qA) s ((mem_imageRel_iff f R_A (f qA) s).mpr (Exists.intro qA (And.intro rfl hqA.2)))
      rw [<- hqA.1]
      exact hg.2 (g (f qA)) s ((mem_imageRel_iff g R_B (g (f qA)) s).mpr
        (Exists.intro (f qA) (And.intro rfl hB)))

/-- Completeness step along `PNApprox` (`Lemma 18`, part 2, Figure 6): explicitly assumes `N.IsKBounded k`
to apply `Theorem 11`. -/
theorem pnApprox_complete {numAct P : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (N : Net P numAct) (hkb : N.IsKBounded k)
    (R_N : StateRel (Net.rgOfNet N k hkb).numStates M.numStates)
    (himpl : IsImplRel (Net.rgOfNet N k hkb) M R_N)
    {B : FinLTS numAct} (hBtr : B.TotallyReachable)
    {R_B : StateRel B.numStates M.numStates}
    (hBR : EnrichedLTSLeq B R_B (Net.rgOfNet N k hkb) R_N) :
    Exists fun cr : SynthCand numAct M.numStates =>
      Membership.mem (pnApprox k hk M B R_B) cr /\
      EnrichedLTSLeq cr.1 cr.2 (Net.rgOfNet N k hkb) R_N := by
  let hsn := lem10_sn_kBounded B hk
  let C := Net.rgOfNet (snNet B k) k hsn
  let hrgC := Net.rgOfNet_isReachGraph (snNet B k) k hsn
  let hrgN := Net.rgOfNet_isReachGraph N k hkb
  have hdetC := (lem5_rg_properties hrgC).2
  have hdetN := (lem5_rg_properties hrgN).2
  cases hBR with | intro fB hfB =>
    have hBC_leq := (thm11_sn_universal_overapprox B hk).1 hBtr
    have hCN_leq := (thm11_sn_universal_overapprox B hk).2 P N hkb (Exists.intro fB hfB.1)
    cases hBC_leq with | intro f hf => cases hCN_leq with | intro fC hfC =>
      have hf_find : findDetHom B C = some f := findDetHom_complete hBtr hdetC hf
      have hcomm : forall q : Fin B.numStates, fB q = fC (f q) :=
        FinLTS.lem2_ltsHom_unique hBtr hdetN hfB.1 (FinLTS.ltsHom_comp hf hfC)
      let RCstar : StateRel C.numStates M.numStates := pullbackRel fC R_N
      have hexpC : IsExpansionRel C M RCstar :=
        isExpansionRel_pullback hfC (isImplRel_isExpansionRel himpl)
      have hsub_fRB : RelSubset (imageRel f R_B) RCstar := by
        intro qC s hqC
        cases (mem_imageRel_iff f R_B qC s).mp hqC with | intro qB hqB =>
          have hRN : Membership.mem R_N (fB qB, s) :=
            hfB.2 (fB qB) s ((mem_imageRel_iff fB R_B (fB qB) s).mpr (Exists.intro qB (And.intro rfl hqB.2)))
          rw [hcomm qB, hqB.1] at hRN
          exact (mem_pullbackRel_iff fC R_N qC s).mpr hRN
      cases minExpansions_complete C M (imageRel f R_B) RCstar hexpC hsub_fRB with | intro RC hRC =>
        have hmem_pn : Membership.mem (pnApprox k hk M B R_B) (Sigma.mk C RC) := by
          unfold pnApprox
          dsimp only
          change Membership.mem (match findDetHom B C with
            | none => []
            | some f0 => (minExpansions C M (imageRel f0 R_B)).map
                (fun r : StateRel C.numStates M.numStates => (Sigma.mk C r : SynthCand numAct M.numStates)))
            (Sigma.mk C RC)
          rw [hf_find]
          exact List.mem_map.mpr (Exists.intro RC (And.intro hRC.1 rfl))
        have hRC_leq : EnrichedLTSLeq C RC (Net.rgOfNet N k hkb) R_N :=
          Exists.intro fC (And.intro hfC
            (relSubset_trans (fun qN s hm => by
              cases (mem_imageRel_iff fC RC qN s).mp hm with | intro qC hqC =>
                exact (mem_imageRel_iff fC RCstar qN s).mpr
                  (Exists.intro qC (And.intro hqC.1 (hRC.2 qC s hqC.2))))
              (imageRel_pullback_subset fC R_N)))
        exact Exists.intro (Sigma.mk C RC) (And.intro hmem_pn hRC_leq)

/-- Inductive completeness across `recurseFuel`. -/
theorem recurseFuel_complete {numAct P : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (N : Net P numAct) (hkb : N.IsKBounded k)
    (R_N : StateRel (Net.rgOfNet N k hkb).numStates M.numStates)
    (himpl : IsImplRel (Net.rgOfNet N k hkb) M R_N)
    (fuel : Nat) (A : FinLTS numAct) (R_A : StateRel A.numStates M.numStates)
    (hinv : AlgStateInv k M A R_A) (hlt : algMeasureNat k M A R_A < fuel)
    (hAR : EnrichedLTSLeq A R_A (Net.rgOfNet N k hkb) R_N) :
    Exists fun out => recurseFuel k hk M fuel A R_A = some out /\
      Exists fun cr : SynthCand numAct M.numStates =>
        Membership.mem out cr /\ EnrichedLTSLeq cr.1 cr.2 (Net.rgOfNet N k hkb) R_N := by
  induction fuel generalizing A R_A with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ f ih =>
      simp only [recurseFuel]
      cases hm : (unimplementedMust A M R_A).isEmpty with
      | true =>
          exact Exists.intro [Sigma.mk A R_A]
            (And.intro rfl (Exists.intro (Sigma.mk A R_A) (And.intro (List.mem_singleton_self _) hAR)))
      | false =>
          have hne : Not (unimplementedMust A M R_A = []) := fun hemp => by rw [hemp] at hm; cases hm
          cases hAR with | intro fA hfA =>
            cases expandMTS_complete A (Net.rgOfNet N k hkb) M R_A R_N himpl fA hfA.1 hfA.2
                (unimplementedMust A M R_A) (fun ob hob => by
                  cases mem_unimplementedMust_spec hob with | intro s hs =>
                    exact Exists.intro s (And.intro hs.1 hs.2.1)) with
            | intro ec hec =>
                have hexp_ec := expandMTS_sound A M R_A hinv.tr (unimplementedMust A M R_A) ec hec.1
                cases pnApprox_complete k hk M N hkb R_N himpl hexp_ec.tr
                    (by cases hec.2 with | intro fB hfB => exact Exists.intro fB hfB) with
                | intro cr hcr =>
                    have hstep := lem15_measure_strict_decrease k hk M hinv hne hec.1 hcr.1
                    cases ih cr.1 cr.2 hstep.1
                        (Nat.lt_of_lt_of_le hstep.2.2 (Nat.le_of_lt_succ hlt)) hcr.2 with
                    | intro out_cr hout_cr =>
                        cases lem15_recurseFuel_terminates k hk M (f + 1) A R_A hinv hlt with
                        | intro out_all hout_all =>
                            simp only [recurseFuel, hm, Bool.false_eq_true, ite_false] at hout_all
                            have hex_ec : Exists fun out_ec =>
                                flatMapOption (fun cr' => recurseFuel k hk M f cr'.1 cr'.2)
                                  (pnApprox k hk M ec.lts ec.rel) = some out_ec := by
                              refine flatMapOption_exists_some _ (pnApprox k hk M ec.lts ec.rel) (fun cr' hcr' => ?_)
                              have hst' := lem15_measure_strict_decrease k hk M hinv hne hec.1 hcr'
                              exact lem15_recurseFuel_terminates k hk M f cr'.1 cr'.2 hst'.1
                                (Nat.lt_of_lt_of_le hst'.2.2 (Nat.le_of_lt_succ hlt))
                            cases hex_ec with | intro out_ec hout_ec =>
                              refine Exists.intro out_all (And.intro hout_all ?_)
                              cases hout_cr.2 with | intro cr_sol hcr_sol =>
                                have hmem_ec : Membership.mem out_ec cr_sol :=
                                  (mem_flatMapOption _ _ hout_ec cr_sol).mpr
                                    (Exists.intro cr (And.intro hcr.1
                                      (Exists.intro out_cr (And.intro hout_cr.1 hcr_sol.1))))
                                exact Exists.intro cr_sol (And.intro
                                  ((mem_flatMapOption _ _ hout_all cr_sol).mpr
                                    (Exists.intro ec (And.intro hec.1
                                      (Exists.intro out_ec (And.intro hout_ec hmem_ec)))))
                                  hcr_sol.2)

/-- **Lemma 18 (Completeness relative to `k`-Bounded Nets):** For any `k >= 1`, hMTS `M`, and
**`k`-bounded** Petri net `N` whose reachability graph `RG(N)` implements `M` via `R_N`, there
exists `(A, R_A) in RealiseMTS(k, M)` with `(A, R_A) <= (RG(N), R_N)`.
(Carries the explicit `k`-boundedness hypothesis `hkb : N.IsKBounded k` required for `Theorem 11`.) -/
theorem lem18_completeness {numAct P : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (N : Net P numAct) (hkb : N.IsKBounded k)
    (R_N : StateRel (Net.rgOfNet N k hkb).numStates M.numStates)
    (himpl : IsImplRel (Net.rgOfNet N k hkb) M R_N) :
    Exists fun cr : SynthCand numAct M.numStates =>
      Membership.mem (realiseMTS k hk M) cr /\
      EnrichedLTSLeq cr.1 cr.2 (Net.rgOfNet N k hkb) R_N := by
  have hmax := realiseMTSFuel?_maxFuel_eq k hk M
  unfold realiseMTSFuel? at hmax
  have hinit := (isImplRel_isExpansionRel himpl).1
  cases hinit with | intro s0 hs0 =>
    have hs0_mem : Membership.mem M.initList s0 := (M.mem_initList_iff s0).mpr hs0.1
    let A0 := trivialLTS numAct
    let R0 : StateRel A0.numStates M.numStates := [(A0.init, s0)]
    have hinv0 := root_algStateInv k M hs0_mem
    let f0 : Fin A0.numStates -> Fin (Net.rgOfNet N k hkb).numStates :=
      fun _ => (Net.rgOfNet N k hkb).init
    have hf0_hom : FinLTS.LTSHom A0 (Net.rgOfNet N k hkb) f0 :=
      And.intro rfl (fun _ _ _ h => by cases h)
    have hsub0 : RelSubset (imageRel f0 R0) R_N := by
      intro qN s hqN
      cases (mem_imageRel_iff f0 R0 qN s).mp hqN with | intro q0 hq0 =>
        have hp : (q0, s) = (A0.init, s0) := List.mem_singleton.mp hq0.2
        have hs_eq : s = s0 := congrArg Prod.snd hp
        rw [<- hq0.1, hs_eq]
        exact hs0.2
    have hAR0 : EnrichedLTSLeq A0 R0 (Net.rgOfNet N k hkb) R_N :=
      Exists.intro f0 (And.intro hf0_hom hsub0)
    cases recurseFuel_complete k hk M N hkb R_N himpl (maxFuel k M) A0 R0 hinv0
        (algMeasureNat_lt_maxFuel k M hinv0) hAR0 with
    | intro out0 hout0 =>
        cases hout0.2 with | intro cr hcr =>
          refine Exists.intro cr (And.intro ?_ hcr.2)
          exact (mem_flatMapOption _ M.initList hmax cr).mpr
            (Exists.intro s0 (And.intro hs0_mem (Exists.intro out0 (And.intro hout0.1 hcr.1))))

/-- Variant of `Lemma 18` for any abstract `rg : FinLTS numAct` satisfying `IsReachGraph N rg mark`. -/
theorem lem18_completeness_isReachGraph {numAct P : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct)
    (N : Net P numAct) (hkb : N.IsKBounded k) {rg : FinLTS numAct} {mark : Fin rg.numStates -> MS P}
    (hrg : IsReachGraph N rg mark) (himpl : Implements rg M) :
    Exists fun cr : SynthCand numAct M.numStates =>
      Membership.mem (realiseMTS k hk M) cr /\
      FinLTS.LTSLeq cr.1 rg := by
  have hiso : FinLTS.LTSIso rg (Net.rgOfNet N k hkb) :=
    isReachGraph_unique_iso hrg (Net.rgOfNet_isReachGraph N k hkb)
  cases implements_of_ltsIso hiso himpl with | intro R_N hRN =>
    cases lem18_completeness k hk M N hkb R_N hRN with | intro cr hcr =>
      cases hcr.2 with | intro f hf => cases hiso with | intro _ h1 => cases h1 with | intro g hg =>
        exact Exists.intro cr (And.intro hcr.1 (Exists.intro (fun q => g (f q))
          (FinLTS.ltsHom_comp hf.1 hg.2.1)))

/-- **Corollary 19 (`RealiseMTS` Decision Equivalence):** For any `k >= 1` and hMTS `M`,
`RealiseMTS(k, M)` is non-empty if and only if there exists a `k`-bounded Petri net `N` whose
reachability graph implements `M`. -/
theorem cor19_equiv {numAct : Nat} (k : Nat) (hk : 0 < k) (M : HMTS numAct) :
    Not (realiseMTS k hk M = []) <->
      Exists fun P : Nat => Exists fun N : Net P numAct =>
        Exists fun hkb : N.IsKBounded k => Implements (Net.rgOfNet N k hkb) M := by
  constructor
  . intro hne
    cases hr : realiseMTS k hk M with
    | nil => exact False.elim (hne hr)
    | cons cr rest =>
        have hmem : Membership.mem (realiseMTS k hk M) cr := by
          rw [hr]; exact List.mem_cons_self
        have hs := lem16_soundness k hk M hmem
        cases hs.1 with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb hiso =>
          exact Exists.intro P (Exists.intro N (Exists.intro hkb
            (implements_of_ltsIso hiso hs.2.2)))
  . intro hex hemp
    cases hex with | intro P hP => cases hP with | intro N hN => cases hN with | intro hkb himpl =>
      cases himpl with | intro R_N hRN =>
        cases lem18_completeness k hk M N hkb R_N hRN with | intro cr hcr =>
          rw [hemp] at hcr; cases hcr.1

/-- Negative formulation of `Corollary 19`: `RealiseMTS(k, M) = []` if and only if no `k`-bounded
Petri net can realise `M`. -/
theorem cor19_empty_iff_no_kBounded_realisation {numAct : Nat} (k : Nat) (hk : 0 < k)
    (M : HMTS numAct) :
    realiseMTS k hk M = [] <->
      forall (P : Nat) (N : Net P numAct) (hkb : N.IsKBounded k),
        Not (Implements (Net.rgOfNet N k hkb) M) := by
  constructor
  . intro hemp P N hkb himpl
    exact (cor19_equiv k hk M).mpr
      (Exists.intro P (Exists.intro N (Exists.intro hkb himpl))) hemp
  . intro hno
    cases hr : realiseMTS k hk M with
    | nil => rfl
    | cons cr rest =>
        exfalso
        have hne : Not (realiseMTS k hk M = []) := fun h => by rw [hr] at h; cases h
        cases (cor19_equiv k hk M).mp hne with | intro P hP =>
          cases hP with | intro N hN => cases hN with | intro hkb himpl =>
            exact hno P N hkb himpl

end PNP.SchlachterW17
