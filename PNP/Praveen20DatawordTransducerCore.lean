/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# Streaming String Register Transducers, Factored Outputs, and Prefix Congruence (Praveen 2020)

Formalizes the foundational dataword transducer model, origin semantics, factored outputs,
influencing data values, and prefix congruence relation from Sections 2-3 and Appendix B of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Datawords, Infinite Domains, Data Isomorphism, and Permutations (`Section 1`):**
   - `Infinite D` typeclass providing fresh data elements outside any finite list, with canonical
     instance on `Nat`, plus `FiniteAlpha` for finite alphabets.
   - `DataPerm D` bijections with identity, inverse, composition, swaps, and constructive
     finite-bijection extension (`DataPerm.extendBij`, `DataPerm.extendBijFixing`).
   - `DataIsomorphic`, `substData`, and `SafeReplacement` with its exact iff characterization
     (`safeReplacement_iff`).
2. **Transductions and Deterministic Copyless SSRTs (`Section 2`, `Definition 1`):**
   - `Transduction Sigma Gamma D` tracking valid input-origin bounds (`1 <= o <= |w|`),
     `PermInvariant`, `WithoutDataPeeking`, and `LinearBlowup`.
   - `SSRT Sigma Gamma` with deterministic mutually exclusive register guards, copyless variable
     updates, guarded empty-word initial output (`init_output_vars_only` restricting `O(q0)` to
     `X*`), and origin-checked evaluation (`runSSRT`, `evalSSRTOutput`, `SSRTImplements`).
3. **Factored Outputs, Influencing Values, and Prefix Congruence (`Definitions 3-7`, `Lemma 8`):**
   - Unified `factorOut3` / `factorOut2` with `consCollapse` / `collapseAbstract` and
     `shiftFactored` (`Def 3`), `Memorable` (`Def 4`), `Vulnerable` (`Def 5`), `ifl` / `aifl`
     (`Def 6`), equivariance (`Lemmas 38-39`), `EquivF` (`Def 7`), and `lemma8_equivF_equivalence`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Pure-ASCII List Utilities, Infinite Domains, and Data Permutations -/

section Preliminaries

/-- Pure-ASCII abbreviation for list membership. -/
abbrev LMem {alpha : Type} (x : alpha) (xs : List alpha) : Prop := Membership.mem xs x

/-- Constructive witness that a data domain `D` is infinite: any finite list of excluded elements
    admits a fresh element outside it. -/
class Infinite (D : Type) where
  -- Produce an element of `D` outside `xs`.
  fresh : List D -> D
  -- Guarantee that `fresh xs` does not occur in `xs`.
  fresh_not_mem : forall xs : List D, Not (LMem (fresh xs) xs)

/-- Upper bound property of `List.foldr max 0`. -/
theorem mem_le_foldr_max {xs : List Nat} {x : Nat} (hx : LMem x xs) :
    x <= xs.foldr max 0 := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact Nat.le_max_left _ _
      . exact Nat.le_trans (ih hx') (Nat.le_max_right _ _)

-- Canonical infinite data domain instance on `Nat`.
instance instInfiniteNat : Infinite Nat where
  fresh := fun xs => xs.foldr max 0 + 1
  fresh_not_mem := fun xs hmem => by have hle := mem_le_foldr_max hmem; omega

/-- Produce a sequence of `n` pairwise distinct elements of `D` avoiding `avoid`. -/
noncomputable def freshSeq {D : Type} [Infinite D] : Nat -> List D -> List D
  | 0, _ => []
  | n + 1, avoid => let d := Infinite.fresh avoid; d :: freshSeq n (d :: avoid)

/-- Every element produced by `freshSeq n avoid` avoids `avoid`. -/
theorem freshSeq_disjoint {D : Type} [Infinite D] (n : Nat) (avoid : List D) :
    forall d : D, LMem d (freshSeq n avoid) -> Not (LMem d avoid) := by
  induction n generalizing avoid with
  | zero => intro _ hd; cases hd
  | succ n ih =>
      intro d hd hmem
      simp only [freshSeq, List.mem_cons] at hd
      rcases hd with rfl | hd'
      . exact Infinite.fresh_not_mem avoid hmem
      . exact ih (Infinite.fresh avoid :: avoid) d hd' (List.mem_cons_of_mem _ hmem)

/-- `freshSeq n avoid` has exact length `n`. -/
theorem freshSeq_length {D : Type} [Infinite D] (n : Nat) (avoid : List D) :
    (freshSeq n avoid).length = n := by
  induction n generalizing avoid with | zero => rfl | succ n ih => simp [freshSeq, ih]

/-- `freshSeq n avoid` contains no duplicate elements. -/
theorem freshSeq_nodup {D : Type} [Infinite D] (n : Nat) (avoid : List D) :
    (freshSeq n avoid).Nodup := by
  induction n generalizing avoid with
  | zero => exact List.nodup_nil
  | succ n ih =>
      simp only [freshSeq]
      exact List.nodup_cons.mpr (And.intro (fun hmem =>
        freshSeq_disjoint n (Infinite.fresh avoid :: avoid) (Infinite.fresh avoid) hmem
          (List.mem_cons_self ..)) (ih _))

/-- Finite enumeration witness for an alphabet or finite index type. -/
class FiniteAlpha (alpha : Type) where
  -- Complete duplicate-free enumeration of all elements of `alpha`.
  elems : List alpha
  -- No duplicates in `elems`.
  elems_nodup : elems.Nodup
  -- Completeness: every element of `alpha` appears in `elems`.
  mem_elems : forall a : alpha, LMem a elems

/-- Decidable membership in a list via `DecidableEq`. -/
def memListB {alpha : Type} [DecidableEq alpha] (x : alpha) (xs : List alpha) : Bool :=
  xs.any (fun y => y == x)

/-- Specification of `memListB`. -/
theorem memListB_eq_true_iff {alpha : Type} [DecidableEq alpha] (x : alpha) (xs : List alpha) :
    memListB x xs = true <-> LMem x xs := by
  simp only [memListB, List.any_eq_true, beq_iff_eq]
  exact Iff.intro (fun | Exists.intro _ hy => by rw [hy.2] at hy; exact hy.1)
    (fun h => Exists.intro x (And.intro h rfl))

/-- `dedupList` commutes with mapping an injective function. -/
theorem dedupList_map_inj {alpha beta : Type} [DecidableEq alpha] [DecidableEq beta]
    (fn : alpha -> beta) (hinj : forall x y, fn x = fn y -> x = y) (xs : List alpha) :
    dedupList (xs.map fn) = (dedupList xs).map fn := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, dedupList, ih]
      have hiff : LMem (fn a) ((dedupList xs).map fn) <-> LMem a (dedupList xs) := Iff.intro
        (fun hm => by cases List.mem_map.mp hm with | intro y hy => rw [<- hinj y a hy.2]; exact hy.1)
        (fun hm => List.mem_map.mpr (Exists.intro a (And.intro hm rfl)))
      by_cases h : LMem a (dedupList xs)
      . simp [h, hiff.mpr h]
      . have hnot : Not (LMem (fn a) ((dedupList xs).map fn)) := fun hm => h (hiff.mp hm)
        simp [h, hnot]

/-- A data word over finite input alphabet `Sigma` and data domain `D`. -/
abbrev Dataword (Sigma D : Type) : Type := List (Prod Sigma D)

/-- A single output triple `(gamma, d, origin)` with 1-based input origin `origin`. -/
abbrev OriginTriple (Gamma D : Type) : Type := Prod Gamma (Prod D Nat)

/-- An output data word with origin information over finite output alphabet `Gamma`. -/
abbrev OriginWord (Gamma D : Type) : Type := List (OriginTriple Gamma D)

/-- Extract the list of data values occurring in a data word `w`. -/
def dataVals {Sigma D : Type} (w : Dataword Sigma D) : List D :=
  w.map Prod.snd

/-- Extract the list of data values occurring in an origin word `w`. -/
def originDataVals {Gamma D : Type} (w : OriginWord Gamma D) : List D :=
  w.map (fun t => t.2.1)

/-- Bijection (permutation) on data domain `D`. -/
structure DataPerm (D : Type) where
  -- Forward map `pi`.
  toFun : D -> D
  -- Inverse map `pi^{-1}`.
  invFun : D -> D
  -- Left inverse law `pi^{-1} (pi d) = d`.
  left_inv : forall d : D, invFun (toFun d) = d
  -- Right inverse law `pi (pi^{-1} d) = d`.
  right_inv : forall d : D, toFun (invFun d) = d

/-- Identity permutation on `D`. -/
def DataPerm.id (D : Type) : DataPerm D where
  toFun := fun d => d
  invFun := fun d => d
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Inverse of a permutation `pi`. -/
def DataPerm.symm {D : Type} (pi : DataPerm D) : DataPerm D where
  toFun := pi.invFun
  invFun := pi.toFun
  left_inv := pi.right_inv
  right_inv := pi.left_inv

/-- Composition `(pi1 o pi2)` of two permutations on `D`. -/
def DataPerm.comp {D : Type} (pi1 pi2 : DataPerm D) : DataPerm D where
  toFun := fun d => pi1.toFun (pi2.toFun d)
  invFun := fun d => pi2.invFun (pi1.invFun d)
  left_inv := fun d => by rw [pi1.left_inv, pi2.left_inv]
  right_inv := fun d => by rw [pi2.right_inv, pi1.right_inv]

/-- Involutive transposition function swapping `a` and `b`. -/
private theorem swapFun_idem {D : Type} [DecidableEq D] (a b d : D) :
    (fun x => if x = a then b else if x = b then a else x)
      (if d = a then b else if d = b then a else d) = d := by
  by_cases h1 : d = a
  . rw [h1]; by_cases h2 : b = a <;> simp [h2]
  . by_cases h2 : d = b <;> simp [h1, h2]

/-- Transposition swapping `a` and `b` and fixing all other elements of `D`. -/
def DataPerm.swap {D : Type} [DecidableEq D] (a b : D) : DataPerm D where
  toFun := fun d => if d = a then b else if d = b then a else d
  invFun := fun d => if d = a then b else if d = b then a else d
  left_inv := fun d => swapFun_idem a b d
  right_inv := fun d => swapFun_idem a b d

/-- Injectivity of `DataPerm.toFun`. -/
theorem DataPerm.toFun_inj {D : Type} (pi : DataPerm D) {a b : D}
    (h : pi.toFun a = pi.toFun b) : a = b := by
  have h1 := congrArg pi.invFun h
  rw [pi.left_inv, pi.left_inv] at h1
  exact h1

/-- Evaluation of `DataPerm.swap a b` at `a`. -/
@[simp] theorem DataPerm.swap_left {D : Type} [DecidableEq D] (a b : D) :
    (DataPerm.swap a b).toFun a = b := by
  simp [DataPerm.swap]

/-- Evaluation of `DataPerm.swap a b` at `b`. -/
@[simp] theorem DataPerm.swap_right {D : Type} [DecidableEq D] (a b : D) :
    (DataPerm.swap a b).toFun b = a := by
  by_cases h : b = a <;> simp [DataPerm.swap, h]

/-- Evaluation of `DataPerm.swap a b` at any `d` distinct from `a` and `b`. -/
theorem DataPerm.swap_other {D : Type} [DecidableEq D] {a b d : D}
    (ha : Not (d = a)) (hb : Not (d = b)) : (DataPerm.swap a b).toFun d = d := by
  simp [DataPerm.swap, ha, hb]

/-- `invFun` of `DataPerm.swap a b` coincides with `toFun`. -/
@[simp] theorem DataPerm.swap_invFun {D : Type} [DecidableEq D] (a b : D) :
    (DataPerm.swap a b).invFun = (DataPerm.swap a b).toFun := rfl

/-- Constructive finite-bijection extension: any two equal-length duplicate-free lists `xs`, `ys`
    are mapped pointwise by a global permutation `pi : DataPerm D`. -/
theorem DataPerm.extendBij {D : Type} [DecidableEq D] (xs ys : List D)
    (hnd1 : xs.Nodup) (hnd2 : ys.Nodup) (hlen : xs.length = ys.length) :
    Exists fun pi : DataPerm D =>
      (forall i (h : i < xs.length), Exists fun hy : i < ys.length =>
        pi.toFun (xs[i]'h) = ys[i]'hy) /\
      (forall x, LMem x xs -> LMem (pi.toFun x) ys) /\
      (forall y, LMem y ys -> LMem (pi.invFun y) xs) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          refine Exists.intro (DataPerm.id D) (And.intro (fun i h => ?_) (And.intro ?_ ?_))
          . cases h
          . intro x hx; cases hx
          . intro y hy; cases hy
      | cons _ _ => simp at hlen
  | cons a xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons b ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnd1' := List.nodup_cons.mp hnd1
          have hnd2' := List.nodup_cons.mp hnd2
          cases ih ys hnd1'.2 hnd2'.2 hlen with | intro pi0 hpi0 =>
          have ha_ne : forall y : D, LMem y ys -> Not (y = pi0.toFun a) := by
            intro y hy heq
            have h0 := congrArg pi0.invFun heq
            rw [pi0.left_inv] at h0
            have hinv : a = pi0.invFun y := h0.symm
            rw [hinv] at hnd1'
            exact hnd1'.1 (hpi0.2.2 y hy)
          have hfix : forall y : D, LMem y ys ->
              (DataPerm.swap (pi0.toFun a) b).toFun y = y := fun y hy =>
            DataPerm.swap_other (ha_ne y hy) (fun heq => hnd2'.1 (by rw [<- heq]; exact hy))
          let pi := DataPerm.comp (DataPerm.swap (pi0.toFun a) b) pi0
          refine Exists.intro pi (And.intro ?_ (And.intro ?_ ?_))
          . intro i hi
            cases i with
            | zero =>
                refine Exists.intro (Nat.zero_lt_succ ys.length) ?_
                simp only [pi, DataPerm.comp, List.getElem_cons_zero, DataPerm.swap_left]
            | succ k =>
                have hk : k < xs.length := by simp at hi; omega
                cases hpi0.1 k hk with | intro hky heqk =>
                refine Exists.intro (Nat.succ_lt_succ hky) ?_
                simp only [pi, DataPerm.comp, List.getElem_cons_succ]
                rw [hfix _ (hpi0.2.1 (xs[k]'hk) (List.getElem_mem hk)), heqk]
          . intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            . simp [pi, DataPerm.comp]
            . have hy := hpi0.2.1 x hmem
              rw [show pi.toFun x = pi0.toFun x from hfix _ hy]
              exact List.mem_cons_of_mem b hy
          . intro y hy
            rcases List.mem_cons.mp hy with rfl | hmem
            . simp [pi, DataPerm.comp, pi0.left_inv]
            . have hne1 := ha_ne y hmem
              have hne2 : Not (y = b) := fun heq => hnd2'.1 (by rw [<- heq]; exact hmem)
              simp only [pi, DataPerm.comp, DataPerm.swap_invFun, DataPerm.swap_other hne1 hne2]
              exact List.mem_cons_of_mem a (hpi0.2.2 y hmem)

/-- Finite-bijection extension fixing a shared prefix `common` and mapping `xs` to `ys`,
    when `xs` and `ys` are each disjoint from `common`. -/
theorem DataPerm.extendBijFixing {D : Type} [DecidableEq D]
    (common xs ys : List D) (hndC : common.Nodup) (hndX : xs.Nodup) (hndY : ys.Nodup)
    (hdisjX : forall c, LMem c common -> Not (LMem c xs))
    (hdisjY : forall c, LMem c common -> Not (LMem c ys))
    (hlen : xs.length = ys.length) :
    Exists fun pi : DataPerm D =>
      (forall c, LMem c common -> pi.toFun c = c) /\
      (forall i (h : i < xs.length), Exists fun hy : i < ys.length =>
        pi.toFun (xs[i]'h) = ys[i]'hy) := by
  have hndCX : (common ++ xs).Nodup := by
    refine List.nodup_append.mpr (And.intro hndC (And.intro hndX ?_))
    intro c hc d hd heq
    rw [heq] at hc
    exact hdisjX d hc hd
  have hndCY : (common ++ ys).Nodup :=
    List.nodup_append.mpr (And.intro hndC (And.intro hndY
      (fun c hc d hd heq => by rw [heq] at hc; exact hdisjY d hc hd)))
  cases DataPerm.extendBij (common ++ xs) (common ++ ys) hndCX hndCY (by simp [hlen]) with
  | intro pi hpi =>
      refine Exists.intro pi (And.intro ?_ ?_)
      . intro c hc
        cases List.getElem_of_mem hc with | intro idx hidx =>
        cases hidx with | intro hlt heq =>
        cases hpi.1 idx (by simp; omega) with | intro _ hget =>
        rwa [List.getElem_append_left hlt, List.getElem_append_left (by omega), heq] at hget
      . intro i hi
        have hlt' : common.length + i < (common ++ xs).length := by simp; omega
        cases hpi.1 (common.length + i) hlt' with | intro hly hget =>
        have hy : i < ys.length := by simp at hly; omega
        refine Exists.intro hy ?_
        have h1 : (common ++ xs)[common.length + i]'hlt' = xs[i]'hi := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
        have h2 : (common ++ ys)[common.length + i]'hly = ys[i]'hy := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
        rw [h1, h2] at hget; exact hget

/-- Apply a data permutation `pi` to a data word `w`. -/
def permWord {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) : Dataword Sigma D :=
  w.map (fun p => (p.1, pi.toFun p.2))

/-- Apply a data permutation `pi` to an origin word `w`. -/
def permOriginWord {Gamma D : Type} (pi : DataPerm D) (w : OriginWord Gamma D) :
    OriginWord Gamma D :=
  w.map (fun t => (t.1, pi.toFun t.2.1, t.2.2))

/-- `permWord` with identity permutation is the identity. -/
@[simp] theorem permWord_id {Sigma D : Type} (w : Dataword Sigma D) :
    permWord (DataPerm.id D) w = w := by
  induction w with
  | nil => rfl
  | cons p w ih => change (p.1, p.2) :: permWord (DataPerm.id D) w = p :: w; rw [ih]

/-- `permWord` preserves word length. -/
@[simp] theorem permWord_length {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    (permWord pi w).length = w.length := by simp [permWord]

/-- `permWord` distributes over append. -/
@[simp] theorem permWord_append {Sigma D : Type} (pi : DataPerm D)
    (u v : Dataword Sigma D) :
    permWord pi (u ++ v) = permWord pi u ++ permWord pi v := by simp [permWord, List.map_append]

/-- `permWord` composes permutations. -/
theorem permWord_comp {Sigma D : Type} (pi1 pi2 : DataPerm D) (w : Dataword Sigma D) :
    permWord pi1 (permWord pi2 w) = permWord (DataPerm.comp pi1 pi2) w := by
  simp only [permWord, DataPerm.comp, List.map_map]; rfl

/-- Canceling `pi.symm` and `pi` on `permWord`. -/
@[simp] theorem permWord_symm_apply {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    permWord pi.symm (permWord pi w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      change (p.1, pi.invFun (pi.toFun p.2)) :: permWord pi.symm (permWord pi w) = p :: w
      rw [pi.left_inv, ih]

/-- Canceling `pi` and `pi.symm` on `permWord`. -/
@[simp] theorem permWord_apply_symm {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    permWord pi (permWord pi.symm w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      change (p.1, pi.toFun (pi.invFun p.2)) :: permWord pi (permWord pi.symm w) = p :: w
      rw [pi.right_inv, ih]

/-- `permWord pi` is unchanged if `pi` fixes every data value occurring in `w`. -/
theorem permWord_eq_self_of_id_on {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D)
    (hid : forall d, LMem d (dataVals w) -> pi.toFun d = d) :
    permWord pi w = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      have h1 : pi.toFun p.2 = p.2 := hid p.2 (List.mem_cons_self ..)
      have h2 := ih (fun d hd => hid d (List.mem_cons_of_mem _ hd))
      change (p.1, pi.toFun p.2) :: permWord pi w = p :: w
      rw [h1, h2]

/-- Membership in `dataVals (permWord pi w)`. -/
theorem mem_dataVals_permWord {Sigma D : Type} {pi : DataPerm D} {w : Dataword Sigma D}
    {d : D} : LMem d (dataVals (permWord pi w)) <-> LMem (pi.invFun d) (dataVals w) := by
  simp only [dataVals, permWord, List.map_map, List.mem_map, Function.comp_def]
  constructor
  . intro h; cases h with | intro p hp =>
    exact Exists.intro p (And.intro hp.1 (by have h0 := congrArg pi.invFun hp.2; rwa [pi.left_inv] at h0))
  . intro h; cases h with | intro p hp =>
    exact Exists.intro p (And.intro hp.1 (by have h0 := congrArg pi.toFun hp.2; rwa [pi.right_inv] at h0))

/-- `permOriginWord` distributes over append. -/
@[simp] theorem permOriginWord_append {Gamma D : Type} (pi : DataPerm D)
    (u v : OriginWord Gamma D) :
    permOriginWord pi (u ++ v) = permOriginWord pi u ++ permOriginWord pi v := by
  simp [permOriginWord, List.map_append]

/-- Canceling `pi.symm` and `pi` on `permOriginWord`. -/
@[simp] theorem permOriginWord_symm_apply {Gamma D : Type} (pi : DataPerm D)
    (w : OriginWord Gamma D) :
    permOriginWord pi.symm (permOriginWord pi w) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
      change (t.1, pi.invFun (pi.toFun t.2.1), t.2.2) ::
        permOriginWord pi.symm (permOriginWord pi w) = t :: w
      rw [pi.left_inv, ih]

/-- Canceling `pi` and `pi.symm` on `permOriginWord`. -/
@[simp] theorem permOriginWord_apply_symm {Gamma D : Type} (pi : DataPerm D)
    (w : OriginWord Gamma D) :
    permOriginWord pi (permOriginWord pi.symm w) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
      change (t.1, pi.toFun (pi.invFun t.2.1), t.2.2) ::
        permOriginWord pi (permOriginWord pi.symm w) = t :: w
      rw [pi.right_inv, ih]

/-- `permOriginWord` composes permutations. -/
theorem permOriginWord_comp {Gamma D : Type} (pi1 pi2 : DataPerm D) (w : OriginWord Gamma D) :
    permOriginWord pi1 (permOriginWord pi2 w) = permOriginWord (DataPerm.comp pi1 pi2) w := by
  simp only [permOriginWord, DataPerm.comp, List.map_map]; rfl

/-- Replace every occurrence of `d` in `w` by `d'` (`w[d/d']`). -/
def substData {Sigma D : Type} [DecidableEq D] (d d' : D)
    (w : Dataword Sigma D) : Dataword Sigma D :=
  w.map (fun p => (p.1, if p.2 = d then d' else p.2))

/-- `substData` distributes over append. -/
@[simp] theorem substData_append {Sigma D : Type} [DecidableEq D] (d d' : D)
    (u v : Dataword Sigma D) :
    substData d d' (u ++ v) = substData d d' u ++ substData d d' v := by
  simp [substData, List.map_append]

/-- `substData d d w = w`. -/
@[simp] theorem substData_self {Sigma D : Type} [DecidableEq D] (d : D)
    (w : Dataword Sigma D) : substData d d w = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      cases p with | mk s x =>
      change (s, if x = d then d else x) :: substData d d w = (s, x) :: w
      by_cases h : x = d <;> simp [h, ih]

/-- `substData d d' w = w` whenever `d` does not occur in `w`. -/
theorem substData_of_not_mem {Sigma D : Type} [DecidableEq D] {d d' : D}
    {w : Dataword Sigma D} (h : Not (LMem d (dataVals w))) :
    substData d d' w = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      simp only [dataVals, List.map_cons, List.mem_cons] at h
      have hne : Not (p.2 = d) := fun heq => h (Or.inl heq.symm)
      have hrec := ih (fun hm => h (Or.inr hm))
      change (p.1, if p.2 = d then d' else p.2) :: substData d d' w = p :: w
      simp [hne, hrec]

/-- Applying `DataPerm.swap d d'` equals `substData d d'` when `d'` does not occur in `w`. -/
theorem permWord_swap_eq_substData {Sigma D : Type} [DecidableEq D] {d d' : D}
    {w : Dataword Sigma D} (h : Not (LMem d' (dataVals w))) :
    permWord (DataPerm.swap d d') w = substData d d' w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      simp only [dataVals, List.map_cons, List.mem_cons] at h
      have hne : Not (p.2 = d') := fun heq => h (Or.inl heq.symm)
      have hrec := ih (fun hm => h (Or.inr hm))
      change (p.1, (DataPerm.swap d d').toFun p.2) :: permWord (DataPerm.swap d d') w =
        (p.1, if p.2 = d then d' else p.2) :: substData d d' w
      rw [hrec]; congr 2
      by_cases hd : p.2 = d <;> simp [DataPerm.swap, hd, hne]

/-- `permWord` distributes over `substData`. -/
theorem permWord_substData {Sigma D : Type} [DecidableEq D] (pi : DataPerm D)
    (d d' : D) (w : Dataword Sigma D) :
    permWord pi (substData d d' w) = substData (pi.toFun d) (pi.toFun d') (permWord pi w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      change (p.1, pi.toFun (if p.2 = d then d' else p.2)) :: permWord pi (substData d d' w) =
        (p.1, if pi.toFun p.2 = pi.toFun d then pi.toFun d' else pi.toFun p.2) ::
          substData (pi.toFun d) (pi.toFun d') (permWord pi w)
      by_cases h : p.2 = d
      . simp [h, ih]
      . have hpi : Not (pi.toFun p.2 = pi.toFun d) := fun heq => h (pi.toFun_inj heq)
        simp [h, hpi, ih]

/-- Data word isomorphism `w1 ~ w2`: equal length, pointwise equal letters, and identical
    pairwise data equality pattern. -/
def DataIsomorphic {Sigma D : Type} (w1 w2 : Dataword Sigma D) : Prop :=
  w1.length = w2.length /\
    (forall i (h1 : i < w1.length) (h2 : i < w2.length), (w1[i]'h1).1 = (w2[i]'h2).1) /\
    (forall i j (hi1 : i < w1.length) (hj1 : j < w1.length)
        (hi2 : i < w2.length) (hj2 : j < w2.length),
      ((w1[i]'hi1).2 = (w1[j]'hj1).2 <-> (w2[i]'hi2).2 = (w2[j]'hj2).2))

/-- Permuting a data word preserves isomorphism (`permWord pi w ~ w`). -/
theorem permWord_isomorphic {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    DataIsomorphic (permWord pi w) w := by
  refine And.intro (permWord_length pi w) (And.intro ?_ ?_)
  . intro i hi1 hi2; simp [permWord]
  . intro i j hi1 hj1 hi2 hj2
    simp only [permWord, List.getElem_map]
    exact Iff.intro (fun h => pi.toFun_inj h) (fun h => by rw [h])

/-- `d'` is a safe replacement for `d` in `w` when `w[d/d'] ~ w`. -/
def SafeReplacement {Sigma D : Type} [DecidableEq D] (d d' : D)
    (w : Dataword Sigma D) : Prop :=
  DataIsomorphic (substData d d' w) w

/-- Exact characterization of `SafeReplacement d d' w`: either `d' = d`, or `d` does not occur
    in `w`, or `d'` does not occur in `w`. -/
theorem safeReplacement_iff {Sigma D : Type} [DecidableEq D] {d d' : D}
    {w : Dataword Sigma D} :
    SafeReplacement d d' w <->
      (d' = d \/ Not (LMem d (dataVals w)) \/ Not (LMem d' (dataVals w))) := by
  have subLen : (substData d d' w).length = w.length := by simp [substData]
  have not_mem_idx : forall x, Not (LMem x (dataVals w)) ->
      forall k (hk : k < w.length), Not ((w[k]'hk).2 = x) := fun x hx k hk h0 =>
    hx (List.mem_map.mpr (Exists.intro (w[k]'hk) (And.intro (List.getElem_mem hk) h0)))
  constructor
  . intro h
    by_cases heq : d' = d
    . exact Or.inl heq
    . by_cases hd : LMem d (dataVals w)
      . by_cases hd' : LMem d' (dataVals w)
        . exfalso
          cases List.mem_map.mp hd with | intro p1 hp1 =>
          cases List.mem_map.mp hd' with | intro p2 hp2 =>
          cases List.getElem_of_mem hp1.1 with | intro i hi =>
          cases List.getElem_of_mem hp2.1 with | intro j hj =>
          have hsi : (w[i]'hi.1).2 = d := by rw [hi.2]; exact hp1.2
          have hsj : (w[j]'hj.1).2 = d' := by rw [hj.2]; exact hp2.2
          have hiS : i < (substData d d' w).length := by simp [substData, hi.1]
          have hjS : j < (substData d d' w).length := by simp [substData, hj.1]
          have heqSub : ((substData d d' w)[i]'hiS).2 = ((substData d d' w)[j]'hjS).2 := by
            simp only [substData, List.getElem_map, hsi, hsj, ite_true]; simp [heq]
          have heqOrig := (h.2.2 i j hiS hjS hi.1 hj.1).mp heqSub
          rw [hsi, hsj] at heqOrig
          exact heq heqOrig.symm
        . exact Or.inr (Or.inr hd')
      . exact Or.inr (Or.inl hd)
  . intro h
    rcases h with rfl | hd | hd'
    . unfold SafeReplacement; rw [substData_self]
      exact And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => Iff.rfl))
    . refine And.intro subLen (And.intro (fun i _ _ => by simp [substData]) (fun i j _ _ hi2 hj2 => ?_))
      simp [substData, not_mem_idx d hd i hi2, not_mem_idx d hd j hj2]
    . refine And.intro subLen (And.intro (fun i _ _ => by simp [substData]) (fun i j _ _ hi2 hj2 => ?_))
      have hi1 := not_mem_idx d' hd' i hi2
      have hj1 := not_mem_idx d' hd' j hj2
      have hne1 : Not (d' = (w[j]'hj2).2) := fun h0 => hj1 h0.symm
      by_cases hpi : (w[i]'hi2).2 = d <;> by_cases hpj : (w[j]'hj2).2 = d
      . simp [substData, hpi, hpj]
      . have hpj' : Not (d = (w[j]'hj2).2) := fun h0 => hpj h0.symm
        simp [substData, hpi, hpj, hne1, hpj']
      . simp [substData, hpi, hpj, hi1]
      . simp [substData, hpi, hpj]

/-- Any value `d'` not occurring in `w` is a safe replacement for any `d` in `w`. -/
theorem safeReplacement_of_not_mem {Sigma D : Type} [DecidableEq D] {d d' : D}
    {w : Dataword Sigma D} (h : Not (LMem d' (dataVals w))) :
    SafeReplacement d d' w :=
  safeReplacement_iff.mpr (Or.inr (Or.inr h))

/-- `SafeReplacement` is equivariant under data permutations. -/
theorem safeReplacement_perm {Sigma D : Type} [DecidableEq D] (pi : DataPerm D)
    {d d' : D} {w : Dataword Sigma D} (hs : SafeReplacement d d' w) :
    SafeReplacement (pi.toFun d) (pi.toFun d') (permWord pi w) := by
  rw [safeReplacement_iff] at hs; rw [safeReplacement_iff]
  rcases hs with rfl | h1 | h2
  . exact Or.inl rfl
  . refine Or.inr (Or.inl (fun hmem => h1 ?_))
    simp only [dataVals, permWord, List.map_map, List.mem_map] at hmem
    cases hmem with | intro p hp =>
    exact List.mem_map.mpr (Exists.intro p (And.intro hp.1 (pi.toFun_inj hp.2)))
  . refine Or.inr (Or.inr (fun hmem => h2 ?_))
    simp only [dataVals, permWord, List.map_map, List.mem_map] at hmem
    cases hmem with | intro p hp =>
    exact List.mem_map.mpr (Exists.intro p (And.intro hp.1 (pi.toFun_inj hp.2)))

end Preliminaries

/-! ## Section 2: Transductions and Deterministic Copyless SSRT Model (Definition 1) -/

section TransductionAndSSRT

/-- A data word transduction mapping `(Sigma * D)*` to `(Gamma * D * Nat)*` with valid 1-based
    input-origin indices `1 <= o <= |w|`. -/
structure Transduction (Sigma Gamma D : Type) where
  -- Output origin word on input `w`.
  run : Dataword Sigma D -> OriginWord Gamma D
  -- Every output triple carries a valid 1-based position in `w`.
  origins_valid : forall w g d o, LMem (g, d, o) (run w) -> 1 <= o /\ o <= w.length

/-- Permutation invariance: `f(pi(w)) = pi(f(w))` for every permutation `pi` and word `w`. -/
def PermInvariant {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D) : Prop :=
  forall (pi : DataPerm D) (w : Dataword Sigma D),
    f.run (permWord pi w) = permOriginWord pi (f.run w)

/-- No data peeking: every output data value `d` emitted at origin `o` occurred in the input at
    some position `i <= o`. -/
def WithoutDataPeeking {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D) : Prop :=
  forall (w : Dataword Sigma D) (g : Gamma) (d : D) (o : Nat),
    LMem (g, d, o) (f.run w) ->
    Exists fun i : Nat => 1 <= i /\ i <= o /\ Exists fun s : Sigma => w[i - 1]? = some (s, d)

/-- Without data peeking, the output on the empty word is empty. -/
theorem withoutDataPeeking_nil {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (_hn : WithoutDataPeeking f) : f.run [] = [] := by
  cases h : f.run [] with
  | nil => rfl
  | cons t ts =>
      cases t with | mk g rest =>
      cases rest with | mk d o =>
      have hmem : LMem (g, d, o) (f.run []) := by rw [h]; exact List.mem_cons_self ..
      have hv := f.origins_valid [] g d o hmem
      simp only [List.length_nil] at hv; omega

/-- Without data peeking, every data value in `f(w)` occurs in `w`. -/
theorem withoutDataPeeking_mem_dataVals {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hn : WithoutDataPeeking f) {w : Dataword Sigma D} {g : Gamma} {d : D} {o : Nat}
    (hmem : LMem (g, d, o) (f.run w)) : LMem d (dataVals w) := by
  cases hn w g d o hmem with | intro i hi =>
  cases hi.2.2 with | intro s hs =>
  have hget : w[i - 1]? = some (s, d) := hs
  have hlt : i - 1 < w.length := by
    by_cases h0 : i - 1 < w.length
    . exact h0
    . rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
  rw [List.getElem?_eq_getElem hlt] at hget
  injection hget with hpair
  have hmemw : LMem (s, d) w := by rw [<- hpair]; exact List.getElem_mem hlt
  exact List.mem_map.mpr (Exists.intro (s, d) (And.intro hmemw rfl))

/-- Count of triples in `out` whose origin equals `o`. -/
def originCount {Gamma D : Type} (o : Nat) (out : OriginWord Gamma D) : Nat :=
  (out.filter (fun t => t.2.2 == o)).length

/-- Upper bound on `out.length` given a uniform bound `K` on `originCount o out` across `1..n`. -/
theorem length_le_mul_of_originCount {Gamma D : Type} {out : OriginWord Gamma D}
    {n K : Nat} (hvalid : forall g d o, LMem (g, d, o) out -> 1 <= o /\ o <= n)
    (hcnt : forall o, originCount o out <= K) : out.length <= n * K := by
  have aux : forall m : Nat, (out.filter (fun t => decide (t.2.2 <= m))).length <= m * K := by
    intro m
    induction m with
    | zero =>
        have hempty : out.filter (fun t => decide (t.2.2 <= 0)) = [] := List.filter_eq_nil_iff.mpr
          (fun t ht => by have hv := hvalid t.1 t.2.1 t.2.2 ht; simp only [decide_eq_true_eq]; omega)
        rw [hempty]; exact Nat.zero_le _
    | succ m ih =>
        have hpart : (out.filter (fun t => decide (t.2.2 <= m + 1))).length <=
            (out.filter (fun t => decide (t.2.2 <= m))).length + originCount (m + 1) out := by
          unfold originCount; clear ih hvalid hcnt
          induction out with
          | nil => simp
          | cons t ts ihs =>
              simp only [List.filter_cons]
              by_cases h1 : t.2.2 <= m + 1
              . by_cases h2 : t.2.2 <= m
                . have hne : (t.2.2 == m + 1) = false := beq_false_of_ne (by omega)
                  simp [h1, h2, hne]; omega
                . have heq : (t.2.2 == m + 1) = true := beq_iff_eq.mpr (by omega)
                  simp [h1, h2, heq]; omega
              . have h2 : Not (t.2.2 <= m) := by omega
                have hne : (t.2.2 == m + 1) = false := beq_false_of_ne (by omega)
                simp [h1, h2, hne]; exact ihs
        calc _ <= (out.filter (fun t => decide (t.2.2 <= m))).length + originCount (m + 1) out := hpart
          _ <= m * K + K := Nat.add_le_add ih (hcnt (m + 1))
          _ = (m + 1) * K := by rw [Nat.succ_mul]
  have hall : out.filter (fun t => decide (t.2.2 <= n)) = out :=
    List.filter_eq_self.mpr (fun t ht => by simp only [decide_eq_true_eq]; exact (hvalid t.1 t.2.1 t.2.2 ht).2)
  have hres := aux n; rwa [hall] at hres

/-- Linear blow-up: there is a constant `K` bounding output positions per input origin. -/
def LinearBlowup {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D) : Prop :=
  Exists fun K : Nat => forall (w : Dataword Sigma D) (o : Nat), originCount o (f.run w) <= K

/-- Boolean combination of register equality/disequality constraints (`Phi` in Definition 1). -/
inductive RegGuard (R : Type) : Type where
  -- Always satisfied guard.
  | tt
  -- Always false guard.
  | ff
  -- Holds when register `r` is defined and equals the current data value (`r=`).
  | eqReg (r : R)
  -- Holds when register `r` is undefined or differs from the current data value (`r!=`).
  | neReg (r : R)
  -- Conjunction of two guards.
  | andG (g1 g2 : RegGuard R)
  -- Disjunction of two guards.
  | orG (g1 g2 : RegGuard R)
  -- Negation of a guard.
  | notG (g : RegGuard R)
  deriving DecidableEq, Repr

/-- Evaluate a register guard on data value `d` and partial register valuation `regVal`. -/
def evalGuard {R D : Type} [DecidableEq D] (d : D) (regVal : R -> Option D) :
    RegGuard R -> Bool
  | .tt => true
  | .ff => false
  | .eqReg r => match regVal r with
      | none => false
      | some v => d == v
  | .neReg r => match regVal r with
      | none => true
      | some v => d != v
  | .andG g1 g2 => evalGuard d regVal g1 && evalGuard d regVal g2
  | .orG g1 g2 => evalGuard d regVal g1 || evalGuard d regVal g2
  | .notG g => !(evalGuard d regVal g)

/-- Guard evaluation is invariant under simultaneous data permutation. -/
theorem evalGuard_perm {R D : Type} [DecidableEq D] (pi : DataPerm D)
    (d : D) (regVal : R -> Option D) (g : RegGuard R) :
    evalGuard (pi.toFun d) (fun r => Option.map pi.toFun (regVal r)) g =
      evalGuard d regVal g := by
  induction g with
  | tt => rfl
  | ff => rfl
  | eqReg r =>
      simp only [evalGuard]
      cases regVal r with
      | none => rfl
      | some v =>
          by_cases h : d = v
          . rw [h]; simp
          . simp [Option.map_some, beq_false_of_ne h, beq_false_of_ne (fun heq => h (pi.toFun_inj heq))]
  | neReg r =>
      simp only [evalGuard]
      cases regVal r with
      | none => rfl
      | some v =>
          by_cases h : d = v
          . rw [h]; simp
          . simp [Option.map_some, bne, beq_false_of_ne h, beq_false_of_ne (fun heq => h (pi.toFun_inj heq))]
  | andG g1 g2 ih1 ih2 => simp only [evalGuard, ih1, ih2]
  | orG g1 g2 ih1 ih2 => simp only [evalGuard, ih1, ih2]
  | notG g ih => simp only [evalGuard, ih]

/-- Atoms in SSRT variable update templates and output templates (`(Gamma * R_hat) \cup X`). -/
inductive OutAtom (Gamma R X : Type) : Type where
  -- Output `(gamma, curr)` paired with the current data value and position.
  | curr (g : Gamma)
  -- Output `(gamma, r)` paired with register `r`'s stored data value and current position.
  | reg (g : Gamma) (r : R)
  -- Splice the contents of data word variable `x`.
  | var (x : X)
  deriving DecidableEq, Repr

/-- Count occurrences of variable `x` inside one atom list. -/
def countVarInAtoms {Gamma R X : Type} [DecidableEq X] (x : X)
    (atoms : List (OutAtom Gamma R X)) : Nat :=
  (atoms.filter (fun a => match a with | .var y => y == x | _ => false)).length

/-- Count occurrences of variable `x` across `{ud y | y in vars}`. -/
def countVarInUpdate {Gamma R X : Type} [DecidableEq X] (x : X)
    (vars : List X) (ud : X -> List (OutAtom Gamma R X)) : Nat :=
  vars.foldl (fun acc y => acc + countVarInAtoms x (ud y)) 0

/-- Helper: `countVarInAtoms` over `append` sums over parts. -/
theorem countVarInAtoms_append {Gamma R X : Type} [DecidableEq X] (x : X)
    (xs ys : List (OutAtom Gamma R X)) :
    countVarInAtoms x (xs ++ ys) = countVarInAtoms x xs + countVarInAtoms x ys := by
  simp [countVarInAtoms, List.filter_append, List.length_append]

/-- Single transition of a deterministic copyless SSRT. -/
structure SSRTTransition (Sigma Gamma Q R X : Type) where
  -- Source control state.
  src : Q
  -- Input letter matched by this transition.
  sym : Sigma
  -- Guard on current data value and registers.
  guard : RegGuard R
  -- Target control state.
  dst : Q
  -- Registers assigned the current data value on this transition.
  assignRegs : List R
  -- Copyless update function for data word variables.
  ud : X -> List (OutAtom Gamma R X)

/-- Deterministic copyless Streaming String Register Transducer (Definition 1).
    Incorporates the empty-word guard restricting `O(q0)` to `X*`. -/
structure SSRT (Sigma Gamma : Type) where
  -- Finite control state type.
  Q : Type
  -- Finite register type.
  R : Type
  -- Finite data word variable type.
  X : Type
  -- Decidable equality on control states.
  [decQ : DecidableEq Q]
  -- Decidable equality on registers.
  [decR : DecidableEq R]
  -- Decidable equality on variables.
  [decX : DecidableEq X]
  -- Finite list of all control states.
  states : List Q
  -- No duplicates in `states`.
  states_nodup : states.Nodup
  -- Completeness of `states`.
  mem_states : forall q : Q, LMem q states
  -- Finite list of all registers.
  regs : List R
  -- No duplicates in `regs`.
  regs_nodup : regs.Nodup
  -- Completeness of `regs`.
  mem_regs : forall r : R, LMem r regs
  -- Finite list of all data word variables.
  vars : List X
  -- No duplicates in `vars`.
  vars_nodup : vars.Nodup
  -- Completeness of `vars`.
  mem_vars : forall x : X, LMem x vars
  -- Initial control state.
  q0 : Q
  -- Initial state membership.
  q0_mem : LMem q0 states
  -- Partial output template `O(q)`.
  output : Q -> Option (List (OutAtom Gamma R X))
  -- Empty-word guard: `O(q0)` may reference only data word variables in `X*`.
  init_output_vars_only : forall atoms, output q0 = some atoms ->
    forall a, LMem a atoms -> Exists fun x => a = OutAtom.var x
  -- Copylessness of `O(q)`: each variable occurs at most once in `O(q)`.
  output_copyless : forall q atoms x, output q = some atoms ->
    countVarInAtoms x atoms <= 1
  -- Finite list of transitions.
  transitions : List (SSRTTransition Sigma Gamma Q R X)
  -- Assigned registers belong to `regs`.
  transitions_regs_mem : forall t r, LMem t transitions -> LMem r t.assignRegs -> LMem r regs
  -- Copylessness of transitions: each variable occurs at most once across `{ud y | y in vars}`.
  transitions_copyless : forall t x, LMem t transitions ->
    countVarInUpdate x vars t.ud <= 1
  -- Determinism: distinct transitions sharing `(src, sym)` have mutually exclusive guards.
  deterministic : forall (D : Type) [DecidableEq D] i j
    (hi : i < transitions.length) (hj : j < transitions.length),
    i != j ->
    (transitions[i]'hi).src = (transitions[j]'hj).src ->
    (transitions[i]'hi).sym = (transitions[j]'hj).sym ->
    forall (d : D) (regVal : R -> Option D),
      Not (evalGuard d regVal (transitions[i]'hi).guard = true /\
        evalGuard d regVal (transitions[j]'hj).guard = true)

-- Register `DecidableEq` instances for `SSRT` components.
attribute [instance] SSRT.decQ SSRT.decR SSRT.decX

/-- Valuation assigning partial register values (`R -> Option D`) and data word variable contents
    (`X -> OriginWord Gamma D`). -/
structure SSRTVal (R X Gamma D : Type) where
  -- Partial valuation on registers.
  reg : R -> Option D
  -- Valuation on data word variables.
  var : X -> OriginWord Gamma D

/-- Initial valuation `val_eps` with all registers undefined and all variables empty. -/
def initSSRTVal {R X Gamma D : Type} : SSRTVal R X Gamma D where
  reg := fun _ => none
  var := fun _ => []

/-- Permute all data values stored in a valuation `val` by `pi`. -/
def permSSRTVal {R X Gamma D : Type} (pi : DataPerm D) (val : SSRTVal R X Gamma D) :
    SSRTVal R X Gamma D where
  reg := fun r => Option.map pi.toFun (val.reg r)
  var := fun x => permOriginWord pi (val.var x)

/-- Evaluate an output atom list at step/position `pos` and current/last data value `curData`,
    failing (`none`) if `curr` or an undefined register is evaluated or `pos = 0`. -/
def evalAtoms {Gamma R X D : Type} (pos : Nat) (curData : Option D)
    (val : SSRTVal R X Gamma D) : List (OutAtom Gamma R X) -> Option (OriginWord Gamma D)
  | [] => some []
  | a :: rest =>
      match evalAtoms pos curData val rest with
      | none => none
      | some restOut =>
          match a with
          | .var y => some (val.var y ++ restOut)
          | .curr g =>
              match curData with
              | none => none
              | some d => if pos = 0 then none else some ((g, d, pos) :: restOut)
          | .reg g r =>
              match val.reg r with
              | none => none
              | some dr => if pos = 0 then none else some ((g, dr, pos) :: restOut)

/-- `evalAtoms` commutes with append when both segments succeed. -/
theorem evalAtoms_append {Gamma R X D : Type} (pos : Nat) (curData : Option D)
    (val : SSRTVal R X Gamma D) (xs ys : List (OutAtom Gamma R X)) :
    evalAtoms pos curData val (xs ++ ys) =
      match evalAtoms pos curData val xs, evalAtoms pos curData val ys with
      | some ox, some oy => some (ox ++ oy)
      | _, _ => none := by
  induction xs with
  | nil =>
      simp only [List.nil_append, evalAtoms]
      cases evalAtoms pos curData val ys <;> rfl
  | cons a xs ih =>
      simp only [List.cons_append, evalAtoms, ih]
      cases hys : evalAtoms pos curData val ys with
      | none => cases evalAtoms pos curData val xs <;> simp
      | some oy =>
          cases hxs : evalAtoms pos curData val xs with
          | none => simp
          | some ox =>
              cases a with
              | var y => simp [List.append_assoc]
              | curr g =>
                  cases curData with
                  | none => simp
                  | some d => by_cases hp : pos = 0 <;> simp [hp]
              | reg g r =>
                  cases hreg : val.reg r with
                  | none => simp [hreg]
                  | some dr => by_cases hp : pos = 0 <;> simp [hreg, hp]

/-- `evalAtoms` commutes with `permSSRTVal` and `permOriginWord`. -/
theorem evalAtoms_perm {Gamma R X D : Type} (pi : DataPerm D) (pos : Nat)
    (curData : Option D) (val : SSRTVal R X Gamma D) (atoms : List (OutAtom Gamma R X)) :
    evalAtoms pos (Option.map pi.toFun curData) (permSSRTVal pi val) atoms =
      Option.map (permOriginWord pi) (evalAtoms pos curData val atoms) := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
      simp only [evalAtoms, ih]
      cases evalAtoms pos curData val rest with
      | none => simp
      | some restOut =>
          simp only [Option.map_some]
          cases a with
          | var y => simp [permSSRTVal, permOriginWord_append]
          | curr g =>
              cases curData with
              | none => simp
              | some d => by_cases hp : pos = 0 <;> simp [hp, permOriginWord]
          | reg g r =>
              simp only [permSSRTVal]
              cases val.reg r with
              | none => simp
              | some dr => by_cases hp : pos = 0 <;> simp [hp, permOriginWord]

/-- Find the unique transition matching `(q, sym, d, regVal)`. -/
def findTransition {Sigma Gamma Q R X D : Type} [DecidableEq Q] [DecidableEq Sigma]
    [DecidableEq D] (ts : List (SSRTTransition Sigma Gamma Q R X)) (q : Q) (sym : Sigma)
    (d : D) (regVal : R -> Option D) : Option (SSRTTransition Sigma Gamma Q R X) :=
  ts.find? (fun t => (t.src == q) && (t.sym == sym) && evalGuard d regVal t.guard)

/-- `findTransition` specification: returns an element of `ts` matching `(q, sym, d, regVal)`. -/
theorem findTransition_mem_iff {Sigma Gamma Q R X D : Type} [DecidableEq Q] [DecidableEq Sigma]
    [DecidableEq D] {ts : List (SSRTTransition Sigma Gamma Q R X)} {q : Q} {sym : Sigma}
    {d : D} {regVal : R -> Option D} {t : SSRTTransition Sigma Gamma Q R X} :
    findTransition ts q sym d regVal = some t ->
    LMem t ts /\ t.src = q /\ t.sym = sym /\ evalGuard d regVal t.guard = true := by
  intro h
  unfold findTransition at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact And.intro hmem (And.intro hpred.1.1 (And.intro hpred.1.2 hpred.2))

/-- Check whether every `ud x` (`x in vars`) evaluates to `some` at `(i + 1, d, val)`. -/
def allVarsDefinedB {Gamma R X D : Type} (vars : List X) (i : Nat) (d : D)
    (val : SSRTVal R X Gamma D) (ud : X -> List (OutAtom Gamma R X)) : Bool :=
  vars.all (fun x => (evalAtoms (i + 1) (some d) val (ud x)).isSome)

/-- Execute one transition `t` on configuration `(q, val, i)` reading `(sym, d)`. -/
def applyTransition {Sigma Gamma Q R X D : Type} [DecidableEq R]
    (t : SSRTTransition Sigma Gamma Q R X) (i : Nat) (d : D)
    (val : SSRTVal R X Gamma D) : Prod Q (Prod (SSRTVal R X Gamma D) Nat) :=
  let reg' : R -> Option D := fun r => if memListB r t.assignRegs then some d else val.reg r
  let var' : X -> OriginWord Gamma D := fun x =>
    match evalAtoms (i + 1) (some d) val (t.ud x) with
    | some o => o
    | none => []
  (t.dst, { reg := reg', var := var' }, i + 1)

/-- Execute one deterministic step of `S` from `(q, val, i)` on input pair `(sigma, d)`. -/
def stepSSRT {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (cfg : Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat))
    (sd : Prod Sigma D) : Option (Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat)) :=
  match findTransition S.transitions cfg.1 sd.1 sd.2 cfg.2.1.reg with
  | none => none
  | some t =>
      if allVarsDefinedB S.vars cfg.2.2 sd.2 cfg.2.1 t.ud then
        some (applyTransition t cfg.2.2 sd.2 cfg.2.1)
      else
        none

/-- Run `S` starting from an arbitrary configuration `(q, val, i)` over a data word `w`. -/
def runSSRTFrom {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] :
    Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat) -> Dataword Sigma D ->
      Option (Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat))
  | cfg, [] => some cfg
  | cfg, sd :: rest =>
      match stepSSRT S cfg sd with
      | none => none
      | some cfg' => runSSRTFrom S cfg' rest

/-- Run `S` from its initial configuration `(q0, initSSRTVal, 0)` on input `w`. -/
def runSSRT {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (w : Dataword Sigma D) :
    Option (Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat)) :=
  runSSRTFrom S (S.q0, initSSRTVal, 0) w

/-- Evaluate `S`'s final output `O(q)` after reading `w` into `(q, val, n)`. -/
def evalSSRTOutput {Sigma Gamma : Type} (S : SSRT Sigma Gamma) {D : Type}
    (w : Dataword Sigma D) (q : S.Q) (val : SSRTVal S.R S.X Gamma D) :
    Option (OriginWord Gamma D) :=
  match S.output q with
  | none => none
  | some atoms => evalAtoms w.length (w.getLast?.map Prod.snd) val atoms

/-- Full transduction semantics `[[S]](w)` returning `Option (OriginWord Gamma D)`. -/
def runSSRTFull {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (w : Dataword Sigma D) : Option (OriginWord Gamma D) :=
  match runSSRT S w with
  | none => none
  | some (q, val, _) => evalSSRTOutput S w q val

/-- Predicate stating that `S` implements transduction `f` on domain `D`. -/
def SSRTImplements {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (f : Transduction Sigma Gamma D) : Prop :=
  forall w : Dataword Sigma D, runSSRTFull S w = some (f.run w)

/-- `runSSRTFrom` splits across word concatenation `u ++ v`. -/
theorem runSSRTFrom_append {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (cfg : Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat))
    (u v : Dataword Sigma D) :
    runSSRTFrom S cfg (u ++ v) =
      match runSSRTFrom S cfg u with
      | none => none
      | some cfg' => runSSRTFrom S cfg' v := by
  induction u generalizing cfg with
  | nil => rfl
  | cons sd u ih =>
      simp only [List.cons_append, runSSRTFrom]
      cases stepSSRT S cfg sd with
      | none => rfl
      | some cfg1 => exact ih cfg1

/-- Step count component of `runSSRTFrom` advances by `w.length`. -/
theorem runSSRTFrom_step_count {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] {cfg cfg' : Prod S.Q (Prod (SSRTVal S.R S.X Gamma D) Nat)}
    {w : Dataword Sigma D} (h : runSSRTFrom S cfg w = some cfg') :
    cfg'.2.2 = cfg.2.2 + w.length := by
  induction w generalizing cfg with
  | nil =>
      simp only [runSSRTFrom, Option.some.injEq] at h
      subst h; simp
  | cons sd w ih =>
      simp only [runSSRTFrom] at h
      cases hs : stepSSRT S cfg sd with
      | none => rw [hs] at h; cases h
      | some cfg1 =>
          rw [hs] at h
          have h1 : cfg1.2.2 = cfg.2.2 + 1 := by
            unfold stepSSRT at hs
            cases hf : findTransition S.transitions cfg.1 sd.1 sd.2 cfg.2.1.reg with
            | none => rw [hf] at hs; cases hs
            | some t =>
                rw [hf] at hs
                by_cases hall : allVarsDefinedB S.vars cfg.2.2 sd.2 cfg.2.1 t.ud = true
                . simp only [hall, ite_true, applyTransition, Option.some.injEq] at hs
                  rw [<- hs]
                . simp [hall] at hs
          have hrec := ih h
          simp only [List.length_cons]
          omega

/-- `findTransition` is invariant under permuting `d` and `regVal`. -/
theorem findTransition_perm {Sigma Gamma Q R X D : Type} [DecidableEq Q] [DecidableEq Sigma]
    [DecidableEq D] (pi : DataPerm D) (ts : List (SSRTTransition Sigma Gamma Q R X))
    (q : Q) (sym : Sigma) (d : D) (regVal : R -> Option D) :
    findTransition ts q sym (pi.toFun d) (fun r => Option.map pi.toFun (regVal r)) =
      findTransition ts q sym d regVal := by
  unfold findTransition; congr 1; funext t; rw [evalGuard_perm]

/-- Equivariance of one step of `S` under data permutation `pi`. -/
theorem stepSSRT_perm {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (pi : DataPerm D) (q : S.Q) (val : SSRTVal S.R S.X Gamma D)
    (i : Nat) (sd : Prod Sigma D) :
    stepSSRT S (q, permSSRTVal pi val, i) (sd.1, pi.toFun sd.2) =
      Option.map (fun r => (r.1, permSSRTVal pi r.2.1, r.2.2)) (stepSSRT S (q, val, i) sd) := by
  unfold stepSSRT
  have hft := findTransition_perm pi S.transitions q sd.1 sd.2 val.reg
  change (match findTransition S.transitions q sd.1 (pi.toFun sd.2)
      (fun r => Option.map pi.toFun (val.reg r)) with
    | none => none
    | some t =>
        if allVarsDefinedB S.vars i (pi.toFun sd.2) (permSSRTVal pi val) t.ud then
          some (applyTransition t i (pi.toFun sd.2) (permSSRTVal pi val))
        else none) = _
  rw [hft]
  cases hf : findTransition S.transitions q sd.1 sd.2 val.reg with
  | none => rfl
  | some t =>
      dsimp only
      have hall : allVarsDefinedB S.vars i (pi.toFun sd.2) (permSSRTVal pi val) t.ud =
          allVarsDefinedB S.vars i sd.2 val t.ud := by
        unfold allVarsDefinedB; congr 1; funext x
        have hcur : Option.map pi.toFun (some sd.2) = some (pi.toFun sd.2) := rfl
        rw [<- hcur, evalAtoms_perm]
        cases evalAtoms (i + 1) (some sd.2) val (t.ud x) <;> rfl
      rw [hall]
      by_cases hb : allVarsDefinedB S.vars i sd.2 val t.ud = true
      . simp only [hb, ite_true, applyTransition, Option.map_some, Option.some.injEq]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        cases val with | mk rv vv =>
        simp only [permSSRTVal]; congr 1
        . funext r; by_cases hm : memListB r t.assignRegs = true <;> simp [hm]
        . funext x
          have hep := evalAtoms_perm pi (i + 1) (some sd.2) { reg := rv, var := vv } (t.ud x)
          change evalAtoms (i + 1) (some (pi.toFun sd.2)) (permSSRTVal pi { reg := rv, var := vv })
            (t.ud x) = _ at hep
          simp only [permSSRTVal] at hep
          rw [hep]
          cases evalAtoms (i + 1) (some sd.2) { reg := rv, var := vv } (t.ud x) <;> rfl
      . simp [hb]

/-- Equivariance of `runSSRTFrom` under data permutation `pi`. -/
theorem runSSRTFrom_perm {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (pi : DataPerm D) (q : S.Q) (val : SSRTVal S.R S.X Gamma D)
    (i : Nat) (w : Dataword Sigma D) :
    runSSRTFrom S (q, permSSRTVal pi val, i) (permWord pi w) =
      Option.map (fun r => (r.1, permSSRTVal pi r.2.1, r.2.2))
        (runSSRTFrom S (q, val, i) w) := by
  induction w generalizing q val i with
  | nil => rfl
  | cons sd w ih =>
      simp only [permWord, List.map_cons, runSSRTFrom, stepSSRT_perm S pi q val i sd]
      cases hst : stepSSRT S (q, val, i) sd with
      | none => rfl
      | some cfg' => simp only [Option.map_some]; exact ih cfg'.1 cfg'.2.1 cfg'.2.2

/-- Equivariance of `runSSRT` under data permutation `pi`. -/
theorem runSSRT_perm {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (pi : DataPerm D) (w : Dataword Sigma D) :
    runSSRT S (permWord pi w) =
      Option.map (fun r => (r.1, permSSRTVal pi r.2.1, r.2.2)) (runSSRT S w) := by
  have hinit : (initSSRTVal : SSRTVal S.R S.X Gamma D) = permSSRTVal pi initSSRTVal := by
    simp only [initSSRTVal, permSSRTVal]; congr 1
  unfold runSSRT
  have hrun := runSSRTFrom_perm S pi S.q0 initSSRTVal 0 w
  rwa [<- hinit] at hrun

/-- Helper: `getLast?` commutes with `List.map`. -/
theorem getLast?_permWord {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    (permWord pi w).getLast?.map Prod.snd =
      Option.map pi.toFun (w.getLast?.map Prod.snd) := by
  induction w with
  | nil => rfl
  | cons sd w ih =>
      cases w with
      | nil => rfl
      | cons sd2 w2 => simpa [permWord, List.getLast?_cons_cons] using ih

/-- Equivariance of `runSSRTFull` under data permutation `pi`. -/
theorem runSSRTFull_perm {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] (pi : DataPerm D) (w : Dataword Sigma D) :
    runSSRTFull S (permWord pi w) = Option.map (permOriginWord pi) (runSSRTFull S w) := by
  unfold runSSRTFull; rw [runSSRT_perm]
  cases hr : runSSRT S w with
  | none => rfl
  | some cfg =>
      simp only [Option.map_some, evalSSRTOutput]
      cases ho : S.output cfg.1 with
      | none => rfl
      | some atoms =>
          dsimp only
          rw [permWord_length, getLast?_permWord, evalAtoms_perm]

end TransductionAndSSRT

/-! ## Section 3: Offset Factored Outputs, Memorable/Vulnerable Values, and `equiv_f` -/

section FactoredOutputsAndCongruence

/-- Abstract origin markers replacing masked input segments (`Definition 3`). -/
inductive AbsOrigin : Type where
  -- Origin inside the underlined prefix `u`.
  | left
  -- Origin inside the underlined middle `v`.
  | middle
  -- Origin inside the underlined suffix `w`.
  | right
  deriving DecidableEq, Repr

/-- Elements of an offset factored output (`(*, *, abs)` or concrete `(gamma, d, o)` with `o : Int`). -/
inductive FactoredAtom (Gamma D : Type) : Type where
  -- Retained triple with signed integer origin (supports arbitrary offset shifts `f_z`).
  | concrete (g : Gamma) (d : D) (origin : Int)
  -- Abstract origin marker replacing one or more masked triples.
  | abstract (abs : AbsOrigin)
  deriving DecidableEq, Repr

/-- Prepend one `FactoredAtom` while merging adjacent identical `.abstract` markers. -/
def consCollapse {Gamma D : Type} (x : FactoredAtom Gamma D)
    (rest : List (FactoredAtom Gamma D)) : List (FactoredAtom Gamma D) :=
  match x, rest with
  | .abstract a, .abstract b :: ts =>
      if a = b then .abstract b :: ts else .abstract a :: .abstract b :: ts
  | _, _ => x :: rest

/-- Collapse consecutive identical `.abstract a` markers into a single `.abstract a`. -/
def collapseAbstract {Gamma D : Type} :
    List (FactoredAtom Gamma D) -> List (FactoredAtom Gamma D)
  | [] => []
  | x :: xs => consCollapse x (collapseAbstract xs)

/-- `consCollapse (.abstract a)` is idempotent on `consCollapse (.abstract a)`. -/
theorem consCollapse_abstract_idem {Gamma D : Type} (a : AbsOrigin)
    (l : List (FactoredAtom Gamma D)) :
    consCollapse (.abstract a) (consCollapse (.abstract a) l) =
      consCollapse (.abstract a) l := by
  cases l with
  | nil => simp [consCollapse]
  | cons y ys =>
      cases y with
      | concrete g d o => simp [consCollapse]
      | abstract b => by_cases h : a = b <;> simp [consCollapse, h]

/-- Helper: `collapseAbstract` fixes `consCollapse x (collapseAbstract xs)`. -/
private theorem collapseAbstract_consCollapse {Gamma D : Type} (x : FactoredAtom Gamma D)
    (xs : List (FactoredAtom Gamma D)) :
    collapseAbstract (consCollapse x (collapseAbstract xs)) =
      consCollapse x (collapseAbstract xs) := by
  induction xs generalizing x with
  | nil =>
      cases x <;> simp [collapseAbstract, consCollapse]
  | cons y ys ih =>
      cases x with
      | concrete g d o =>
          change FactoredAtom.concrete g d o ::
              collapseAbstract (consCollapse y (collapseAbstract ys)) =
            FactoredAtom.concrete g d o :: consCollapse y (collapseAbstract ys)
          rw [ih y]
      | abstract a =>
          cases hrec : collapseAbstract (y :: ys) with
          | nil =>
              have himp : collapseAbstract (y :: ys) = [] -> False := by
                clear hrec ih; intro h0
                cases y with
                | concrete _ _ _ => simp [collapseAbstract, consCollapse] at h0
                | abstract c =>
                    simp only [collapseAbstract] at h0
                    cases hys : collapseAbstract ys with
                    | nil => simp [hys, consCollapse] at h0
                    | cons z zs =>
                        rw [hys] at h0; cases z <;> simp [consCollapse] at h0
                        split at h0 <;> cases h0
              exact absurd hrec himp
          | cons z zs =>
              have hfix : collapseAbstract (z :: zs) = z :: zs := by rw [<- hrec]; exact ih y
              cases z with
              | concrete g0 d0 o0 =>
                  change consCollapse (.abstract a) (collapseAbstract (.concrete g0 d0 o0 :: zs)) =
                    .abstract a :: .concrete g0 d0 o0 :: zs
                  rw [hfix]; rfl
              | abstract b =>
                  by_cases hab : a = b
                  . subst hab; simpa [consCollapse] using hfix
                  . simp only [consCollapse, hab, ite_false]
                    change consCollapse (.abstract a) (collapseAbstract (.abstract b :: zs)) =
                      .abstract a :: .abstract b :: zs
                    rw [hfix]; simp [consCollapse, hab]

/-- `collapseAbstract` is idempotent. -/
theorem collapseAbstract_idem {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    collapseAbstract (collapseAbstract xs) = collapseAbstract xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact collapseAbstract_consCollapse x xs

/-- Mapping any function that fixes all `.abstract` atoms commutes with `collapseAbstract`
    up to outer collapsing. -/
theorem collapseAbstract_map_of_fix_abstract {Gamma1 D1 Gamma2 D2 : Type}
    (g : FactoredAtom Gamma1 D1 -> FactoredAtom Gamma2 D2)
    (hfix : forall a, g (.abstract a) = .abstract a)
    (xs : List (FactoredAtom Gamma1 D1)) :
    collapseAbstract (xs.map g) = collapseAbstract ((collapseAbstract xs).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | concrete c d o => simp only [List.map_cons, collapseAbstract, consCollapse, ih]
      | abstract a =>
          simp only [List.map_cons, collapseAbstract, hfix a, ih]
          cases hr : collapseAbstract xs with
          | nil => simp [consCollapse, collapseAbstract, hfix a]
          | cons y ys =>
              cases y with
              | concrete _ _ _ => simp [consCollapse, collapseAbstract, hfix a]
              | abstract b =>
                  by_cases h : a = b
                  . subst h; simp only [consCollapse, ite_true, List.map_cons, collapseAbstract, hfix a]
                    exact consCollapse_abstract_idem a (collapseAbstract (ys.map g))
                  . simp [consCollapse, h, collapseAbstract, hfix a]

/-- Mask a single origin triple according to three-part lengths `(nL, nM)` and masking flags. -/
def maskAtom3 {Gamma D : Type} (maskL maskM maskR : Bool) (nL nM : Nat)
    (t : OriginTriple Gamma D) : FactoredAtom Gamma D :=
  if t.2.2 <= nL then
    if maskL then .abstract .left else .concrete t.1 t.2.1 (Int.ofNat t.2.2)
  else if t.2.2 <= nL + nM then
    if maskM then .abstract .middle else .concrete t.1 t.2.1 (Int.ofNat t.2.2)
  else
    if maskR then .abstract .right else .concrete t.1 t.2.1 (Int.ofNat t.2.2)

/-- Three-part factored output (`Definition 3`). -/
def factorOut3 {Gamma D : Type} (maskL maskM maskR : Bool) (nL nM : Nat)
    (out : OriginWord Gamma D) : List (FactoredAtom Gamma D) :=
  collapseAbstract (out.map (maskAtom3 maskL maskM maskR nL nM))

/-- Two-part factored output (`Definition 3`): `nM = 0` and `maskM = false`. -/
def factorOut2 {Gamma D : Type} (maskL maskR : Bool) (nL : Nat)
    (out : OriginWord Gamma D) : List (FactoredAtom Gamma D) :=
  factorOut3 maskL false maskR nL 0 out

/-- Shift integer origin of a concrete atom by `z : Int`, keeping `.abstract` atoms unchanged. -/
def shiftAtom {Gamma D : Type} (z : Int) : FactoredAtom Gamma D -> FactoredAtom Gamma D
  | .concrete g d o => .concrete g d (o + z)
  | .abstract a => .abstract a

/-- Shift all concrete origins in a factored output by `z : Int` (`f_z`). -/
def shiftFactored {Gamma D : Type} (z : Int)
    (xs : List (FactoredAtom Gamma D)) : List (FactoredAtom Gamma D) :=
  xs.map (shiftAtom z)

/-- Shifting by `0` is the identity. -/
@[simp] theorem shiftFactored_zero {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    shiftFactored 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change shiftAtom 0 x :: shiftFactored 0 xs = x :: xs; rw [ih]; cases x <;> simp [shiftAtom]

/-- Shifting by `z2` then `z1` equals shifting by `z2 + z1`. -/
theorem shiftFactored_add {Gamma D : Type} (z1 z2 : Int) (xs : List (FactoredAtom Gamma D)) :
    shiftFactored z1 (shiftFactored z2 xs) = shiftFactored (z2 + z1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change shiftAtom z1 (shiftAtom z2 x) :: shiftFactored z1 (shiftFactored z2 xs) =
        shiftAtom (z2 + z1) x :: shiftFactored (z2 + z1) xs
      rw [ih]; cases x <;> simp [shiftAtom, Int.add_assoc]

/-- `shiftFactored z` commutes with `consCollapse`. -/
theorem shiftFactored_consCollapse {Gamma D : Type} (z : Int) (x : FactoredAtom Gamma D)
    (xs : List (FactoredAtom Gamma D)) :
    shiftFactored z (consCollapse x xs) = consCollapse (shiftAtom z x) (shiftFactored z xs) := by
  cases x with
  | concrete g d o => rfl
  | abstract a =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          cases y with
          | concrete _ _ _ => rfl
          | abstract b => by_cases h : a = b <;> simp [consCollapse, shiftFactored, shiftAtom, h]

/-- `shiftFactored z` commutes with `collapseAbstract`. -/
theorem shiftFactored_collapseAbstract {Gamma D : Type} (z : Int)
    (xs : List (FactoredAtom Gamma D)) :
    shiftFactored z (collapseAbstract xs) = collapseAbstract (shiftFactored z xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collapseAbstract]; rw [shiftFactored_consCollapse, ih]; rfl

/-- `shiftFactored z` is injective. -/
theorem shiftFactored_inj {Gamma D : Type} (z : Int) {xs ys : List (FactoredAtom Gamma D)}
    (h : shiftFactored z xs = shiftFactored z ys) : xs = ys := by
  have h1 := congrArg (shiftFactored (-z)) h
  rwa [shiftFactored_add, shiftFactored_add, Int.add_right_neg, shiftFactored_zero,
    shiftFactored_zero] at h1

/-- Permute the data value in a single factored atom. -/
def permFactoredAtom {Gamma D : Type} (pi : DataPerm D) :
    FactoredAtom Gamma D -> FactoredAtom Gamma D
  | .concrete g d o => .concrete g (pi.toFun d) o
  | .abstract a => .abstract a

/-- Permute all concrete data values in a factored output (`pi(f_z(u | v))`). -/
def permFactored {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) : List (FactoredAtom Gamma D) :=
  xs.map (permFactoredAtom pi)

/-- `permFactored` with identity is the identity. -/
@[simp] theorem permFactored_id {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    permFactored (DataPerm.id D) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change permFactoredAtom (DataPerm.id D) x :: permFactored (DataPerm.id D) xs = x :: xs
      rw [ih]; cases x <;> simp [permFactoredAtom, DataPerm.id]

/-- `permFactored` composes permutations. -/
theorem permFactored_comp {Gamma D : Type} (pi1 pi2 : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    permFactored pi1 (permFactored pi2 xs) = permFactored (DataPerm.comp pi1 pi2) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change permFactoredAtom pi1 (permFactoredAtom pi2 x) :: permFactored pi1 (permFactored pi2 xs) =
        permFactoredAtom (DataPerm.comp pi1 pi2) x :: permFactored (DataPerm.comp pi1 pi2) xs
      rw [ih]; cases x <;> simp [permFactoredAtom, DataPerm.comp]

/-- Canceling `pi.symm` and `pi` on `permFactored`. -/
@[simp] theorem permFactored_symm_apply {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    permFactored pi.symm (permFactored pi xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change permFactoredAtom pi.symm (permFactoredAtom pi x) :: permFactored pi.symm (permFactored pi xs) = x :: xs
      rw [ih]; cases x <;> simp [permFactoredAtom, DataPerm.symm, pi.left_inv]

/-- Canceling `pi` and `pi.symm` on `permFactored`. -/
@[simp] theorem permFactored_apply_symm {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    permFactored pi (permFactored pi.symm xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change permFactoredAtom pi (permFactoredAtom pi.symm x) :: permFactored pi (permFactored pi.symm xs) = x :: xs
      rw [ih]; cases x <;> simp [permFactoredAtom, DataPerm.symm, pi.right_inv]

/-- `permFactored` commutes with `shiftFactored`. -/
theorem permFactored_shiftFactored {Gamma D : Type} (pi : DataPerm D) (z : Int)
    (xs : List (FactoredAtom Gamma D)) :
    permFactored pi (shiftFactored z xs) = shiftFactored z (permFactored pi xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change permFactoredAtom pi (shiftAtom z x) :: permFactored pi (shiftFactored z xs) =
        shiftAtom z (permFactoredAtom pi x) :: shiftFactored z (permFactored pi xs)
      rw [ih]; cases x <;> simp [permFactoredAtom, shiftAtom]

/-- `permFactored` commutes with `consCollapse`. -/
theorem permFactored_consCollapse {Gamma D : Type} (pi : DataPerm D)
    (x : FactoredAtom Gamma D) (xs : List (FactoredAtom Gamma D)) :
    permFactored pi (consCollapse x xs) = consCollapse (permFactoredAtom pi x) (permFactored pi xs) := by
  cases x with
  | concrete g d o => rfl
  | abstract a =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          cases y with
          | concrete _ _ _ => rfl
          | abstract b => by_cases h : a = b <;> simp [consCollapse, permFactored, permFactoredAtom, h]

/-- `permFactored` commutes with `collapseAbstract`. -/
theorem permFactored_collapseAbstract {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    permFactored pi (collapseAbstract xs) = collapseAbstract (permFactored pi xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collapseAbstract]; rw [permFactored_consCollapse, ih]; rfl

/-- `permFactored` commutes with `factorOut3 (maskL, maskM, maskR)` and `permOriginWord`. -/
theorem permFactored_factorOut3 {Gamma D : Type} (pi : DataPerm D)
    (maskL maskM maskR : Bool) (nL nM : Nat) (out : OriginWord Gamma D) :
    permFactored pi (factorOut3 maskL maskM maskR nL nM out) =
      factorOut3 maskL maskM maskR nL nM (permOriginWord pi out) := by
  unfold factorOut3
  rw [permFactored_collapseAbstract]
  congr 1
  induction out with
  | nil => rfl
  | cons t ts ih =>
      change permFactoredAtom pi (maskAtom3 maskL maskM maskR nL nM t) ::
          permFactored pi (ts.map (maskAtom3 maskL maskM maskR nL nM)) =
        maskAtom3 maskL maskM maskR nL nM (t.1, pi.toFun t.2.1, t.2.2) ::
          (permOriginWord pi ts).map (maskAtom3 maskL maskM maskR nL nM)
      rw [ih]; congr 1
      unfold maskAtom3
      by_cases h1 : t.2.2 <= nL
      . simp only [h1, ite_true]; cases maskL <;> rfl
      . by_cases h2 : t.2.2 <= nL + nM
        . simp only [h1, ite_false, h2, ite_true]; cases maskM <;> rfl
        . simp only [h1, ite_false, h2]; cases maskR <;> rfl

/-- Factored output `f(u_bar | v)` masking the left prefix `u`. -/
def fOutL {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  factorOut2 true false u.length (f.run (u ++ v))

/-- Offset factored output `f_z(u_bar | v)`. -/
def fOutLz {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D) (z : Int)
    (u v : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  shiftFactored z (fOutL f u v)

/-- Factored output `f(u | v_bar)` masking the right suffix `v`. -/
def fOutR {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  factorOut2 false true u.length (f.run (u ++ v))

/-- Factored output `f(u_bar | v | w_bar)` masking both left `u` and right `w`. -/
def fOutMid {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v w : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  factorOut3 true false true u.length v.length (f.run (u ++ v ++ w))

/-- Offset factored output `f_z(u_bar | v | w_bar)`. -/
def fOutMidz {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D) (z : Int)
    (u v w : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  shiftFactored z (fOutMid f u v w)

/-- Fully abstracted three-part factored output `f(u_bar | v_bar | w_bar)`. -/
def fOutAll {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v w : Dataword Sigma D) : List (FactoredAtom Gamma D) :=
  factorOut3 true true true u.length v.length (f.run (u ++ v ++ w))

/-- Lemma 38 (three-part factored output equivariance): for permutation-invariant `f`,
    `pi(f_z(u | v | w)) = f_z(pi(u) | pi(v) | pi(w))` under any masking flags. -/
theorem lemma38_factorOut3_perm {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hinv : PermInvariant f) (pi : DataPerm D) (maskL maskM maskR : Bool)
    (z : Int) (u v w : Dataword Sigma D) :
    permFactored pi (shiftFactored z
      (factorOut3 maskL maskM maskR u.length v.length (f.run (u ++ v ++ w)))) =
    shiftFactored z (factorOut3 maskL maskM maskR
      (permWord pi u).length (permWord pi v).length
      (f.run (permWord pi u ++ permWord pi v ++ permWord pi w))) := by
  rw [permWord_length, permWord_length, <- permWord_append, <- permWord_append, hinv pi]
  rw [permFactored_shiftFactored, permFactored_factorOut3]

/-- Lemma 38 specialization for `fOutLz`: `pi(f_z(u_bar | v)) = f_z(pi(u)_bar | pi(v))`. -/
theorem lemma38_fOutLz_perm {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hinv : PermInvariant f) (pi : DataPerm D) (z : Int) (u v : Dataword Sigma D) :
    permFactored pi (fOutLz f z u v) = fOutLz f z (permWord pi u) (permWord pi v) := by
  unfold fOutLz fOutL factorOut2
  have h := lemma38_factorOut3_perm hinv pi true false false z u [] v
  simp only [permWord, List.map_nil, List.append_nil, List.length_nil] at h
  exact h

/-- Lemma 38 specialization for `fOutR`: `pi(f(u | v_bar)) = f(pi(u) | pi(v)_bar)`. -/
theorem lemma38_fOutR_perm {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hinv : PermInvariant f) (pi : DataPerm D) (u v : Dataword Sigma D) :
    permFactored pi (fOutR f u v) = fOutR f (permWord pi u) (permWord pi v) := by
  unfold fOutR factorOut2
  have h := lemma38_factorOut3_perm hinv pi false false true 0 u [] v
  simp only [permWord, List.map_nil, List.append_nil, List.length_nil, shiftFactored_zero] at h
  exact h

/-- Lemma 38 specialization for `fOutMidz`:
    `pi(f_z(u_bar | v | w_bar)) = f_z(pi(u)_bar | pi(v) | pi(w)_bar)`. -/
theorem lemma38_fOutMidz_perm {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hinv : PermInvariant f) (pi : DataPerm D) (z : Int) (u v w : Dataword Sigma D) :
    permFactored pi (fOutMidz f z u v w) =
      fOutMidz f z (permWord pi u) (permWord pi v) (permWord pi w) :=
  lemma38_factorOut3_perm hinv pi true false true z u v w

/-- `d` is `f`-memorable in `u` (`Definition 4`) if some suffix `v` and safe replacement `d'` in
    `u` distinguish `f(u[d/d']_bar | v)` from `f(u_bar | v)`. -/
def Memorable {Sigma Gamma D : Type} [DecidableEq D] (f : Transduction Sigma Gamma D)
    (d : D) (u : Dataword Sigma D) : Prop :=
  Exists fun v : Dataword Sigma D =>
    Exists fun d' : D =>
      SafeReplacement d d' u /\ Not (fOutL f (substData d d' u) v = fOutL f u v)

/-- `d` is `f`-vulnerable in `u` (`Definition 5`) if there exist `u'`, `v`, and safe replacement
    `d'` in `u ++ u' ++ v` with `d` absent from `u'` such that `f(u u' | v[d/d']_bar) != f(u u' | v_bar)`. -/
def Vulnerable {Sigma Gamma D : Type} [DecidableEq D] (f : Transduction Sigma Gamma D)
    (d : D) (u : Dataword Sigma D) : Prop :=
  Exists fun u' : Dataword Sigma D =>
    Exists fun v : Dataword Sigma D =>
      Exists fun d' : D =>
        Not (LMem d (dataVals u')) /\
        SafeReplacement d d' (u ++ u' ++ v) /\
        Not (fOutR f (u ++ u') (substData d d' v) = fOutR f (u ++ u') v)

/-- `d` is `f`-influencing in `u` (`Definition 6`) if it is `f`-memorable or `f`-vulnerable in `u`. -/
def Influencing {Sigma Gamma D : Type} [DecidableEq D] (f : Transduction Sigma Gamma D)
    (d : D) (u : Dataword Sigma D) : Prop :=
  Memorable f d u \/ Vulnerable f d u

/-- Classification tag for `f`-influencing values (`Definition 6`). -/
inductive InflType : Type where
  -- Memorable only (`m`).
  | m
  -- Vulnerable only (`v`).
  | v
  -- Both vulnerable and memorable (`vm`).
  | vm
  deriving DecidableEq, Repr

/-- Any `f`-memorable data value in `u` must occur in `u`. -/
theorem memorable_mem_dataVals {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} {d : D} {u : Dataword Sigma D}
    (hm : Memorable f d u) : LMem d (dataVals u) := by
  by_cases hmem : LMem d (dataVals u)
  . exact hmem
  . exfalso
    cases hm with | intro v hv =>
    cases hv with | intro d' hd' =>
    rw [substData_of_not_mem hmem] at hd'
    exact hd'.2 rfl

/-- Sequence of distinct data values in `u`, ordered from freshest (rightmost last occurrence) to
    oldest. Index `0` holds the 1st (freshest) element. -/
def uniqRevData {Sigma D : Type} [DecidableEq D] (u : Dataword Sigma D) : List D :=
  (dedupList (dataVals u)).reverse

/-- Membership in `uniqRevData u` coincides with occurrence in `u`. -/
theorem mem_uniqRevData {Sigma D : Type} [DecidableEq D] {u : Dataword Sigma D} {d : D} :
    LMem d (uniqRevData u) <-> LMem d (dataVals u) := by
  simp only [uniqRevData, List.mem_reverse, mem_dedupList]

/-- Helper: reversing a duplicate-free list preserves `Nodup`. -/
private theorem nodup_reverse_of_nodup {alpha : Type} :
    forall xs : List alpha, xs.Nodup -> xs.reverse.Nodup
  | [], h => h
  | x :: xs, h => by
      have h' := List.nodup_cons.mp h
      rw [List.reverse_cons]
      exact List.nodup_append.mpr (And.intro (nodup_reverse_of_nodup xs h'.2)
        (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
          (fun y hy z hz heq => by
            rw [heq] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rw [hz] at hy; simp only [List.mem_reverse] at hy; exact h'.1 hy)))

/-- `uniqRevData u` has no duplicates. -/
theorem nodup_uniqRevData {Sigma D : Type} [DecidableEq D] (u : Dataword Sigma D) :
    (uniqRevData u).Nodup :=
  nodup_reverse_of_nodup (dedupList (dataVals u)) (nodup_dedupList (dataVals u))

/-- Equivariance of `uniqRevData` under data permutations. -/
theorem uniqRevData_perm {Sigma D : Type} [DecidableEq D] (pi : DataPerm D)
    (u : Dataword Sigma D) :
    uniqRevData (permWord pi u) = (uniqRevData u).map pi.toFun := by
  have hdv : dataVals (permWord pi u) = (dataVals u).map pi.toFun := by
    simp only [dataVals, permWord, List.map_map]; rfl
  unfold uniqRevData
  rw [hdv, dedupList_map_inj pi.toFun (fun _ _ h => pi.toFun_inj h), List.map_reverse]

/-- `ifl_f(u)` (`Definition 6`): sequence of `f`-influencing values occurring in `u`, ordered
    from freshest (`1`-st = index `0`) to oldest (`m`-th). -/
noncomputable def ifl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) : List D :=
  (uniqRevData u).filter (fun d => @decide (Influencing f d u) (Classical.propDecidable _))

/-- Type annotation `t(d)` of an influencing value `d` in `u`. -/
noncomputable def inflTypeOf {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (d : D) : InflType :=
  @ite InflType (Memorable f d u) (Classical.propDecidable _)
    (@ite InflType (Vulnerable f d u) (Classical.propDecidable _) .vm .m)
    .v

/-- `aifl_f(u)` (`Definition 6`): annotated sequence of `(d_i, t(d_i))` ordered freshest-first. -/
noncomputable def aifl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) : List (Prod D InflType) :=
  (ifl f u).map (fun d => (d, inflTypeOf f u d))

/-- Apply permutation `pi` to `aifl_f(u)`. -/
def permAifl {D : Type} (pi : DataPerm D) (xs : List (Prod D InflType)) : List (Prod D InflType) :=
  xs.map (fun p => (pi.toFun p.1, p.2))

/-- Membership in `ifl f u` characterizes occurring `f`-influencing values in `u`. -/
theorem mem_ifl_iff {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} {u : Dataword Sigma D} {d : D} :
    LMem d (ifl f u) <-> LMem d (dataVals u) /\ Influencing f d u := by
  simp only [LMem, ifl, List.mem_filter, mem_uniqRevData, decide_eq_true_eq]

/-- `ifl f u` contains no duplicates. -/
theorem nodup_ifl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) : (ifl f u).Nodup := by
  unfold ifl; exact (nodup_uniqRevData u).filter _

/-- Mapping `(Prod.fst)` over `aifl f u` yields `ifl f u`. -/
@[simp] theorem map_fst_aifl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) :
    (aifl f u).map Prod.fst = ifl f u := by
  simp [aifl, List.map_map, Function.comp_def]

/-- Length of `aifl f u` equals length of `ifl f u`. -/
@[simp] theorem aifl_length {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) :
    (aifl f u).length = (ifl f u).length := by
  simp [aifl]

/-- Memorable values are equivariant under data permutations. -/
theorem memorable_perm_iff {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (d : D) (u : Dataword Sigma D) :
    Memorable f (pi.toFun d) (permWord pi u) <-> Memorable f d u := by
  have fwd : forall (p : DataPerm D) (x : D) (w : Dataword Sigma D),
      Memorable f x w -> Memorable f (p.toFun x) (permWord p w) := by
    intro p x w hx
    cases hx with | intro v hv =>
    cases hv with | intro d' hd' =>
    refine Exists.intro (permWord p v) (Exists.intro (p.toFun d') (And.intro ?_ ?_))
    . exact safeReplacement_perm p hd'.1
    . intro heq; apply hd'.2
      rw [<- permWord_substData p x d' w] at heq
      have hL := lemma38_fOutLz_perm hinv p 0 (substData x d' w) v
      have hR := lemma38_fOutLz_perm hinv p 0 w v
      simp only [fOutLz, shiftFactored_zero] at hL hR
      rw [<- hL, <- hR] at heq
      simpa using congrArg (permFactored p.symm) heq
  constructor
  . intro h; have h0 := fwd pi.symm (pi.toFun d) (permWord pi u) h
    change Memorable f (pi.invFun (pi.toFun d)) (permWord pi.symm (permWord pi u)) at h0
    rwa [pi.left_inv, permWord_symm_apply] at h0
  . exact fwd pi d u

/-- Vulnerable values are equivariant under data permutations. -/
theorem vulnerable_perm_iff {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (d : D) (u : Dataword Sigma D) :
    Vulnerable f (pi.toFun d) (permWord pi u) <-> Vulnerable f d u := by
  have fwd : forall (p : DataPerm D) (x : D) (w : Dataword Sigma D),
      Vulnerable f x w -> Vulnerable f (p.toFun x) (permWord p w) := by
    intro p x w hx
    cases hx with | intro u' hu' =>
    cases hu' with | intro v hv =>
    cases hv with | intro d' hd' =>
    refine Exists.intro (permWord p u') (Exists.intro (permWord p v)
      (Exists.intro (p.toFun d') (And.intro ?_ (And.intro ?_ ?_))))
    . intro hmem; rw [mem_dataVals_permWord, p.left_inv] at hmem; exact hd'.1 hmem
    . simpa [permWord_append] using safeReplacement_perm p hd'.2.1
    . intro heq; apply hd'.2.2
      rw [<- permWord_substData p x d' v, <- permWord_append] at heq
      have hL := lemma38_fOutR_perm hinv p (w ++ u') (substData x d' v)
      have hR := lemma38_fOutR_perm hinv p (w ++ u') v
      rw [<- hL, <- hR] at heq
      simpa using congrArg (permFactored p.symm) heq
  constructor
  . intro h; have h0 := fwd pi.symm (pi.toFun d) (permWord pi u) h
    change Vulnerable f (pi.invFun (pi.toFun d)) (permWord pi.symm (permWord pi u)) at h0
    rwa [pi.left_inv, permWord_symm_apply] at h0
  . exact fwd pi d u

/-- Corollary of Lemma 39 for `ifl`: `ifl f (permWord pi u) = (ifl f u).map pi.toFun`. -/
theorem ifl_perm {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (u : Dataword Sigma D) :
    ifl f (permWord pi u) = (ifl f u).map pi.toFun := by
  unfold ifl
  rw [uniqRevData_perm pi u, List.filter_map]
  refine congrArg (List.map pi.toFun) (congrArg (fun fn => List.filter fn (uniqRevData u)) ?_)
  funext d; simp only [Function.comp_def]
  have hiff : Influencing f (pi.toFun d) (permWord pi u) <-> Influencing f d u := by
    simp only [Influencing, memorable_perm_iff hinv, vulnerable_perm_iff hinv]
  by_cases h : Influencing f d u
  . rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr h),
      @decide_eq_true _ (Classical.propDecidable _) h]
  . rw [@decide_eq_false _ (Classical.propDecidable _) (fun hp => h (hiff.mp hp)),
      @decide_eq_false _ (Classical.propDecidable _) h]

/-- Lemma 39: for permutation-invariant `f`, `aifl_f(pi(u)) = pi(aifl_f(u))`. -/
theorem lemma39_aifl_perm {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (u : Dataword Sigma D) :
    aifl f (permWord pi u) = permAifl pi (aifl f u) := by
  unfold aifl permAifl
  rw [ifl_perm hinv pi u, List.map_map, List.map_map]
  congr 1
  funext d
  change (pi.toFun d, inflTypeOf f (permWord pi u) (pi.toFun d)) =
    (pi.toFun d, inflTypeOf f u d)
  congr 1
  by_cases hm : Memorable f d u <;> by_cases hv : Vulnerable f d u
  . have hm' := (memorable_perm_iff hinv pi d u).mpr hm
    have hv' := (vulnerable_perm_iff hinv pi d u).mpr hv
    simp only [inflTypeOf, hm, hv, hm', hv', ite_true]
  . have hm' := (memorable_perm_iff hinv pi d u).mpr hm
    have hv' : Not (Vulnerable f (pi.toFun d) (permWord pi u)) :=
      fun h => hv ((vulnerable_perm_iff hinv pi d u).mp h)
    simp only [inflTypeOf, hm, hv, hm', hv', ite_true, ite_false]
  . have hm' : Not (Memorable f (pi.toFun d) (permWord pi u)) :=
      fun h => hm ((memorable_perm_iff hinv pi d u).mp h)
    simp only [inflTypeOf, hm, hm', ite_false]
  . have hm' : Not (Memorable f (pi.toFun d) (permWord pi u)) :=
      fun h => hm ((memorable_perm_iff hinv pi d u).mp h)
    simp only [inflTypeOf, hm, hm', ite_false]

/-- Prefix congruence relation `u1 ~_f u2` (`Definition 7`). -/
def EquivF {Sigma Gamma D : Type} [DecidableEq D] (f : Transduction Sigma Gamma D)
    (u1 u2 : Dataword Sigma D) : Prop :=
  Exists fun pi : DataPerm D =>
    (forall v : Dataword Sigma D,
      fOutLz f ((u1.length : Int) - (u2.length : Int)) (permWord pi u2) v = fOutL f u1 v) /\
    aifl f (permWord pi u2) = aifl f u1 /\
    (forall u v1 v2 : Dataword Sigma D,
      fOutR f (u1 ++ u) v1 = fOutR f (u1 ++ u) v2 <->
      fOutR f (permWord pi u2 ++ u) v1 = fOutR f (permWord pi u2 ++ u) v2)

/-- Helper: permutation equivalence for `fOutR` equality under `pi`. -/
private theorem fOutR_perm_eq_iff {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hinv : PermInvariant f) (pi : DataPerm D) (w u v1 v2 : Dataword Sigma D) :
    fOutR f (w ++ u) v1 = fOutR f (w ++ u) v2 <->
      fOutR f (permWord pi w ++ permWord pi u) (permWord pi v1) =
        fOutR f (permWord pi w ++ permWord pi u) (permWord pi v2) := by
  constructor
  . intro heq; have hc := congrArg (permFactored pi) heq
    rw [lemma38_fOutR_perm hinv pi, lemma38_fOutR_perm hinv pi] at hc
    simpa [permWord_append] using hc
  . intro heq; have hc := congrArg (permFactored pi.symm) heq
    rw [lemma38_fOutR_perm hinv pi.symm, lemma38_fOutR_perm hinv pi.symm] at hc
    simpa [permWord_append, permWord_symm_apply] using hc

/-- Any data word is `EquivF`-equivalent to any permutation of itself (`pi(u) ~_f u`). -/
theorem equivF_perm {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (pi : DataPerm D) (u : Dataword Sigma D) :
    EquivF f (permWord pi u) u := by
  refine Exists.intro pi (And.intro ?_ (And.intro rfl (fun _ _ _ => Iff.rfl)))
  intro v; rw [show ((permWord pi u).length : Int) - (u.length : Int) = 0 by simp [permWord_length]]
  simp [fOutLz]

/-- `EquivF` is reflexive for every transduction `f`. -/
theorem equivF_refl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) : EquivF f u u := by
  simpa using equivF_perm f (DataPerm.id D) u

/-- `EquivF` is symmetric when `f` is permutation-invariant. -/
theorem equivF_symm {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {u1 u2 : Dataword Sigma D} (h : EquivF f u1 u2) : EquivF f u2 u1 := by
  cases h with | intro pi hpi =>
  refine Exists.intro pi.symm (And.intro ?_ (And.intro ?_ ?_))
  . intro v
    have h2 := congrArg (permFactored pi.symm) (hpi.1 (permWord pi v))
    have hh := lemma38_fOutLz_perm hinv pi.symm 0 u1 (permWord pi v)
    simp only [fOutLz, shiftFactored_zero, permWord_symm_apply] at hh
    rw [lemma38_fOutLz_perm hinv pi.symm, permWord_symm_apply, permWord_symm_apply, hh] at h2
    have h3 := congrArg (shiftFactored ((u2.length : Int) - (u1.length : Int))) h2
    simp only [fOutLz, shiftFactored_add] at h3; simp only [fOutLz]
    rw [show ((u1.length : Int) - (u2.length : Int)) + ((u2.length : Int) - (u1.length : Int)) = 0
      by omega, shiftFactored_zero] at h3
    exact h3.symm
  . have h2 := congrArg (permAifl pi.symm) hpi.2.1
    rw [<- lemma39_aifl_perm hinv pi.symm, permWord_symm_apply, <- lemma39_aifl_perm hinv pi.symm] at h2
    exact h2.symm
  . intro u v1 v2
    have h3 := hpi.2.2 (permWord pi u) (permWord pi v1) (permWord pi v2)
    have hA := fOutR_perm_eq_iff hinv pi.symm u1 (permWord pi u) (permWord pi v1) (permWord pi v2)
    have hB := fOutR_perm_eq_iff hinv pi.symm (permWord pi u2) (permWord pi u) (permWord pi v1) (permWord pi v2)
    simp only [permWord_symm_apply] at hA hB; rw [hA, hB] at h3; exact h3.symm

/-- `EquivF` is transitive when `f` is permutation-invariant. -/
theorem equivF_trans {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {u1 u2 u3 : Dataword Sigma D} (h12 : EquivF f u1 u2) (h23 : EquivF f u2 u3) :
    EquivF f u1 u3 := by
  cases h12 with | intro pi1 hpi1 =>
  cases h23 with | intro pi2 hpi2 =>
  refine Exists.intro (DataPerm.comp pi1 pi2) (And.intro ?_ (And.intro ?_ ?_))
  . intro v
    have hc1 := hpi1.1 v
    have hc2 := congrArg (permFactored pi1) (hpi2.1 (permWord pi1.symm v))
    have hh0 := lemma38_fOutLz_perm hinv pi1 0 u2 (permWord pi1.symm v)
    simp only [fOutLz, shiftFactored_zero, permWord_apply_symm] at hh0
    rw [lemma38_fOutLz_perm hinv pi1, permWord_apply_symm, hh0] at hc2
    have hs := congrArg (shiftFactored ((u1.length : Int) - (u2.length : Int))) hc2
    simp only [fOutLz, shiftFactored_add] at hs; simp only [fOutLz] at hc1; simp only [fOutLz]
    rw [show ((u2.length : Int) - (u3.length : Int)) + ((u1.length : Int) - (u2.length : Int)) =
      (u1.length : Int) - (u3.length : Int) by omega] at hs
    rw [<- permWord_comp, hs]; exact hc1
  . have hc := congrArg (permAifl pi1) hpi2.2.1
    rw [<- lemma39_aifl_perm hinv pi1, <- lemma39_aifl_perm hinv pi1, permWord_comp] at hc
    rw [hc, hpi1.2.1]
  . intro u v1 v2
    have hA := hpi1.2.2 u v1 v2
    have hB := hpi2.2.2 (permWord pi1.symm u) (permWord pi1.symm v1) (permWord pi1.symm v2)
    have h1 := fOutR_perm_eq_iff hinv pi1 u2 (permWord pi1.symm u) (permWord pi1.symm v1) (permWord pi1.symm v2)
    have h2 := fOutR_perm_eq_iff hinv pi1 (permWord pi2 u3) (permWord pi1.symm u)
      (permWord pi1.symm v1) (permWord pi1.symm v2)
    simp only [permWord_apply_symm] at h1 h2; rw [permWord_comp] at h2; rw [h1, h2] at hB
    exact Iff.trans hA hB

/-- Lemma 8: when `f` is invariant under permutations, `EquivF f` is an equivalence relation. -/
theorem lemma8_equivF_equivalence {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) :
    Equivalence (EquivF f) where
  refl := equivF_refl f
  symm := equivF_symm hinv
  trans := equivF_trans hinv

end FactoredOutputsAndCongruence

end PNP.Praveen20
