/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20InfluencingConsequencesCore

/-!
# Suffix Congruence and Block Decomposition (Praveen 2020)

Formalizes Sections 4.3-4.4 and Appendix C.2 (`Definition 15` through `Lemma 18`) of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Infinite Ramsey & Suffix Congruence (`Definition 15`, `Lemma 50`, `Lemma 16`):**
   - `infinite_ramsey_bool` and `infinite_ramsey_fin` (classical 0-Mathlib pair Ramsey theorem).
   - `EquivSuffix`, `lemma16_equivSuffix_equivalence`, `lemma50_transfer_equalizing`, and
     `lemma16_equivSuffix_finiteIndex`.
2. **Block Decomposition & Bounds (`Proposition 17`, `Lemma 18`):**
   - `NonRightSym`, `concreteFactoredBlocks`, `concreteOriginBlocks`, `nonRightSkeleton`,
     `concretizeBlocks`, `prop17_concretize_nonRight`, and `lemma18_block_bounds`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 4a: Infinite Ramsey, Suffix Congruence, and `Lemma 16` -/

section SuffixCongruenceAndRamsey

-- Predicate asserting that a set of natural numbers is unbounded (infinite).
private def NatSetInf (P : Nat -> Prop) : Prop :=
  forall m : Nat, Exists fun n : Nat => m < n /\ P n

-- Helper: any subset of `Nat` whose complement on `{y | x < y /\ P y}` is bounded is infinite.
private theorem natSetInf_split_bool (P : Nat -> Prop) (hP : NatSetInf P)
    (col : Nat -> Nat -> Bool) (x : Nat) :
    Exists fun b : Bool => NatSetInf (fun y => x < y /\ P y /\ col x y = b) := by
  by_cases ht : NatSetInf (fun y => x < y /\ P y /\ col x y = true)
  . exact Exists.intro true ht
  . refine Exists.intro false ?_
    intro m
    have hnot : Exists fun m0 : Nat => forall n : Nat,
        Not (m0 < n /\ x < n /\ P n /\ col x n = true) := by
      by_cases hex : Exists fun m0 : Nat => forall n : Nat,
          Not (m0 < n /\ x < n /\ P n /\ col x n = true)
      . exact hex
      . exfalso; apply ht
        intro m0
        by_cases hwin : Exists fun n : Nat => m0 < n /\ x < n /\ P n /\ col x n = true
        . exact hwin
        . exfalso; apply hex
          exact Exists.intro m0 (fun n hn => hwin (Exists.intro n hn))
    cases hnot with | intro m0 hm0 =>
    let bound := Nat.max m (Nat.max m0 x)
    cases hP bound with | intro n hn =>
    have hm_lt : m < n := Nat.lt_of_le_of_lt (Nat.le_max_left m (Nat.max m0 x)) hn.1
    have hm0_lt : m0 < n :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left m0 x) (Nat.le_max_right m _)) hn.1
    have hx_lt : x < n :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right m0 x) (Nat.le_max_right m _)) hn.1
    have hcol : col x n = false := by
      cases hc : col x n with
      | false => rfl
      | true => exact absurd (And.intro hm0_lt (And.intro hx_lt (And.intro hn.2 hc))) (hm0 n)
    exact Exists.intro n (And.intro hm_lt (And.intro hx_lt (And.intro hn.2 hcol)))

-- State carried through the infinite Ramsey construction over `Bool` pair colorings.
private structure RamseyState (col : Nat -> Nat -> Bool) where
  -- Remaining infinite pool of vertices.
  pool : Nat -> Prop
  -- Witness that `pool` is unbounded.
  pool_inf : NatSetInf pool
  -- Selected vertex at this step.
  elem : Nat
  -- Monochromatic color from `elem` to all future vertices in `nextPool`.
  color : Bool
  -- Next infinite pool strictly above `elem` matching `color`.
  nextPool : Nat -> Prop
  -- Witness that `nextPool` is unbounded.
  nextPool_inf : NatSetInf nextPool
  -- Every element of `nextPool` lies strictly above `elem` in `pool` with edge color `color`.
  nextPool_spec : forall y : Nat, nextPool y -> elem < y /\ pool y /\ col elem y = color

-- Advance one step from any unbounded pool.
private noncomputable def ramseyNextState (col : Nat -> Nat -> Bool)
    (P : Nat -> Prop) (hP : NatSetInf P) : RamseyState col :=
  let elem := Classical.choose (hP 0)
  let hsplit := natSetInf_split_bool P hP col elem
  let b := Classical.choose hsplit
  let hb := Classical.choose_spec hsplit
  { pool := P
    pool_inf := hP
    elem := elem
    color := b
    nextPool := fun y => elem < y /\ P y /\ col elem y = b
    nextPool_inf := hb
    nextPool_spec := fun _ hy => hy }

-- Sequence of Ramsey states iterated from `fun _ => True`.
private noncomputable def ramseyChain (col : Nat -> Nat -> Bool) : Nat -> RamseyState col
  | 0 => ramseyNextState col (fun _ => True) (fun m => Exists.intro (m + 1) (And.intro (Nat.lt_succ_self m) trivial))
  | n + 1 =>
      let prev := ramseyChain col n
      ramseyNextState col prev.nextPool prev.nextPool_inf

-- Every later `ramseyChain` state's `pool` is contained in earlier `nextPool`s.
private theorem ramseyChain_pool_subset (col : Nat -> Nat -> Bool) (i d : Nat) (y : Nat) :
    (ramseyChain col (i + d + 1)).pool y -> (ramseyChain col i).nextPool y := by
  induction d generalizing y with
  | zero => intro hy; exact hy
  | succ d ih =>
      intro hy
      have hsub : (ramseyChain col (i + d + 2)).pool y -> (ramseyChain col (i + d + 1)).nextPool y :=
        fun h => h
      exact ih y ((ramseyChain col (i + d + 1)).nextPool_spec y (hsub hy)).2.1

-- For `i < j`, `(ramseyChain col j).elem` lies in `(ramseyChain col i).nextPool`.
private theorem ramseyChain_elem_in_prev_nextPool (col : Nat -> Nat -> Bool) {i j : Nat} (hij : i < j) :
    (ramseyChain col i).nextPool (ramseyChain col j).elem := by
  have hjd : Exists fun d : Nat => j = i + d + 1 := Exists.intro (j - i - 1) (by omega)
  cases hjd with | intro d hjd =>
  subst hjd
  have helem : (ramseyChain col (i + d + 1)).pool (ramseyChain col (i + d + 1)).elem := by
    have h0 := Classical.choose_spec ((ramseyChain col (i + d + 1)).pool_inf 0)
    cases hst : ramseyChain col (i + d + 1) with
    | mk pool pool_inf elem color nextPool nextPool_inf nextPool_spec =>
        have hch : elem = Classical.choose (pool_inf 0) := by
          cases hd : i + d + 1 with
          | zero => cases hd
          | succ n =>
              simp only [ramseyChain, ramseyNextState] at hst
              cases hst; rfl
        have hp : pool (Classical.choose (pool_inf 0)) := (Classical.choose_spec (pool_inf 0)).2
        rw [<- hch] at hp; exact hp
  exact ramseyChain_pool_subset col i d _ helem

-- Pick a color occurring infinitely often in `f : Nat -> Bool`.
private theorem inf_bool_seq (f : Nat -> Bool) :
    Exists fun b : Bool => NatSetInf (fun n => f n = b) := by
  by_cases ht : NatSetInf (fun n => f n = true)
  . exact Exists.intro true ht
  . refine Exists.intro false ?_
    intro m
    have hnot : Exists fun m0 : Nat => forall n : Nat, Not (m0 < n /\ f n = true) := by
      by_cases hex : Exists fun m0 : Nat => forall n : Nat, Not (m0 < n /\ f n = true)
      . exact hex
      . exfalso; apply ht
        intro m0
        by_cases hw : Exists fun n : Nat => m0 < n /\ f n = true
        . exact hw
        . exfalso; apply hex; exact Exists.intro m0 (fun n hn => hw (Exists.intro n hn))
    cases hnot with | intro m0 hm0 =>
    let n := Nat.max m m0 + 1
    have hf : f n = false := by
      cases hc : f n with
      | false => rfl
      | true =>
          have hm0_lt : m0 < n := Nat.lt_of_le_of_lt (Nat.le_max_right m m0) (Nat.lt_succ_self _)
          exact absurd (And.intro hm0_lt hc) (hm0 n)
    have hm_lt : m < n := Nat.lt_of_le_of_lt (Nat.le_max_left m m0) (Nat.lt_succ_self _)
    exact Exists.intro n (And.intro hm_lt hf)

-- Strictly increasing subsequence enumerating an infinite predicate `P : Nat -> Prop`.
private noncomputable def enumInfSeq (P : Nat -> Prop) (hP : NatSetInf P) : Nat -> Nat
  | 0 => Classical.choose (hP 0)
  | k + 1 => Classical.choose (hP (enumInfSeq P hP k))

-- `enumInfSeq` is strictly increasing and every value satisfies `P`.
private theorem enumInfSeq_spec (P : Nat -> Prop) (hP : NatSetInf P) :
    (forall i j : Nat, i < j -> enumInfSeq P hP i < enumInfSeq P hP j) /\
    (forall k : Nat, P (enumInfSeq P hP k)) := by
  have hstep : forall k : Nat, enumInfSeq P hP k < enumInfSeq P hP (k + 1) := fun k =>
    (Classical.choose_spec (hP (enumInfSeq P hP k))).1
  have hmono : forall i j : Nat, i < j -> enumInfSeq P hP i < enumInfSeq P hP j := by
    intro i j hij
    induction j with
    | zero => cases hij
    | succ j ih =>
        by_cases heq : i = j
        . rw [heq]; exact hstep j
        . exact Nat.lt_trans (ih (by omega)) (hstep j)
  refine And.intro hmono ?_
  intro k
  cases k with
  | zero => exact (Classical.choose_spec (hP 0)).2
  | succ k => exact (Classical.choose_spec (hP (enumInfSeq P hP k))).2

/-- Infinite 2-color pair Ramsey theorem (`0`-Mathlib): every `Bool` coloring of pairs `(i, j)`
    with `i < j` admits a strictly increasing monochromatic subsequence `g : Nat -> Nat`. -/
theorem infinite_ramsey_bool (col : Nat -> Nat -> Bool) :
    Exists fun b : Bool => Exists fun g : Nat -> Nat =>
      (forall i j : Nat, i < j -> g i < g j) /\
      (forall i j : Nat, i < j -> col (g i) (g j) = b) := by
  let chain := ramseyChain col
  cases inf_bool_seq (fun n => (chain n).color) with | intro b hb =>
  let idx := enumInfSeq (fun n => (chain n).color = b) hb
  have hidx := enumInfSeq_spec (fun n => (chain n).color = b) hb
  let g : Nat -> Nat := fun k => (chain (idx k)).elem
  refine Exists.intro b (Exists.intro g (And.intro ?_ ?_))
  . intro i j hij
    have hlt := hidx.1 i j hij
    have hmem := ramseyChain_elem_in_prev_nextPool col hlt
    exact ((chain (idx i)).nextPool_spec (g j) hmem).1
  . intro i j hij
    have hlt := hidx.1 i j hij
    have hmem := ramseyChain_elem_in_prev_nextPool col hlt
    have hcol := ((chain (idx i)).nextPool_spec (g j) hmem).2.2
    rw [hcol, hidx.2 i]

/-- Infinite `k`-color pair Ramsey theorem (`0`-Mathlib): every `Fin K` coloring (`0 < K`) of
    pairs `(i, j)` with `i < j` admits a strictly increasing monochromatic subsequence. -/
theorem infinite_ramsey_fin :
    forall (K : Nat) (_hK : 0 < K) (col : Nat -> Nat -> Fin K),
      Exists fun c : Fin K => Exists fun g : Nat -> Nat =>
        (forall i j : Nat, i < j -> g i < g j) /\
        (forall i j : Nat, i < j -> col (g i) (g j) = c)
  | 0, hK, _ => absurd hK (Nat.lt_irrefl 0)
  | 1, _, col =>
      Exists.intro (Fin.mk 0 (Nat.zero_lt_succ 0))
        (Exists.intro id (And.intro (fun _ _ h => h) (fun i j _ => Fin.ext (by
          have := (col i j).isLt; omega))))
  | k + 2, _, col => by
      let bcol : Nat -> Nat -> Bool := fun i j => decide ((col i j).val = k + 1)
      cases infinite_ramsey_bool bcol with | intro b hb =>
      cases hb with | intro g1 hg1 =>
      cases b with
      | true =>
          refine Exists.intro (Fin.mk (k + 1) (Nat.lt_succ_self (k + 1)))
            (Exists.intro g1 (And.intro hg1.1 (fun i j hij => Fin.ext ?_)))
          have heq := hg1.2 i j hij
          simp only [bcol, decide_eq_true_eq] at heq
          exact heq
      | false =>
          let col' : Nat -> Nat -> Fin (k + 1) := fun i j =>
            if h : i < j then
              Fin.mk (col (g1 i) (g1 j)).val (by
                have hlt : (col (g1 i) (g1 j)).val < k + 2 := (col (g1 i) (g1 j)).isLt
                have hne : Not ((col (g1 i) (g1 j)).val = k + 1) := by
                  have hf := hg1.2 i j h
                  simp only [bcol, decide_eq_false_iff_not] at hf
                  exact hf
                omega)
            else Fin.mk 0 (Nat.zero_lt_succ k)
          cases infinite_ramsey_fin (k + 1) (Nat.zero_lt_succ k) col' with | intro c' hc' =>
          cases hc' with | intro g2 hg2 =>
          refine Exists.intro (Fin.mk c'.val (Nat.lt_succ_of_lt c'.isLt))
            (Exists.intro (fun n => g1 (g2 n)) (And.intro ?_ ?_))
          . intro i j hij; exact hg1.1 (g2 i) (g2 j) (hg2.1 i j hij)
          . intro i j hij
            have heq := congrArg Fin.val (hg2.2 i j hij)
            have hlt : g2 i < g2 j := hg2.1 i j hij
            simp only [col', hlt, dite_true] at heq
            exact Fin.ext heq

/-- `Definition 15` (Suffix congruence `~_f^E`): two suffixes `v1`, `v2` are `EquivSuffix f E`
    equivalent iff for every prefix `u`, `f(u_eq | v1_bar) = f(u_eq | v2_bar)`. -/
def EquivSuffix {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (E : EqualizingScheme f)
    (v1 v2 : Dataword Sigma D) : Prop :=
  forall u : Dataword Sigma D, fOutR f (E.eqWord u) v1 = fOutR f (E.eqWord u) v2

/-- `EquivSuffix f E` is an equivalence relation. -/
theorem lemma16_equivSuffix_equivalence {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (E : EqualizingScheme f) :
    Equivalence (EquivSuffix f E) where
  refl := fun _ _ => rfl
  symm := fun h u => (h u).symm
  trans := fun h1 h2 u => (h1 u).trans (h2 u)

/-- Transfer of `EquivSuffix` equality along `E.perm u` to un-equalized prefix `u`. -/
theorem equivSuffix_fOutR_unequalized {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (E : EqualizingScheme f)
    {v1 v2 : Dataword Sigma D} (heq : EquivSuffix f E v1 v2) (u : Dataword Sigma D) :
    fOutR f u (permWord (E.perm u).symm v1) = fOutR f u (permWord (E.perm u).symm v2) := by
  have h0 := congrArg (permFactored (E.perm u).symm) (heq u)
  rw [lemma38_fOutR_perm hinv, lemma38_fOutR_perm hinv] at h0
  simpa [EqualizingScheme.eqWord, permWord_symm_apply] using h0

/-- `Lemma 50` (Transfer between equalizing schemes): given a finite bound `I` on `|ifl f u|`
    (supplied by a `ClassSystem (EquivF f)`), any two equalizing schemes `E1` and `E2` possess a
    single global permutation `pi` transferring `fOutR` distinguishability from `E1` to `E2`
    over the exact same witness prefix `u`. -/
theorem lemma50_transfer_equalizing {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E1 E2 : EqualizingScheme f) :
    Exists fun pi : DataPerm D =>
      forall u v1 v2 : Dataword Sigma D,
        Not (fOutR f (E1.eqWord u) v1 = fOutR f (E1.eqWord u) v2) ->
        Not (fOutR f (E2.eqWord u) (permWord pi v1) = fOutR f (E2.eqWord u) (permWord pi v2)) := by
  let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
  let xs := (List.range I).map (fun k => E1.canon (k + 1))
  let ys := (List.range I).map (fun k => E2.canon (k + 1))
  have hndX : xs.Nodup := by
    refine nodup_map_of_inj_on _ _ List.nodup_range (fun a b _ _ h => ?_)
    exact Nat.succ_inj.mp (E1.canon_inj (a + 1) (b + 1) h)
  have hndY : ys.Nodup := by
    refine nodup_map_of_inj_on _ _ List.nodup_range (fun a b _ _ h => ?_)
    exact Nat.succ_inj.mp (E2.canon_inj (a + 1) (b + 1) h)
  have hlen : xs.length = ys.length := by simp [xs, ys]
  cases DataPerm.extendBij xs ys hndX hndY hlen with | intro pi hpi =>
  refine Exists.intro pi (fun u v1 v2 hne heq => hne ?_)
  let tau := DataPerm.comp (E2.perm u) (E1.perm u).symm
  let sigma := DataPerm.comp pi tau.symm
  have hsigma_fix : forall d : D, Vulnerable f d (E2.eqWord u) -> sigma.toFun d = d := by
    intro d hv
    have hm := mem_ifl_of_influencing hinv hn (Or.inr hv)
    cases List.getElem_of_mem hm with | intro k hk =>
    have hlen_u : (ifl f u).length = (ifl f (E2.eqWord u)).length := by
      simp [EqualizingScheme.eqWord, ifl_perm hinv]
    have hku : k < (ifl f u).length := by rw [hlen_u]; exact hk.1
    have hkI : k < I := Nat.lt_of_lt_of_le hku (equivF_infl_bound hinv C u)
    have hd_c2 : d = E2.canon (k + 1) := by
      rw [<- hk.2]; exact eqWord_ifl_getElem hinv E2 u k hk.1
    have htau_symm : tau.symm.toFun (E2.canon (k + 1)) = E1.canon (k + 1) := by
      simp only [tau, DataPerm.symm, DataPerm.comp]
      have he2 : (E2.perm u).invFun (E2.canon (k + 1)) = (ifl f u)[k]'hku := by
        rw [<- E2.perm_ifl u k hku]; exact (E2.perm u).left_inv _
      change (E1.perm u).toFun ((E2.perm u).invFun (E2.canon (k + 1))) = E1.canon (k + 1)
      rw [he2]; exact E1.perm_ifl u k hku
    have hpi_k : pi.toFun (E1.canon (k + 1)) = E2.canon (k + 1) := by
      have hkxs : k < xs.length := by simp [xs, hkI]
      cases hpi.1 k hkxs with | intro hky heqk =>
      simp only [xs, ys, List.getElem_map, List.getElem_range] at heqk
      exact heqk
    change pi.toFun (tau.symm.toFun d) = d
    rw [hd_c2, htau_symm, hpi_k]
  have hcomp_v : forall v : Dataword Sigma D, permWord sigma (permWord tau v) = permWord pi v := by
    intro v
    rw [permWord_comp]
    unfold permWord
    refine List.map_congr_left (fun p _ => ?_)
    change (p.1, pi.toFun (tau.invFun (tau.toFun p.2))) = (p.1, pi.toFun p.2)
    rw [tau.left_inv]
  have hw1 : fOutR f (E2.eqWord u) (permWord tau v1) = fOutR f (E2.eqWord u) (permWord pi v1) := by
    rw [<- hcomp_v v1]
    exact (lemma42_perm_non_vuln (u := E2.eqWord u) (v := permWord tau v1) hsigma_fix).symm
  have hw2 : fOutR f (E2.eqWord u) (permWord tau v2) = fOutR f (E2.eqWord u) (permWord pi v2) := by
    rw [<- hcomp_v v2]
    exact (lemma42_perm_non_vuln (u := E2.eqWord u) (v := permWord tau v2) hsigma_fix).symm
  have htau_eq : permWord tau (E1.eqWord u) = E2.eqWord u := by
    simp only [tau, EqualizingScheme.eqWord, <- permWord_comp, permWord_symm_apply]
  have h38_1 := lemma38_fOutR_perm hinv tau (E1.eqWord u) v1
  have h38_2 := lemma38_fOutR_perm hinv tau (E1.eqWord u) v2
  rw [htau_eq, hw1] at h38_1
  rw [htau_eq, hw2] at h38_2
  have htau_f : permFactored tau (fOutR f (E1.eqWord u) v1) =
      permFactored tau (fOutR f (E1.eqWord u) v2) := by
    rw [h38_1, h38_2, heq]
  have hback := congrArg (permFactored tau.symm) htau_f
  simpa using hback

-- Helper: enumerate all lists over `alpha` of length at most `n` with entries in `atoms`.
private def allListsUpTo {alpha : Type} (atoms : List alpha) : Nat -> List (List alpha)
  | 0 => [[]]
  | n + 1 =>
      let prev := allListsUpTo atoms n
      [] :: atoms.flatMap (fun a => prev.map (fun xs => a :: xs))

-- Completeness of `allListsUpTo`: every bounded list over `atoms` appears in `allListsUpTo`.
private theorem mem_allListsUpTo {alpha : Type} (atoms : List alpha) :
    forall (n : Nat) (xs : List alpha), xs.length <= n ->
      (forall a, LMem a xs -> LMem a atoms) -> LMem xs (allListsUpTo atoms n)
  | 0, xs, hlen, _ => by
      cases xs with
      | nil => simp [allListsUpTo, LMem]
      | cons _ _ => simp at hlen
  | n + 1, [], _, _ => by simp [allListsUpTo, LMem]
  | n + 1, a :: xs, hlen, hmem => by
      simp only [List.length_cons] at hlen
      have hsub := mem_allListsUpTo atoms n xs (by omega)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      simp only [allListsUpTo, LMem, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr (Exists.intro a (And.intro (hmem a (List.mem_cons_self ..))
        (Exists.intro xs (And.intro hsub rfl))))

-- Finite pigeonhole principle on a list: any function into `xs` collides within `0..xs.length`.
private theorem pigeonhole_list {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha) (g : Nat -> alpha),
      (forall i : Nat, i <= xs.length -> LMem (g i) xs) ->
      Exists fun i : Nat => Exists fun j : Nat => i < j /\ g i = g j
  | [], g, h => by
      have hm := h 0 (Nat.le_refl 0)
      cases hm
  | x :: xs, g, h => by
      by_cases hhit : Exists fun i : Nat => Exists fun j : Nat =>
          i < j /\ i <= (x :: xs).length /\ j <= (x :: xs).length /\ g i = x /\ g j = x
      . cases hhit with | intro i hi =>
        cases hi with | intro j hj =>
        exact Exists.intro i (Exists.intro j (And.intro hj.1 (hj.2.2.2.1.trans hj.2.2.2.2.symm)))
      . have hsub : Exists fun k : Nat => k <= (x :: xs).length /\
            forall i : Nat, i <= (x :: xs).length -> Not (i = k) -> Not (g i = x) := by
          by_cases h1 : Exists fun k : Nat => k <= (x :: xs).length /\ g k = x
          . cases h1 with | intro k hk =>
            refine Exists.intro k (And.intro hk.1 (fun i hi hne hgi => hhit ?_))
            by_cases hik : i < k
            . exact Exists.intro i (Exists.intro k (And.intro hik
                (And.intro hi (And.intro hk.1 (And.intro hgi hk.2)))))
            . exact Exists.intro k (Exists.intro i (And.intro (by omega)
                (And.intro hk.1 (And.intro hi (And.intro hk.2 hgi)))))
          . refine Exists.intro 0 (And.intro (Nat.zero_le _) (fun i hi _ hgi => h1 ?_))
            exact Exists.intro i (And.intro hi hgi)
        cases hsub with | intro k hk =>
        let g' : Nat -> alpha := fun i => if i < k then g i else g (i + 1)
        have hg' : forall i : Nat, i <= xs.length -> LMem (g' i) xs := by
          intro i hi
          have hmem : LMem (g' i) (x :: xs) := by
            by_cases hik : i < k
            . simp only [g', hik, ite_true]
              exact h i (by simp only [List.length_cons] at hk; simp only [List.length_cons]; omega)
            . simp only [g', hik, ite_false]; exact h (i + 1) (by simp only [List.length_cons]; omega)
          have hne_x : Not (g' i = x) := by
            by_cases hik : i < k
            . simp only [g', hik, ite_true]
              exact hk.2 i (by simp only [List.length_cons] at hk; simp only [List.length_cons]; omega) (by omega)
            . simp only [g', hik, ite_false]
              exact hk.2 (i + 1) (by simp only [List.length_cons]; omega) (by omega)
          cases List.mem_cons.mp hmem with
          | inl heq => exact absurd heq hne_x
          | inr htail => exact htail
        cases pigeonhole_list xs g' hg' with | intro i hi =>
        cases hi with | intro j hj =>
        by_cases hik : i < k <;> by_cases hjk : j < k
        . exact Exists.intro i (Exists.intro j (And.intro hj.1
            (by simpa [g', hik, hjk] using hj.2)))
        . exact Exists.intro i (Exists.intro (j + 1) (And.intro (by omega)
            (by simpa [g', hik, hjk] using hj.2)))
        . exfalso; omega
        . exact Exists.intro (i + 1) (Exists.intro (j + 1) (And.intro (by omega)
            (by simpa [g', hik, hjk] using hj.2)))

-- Helper: count of `.concrete` atoms in `collapseAbstract xs` is at most the count in `xs`.
private theorem concreteCount_collapseAbstract_le {Gamma D : Type}
    (xs : List (FactoredAtom Gamma D)) :
    (collapseAbstract xs).countP (fun a => match a with | .concrete _ _ _ => true | .abstract _ => false) <=
      xs.countP (fun a => match a with | .concrete _ _ _ => true | .abstract _ => false) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [collapseAbstract]
      cases x with
      | concrete g d o =>
          simp only [consCollapse, List.countP_cons]
          omega
      | abstract a =>
          simp only [List.countP_cons]
          cases hc : collapseAbstract xs with
          | nil => simp [consCollapse]
          | cons y ys =>
              cases y with
              | concrete gy dy oy =>
                  simp only [consCollapse, List.countP_cons]
                  rw [hc, List.countP_cons] at ih
                  exact Nat.le_trans ih (Nat.le_add_right _ 0)
              | abstract b =>
                  by_cases hab : a = b
                  . subst hab; simp only [consCollapse, ite_true]
                    rw [hc] at ih; exact ih
                  . simp only [consCollapse, hab, ite_false, List.countP_cons]
                    rw [hc, List.countP_cons] at ih; exact ih

-- Helper: invariant that `xs` only uses `.abstract .right` with no adjacent duplicates.
private def onlyRightAbsLocal {Gamma D : Type} : List (FactoredAtom Gamma D) -> Prop
  | [] => True
  | .concrete _ _ _ :: xs => onlyRightAbsLocal xs
  | .abstract .right :: .abstract .right :: _ => False
  | .abstract .right :: xs => onlyRightAbsLocal xs
  | .abstract _ :: _ => False

-- Helper: any `onlyRightAbsLocal` list has length at most `2 * concreteCount + 1`.
private theorem length_le_two_mul_concrete_of_onlyRightAbs {Gamma D : Type} :
    forall xs : List (FactoredAtom Gamma D),
      onlyRightAbsLocal xs ->
      xs.length <=
        2 * (xs.countP (fun a => match a with | .concrete _ _ _ => true | .abstract _ => false)) + 1
  | [] => fun _ => by simp
  | .concrete _ _ _ :: xs => fun h => by
      have ih := length_le_two_mul_concrete_of_onlyRightAbs xs h
      simp only [List.length_cons, List.countP_cons, ite_true]
      omega
  | .abstract .left :: _ => fun h => False.elim h
  | .abstract .middle :: _ => fun h => False.elim h
  | .abstract .right :: [] => fun _ => by simp
  | .abstract .right :: .concrete g d o :: ys => fun h => by
      have ih := length_le_two_mul_concrete_of_onlyRightAbs ys h
      simp only [List.length_cons, List.countP_cons, ite_true, ite_false, Bool.false_eq_true]
      omega
  | .abstract .right :: .abstract .left :: _ => fun h => by cases h
  | .abstract .right :: .abstract .middle :: _ => fun h => by cases h
  | .abstract .right :: .abstract .right :: _ => fun h => False.elim h

-- Helper: `fOutR` outputs always satisfy `onlyRightAbsLocal`.
private theorem onlyRightAbsLocal_fOutR {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v : Dataword Sigma D) : onlyRightAbsLocal (fOutR f u v) := by
  suffices h : forall xs : List (FactoredAtom Gamma D),
      (forall a, LMem a xs -> match a with
        | .concrete _ _ _ => True
        | .abstract .right => True
        | .abstract _ => False) ->
      onlyRightAbsLocal (collapseAbstract xs) by
    refine h _ (fun a ha => ?_)
    cases List.mem_map.mp ha with | intro t ht =>
    rw [<- ht.2]; unfold maskAtom3
    by_cases h1 : t.2.2 <= u.length
    . simp [h1]
    . simp [h1]
  intro xs hx
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
      have hx0 := hx x (List.mem_cons_self ..)
      have hxt := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      simp only [collapseAbstract]
      cases x with
      | concrete _ _ _ => exact hxt
      | abstract b =>
          cases b with
          | left => exact False.elim hx0
          | middle => exact False.elim hx0
          | right =>
              cases hc : collapseAbstract xs with
              | nil => exact trivial
              | cons y ys =>
                  rw [hc] at hxt
                  cases y with
                  | concrete _ _ _ => exact hxt
                  | abstract c =>
                      cases c with
                      | left => exact False.elim hxt
                      | middle => exact False.elim hxt
                      | right => simp only [consCollapse, ite_true]; exact hxt

-- Helper: upper bound on `countP` of `out` mapped to `.concrete` via `maskAtom3 false false true nL 0`.
private theorem countP_concrete_fOutR_le {Gamma D : Type}
    (out : OriginWord Gamma D) (nL K : Nat)
    (hvalid : forall g d o, LMem (g, d, o) out -> 1 <= o)
    (hcnt : forall o, originCount o out <= K) :
    (out.map (maskAtom3 false false true nL 0)).countP
        (fun a => match a with | .concrete _ _ _ => true | .abstract _ => false) <= nL * K := by
  have hcount : (out.map (maskAtom3 false false true nL 0)).countP
      (fun a => match a with | .concrete _ _ _ => true | .abstract _ => false) =
      (out.filter (fun t => decide (t.2.2 <= nL))).length := by
    clear hvalid hcnt
    induction out with
    | nil => rfl
    | cons t ts ih =>
        simp only [List.map_cons, List.countP_cons, List.filter_cons, maskAtom3]
        by_cases hle : t.2.2 <= nL
        . simp [hle, ih]
        . simp [hle, ih]
  rw [hcount]
  refine length_le_mul_of_originCount (K := K) (fun g d o hm => ?_) (fun o => ?_)
  . have hm' := List.mem_filter.mp hm
    simp only [decide_eq_true_eq] at hm'
    exact And.intro (hvalid g d o hm'.1) hm'.2
  . unfold originCount
    have hle : ((out.filter (fun t => decide (t.2.2 <= nL))).filter (fun t => t.2.2 == o)).length <=
        (out.filter (fun t => t.2.2 == o)).length := by
      clear hvalid hcnt hcount
      induction out with
      | nil => exact Nat.le_refl 0
      | cons t ts ih =>
          simp only [List.filter_cons]
          by_cases h1 : t.2.2 <= nL <;> by_cases h2 : (t.2.2 == o) = true
          . simp only [decide_eq_true h1, ite_true, List.filter_cons, h2, List.length_cons]
            exact Nat.add_le_add_right ih 1
          . simp only [decide_eq_true h1, ite_true, List.filter_cons, h2, Bool.false_eq_true, ite_false]
            exact ih
          . simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, h2, ite_true, List.length_cons]
            exact Nat.le_trans ih (Nat.le_succ _)
          . simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, h2]
            exact ih
    exact Nat.le_trans hle (hcnt o)

-- Helper: length of `fOutR f u v` is bounded by `2 * (u.length * K) + 1` under `LinearBlowup f`.
private theorem length_fOutR_le {Sigma Gamma D : Type}
    {f : Transduction Sigma Gamma D} {K : Nat}
    (hcnt : forall (w : Dataword Sigma D) (o : Nat), originCount o (f.run w) <= K)
    (u v : Dataword Sigma D) :
    (fOutR f u v).length <= 2 * (u.length * K) + 1 := by
  have hlen := length_le_two_mul_concrete_of_onlyRightAbs (fOutR f u v)
    (onlyRightAbsLocal_fOutR f u v)
  have hcc := concreteCount_collapseAbstract_le
    ((f.run (u ++ v)).map (maskAtom3 false false true u.length 0))
  change (fOutR f u v).countP _ <= _ at hcc
  have hmc := countP_concrete_fOutR_le (f.run (u ++ v)) u.length K
    (fun g d o hm => (f.origins_valid (u ++ v) g d o hm).1) (hcnt (u ++ v))
  omega

-- Helper: build a canonical injective sequence `Nat -> D` agreeing with `xs` on `1..xs.length`.
private noncomputable def basePrefixAvoid {D : Type} [Infinite D] (avoid : List D) : Nat -> List D
  | 0 => []
  | n + 1 => basePrefixAvoid avoid n ++ [Infinite.fresh (avoid ++ basePrefixAvoid avoid n)]

private noncomputable def baseStreamAvoid {D : Type} [Infinite D] (avoid : List D) (n : Nat) : D :=
  Infinite.fresh (avoid ++ basePrefixAvoid avoid n)

private theorem mem_basePrefixAvoid_of_lt {D : Type} [Infinite D] (avoid : List D) {i j : Nat}
    (hij : i < j) : LMem (baseStreamAvoid avoid i) (basePrefixAvoid avoid j) := by
  induction j with
  | zero => cases hij
  | succ k ih =>
      simp only [basePrefixAvoid, LMem, List.mem_append, List.mem_singleton]
      by_cases hlt : i < k
      . exact Or.inl (ih hlt)
      . have heq : i = k := by omega
        rw [heq]; exact Or.inr rfl

private theorem baseStreamAvoid_not_mem {D : Type} [Infinite D] (avoid : List D) (n : Nat) :
    Not (LMem (baseStreamAvoid avoid n) avoid) := fun hm =>
  Infinite.fresh_not_mem (avoid ++ basePrefixAvoid avoid n)
    (List.mem_append.mpr (Or.inl hm))

private theorem baseStreamAvoid_inj {D : Type} [Infinite D] (avoid : List D) (i j : Nat)
    (h : baseStreamAvoid avoid i = baseStreamAvoid avoid j) : i = j := by
  by_cases hlt : i < j
  . exfalso
    have hm := mem_basePrefixAvoid_of_lt avoid hlt
    change LMem (baseStreamAvoid avoid i) (basePrefixAvoid avoid j) at hm
    rw [h] at hm
    exact Infinite.fresh_not_mem (avoid ++ basePrefixAvoid avoid j)
      (List.mem_append.mpr (Or.inr hm))
  . by_cases hgt : j < i
    . exfalso
      have hm := mem_basePrefixAvoid_of_lt avoid hgt
      change LMem (baseStreamAvoid avoid j) (basePrefixAvoid avoid i) at hm
      rw [<- h] at hm
      exact Infinite.fresh_not_mem (avoid ++ basePrefixAvoid avoid i)
        (List.mem_append.mpr (Or.inr hm))
    . omega

private noncomputable def canonWithPrefix {D : Type} [Infinite D] (xs : List D) : Nat -> D
  | 0 => baseStreamAvoid xs 0
  | k + 1 => if hk : k < xs.length then xs[k]'hk else baseStreamAvoid xs (k + 1 - xs.length)

/-- In a duplicate-free list, `getElem` is injective on indices. -/
theorem getElem_inj_of_nodup {alpha : Type} {xs : List alpha} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              exfalso
              have heq' : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
              exact hnd'.1 (by rw [heq']; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
      | succ i =>
          cases j with
          | zero =>
              exfalso
              have heq' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
              exact hnd'.1 (by rw [<- heq']; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
          | succ j =>
              exact congrArg Nat.succ (ih hnd'.2 (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) heq)

private theorem canonWithPrefix_inj {D : Type} [Infinite D] (xs : List D) (hnd : xs.Nodup) :
    forall i j : Nat, canonWithPrefix xs i = canonWithPrefix xs j -> i = j := by
  intro i j heq
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [canonWithPrefix] at heq
          by_cases hj : j < xs.length
          . simp only [hj, dite_true] at heq
            have hm : LMem (xs[j]'hj) xs := List.getElem_mem hj
            rw [<- heq] at hm
            exact absurd hm (baseStreamAvoid_not_mem xs 0)
          . simp only [hj, dite_false] at heq
            have h0 := baseStreamAvoid_inj xs 0 (j + 1 - xs.length) heq
            omega
  | succ i =>
      cases j with
      | zero =>
          simp only [canonWithPrefix] at heq
          by_cases hi : i < xs.length
          . simp only [hi, dite_true] at heq
            have hm : LMem (xs[i]'hi) xs := List.getElem_mem hi
            rw [heq] at hm
            exact absurd hm (baseStreamAvoid_not_mem xs 0)
          . simp only [hi, dite_false] at heq
            have h0 := baseStreamAvoid_inj xs (i + 1 - xs.length) 0 heq
            omega
      | succ j =>
          simp only [canonWithPrefix] at heq
          by_cases hi : i < xs.length <;> by_cases hj : j < xs.length
          . simp only [hi, hj, dite_true] at heq
            exact congrArg Nat.succ (getElem_inj_of_nodup hnd hi hj heq)
          . simp only [hi, hj, dite_true, dite_false] at heq
            have hm : LMem (xs[i]'hi) xs := List.getElem_mem hi
            rw [heq] at hm
            exact absurd hm (baseStreamAvoid_not_mem xs (j + 1 - xs.length))
          . simp only [hi, hj, dite_false, dite_true] at heq
            have hm : LMem (xs[j]'hj) xs := List.getElem_mem hj
            rw [<- heq] at hm
            exact absurd hm (baseStreamAvoid_not_mem xs (i + 1 - xs.length))
          . simp only [hi, hj, dite_false] at heq
            have h0 := baseStreamAvoid_inj xs (i + 1 - xs.length) (j + 1 - xs.length) heq
            omega

-- Helper: witness an element inequivalent to every element of `prev` when `FiniteIndex Rel` fails.
private theorem exists_next_ineq {alpha : Type} (Rel : alpha -> alpha -> Prop)
    (hnot : Not (FiniteIndex Rel)) (prev : List alpha) :
    Exists fun y : alpha => forall r : alpha, LMem r prev -> Not (Rel y r) := by
  by_cases h : Exists fun y : alpha => forall r : alpha, LMem r prev -> Not (Rel y r)
  . exact h
  . exfalso; apply hnot
    refine Exists.intro prev (fun y => ?_)
    by_cases hr : Exists fun r : alpha => LMem r prev /\ Rel y r
    . exact hr
    . exfalso; apply h
      exact Exists.intro y (fun r hmr hrel => hr (Exists.intro r (And.intro hmr hrel)))

-- Construct an infinite pairwise `Rel`-inequivalent sequence whenever `FiniteIndex Rel` fails.
private noncomputable def infIneqList {alpha : Type} (Rel : alpha -> alpha -> Prop)
    (hnot : Not (FiniteIndex Rel)) : Nat -> List alpha
  | 0 => []
  | n + 1 =>
      let prev := infIneqList Rel hnot n
      prev ++ [Classical.choose (exists_next_ineq Rel hnot prev)]

private theorem infIneqList_length {alpha : Type} (Rel : alpha -> alpha -> Prop)
    (hnot : Not (FiniteIndex Rel)) (n : Nat) : (infIneqList Rel hnot n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [infIneqList, ih]

private theorem infIneqList_getElem_ne {alpha : Type} (Rel : alpha -> alpha -> Prop)
    (hnot : Not (FiniteIndex Rel)) {i j : Nat} (hij : i < j)
    (hi : i < (infIneqList Rel hnot (j + 1)).length)
    (hj : j < (infIneqList Rel hnot (j + 1)).length) :
    Not (Rel ((infIneqList Rel hnot (j + 1))[j]'hj) ((infIneqList Rel hnot (j + 1))[i]'hi)) := by
  have hi' : i < (infIneqList Rel hnot j).length := by
    rw [infIneqList_length]; exact hij
  dsimp only [infIneqList] at hj hi
  dsimp only [infIneqList]
  simp only [List.getElem_append_left hi']
  rw [List.getElem_append_right (by rw [infIneqList_length]; exact Nat.le_refl j)]
  simp only [infIneqList_length, Nat.sub_self, List.getElem_cons_zero]
  exact Classical.choose_spec (exists_next_ineq Rel hnot (infIneqList Rel hnot j)) _
    (List.getElem_mem hi')

/-- `Lemma 16`: under the conditions of `Theorem 9` (`PermInvariant`, `WithoutDataPeeking`,
    `LinearBlowup`, finite `EquivF`, finite output alphabet `Gamma`, infinite `D`), the suffix
    congruence `EquivSuffix f E` has finite index for every equalizing scheme `E`. -/
theorem lemma16_equivSuffix_finiteIndex {Sigma Gamma D : Type} [DecidableEq Gamma] [DecidableEq D]
    [Infinite D] [FiniteAlpha Gamma]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (hlb : LinearBlowup f) (hfinF : FiniteIndex (EquivF f)) (E : EqualizingScheme f) :
    FiniteIndex (EquivSuffix f E) := by
  by_cases hfin : FiniteIndex (EquivSuffix f E)
  . exact hfin
  . exfalso
    let C := classSystemOfFiniteIndex (lemma8_equivF_equivalence hinv) hfinF
    let v : Nat -> Dataword Sigma D := fun n =>
      (infIneqList (EquivSuffix f E) hfin (n + 1))[n]'(by rw [infIneqList_length]; exact Nat.lt_succ_self n)
    have hv_diff : forall i j : Nat, i < j -> Exists fun u : Dataword Sigma D =>
        Not (fOutR f (E.eqWord u) (v j) = fOutR f (E.eqWord u) (v i)) := by
      intro i j hij
      have hne_rel : Not (EquivSuffix f E (v j) (v i)) := by
        have hlen_j : (infIneqList (EquivSuffix f E) hfin (j + 1)).length = j + 1 :=
          infIneqList_length _ _ _
        have hlen_i : (infIneqList (EquivSuffix f E) hfin (i + 1)).length = i + 1 :=
          infIneqList_length _ _ _
        have hprefix : forall m n : Nat, m <= n -> forall k (hm : k < (infIneqList (EquivSuffix f E) hfin m).length)
            (hn : k < (infIneqList (EquivSuffix f E) hfin n).length),
            (infIneqList (EquivSuffix f E) hfin m)[k]'hm =
              (infIneqList (EquivSuffix f E) hfin n)[k]'hn := by
          intro m n hmn
          induction n with
          | zero => intro k hm _; have hm0 : m = 0 := by omega
                    cases hm0; rfl
          | succ n ih =>
              intro k hm hn'
              by_cases hmn' : m <= n
              . have hkn : k < (infIneqList (EquivSuffix f E) hfin n).length := by
                  rw [infIneqList_length] at hm; rw [infIneqList_length]; omega
                have hrec := ih hmn' k hm hkn
                dsimp only [infIneqList] at hn'
                dsimp only [infIneqList]
                rw [List.getElem_append_left hkn]; exact hrec
              . have heq : m = n + 1 := by omega
                subst heq; rfl
        have hvi_eq : v i = (infIneqList (EquivSuffix f E) hfin (j + 1))[i]'(by rw [hlen_j]; omega) :=
          hprefix (i + 1) (j + 1) (by omega) i (by rw [hlen_i]; exact Nat.lt_succ_self i)
            (by rw [hlen_j]; omega)
        rw [hvi_eq]
        exact infIneqList_getElem_ne (EquivSuffix f E) hfin hij _ _
      by_cases hex : Exists fun u => Not (fOutR f (E.eqWord u) (v j) = fOutR f (E.eqWord u) (v i))
      . exact hex
      . exfalso; apply hne_rel
        intro u
        by_cases heq : fOutR f (E.eqWord u) (v j) = fOutR f (E.eqWord u) (v i)
        . exact heq
        . exfalso; exact hex (Exists.intro u heq)
    let col : Nat -> Nat -> Fin C.reps.length := fun i j =>
      if h : i < j then C.repOf (Classical.choose (hv_diff i j h))
      else Fin.mk 0 C.nonempty
    cases infinite_ramsey_fin C.reps.length C.nonempty col with | intro c0 hc0 =>
    cases hc0 with | intro g hg =>
    let u_rep := C.reps[c0]
    let canon' := canonWithPrefix (ifl f u_rep)
    have hcanon'_inj : forall i j, canon' i = canon' j -> i = j :=
      canonWithPrefix_inj (ifl f u_rep) (nodup_ifl f u_rep)
    have hperm' : forall w : Dataword Sigma D, Exists fun pi : DataPerm D =>
        forall (i : Nat) (hi : i < (ifl f w).length),
          pi.toFun ((ifl f w)[i]'hi) = canon' (i + 1) := by
      intro w
      let ys := (List.range (ifl f w).length).map (fun i => canon' (i + 1))
      have hnd_y : ys.Nodup := nodup_map_of_inj_on _ _ List.nodup_range (fun a b _ _ h =>
        Nat.succ_inj.mp (hcanon'_inj (a + 1) (b + 1) h))
      cases DataPerm.extendBij (ifl f w) ys (nodup_ifl f w) hnd_y (by simp [ys]) with | intro pi hpi =>
      refine Exists.intro pi (fun i hi => ?_)
      cases hpi.1 i hi with | intro hy heq =>
      simpa [ys] using heq
    let perm' : Dataword Sigma D -> DataPerm D := fun w =>
      @dite (DataPerm D) (EquivF f u_rep w) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => Classical.choose (hperm' w))
    have perm'_ifl : forall (w : Dataword Sigma D) (i : Nat) (hi : i < (ifl f w).length),
        (perm' w).toFun ((ifl f w)[i]'hi) = canon' (i + 1) := by
      intro w i hi
      by_cases h : EquivF f u_rep w
      . simp only [perm', eq_true h, dite_true]
        let pi := Classical.choose h
        have haifl := (Classical.choose_spec h).2.1
        have hifl : (ifl f w).map pi.toFun = ifl f u_rep := by
          rw [<- ifl_perm hinv, <- map_fst_aifl f (permWord pi w), haifl, map_fst_aifl]
        have hi' : i < (ifl f u_rep).length := by
          have := congrArg List.length hifl
          simp only [List.length_map] at this; omega
        have heq_i : ((ifl f w).map pi.toFun)[i]'(by simpa using hi) = (ifl f u_rep)[i]'hi' := by
          congr 1
        rw [List.getElem_map] at heq_i
        change pi.toFun ((ifl f w)[i]'hi) = canon' (i + 1)
        rw [heq_i]
        simp only [canon', canonWithPrefix, hi', dite_true]
      . simp only [perm', eq_false h, dite_false]
        exact Classical.choose_spec (hperm' w) i hi
    let E' : EqualizingScheme f :=
      { canon := canon'
        canon_inj := hcanon'_inj
        perm := perm'
        perm_ifl := perm'_ifl }
    cases lemma50_transfer_equalizing hinv hn C E E' with | intro pi0 hpi0 =>
    let w_seq : Nat -> Dataword Sigma D := fun i => permWord pi0 (v (g i))
    have hw_distinct : forall i j : Nat, i < j ->
        Not (fOutR f u_rep (w_seq j) = fOutR f u_rep (w_seq i)) := by
      intro i j hij heq_u
      have hij_g : g i < g j := hg.1 i j hij
      let u := Classical.choose (hv_diff (g i) (g j) hij_g)
      have hu_diff : Not (fOutR f (E.eqWord u) (v (g j)) = fOutR f (E.eqWord u) (v (g i))) :=
        Classical.choose_spec (hv_diff (g i) (g j) hij_g)
      have hu_diff' := hpi0 u (v (g j)) (v (g i)) hu_diff
      have hcol := congrArg (fun c => C.reps[c]) (hg.2 i j hij)
      simp only [col, hij_g, dite_true] at hcol
      have heqv_u : EquivF f u_rep u := by
        have hspec := C.repOf_spec u
        rw [hcol] at hspec
        exact equivF_symm hinv hspec
      have heq_perm : fOutR f (E'.eqWord u) (w_seq j) = fOutR f (E'.eqWord u) (w_seq i) := by
        dsimp only [E', EqualizingScheme.eqWord, perm']
        split
        . next h_ev =>
          have h3 := (Classical.choose_spec h_ev).2.2 [] (w_seq j) (w_seq i)
          simpa using h3.mp (by simpa using heq_u)
        . next h_nev => exact absurd heqv_u h_nev
      exact hu_diff' heq_perm
    cases hlb with | intro K hK =>
    let allowedConcrete : List (FactoredAtom Gamma D) :=
      (FiniteAlpha.elems (alpha := Gamma)).flatMap (fun g_sym =>
        (dataVals u_rep).flatMap (fun d =>
          (List.range u_rep.length).map (fun o0 =>
            FactoredAtom.concrete g_sym d (Int.ofNat (o0 + 1)))))
    let allowedAtoms : List (FactoredAtom Gamma D) :=
      [.abstract .left, .abstract .middle, .abstract .right] ++ allowedConcrete
    let univ := allListsUpTo allowedAtoms (2 * (u_rep.length * K) + 1)
    have hmem_univ : forall i : Nat, LMem (fOutR f u_rep (w_seq i)) univ := by
      intro i
      refine mem_allListsUpTo allowedAtoms (2 * (u_rep.length * K) + 1) _ (length_fOutR_le hK u_rep (w_seq i))
        (fun a ha => ?_)
      cases a with
      | abstract ab =>
          simp only [allowedAtoms, LMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          cases ab <;> simp
      | concrete g_sym d o =>
          have hd := dataVal_mem_of_mem_fOutR hn ha
          cases hd.2 with | intro o' ho' =>
          simp only [allowedAtoms, allowedConcrete, LMem, List.mem_append, List.mem_flatMap,
            List.mem_map, List.mem_range]
          refine Or.inr ?_
          refine Exists.intro g_sym (And.intro (FiniteAlpha.mem_elems g_sym) ?_)
          refine Exists.intro d (And.intro hd.1 ?_)
          refine Exists.intro (o' - 1) (And.intro (by omega) ?_)
          rw [ho'.1, show o' - 1 + 1 = o' by omega]
    cases pigeonhole_list univ (fun i => fOutR f u_rep (w_seq i)) (fun i _ => hmem_univ i) with
    | intro i hi =>
    cases hi with | intro j hj =>
    exact hw_distinct i j hj.1 hj.2.symm

end SuffixCongruenceAndRamsey

/-! ## Section 4b: Block Decomposition and Bounds (`Proposition 17`, `Lemma 18`) -/

section BlockDecomposition

/-- Symbol in a non-right block skeleton: reference to the `j`-th left block (`P_j`) or the
    `k`-th middle block (`<theta, k>`). -/
inductive NonRightSym : Type where
  -- Reference to the `j`-th left block (`0`-based).
  | left (j : Nat)
  -- Reference to the `k`-th middle block (`0`-based).
  | middle (k : Nat)
  deriving DecidableEq, Repr

/-- Split a list into maximal contiguous non-empty sublists satisfying `p`. -/
def maximalRuns {alpha : Type} (p : alpha -> Bool) : List alpha -> List (List alpha)
  | [] => []
  | x :: xs =>
      if p x then
        match xs with
        | [] => [[x]]
        | y :: _ =>
            if p y then
              match maximalRuns p xs with
              | [] => [[x]]
              | r :: rs => (x :: r) :: rs
            else
              [x] :: maximalRuns p xs
      else
        maximalRuns p xs

-- Predicate identifying `.concrete` factored atoms.
private def isConcreteAtom {Gamma D : Type} : FactoredAtom Gamma D -> Bool
  | .concrete _ _ _ => true
  | .abstract _ => false

-- Predicate identifying non-`.right` factored atoms.
private def isNonRightAtom {Gamma D : Type} : FactoredAtom Gamma D -> Bool
  | .abstract .right => false
  | _ => true

/-- Extract maximal contiguous runs of `.concrete` atoms from a factored output. -/
def concreteFactoredBlocks {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    List (List (FactoredAtom Gamma D)) :=
  maximalRuns isConcreteAtom xs

/-- Convert a list of concrete factored atoms into an `OriginWord` (`(g, d, o.toNat)`). -/
def factoredToOriginWord {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    OriginWord Gamma D :=
  xs.filterMap (fun a => match a with | .concrete g d o => some (g, d, o.toNat) | .abstract _ => none)

/-- Extract maximal contiguous left/middle blocks as `OriginWord`s. -/
def concreteOriginBlocks {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    List (OriginWord Gamma D) :=
  (concreteFactoredBlocks xs).map factoredToOriginWord

-- Number a single non-right run of factored atoms using running `(leftIdx, midIdx)` counters.
private def numberNonRightRun {Gamma D : Type} (lIdx mIdx : Nat) :
    List (FactoredAtom Gamma D) -> Prod (List NonRightSym) (Prod Nat Nat)
  | [] => ([], (lIdx, mIdx))
  | a :: rest =>
      match a with
      | .abstract .left =>
          let r := numberNonRightRun (lIdx + 1) mIdx rest
          (.left lIdx :: r.1, r.2)
      | .abstract .middle =>
          let r := numberNonRightRun lIdx (mIdx + 1) rest
          (.middle mIdx :: r.1, r.2)
      | _ => numberNonRightRun lIdx mIdx rest

-- Number a list of non-right runs sequentially starting from `(lIdx, mIdx)`.
private def numberNonRightRuns {Gamma D : Type} (lIdx mIdx : Nat) :
    List (List (FactoredAtom Gamma D)) -> List (List NonRightSym)
  | [] => []
  | run :: runs =>
      let res := numberNonRightRun lIdx mIdx run
      res.1 :: numberNonRightRuns res.2.1 res.2.2 runs

/-- Extract the indexed non-right block skeleton of a factored output (primarily `fOutAll`). -/
def nonRightSkeleton {Gamma D : Type} (xs : List (FactoredAtom Gamma D)) :
    List (List NonRightSym) :=
  numberNonRightRuns 0 0 (maximalRuns isNonRightAtom xs)

/-- Concretize a non-right block skeleton given lists of left blocks and middle blocks. -/
def concretizeBlocks {alpha : Type} (skel : List (List NonRightSym))
    (leftBlks midBlks : List (List alpha)) : List (List alpha) :=
  skel.map (fun blk => blk.flatMap (fun sym =>
    match sym with
    | .left j => leftBlks.getD j []
    | .middle k => midBlks.getD k []))

-- Helper equations for `maximalRuns` on `cons`.
private theorem maximalRuns_cons_single {alpha : Type} (p : alpha -> Bool) (x : alpha)
    (hx : p x = true) : maximalRuns p [x] = [[x]] := by
  simp only [maximalRuns, hx, ite_true]

private theorem maximalRuns_cons_true_true {alpha : Type} (p : alpha -> Bool)
    (x y : alpha) (ys : List alpha) (hx : p x = true) (hy : p y = true) :
    maximalRuns p (x :: y :: ys) =
      match maximalRuns p (y :: ys) with
      | [] => [[x]]
      | r :: rs => (x :: r) :: rs := by
  simp only [maximalRuns, hx, hy, ite_true]

private theorem maximalRuns_cons_true_false {alpha : Type} (p : alpha -> Bool)
    (x y : alpha) (ys : List alpha) (hx : p x = true) (hy : p y = false) :
    maximalRuns p (x :: y :: ys) = [x] :: maximalRuns p (y :: ys) := by
  simp only [maximalRuns, hx, hy, ite_true, Bool.false_eq_true, ite_false]

private theorem maximalRuns_cons_false {alpha : Type} (p : alpha -> Bool)
    (x : alpha) (xs : List alpha) (hx : p x = false) :
    maximalRuns p (x :: xs) = maximalRuns p xs := by
  simp only [maximalRuns, hx, Bool.false_eq_true, ite_false]

-- Helper: `maximalRuns p (x :: xs)` is non-empty whenever `p x = true`.
private theorem maximalRuns_ne_nil_of_head {alpha : Type} (p : alpha -> Bool)
    (x : alpha) (xs : List alpha) (hx : p x = true) :
    Not (maximalRuns p (x :: xs) = []) := by
  cases xs with
  | nil => rw [maximalRuns_cons_single p x hx]; simp
  | cons y ys =>
      by_cases hy : p y = true
      . rw [maximalRuns_cons_true_true p x y ys hx hy]
        cases maximalRuns p (y :: ys) <;> simp
      . rw [maximalRuns_cons_true_false p x y ys hx (Bool.eq_false_iff.mpr hy)]; simp

/-- Helper: `maximalRuns` commutes with `List.map` when the predicate is preserved. -/
theorem maximalRuns_map {alpha beta : Type} (p : alpha -> Bool) (q : beta -> Bool) (g : alpha -> beta)
    (hp : forall x, q (g x) = p x) :
    forall xs : List alpha, maximalRuns q (xs.map g) = (maximalRuns p xs).map (List.map g)
  | [] => rfl
  | x :: xs => by
      by_cases hpx : p x = true
      . have hqx : q (g x) = true := (hp x).trans hpx
        cases xs with
        | nil =>
            simp only [List.map_cons, List.map_nil]
            rw [maximalRuns_cons_single q (g x) hqx, maximalRuns_cons_single p x hpx]
            rfl
        | cons y ys =>
            by_cases hpy : p y = true
            . have hqy : q (g y) = true := (hp y).trans hpy
              have ih := maximalRuns_map p q g hp (y :: ys)
              simp only [List.map_cons]
              rw [maximalRuns_cons_true_true q (g x) (g y) (ys.map g) hqx hqy]
              rw [maximalRuns_cons_true_true p x y ys hpx hpy]
              change (match maximalRuns q ((y :: ys).map g) with
                | [] => [[g x]] | r :: rs => (g x :: r) :: rs) = _
              rw [ih]
              cases maximalRuns p (y :: ys) with
              | nil => simp
              | cons r rs => simp
            . have hpy' : p y = false := Bool.eq_false_iff.mpr hpy
              have hqy' : q (g y) = false := (hp y).trans hpy'
              have ih := maximalRuns_map p q g hp (y :: ys)
              simp only [List.map_cons]
              rw [maximalRuns_cons_true_false q (g x) (g y) (ys.map g) hqx hqy']
              rw [maximalRuns_cons_true_false p x y ys hpx hpy']
              change [g x] :: maximalRuns q ((y :: ys).map g) = _
              rw [ih]; rfl
      . have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
        have hqx' : q (g x) = false := (hp x).trans hpx'
        simp only [List.map_cons]
        rw [maximalRuns_cons_false q (g x) (xs.map g) hqx', maximalRuns_cons_false p x xs hpx']
        exact maximalRuns_map p q g hp xs

-- Helper: `maximalRuns isConcreteAtom (consCollapse (.abstract a) xs) = maximalRuns isConcreteAtom xs`.
private theorem concreteFactoredBlocks_consCollapse_abstract {Gamma D : Type} (a : AbsOrigin) :
    forall xs : List (FactoredAtom Gamma D),
      concreteFactoredBlocks (consCollapse (.abstract a) xs) = concreteFactoredBlocks xs
  | [] => rfl
  | y :: ys => by
      cases y with
      | concrete g d o => rfl
      | abstract b =>
          by_cases hab : a = b <;> simp [concreteFactoredBlocks, consCollapse, hab, maximalRuns, isConcreteAtom]

/-- Collapsing adjacent abstract atoms leaves `concreteFactoredBlocks` unchanged. -/
theorem concreteFactoredBlocks_collapseAbstract {Gamma D : Type} :
    forall xs : List (FactoredAtom Gamma D),
      concreteFactoredBlocks (collapseAbstract xs) = concreteFactoredBlocks xs
  | [] => rfl
  | x :: xs => by
      have ih := concreteFactoredBlocks_collapseAbstract xs
      cases x with
      | abstract a =>
          simp only [collapseAbstract]
          rw [concreteFactoredBlocks_consCollapse_abstract a (collapseAbstract xs), ih]
          rfl
      | concrete g d o =>
          have h1 : isConcreteAtom (FactoredAtom.concrete g d o) = true := rfl
          cases xs with
          | nil => rfl
          | cons y ys =>
              cases y with
              | concrete gy dy oy =>
                  have h2 : isConcreteAtom (FactoredAtom.concrete gy dy oy) = true := rfl
                  have hca : collapseAbstract (FactoredAtom.concrete gy dy oy :: ys) =
                      FactoredAtom.concrete gy dy oy :: collapseAbstract ys := rfl
                  have hlhs : collapseAbstract (FactoredAtom.concrete g d o ::
                        FactoredAtom.concrete gy dy oy :: ys) =
                      FactoredAtom.concrete g d o :: FactoredAtom.concrete gy dy oy ::
                        collapseAbstract ys := rfl
                  simp only [concreteFactoredBlocks] at ih
                  simp only [concreteFactoredBlocks]
                  rw [hlhs]
                  rw [maximalRuns_cons_true_true isConcreteAtom (FactoredAtom.concrete g d o)
                    (FactoredAtom.concrete gy dy oy) (collapseAbstract ys) h1 h2]
                  rw [maximalRuns_cons_true_true isConcreteAtom (FactoredAtom.concrete g d o)
                    (FactoredAtom.concrete gy dy oy) ys h1 h2]
                  rw [hca] at ih
                  rw [ih]
              | abstract b =>
                  have hc_abs : forall ys' : List (FactoredAtom Gamma D),
                      isConcreteAtom ((collapseAbstract (.abstract b :: ys')).headD (.abstract b)) = false := by
                    intro ys'
                    simp only [collapseAbstract]
                    cases collapseAbstract ys' with
                    | nil => rfl
                    | cons z zs =>
                        cases z with
                        | concrete _ _ _ => rfl
                        | abstract c =>
                            by_cases hbc : b = c <;> simp [consCollapse, hbc, isConcreteAtom]
                  have h2 : isConcreteAtom (FactoredAtom.abstract (Gamma := Gamma) (D := D) b) = false := rfl
                  have hhead_lhs : collapseAbstract (FactoredAtom.concrete g d o ::
                        FactoredAtom.abstract b :: ys) =
                      FactoredAtom.concrete g d o :: collapseAbstract (FactoredAtom.abstract b :: ys) := rfl
                  simp only [concreteFactoredBlocks]
                  rw [hhead_lhs, maximalRuns_cons_true_false isConcreteAtom
                    (FactoredAtom.concrete g d o) (FactoredAtom.abstract b) ys h1 h2]
                  cases hca : collapseAbstract (FactoredAtom.abstract b :: ys) with
                  | nil =>
                      have hcf : concreteFactoredBlocks (collapseAbstract (FactoredAtom.abstract b :: ys)) = [] := by
                        rw [hca]; rfl
                      rw [ih] at hcf
                      change maximalRuns isConcreteAtom [FactoredAtom.concrete g d o] =
                        [FactoredAtom.concrete g d o] :: concreteFactoredBlocks (FactoredAtom.abstract b :: ys)
                      rw [hcf, maximalRuns_cons_single isConcreteAtom _ h1]
                  | cons z zs =>
                      have hhead : isConcreteAtom z = false := by
                        have hh := hc_abs ys; rw [hca] at hh; exact hh
                      rw [maximalRuns_cons_true_false isConcreteAtom
                        (FactoredAtom.concrete g d o) z zs h1 hhead]
                      change [FactoredAtom.concrete g d o] :: concreteFactoredBlocks (z :: zs) =
                        [FactoredAtom.concrete g d o] :: concreteFactoredBlocks (FactoredAtom.abstract b :: ys)
                      rw [<- hca, ih]

/-- Permuting data values distributes directly across `concreteFactoredBlocks`. -/
theorem concreteFactoredBlocks_permFactored {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    concreteFactoredBlocks (permFactored pi xs) =
      (concreteFactoredBlocks xs).map (permFactored pi) :=
  maximalRuns_map isConcreteAtom isConcreteAtom (permFactoredAtom pi)
    (fun a => by cases a <;> rfl) xs

/-- Shifting origins distributes directly across `concreteFactoredBlocks`. -/
theorem concreteFactoredBlocks_shiftFactored {Gamma D : Type} (z : Int)
    (xs : List (FactoredAtom Gamma D)) :
    concreteFactoredBlocks (shiftFactored z xs) =
      (concreteFactoredBlocks xs).map (shiftFactored z) :=
  maximalRuns_map isConcreteAtom isConcreteAtom (shiftAtom z)
    (fun a => by cases a <;> rfl) xs

-- Classify an origin triple relative to prefix length `nL` and middle length `nM`.
private def origRegion {Gamma D : Type} (nL nM : Nat) (t : OriginTriple Gamma D) : AbsOrigin :=
  if t.2.2 <= nL then .left else if t.2.2 <= nL + nM then .middle else .right

-- Group an `OriginWord` into maximal contiguous non-empty runs of identical `origRegion`.
private def collapseOrigRuns {Gamma D : Type} (nL nM : Nat) :
    OriginWord Gamma D -> List (Prod AbsOrigin (OriginWord Gamma D))
  | [] => []
  | t :: ts =>
      let reg := origRegion nL nM t
      match collapseOrigRuns nL nM ts with
      | [] => [(reg, [t])]
      | (reg', grp) :: rest =>
          if reg = reg' then (reg', t :: grp) :: rest
          else (reg, [t]) :: (reg', grp) :: rest

-- Unfolding equation for `collapseOrigRuns` on `cons`.
private theorem collapseOrigRuns_cons {Gamma D : Type} (nL nM : Nat)
    (t : OriginTriple Gamma D) (ts : OriginWord Gamma D) :
    collapseOrigRuns nL nM (t :: ts) =
      let reg := origRegion nL nM t
      match collapseOrigRuns nL nM ts with
      | [] => [(reg, [t])]
      | (reg', grp) :: rest =>
          if reg = reg' then (reg', t :: grp) :: rest
          else (reg, [t]) :: (reg', grp) :: rest := rfl

-- Helper: head tag of `collapseOrigRuns nL nM out` equals `origRegion` of the head of `out`.
private theorem collapseOrigRuns_head_fst {Gamma D : Type} (nL nM : Nat) :
    forall out : OriginWord Gamma D,
      (collapseOrigRuns nL nM out).head?.map Prod.fst = out.head?.map (origRegion nL nM)
  | [] => rfl
  | x :: xs => by
      simp only [collapseOrigRuns]
      cases collapseOrigRuns nL nM xs with
      | nil => rfl
      | cons p ps => by_cases h : origRegion nL nM x = p.1 <;> simp [h]

-- Helper: `collapseAbstract (out.map (maskAtom3 true true true nL nM))` equals
-- `(collapseOrigRuns nL nM out).map (fun p => .abstract p.1)`.
private theorem fOutAll_eq_map_collapseOrigRuns {Gamma D : Type} (nL nM : Nat) :
    forall out : OriginWord Gamma D,
      collapseAbstract (out.map (maskAtom3 true true true nL nM)) =
        (collapseOrigRuns nL nM out).map (fun p => .abstract p.1)
  | [] => rfl
  | t :: ts => by
      have ih := fOutAll_eq_map_collapseOrigRuns nL nM ts
      have hmask : maskAtom3 true true true nL nM t = .abstract (origRegion nL nM t) := by
        unfold maskAtom3 origRegion
        by_cases h1 : t.2.2 <= nL
        . simp [h1]
        . by_cases h2 : t.2.2 <= nL + nM
          . simp [h1, h2]
          . simp [h1, h2]
      simp only [List.map_cons, collapseAbstract, hmask, ih, collapseOrigRuns]
      cases collapseOrigRuns nL nM ts with
      | nil => rfl
      | cons p ps =>
          simp only [List.map_cons]
          by_cases heq : origRegion nL nM t = p.1
          . simp [heq, consCollapse]
          . simp [heq, consCollapse]

-- Helper: `maximalRuns` on `out` with `decide (origRegion nL nM t = tag)` extracts the `tag`-groups.
private theorem maximalRuns_origRegion_eq {Gamma D : Type} (nL nM : Nat) (tag : AbsOrigin) :
    forall out : OriginWord Gamma D,
      maximalRuns (fun t => decide (origRegion nL nM t = tag)) out =
        (collapseOrigRuns nL nM out).filterMap (fun p => if p.1 = tag then some p.2 else none)
  | [] => rfl
  | t :: ts => by
      have ih := maximalRuns_origRegion_eq nL nM tag ts
      by_cases htag : origRegion nL nM t = tag
      . have hpt : decide (origRegion nL nM t = tag) = true := decide_eq_true htag
        cases ts with
        | nil =>
            rw [maximalRuns_cons_single _ t hpt]
            rw [show collapseOrigRuns nL nM [t] = [(origRegion nL nM t, [t])] from rfl]
            simp [htag]
        | cons y ys =>
            have hhd := collapseOrigRuns_head_fst nL nM (y :: ys)
            cases hc : collapseOrigRuns nL nM (y :: ys) with
            | nil => simp [hc] at hhd
            | cons p ps =>
                rw [hc] at hhd
                simp only [List.head?_cons, Option.map_some] at hhd
                have hpy : p.1 = origRegion nL nM y := Option.some.inj hhd
                by_cases hy : origRegion nL nM y = tag
                . have hpy' : decide (origRegion nL nM y = tag) = true := decide_eq_true hy
                  have hp1 : p.1 = tag := hpy.trans hy
                  have htp : origRegion nL nM t = p.1 := htag.trans hp1.symm
                  rw [maximalRuns_cons_true_true _ t y ys hpt hpy', ih, hc,
                    collapseOrigRuns_cons nL nM t (y :: ys), hc]
                  simp only [htp, ite_true, List.filterMap_cons, hp1]
                . have hpy' : decide (origRegion nL nM y = tag) = false := decide_eq_false hy
                  have hp1 : Not (p.1 = tag) := fun h => hy (hpy.symm.trans h)
                  have hneg : Not (tag = p.1) := fun h => hp1 h.symm
                  rw [maximalRuns_cons_true_false _ t y ys hpt hpy', ih, hc,
                    collapseOrigRuns_cons nL nM t (y :: ys), hc]
                  simp [hneg, htag, hp1]
      . have hpt : decide (origRegion nL nM t = tag) = false := decide_eq_false htag
        rw [maximalRuns_cons_false _ t ts hpt, ih, collapseOrigRuns_cons]
        cases hc : collapseOrigRuns nL nM ts with
        | nil => simp [htag]
        | cons p ps =>
            by_cases htp : origRegion nL nM t = p.1
            . have hp1 : Not (p.1 = tag) := fun h => htag (htp.trans h)
              simp [htp, hp1]
            . simp [htp, htag]

-- Helper: `maximalRuns` for non-right origins (`origRegion != .right`) equals flattening non-right groups.
private theorem maximalRuns_nonRight_orig {Gamma D : Type} (nL nM : Nat) :
    forall out : OriginWord Gamma D,
      maximalRuns (fun t => decide (Not (origRegion nL nM t = .right))) out =
        (maximalRuns (fun p => decide (Not (p.1 = .right))) (collapseOrigRuns nL nM out)).map
          (List.flatMap Prod.snd)
  | [] => rfl
  | t :: ts => by
      have ih := maximalRuns_nonRight_orig nL nM ts
      by_cases hnr : Not (origRegion nL nM t = .right)
      . have hpt : decide (Not (origRegion nL nM t = .right)) = true := decide_eq_true hnr
        cases ts with
        | nil =>
            rw [maximalRuns_cons_single _ t hpt]
            rw [show collapseOrigRuns nL nM [t] = [(origRegion nL nM t, [t])] from rfl]
            rw [maximalRuns_cons_single (fun p : Prod AbsOrigin (OriginWord Gamma D) =>
              decide (Not (p.1 = .right))) (origRegion nL nM t, [t]) hpt]
            simp
        | cons y ys =>
            have hhd := collapseOrigRuns_head_fst nL nM (y :: ys)
            cases hc : collapseOrigRuns nL nM (y :: ys) with
            | nil => simp [hc] at hhd
            | cons p ps =>
                rw [hc] at hhd
                simp only [List.head?_cons, Option.map_some] at hhd
                have hpy : p.1 = origRegion nL nM y := Option.some.inj hhd
                by_cases hynr : Not (origRegion nL nM y = .right)
                . have hpy' : decide (Not (origRegion nL nM y = .right)) = true := decide_eq_true hynr
                  have hpnr : Not (p.1 = .right) := by rw [hpy]; exact hynr
                  have hpp : decide (Not (p.1 = .right)) = true := decide_eq_true hpnr
                  rw [maximalRuns_cons_true_true _ t y ys hpt hpy', ih, hc,
                    collapseOrigRuns_cons nL nM t (y :: ys), hc]
                  by_cases htp : origRegion nL nM t = p.1
                  . simp only [htp, ite_true]
                    cases ps with
                    | nil =>
                        rw [maximalRuns_cons_single _ (p.1, t :: p.2) hpp,
                          maximalRuns_cons_single _ p hpp]
                        simp
                    | cons q qs =>
                        by_cases hqnr : Not (q.1 = .right)
                        . have hqp : decide (Not (q.1 = .right)) = true := decide_eq_true hqnr
                          rw [maximalRuns_cons_true_true _ (p.1, t :: p.2) q qs hpp hqp,
                            maximalRuns_cons_true_true _ p q qs hpp hqp]
                          cases maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) =>
                              decide (Not (p.1 = .right))) (q :: qs) with
                          | nil => simp
                          | cons r rs => simp
                        . have hqp : decide (Not (q.1 = .right)) = false := decide_eq_false hqnr
                          rw [maximalRuns_cons_true_false _ (p.1, t :: p.2) q qs hpp hqp,
                            maximalRuns_cons_true_false _ p q qs hpp hqp]
                          simp
                  . simp only [htp, ite_false]
                    rw [maximalRuns_cons_true_true _ (origRegion nL nM t, [t]) p ps hpt hpp]
                    cases maximalRuns (fun p : Prod AbsOrigin (OriginWord Gamma D) =>
                        decide (Not (p.1 = .right))) (p :: ps) with
                    | nil => simp
                    | cons r rs => simp
                . have hpy' : decide (Not (origRegion nL nM y = .right)) = false := decide_eq_false hynr
                  have hpr : p.1 = .right := by rw [hpy]; exact Classical.byContradiction hynr
                  have hpp : decide (Not (p.1 = .right)) = false :=
                    decide_eq_false (by rw [hpr]; exact fun h => h rfl)
                  have htp : Not (origRegion nL nM t = p.1) := fun h => hnr (h.trans hpr)
                  rw [maximalRuns_cons_true_false _ t y ys hpt hpy', ih, hc,
                    collapseOrigRuns_cons nL nM t (y :: ys), hc]
                  simp only [htp, ite_false]
                  rw [maximalRuns_cons_true_false _ (origRegion nL nM t, [t]) p ps hpt hpp]
                  simp
      . have hpt : decide (Not (origRegion nL nM t = .right)) = false := decide_eq_false hnr
        have htr : origRegion nL nM t = .right := Classical.byContradiction hnr
        rw [maximalRuns_cons_false _ t ts hpt, ih, collapseOrigRuns_cons nL nM t ts]
        cases hc : collapseOrigRuns nL nM ts with
        | nil =>
            rw [maximalRuns_cons_false _ (origRegion nL nM t, [t]) [] (decide_eq_false hnr)]
        | cons p ps =>
            by_cases htp : origRegion nL nM t = p.1
            . have hpr : Not (Not (p.1 = .right)) := fun h => h (htp.symm.trans htr)
              have hpp : decide (Not (p.1 = .right)) = false := decide_eq_false hpr
              simp only [htp, ite_true]
              rw [maximalRuns_cons_false _ (p.1, t :: p.2) ps hpp,
                maximalRuns_cons_false _ p ps hpp]
            . simp only [htp, ite_false]
              rw [maximalRuns_cons_false _ (origRegion nL nM t, [t]) (p :: ps) (decide_eq_false hnr)]

-- Clean algebraic theorem linking `numberNonRightRun` directly to `leftBlks` and `midBlks`.
private theorem numberNonRightRun_spec {Gamma D alpha : Type}
    (leftBlks midBlks : List (List alpha)) :
    forall (run : List (Prod AbsOrigin (List alpha))) (lIdx mIdx : Nat),
      (forall p, LMem p run -> p.1 = .left \/ p.1 = .middle) ->
      let nrRun := run.map (fun p => FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1)
      let leftFromIdx := (run.filterMap (fun p => if p.1 = .left then some p.2 else none))
      let midFromIdx := (run.filterMap (fun p => if p.1 = .middle then some p.2 else none))
      (forall k (hk : k < leftFromIdx.length),
        Exists fun hk2 : lIdx + k < leftBlks.length => leftBlks[lIdx + k]'hk2 = leftFromIdx[k]'hk) ->
      (forall k (hk : k < midFromIdx.length),
        Exists fun hk2 : mIdx + k < midBlks.length => midBlks[mIdx + k]'hk2 = midFromIdx[k]'hk) ->
      let res := numberNonRightRun lIdx mIdx nrRun
      res.2.1 = lIdx + leftFromIdx.length /\
      res.2.2 = mIdx + midFromIdx.length /\
      res.1.flatMap (fun sym => match sym with
        | .left j => leftBlks.getD j []
        | .middle k => midBlks.getD k []) = run.flatMap Prod.snd
  | [], lIdx, mIdx, _, _, _ => by
      simp [numberNonRightRun]
  | p :: ps, lIdx, mIdx, htag, hL, hM => by
      have htag_tail : forall q, LMem q ps -> q.1 = .left \/ q.1 = .middle :=
        fun q hq => htag q (List.mem_cons_of_mem _ hq)
      cases hp : p.1 with
      | left =>
          have hL0 := hL 0 (by simp [hp])
          simp only [Nat.add_zero] at hL0
          cases hL0 with | intro hl0 heq0 =>
          have hL_tail : forall k (hk : k < (ps.filterMap (fun q =>
              if q.1 = .left then some q.2 else none)).length),
              Exists fun hk2 : (lIdx + 1) + k < leftBlks.length =>
                leftBlks[(lIdx + 1) + k]'hk2 =
                  (ps.filterMap (fun q => if q.1 = .left then some q.2 else none))[k]'hk := by
            intro k hk
            have hk1 : k + 1 < ((p :: ps).filterMap (fun q =>
                if q.1 = .left then some q.2 else none)).length := by
              simp [hp, hk]
            cases hL (k + 1) hk1 with | intro hk2 heq =>
            have hk2' : (lIdx + 1) + k < leftBlks.length := by omega
            refine Exists.intro hk2' ?_
            simp only [List.filterMap_cons, hp, ite_true, List.getElem_cons_succ] at heq
            have hidx : (lIdx + 1) + k = lIdx + (k + 1) := by omega
            rw [<- heq]
            congr 1
          have hM_tail : forall k (hk : k < (ps.filterMap (fun q =>
              if q.1 = .middle then some q.2 else none)).length),
              Exists fun hk2 : mIdx + k < midBlks.length =>
                midBlks[mIdx + k]'hk2 =
                  (ps.filterMap (fun q => if q.1 = .middle then some q.2 else none))[k]'hk := by
            intro k hk
            simpa [hp] using hM k (by simpa [hp] using hk)
          have ih := numberNonRightRun_spec (Gamma := Gamma) (D := D)
            leftBlks midBlks ps (lIdx + 1) mIdx htag_tail hL_tail hM_tail
          simp only [List.map_cons, hp, numberNonRightRun, List.flatMap_cons]
          refine And.intro (by simp [hp, ih.1]; omega) (And.intro (by simp [hp, ih.2.1]) ?_)
          have hget : leftBlks.getD lIdx [] = p.2 := by
            simp only [List.getD, List.getElem?_eq_getElem hl0, Option.getD_some]
            simpa [hp] using heq0
          rw [hget, ih.2.2]
      | middle =>
          have hM0 := hM 0 (by simp [hp])
          simp only [Nat.add_zero] at hM0
          cases hM0 with | intro hm0 heq0 =>
          have hL_tail : forall k (hk : k < (ps.filterMap (fun q =>
              if q.1 = .left then some q.2 else none)).length),
              Exists fun hk2 : lIdx + k < leftBlks.length =>
                leftBlks[lIdx + k]'hk2 =
                  (ps.filterMap (fun q => if q.1 = .left then some q.2 else none))[k]'hk := by
            intro k hk
            simpa [hp] using hL k (by simpa [hp] using hk)
          have hM_tail : forall k (hk : k < (ps.filterMap (fun q =>
              if q.1 = .middle then some q.2 else none)).length),
              Exists fun hk2 : (mIdx + 1) + k < midBlks.length =>
                midBlks[(mIdx + 1) + k]'hk2 =
                  (ps.filterMap (fun q => if q.1 = .middle then some q.2 else none))[k]'hk := by
            intro k hk
            have hk1 : k + 1 < ((p :: ps).filterMap (fun q =>
                if q.1 = .middle then some q.2 else none)).length := by
              simp [hp, hk]
            cases hM (k + 1) hk1 with | intro hk2 heq =>
            have hk2' : (mIdx + 1) + k < midBlks.length := by omega
            refine Exists.intro hk2' ?_
            simp only [List.filterMap_cons, hp, ite_true, List.getElem_cons_succ] at heq
            have hidx : (mIdx + 1) + k = mIdx + (k + 1) := by omega
            rw [<- heq]
            congr 1
          have ih := numberNonRightRun_spec (Gamma := Gamma) (D := D)
            leftBlks midBlks ps lIdx (mIdx + 1) htag_tail hL_tail hM_tail
          simp only [List.map_cons, hp, numberNonRightRun, List.flatMap_cons]
          refine And.intro (by simp [hp, ih.1]) (And.intro (by simp [hp, ih.2.1]; omega) ?_)
          have hget : midBlks.getD mIdx [] = p.2 := by
            simp only [List.getD, List.getElem?_eq_getElem hm0, Option.getD_some]
            simpa [hp] using heq0
          rw [hget, ih.2.2]
      | right =>
          exfalso
          rcases htag p (List.mem_cons_self ..) with h | h <;> rw [hp] at h <;> cases h

-- Multi-run version of `numberNonRightRun_spec`.
private theorem numberNonRightRuns_spec {Gamma D alpha : Type}
    (leftBlks midBlks : List (List alpha)) :
    forall (runs : List (List (Prod AbsOrigin (List alpha)))) (lIdx mIdx : Nat),
      (forall r p, LMem r runs -> LMem p r -> p.1 = .left \/ p.1 = .middle) ->
      let flatL := (runs.flatMap (List.filterMap (fun p => if p.1 = .left then some p.2 else none)))
      let flatM := (runs.flatMap (List.filterMap (fun p => if p.1 = .middle then some p.2 else none)))
      (forall k (hk : k < flatL.length),
        Exists fun hk2 : lIdx + k < leftBlks.length => leftBlks[lIdx + k]'hk2 = flatL[k]'hk) ->
      (forall k (hk : k < flatM.length),
        Exists fun hk2 : mIdx + k < midBlks.length => midBlks[mIdx + k]'hk2 = flatM[k]'hk) ->
      let skel := numberNonRightRuns lIdx mIdx
        (runs.map (List.map (fun p => FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1)))
      concretizeBlocks skel leftBlks midBlks = runs.map (List.flatMap Prod.snd)
  | [], _, _, _, _, _ => rfl
  | r :: rs, lIdx, mIdx, htag, hL, hM => by
      let fL : Prod AbsOrigin (List alpha) -> Option (List alpha) :=
        fun p => if p.1 = .left then some p.2 else none
      let fM : Prod AbsOrigin (List alpha) -> Option (List alpha) :=
        fun p => if p.1 = .middle then some p.2 else none
      let rL := r.filterMap fL
      let rM := r.filterMap fM
      have hLr : forall k (hk : k < rL.length),
          Exists fun hk2 : lIdx + k < leftBlks.length => leftBlks[lIdx + k]'hk2 = rL[k]'hk := by
        intro k hk
        have hk' : k < ((r :: rs).flatMap (List.filterMap fL)).length := by
          simp only [List.flatMap_cons, List.length_append]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
        cases hL k hk' with | intro hk2 heq =>
        refine Exists.intro hk2 ?_
        rw [heq]; simp only [List.flatMap_cons]; exact List.getElem_append_left hk
      have hMr : forall k (hk : k < rM.length),
          Exists fun hk2 : mIdx + k < midBlks.length => midBlks[mIdx + k]'hk2 = rM[k]'hk := by
        intro k hk
        have hk' : k < ((r :: rs).flatMap (List.filterMap fM)).length := by
          simp only [List.flatMap_cons, List.length_append]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
        cases hM k hk' with | intro hk2 heq =>
        refine Exists.intro hk2 ?_
        rw [heq]; simp only [List.flatMap_cons]; exact List.getElem_append_left hk
      have hhead := numberNonRightRun_spec (Gamma := Gamma) (D := D) leftBlks midBlks r lIdx mIdx
        (fun p hp => htag r p (List.mem_cons_self ..) hp) hLr hMr
      let nextRes := numberNonRightRun lIdx mIdx
        (r.map (fun p => FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1))
      have hhead1 : nextRes.2.1 = lIdx + rL.length := hhead.1
      have hhead21 : nextRes.2.2 = mIdx + rM.length := hhead.2.1
      have hLrs : forall k (hk : k < (rs.flatMap (List.filterMap fL)).length),
          Exists fun hk2 : nextRes.2.1 + k < leftBlks.length =>
            leftBlks[nextRes.2.1 + k]'hk2 = (rs.flatMap (List.filterMap fL))[k]'hk := by
        intro k hk
        have hk' : rL.length + k < ((r :: rs).flatMap (List.filterMap fL)).length := by
          simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hk _
        cases hL (rL.length + k) hk' with | intro hk2 heq =>
        have hk2' : nextRes.2.1 + k < leftBlks.length := by omega
        refine Exists.intro hk2' ?_
        simp only [List.flatMap_cons] at heq
        rw [List.getElem_append_right (Nat.le_add_right rL.length k)] at heq
        simp only [Nat.add_sub_cancel_left] at heq
        have hidx : nextRes.2.1 + k = lIdx + (rL.length + k) := by omega
        rw [<- heq]
        congr 1
      have hMrs : forall k (hk : k < (rs.flatMap (List.filterMap fM)).length),
          Exists fun hk2 : nextRes.2.2 + k < midBlks.length =>
            midBlks[nextRes.2.2 + k]'hk2 = (rs.flatMap (List.filterMap fM))[k]'hk := by
        intro k hk
        have hk' : rM.length + k < ((r :: rs).flatMap (List.filterMap fM)).length := by
          simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hk _
        cases hM (rM.length + k) hk' with | intro hk2 heq =>
        have hk2' : nextRes.2.2 + k < midBlks.length := by omega
        refine Exists.intro hk2' ?_
        simp only [List.flatMap_cons] at heq
        rw [List.getElem_append_right (Nat.le_add_right rM.length k)] at heq
        simp only [Nat.add_sub_cancel_left] at heq
        have hidx : nextRes.2.2 + k = mIdx + (rM.length + k) := by omega
        rw [<- heq]
        congr 1
      have ih := numberNonRightRuns_spec (Gamma := Gamma) (D := D) leftBlks midBlks rs
        nextRes.2.1 nextRes.2.2 (fun r' p hr' => htag r' p (List.mem_cons_of_mem _ hr')) hLrs hMrs
      simp only [concretizeBlocks] at ih
      simp only [List.map_cons, numberNonRightRuns, concretizeBlocks]
      exact congr (congrArg List.cons hhead.2.2) ih

-- Helper: filtering `maximalRuns p xs` with `flatMap` over non-`p`-removed runs preserves `filterMap`.
private theorem maximalRuns_filterMap_eq {alpha beta : Type} (p : alpha -> Bool)
    (g : alpha -> Option beta) (hg : forall a, (g a).isSome -> p a = true) :
    forall xs : List alpha,
      (maximalRuns p xs).flatMap (List.filterMap g) = xs.filterMap g
  | [] => rfl
  | x :: xs => by
      have ih := maximalRuns_filterMap_eq p g hg xs
      by_cases hpx : p x = true
      . cases xs with
        | nil =>
            rw [maximalRuns_cons_single p x hpx]
            simp
        | cons y ys =>
            by_cases hpy : p y = true
            . rw [maximalRuns_cons_true_true p x y ys hpx hpy]
              cases hm : maximalRuns p (y :: ys) with
              | nil => exact absurd hm (maximalRuns_ne_nil_of_head p y ys hpy)
              | cons r rs =>
                  rw [hm] at ih
                  simp only [List.flatMap_cons, List.filterMap_cons] at ih
                  simp only [List.flatMap_cons, List.filterMap_cons]
                  cases g x <;> simp [ih]
            . have hpy' : p y = false := Bool.eq_false_iff.mpr hpy
              rw [maximalRuns_cons_true_false p x y ys hpx hpy']
              simp only [List.flatMap_cons, List.filterMap_cons, ih]
              cases g x <;> simp
      . have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
        rw [maximalRuns_cons_false p x xs hpx']
        have hgx : g x = none := by
          cases h : g x with
          | none => rfl
          | some b => exact absurd (hg x (by simp [h])) (by rw [hpx']; simp)
        simp [hgx, ih]

-- Helper: `concreteOriginBlocks` of `fOutR f u w` equals `maximalRuns (t.2.2 <= u.length) (f.run (u ++ w))`.
private theorem concreteOriginBlocks_fOutR {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u w : Dataword Sigma D) :
    concreteOriginBlocks (fOutR f u w) =
      maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w)) := by
  unfold concreteOriginBlocks fOutR factorOut2 factorOut3
  rw [concreteFactoredBlocks_collapseAbstract]
  unfold concreteFactoredBlocks
  rw [maximalRuns_map (fun t => decide (t.2.2 <= u.length)) isConcreteAtom
    (maskAtom3 false false true u.length 0) (fun t => by
      unfold maskAtom3 isConcreteAtom
      by_cases h1 : t.2.2 <= u.length
      . simp [h1]
      . by_cases h2 : t.2.2 <= u.length + 0
        . omega
        . simp [h1])]
  rw [List.map_map]
  have hcongr : List.map (Function.comp factoredToOriginWord (List.map (maskAtom3 false false true u.length 0)))
      (maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w))) =
      List.map id (maximalRuns (fun t => decide (t.2.2 <= u.length)) (f.run (u ++ w))) := by
    refine List.map_congr_left (fun blk hblk => ?_)
    have hmem_p : forall t, LMem t blk -> t.2.2 <= u.length := by
      have aux : forall xs : List (OriginTriple Gamma D), forall b,
          LMem b (maximalRuns (fun t => decide (t.2.2 <= u.length)) xs) ->
          forall t, LMem t b -> t.2.2 <= u.length := by
        intro xs
        induction xs with
        | nil => intro b hb; cases hb
        | cons x xs ihx =>
            intro b hb t ht
            simp only [maximalRuns] at hb
            by_cases hx : decide (x.2.2 <= u.length) = true
            . simp only [hx, ite_true] at hb
              cases xs with
              | nil =>
                  simp only [List.mem_singleton] at hb; rw [hb] at ht
                  simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
              | cons y ys =>
                  by_cases hy : decide (y.2.2 <= u.length) = true
                  . simp only [hy, ite_true] at hb
                    cases hmr : maximalRuns (fun t => decide (t.2.2 <= u.length)) (y :: ys) with
                    | nil =>
                        rw [hmr] at hb; simp only [List.mem_singleton] at hb; rw [hb] at ht
                        simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
                    | cons r rs =>
                        rw [hmr] at hb
                        rcases List.mem_cons.mp hb with rfl | hb'
                        . rcases List.mem_cons.mp ht with rfl | ht'
                          . exact decide_eq_true_eq.mp hx
                          . exact ihx r (by rw [hmr]; exact List.mem_cons_self ..) t ht'
                        . exact ihx b (by rw [hmr]; exact List.mem_cons_of_mem _ hb') t ht
                  . have hy' : decide (y.2.2 <= u.length) = false := Bool.eq_false_iff.mpr hy
                    simp only [hy', Bool.false_eq_true, ite_false, List.mem_cons] at hb
                    rcases hb with rfl | hb'
                    . simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
                    . exact ihx b hb' t ht
            . have hx' : decide (x.2.2 <= u.length) = false := Bool.eq_false_iff.mpr hx
              simp only [hx', Bool.false_eq_true, ite_false] at hb
              exact ihx b hb t ht
      exact aux (f.run (u ++ w)) blk hblk
    clear hblk
    induction blk with
    | nil => rfl
    | cons t ts ih =>
        have ht := hmem_p t (List.mem_cons_self ..)
        have ih' := ih (fun t' ht' => hmem_p t' (List.mem_cons_of_mem _ ht'))
        dsimp only [Function.comp_def, factoredToOriginWord] at ih'
        dsimp only [Function.comp_def, factoredToOriginWord]
        simp only [List.map_cons, List.filterMap_cons, maskAtom3, ht, ite_true,
          Bool.false_eq_true, ite_false]
        change (t.1, t.2.1, t.2.2) :: _ = t :: id ts
        rw [ih']
  simpa using hcongr

-- Helper: `concreteOriginBlocks` of `fOutMid f u v w` equals
-- `maximalRuns (u.length < t.2.2 /\ t.2.2 <= u.length + v.length) (f.run (u ++ v ++ w))`.
private theorem concreteOriginBlocks_fOutMid {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    concreteOriginBlocks (fOutMid f u v w) =
      maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
        (f.run (u ++ v ++ w)) := by
  unfold concreteOriginBlocks fOutMid factorOut3
  rw [concreteFactoredBlocks_collapseAbstract]
  unfold concreteFactoredBlocks
  rw [maximalRuns_map (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length)) isConcreteAtom
    (maskAtom3 true false true u.length v.length) (fun t => by
      unfold maskAtom3 isConcreteAtom
      by_cases h1 : t.2.2 <= u.length
      . simp [h1, show Not (u.length < t.2.2) by omega]
      . by_cases h2 : t.2.2 <= u.length + v.length
        . simp [h1, h2, show u.length < t.2.2 by omega]
        . simp [h1, h2])]
  rw [List.map_map]
  have hcongr : List.map (Function.comp factoredToOriginWord
        (List.map (maskAtom3 true false true u.length v.length)))
      (maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
        (f.run (u ++ v ++ w))) =
      List.map id (maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length))
        (f.run (u ++ v ++ w))) := by
    refine List.map_congr_left (fun blk hblk => ?_)
    have hmem_p : forall t, LMem t blk -> u.length < t.2.2 /\ t.2.2 <= u.length + v.length := by
      have aux : forall xs : List (OriginTriple Gamma D), forall b,
          LMem b (maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length)) xs) ->
          forall t, LMem t b -> u.length < t.2.2 /\ t.2.2 <= u.length + v.length := by
        intro xs
        induction xs with
        | nil => intro b hb; cases hb
        | cons x xs ihx =>
            intro b hb t ht
            simp only [maximalRuns] at hb
            by_cases hx : decide (u.length < x.2.2 /\ x.2.2 <= u.length + v.length) = true
            . simp only [hx, ite_true] at hb
              cases xs with
              | nil =>
                  simp only [List.mem_singleton] at hb; rw [hb] at ht
                  simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
              | cons y ys =>
                  by_cases hy : decide (u.length < y.2.2 /\ y.2.2 <= u.length + v.length) = true
                  . simp only [hy, ite_true] at hb
                    cases hmr : maximalRuns
                      (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length)) (y :: ys) with
                    | nil =>
                        rw [hmr] at hb; simp only [List.mem_singleton] at hb; rw [hb] at ht
                        simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
                    | cons r rs =>
                        rw [hmr] at hb
                        rcases List.mem_cons.mp hb with rfl | hb'
                        . rcases List.mem_cons.mp ht with rfl | ht'
                          . exact decide_eq_true_eq.mp hx
                          . exact ihx r (by rw [hmr]; exact List.mem_cons_self ..) t ht'
                        . exact ihx b (by rw [hmr]; exact List.mem_cons_of_mem _ hb') t ht
                  . have hy' : decide (u.length < y.2.2 /\ y.2.2 <= u.length + v.length) = false :=
                      Bool.eq_false_iff.mpr hy
                    simp only [hy', Bool.false_eq_true, ite_false, List.mem_cons] at hb
                    rcases hb with rfl | hb'
                    . simp only [List.mem_singleton] at ht; rw [ht]; exact decide_eq_true_eq.mp hx
                    . exact ihx b hb' t ht
            . have hx' : decide (u.length < x.2.2 /\ x.2.2 <= u.length + v.length) = false :=
                Bool.eq_false_iff.mpr hx
              simp only [hx', Bool.false_eq_true, ite_false] at hb
              exact ihx b hb t ht
      exact aux (f.run (u ++ v ++ w)) blk hblk
    clear hblk
    induction blk with
    | nil => rfl
    | cons t ts ih =>
        have ht := hmem_p t (List.mem_cons_self ..)
        have ih' := ih (fun t' ht' => hmem_p t' (List.mem_cons_of_mem _ ht'))
        have hn1 : Not (t.2.2 <= u.length) := by omega
        dsimp only [Function.comp_def, factoredToOriginWord] at ih'
        dsimp only [Function.comp_def, factoredToOriginWord]
        simp only [List.map_cons, List.filterMap_cons, maskAtom3, hn1, ite_false,
          ht.2, ite_true, Bool.false_eq_true]
        change (t.1, t.2.1, t.2.2) :: _ = t :: id ts
        rw [ih']
  simpa using hcongr

/-- `Proposition 17`: concretizing the non-right blocks of `f(u_bar | v_bar | w_bar)` using the
    left blocks of `f(u | (v w)_bar)` and the middle blocks of `f(u_bar | v | w_bar)` recovers
    the exact left blocks of `f(u v | w_bar)`. -/
theorem prop17_concretize_nonRight {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    concretizeBlocks (nonRightSkeleton (fOutAll f u v w))
      (concreteOriginBlocks (fOutR f u (v ++ w)))
      (concreteOriginBlocks (fOutMid f u v w)) =
    concreteOriginBlocks (fOutR f (u ++ v) w) := by
  let out := f.run (u ++ v ++ w)
  have hL : concreteOriginBlocks (fOutR f u (v ++ w)) =
      (collapseOrigRuns u.length v.length out).filterMap (fun p => if p.1 = .left then some p.2 else none) := by
    rw [concreteOriginBlocks_fOutR, <- List.append_assoc]
    change maximalRuns (fun t => decide (t.2.2 <= u.length)) out = _
    rw [<- maximalRuns_origRegion_eq u.length v.length .left out]
    congr 1; funext t
    unfold origRegion
    by_cases h1 : t.2.2 <= u.length
    . simp [h1]
    . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2]
  have hM : concreteOriginBlocks (fOutMid f u v w) =
      (collapseOrigRuns u.length v.length out).filterMap (fun p => if p.1 = .middle then some p.2 else none) := by
    rw [concreteOriginBlocks_fOutMid]
    change maximalRuns (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + v.length)) out = _
    rw [<- maximalRuns_origRegion_eq u.length v.length .middle out]
    congr 1; funext t
    unfold origRegion
    by_cases h1 : t.2.2 <= u.length
    . simp [h1, show Not (u.length < t.2.2) by omega]
    . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2, show u.length < t.2.2 by omega]
  have hR : concreteOriginBlocks (fOutR f (u ++ v) w) =
      (maximalRuns (fun p => decide (Not (p.1 = .right))) (collapseOrigRuns u.length v.length out)).map
        (List.flatMap Prod.snd) := by
    rw [concreteOriginBlocks_fOutR]
    change maximalRuns (fun t => decide (t.2.2 <= (u ++ v).length)) out = _
    rw [<- maximalRuns_nonRight_orig u.length v.length out]
    congr 1; funext t
    unfold origRegion
    simp only [List.length_append]
    by_cases h1 : t.2.2 <= u.length
    . have h1' : t.2.2 <= u.length + v.length := by omega
      simp [h1, h1']
    . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2]
  rw [hL, hM, hR]
  unfold nonRightSkeleton fOutAll factorOut3
  change numberNonRightRuns 0 0 (maximalRuns isNonRightAtom
    (collapseAbstract (out.map (maskAtom3 true true true u.length v.length)))) |>
      fun skel => concretizeBlocks skel _ _ = _
  rw [fOutAll_eq_map_collapseOrigRuns]
  let grps := collapseOrigRuns u.length v.length out
  have hp : forall p : Prod AbsOrigin (OriginWord Gamma D),
      isNonRightAtom (FactoredAtom.abstract (Gamma := Gamma) (D := D) p.1) =
        decide (Not (p.1 = .right)) := by
    intro p; cases p.1 <;> simp [isNonRightAtom]
  rw [maximalRuns_map (fun p => decide (Not (p.1 = .right))) isNonRightAtom
    (fun p => FactoredAtom.abstract p.1) hp grps]
  let runs := maximalRuns (fun p => decide (Not (p.1 = .right))) grps
  have htag : forall r p, LMem r runs -> LMem p r -> p.1 = .left \/ p.1 = .middle := by
    have aux : forall xs : List (Prod AbsOrigin (OriginWord Gamma D)), forall r,
        LMem r (maximalRuns (fun p => decide (Not (p.1 = .right))) xs) ->
        forall p, LMem p r -> p.1 = .left \/ p.1 = .middle := by
      intro xs
      induction xs with
      | nil => intro r hr; cases hr
      | cons x xs ihx =>
          intro r hr p hp'
          simp only [maximalRuns] at hr
          by_cases hnx : decide (Not (x.1 = .right)) = true
          . simp only [hnx, ite_true] at hr
            have hx_lm : x.1 = .left \/ x.1 = .middle := by
              cases hx1 : x.1 with
              | left => exact Or.inl rfl
              | middle => exact Or.inr rfl
              | right => simp [hx1] at hnx
            cases xs with
            | nil =>
                simp only [List.mem_singleton] at hr; rw [hr] at hp'
                simp only [List.mem_singleton] at hp'; rw [hp']; exact hx_lm
            | cons y ys =>
                by_cases hny : decide (Not (y.1 = .right)) = true
                . simp only [hny, ite_true] at hr
                  cases hmr : maximalRuns (fun p => decide (Not (p.1 = .right))) (y :: ys) with
                  | nil =>
                      rw [hmr] at hr; simp only [List.mem_singleton] at hr; rw [hr] at hp'
                      simp only [List.mem_singleton] at hp'; rw [hp']; exact hx_lm
                  | cons r0 rs0 =>
                      rw [hmr] at hr
                      rcases List.mem_cons.mp hr with rfl | hr'
                      . rcases List.mem_cons.mp hp' with rfl | hpt
                        . exact hx_lm
                        . exact ihx r0 (by rw [hmr]; exact List.mem_cons_self ..) p hpt
                      . exact ihx r (by rw [hmr]; exact List.mem_cons_of_mem _ hr') p hp'
                . have hny' : decide (Not (y.1 = .right)) = false := Bool.eq_false_iff.mpr hny
                  simp only [hny', Bool.false_eq_true, ite_false, List.mem_cons] at hr
                  rcases hr with rfl | hr'
                  . simp only [List.mem_singleton] at hp'; rw [hp']; exact hx_lm
                  . exact ihx r hr' p hp'
          . have hnx' : decide (Not (x.1 = .right)) = false := Bool.eq_false_iff.mpr hnx
            simp only [hnx', Bool.false_eq_true, ite_false] at hr
            exact ihx r hr p hp'
    exact fun r p hr hp => aux grps r hr p hp
  have hflatL : runs.flatMap (List.filterMap (fun p => if p.1 = .left then some p.2 else none)) =
      grps.filterMap (fun p => if p.1 = .left then some p.2 else none) :=
    maximalRuns_filterMap_eq (fun p => decide (Not (p.1 = .right)))
      (fun p => if p.1 = .left then some p.2 else none)
      (fun p hs => by
        by_cases h1 : p.1 = .left
        . simp [h1]
        . simp [h1] at hs) grps
  have hflatM : runs.flatMap (List.filterMap (fun p => if p.1 = .middle then some p.2 else none)) =
      grps.filterMap (fun p => if p.1 = .middle then some p.2 else none) :=
    maximalRuns_filterMap_eq (fun p => decide (Not (p.1 = .right)))
      (fun p => if p.1 = .middle then some p.2 else none)
      (fun p hs => by
        by_cases h1 : p.1 = .middle
        . simp [h1]
        . simp [h1] at hs) grps
  refine numberNonRightRuns_spec (Gamma := Gamma) (D := D) _ _ runs 0 0 htag ?_ ?_
  . intro k hk
    have hk' : k < (grps.filterMap (fun p => if p.1 = .left then some p.2 else none)).length := by
      rw [<- hflatL]; exact hk
    refine Exists.intro (by simpa using hk') ?_
    simp only [Nat.zero_add]
    congr 1; exact hflatL.symm
  . intro k hk
    have hk' : k < (grps.filterMap (fun p => if p.1 = .middle then some p.2 else none)).length := by
      rw [<- hflatM]; exact hk
    refine Exists.intro (by simpa using hk') ?_
    simp only [Nat.zero_add]
    congr 1; exact hflatM.symm

-- Helper: count of `.abstract .right` in an `onlyRightAbsLocal` list with `m` concrete blocks is at least `m - 1`.
private theorem rightAbs_ge_concreteBlocks_sub_one {Gamma D : Type} :
    forall xs : List (FactoredAtom Gamma D),
      onlyRightAbsLocal xs ->
      (concreteFactoredBlocks xs).length <=
        xs.countP (fun a => match a with | .abstract .right => true | _ => false) + 1
  | [] => fun _ => by simp [concreteFactoredBlocks, maximalRuns]
  | .abstract .left :: _ => fun h => False.elim h
  | .abstract .middle :: _ => fun h => False.elim h
  | .abstract .right :: xs => fun h => by
      have htail : onlyRightAbsLocal xs := by
        cases xs with
        | nil => exact trivial
        | cons y ys =>
            cases y with
            | concrete _ _ _ => exact h
            | abstract b =>
                cases b with
                | left => exact h
                | middle => exact h
                | right => exact False.elim h
      have ih := rightAbs_ge_concreteBlocks_sub_one xs htail
      have hcb : concreteFactoredBlocks (.abstract .right :: xs) = concreteFactoredBlocks xs :=
        maximalRuns_cons_false isConcreteAtom (.abstract .right) xs rfl
      rw [hcb, List.countP_cons]
      simp only [ite_true]
      omega
  | .concrete g d o :: xs => fun h => by
      have ih := rightAbs_ge_concreteBlocks_sub_one xs h
      cases xs with
      | nil =>
          simp only [concreteFactoredBlocks]
          rw [maximalRuns_cons_single isConcreteAtom _ rfl]
          simp
      | cons y ys =>
          cases y with
          | concrete gy dy oy =>
              simp only [concreteFactoredBlocks] at ih
              simp only [concreteFactoredBlocks]
              rw [maximalRuns_cons_true_true isConcreteAtom (.concrete g d o) (.concrete gy dy oy) ys rfl rfl]
              cases hrec : maximalRuns isConcreteAtom (.concrete gy dy oy :: ys) with
              | nil => exact absurd hrec (maximalRuns_ne_nil_of_head isConcreteAtom _ _ rfl)
              | cons r rs =>
                  rw [hrec] at ih
                  simp only [List.length_cons, List.countP_cons, Bool.false_eq_true, ite_false] at ih
                  simp only [List.length_cons, List.countP_cons, Bool.false_eq_true, ite_false]
                  exact ih
          | abstract b =>
              cases b with
              | left => exact False.elim h
              | middle => exact False.elim h
              | right =>
                  have htail_ys : onlyRightAbsLocal ys := by
                    cases ys with
                    | nil => exact trivial
                    | cons z zs =>
                        cases z with
                        | concrete _ _ _ => exact h
                        | abstract c =>
                            cases c with
                            | left => exact h
                            | middle => exact h
                            | right => exact False.elim h
                  have ih_ys := rightAbs_ge_concreteBlocks_sub_one ys htail_ys
                  simp only [concreteFactoredBlocks] at ih_ys
                  simp only [concreteFactoredBlocks]
                  rw [maximalRuns_cons_true_false isConcreteAtom (.concrete g d o) (.abstract .right) ys rfl rfl]
                  have hcb_tail : maximalRuns isConcreteAtom
                      (FactoredAtom.abstract (Gamma := Gamma) (D := D) .right :: ys) =
                      maximalRuns isConcreteAtom ys :=
                    maximalRuns_cons_false isConcreteAtom (.abstract .right) ys rfl
                  rw [hcb_tail]
                  have hcnt_right : (FactoredAtom.concrete g d o :: FactoredAtom.abstract .right :: ys).countP
                      (fun a => match a with | .abstract .right => true | _ => false) =
                      1 + ys.countP (fun a => match a with | .abstract .right => true | _ => false) := by
                    simp; omega
                  simp only [List.length_cons]
                  rw [hcnt_right]
                  omega

-- Helper: count of `.abstract .right` in `collapseAbstract xs` is at most count in `xs`.
private theorem rightAbs_collapseAbstract_le {Gamma D : Type}
    (xs : List (FactoredAtom Gamma D)) :
    (collapseAbstract xs).countP (fun a => match a with | .abstract .right => true | _ => false) <=
      xs.countP (fun a => match a with | .abstract .right => true | _ => false) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [collapseAbstract, List.countP_cons]
      cases x with
      | concrete g d o =>
          simp only [consCollapse, List.countP_cons, Bool.false_eq_true, ite_false]
          omega
      | abstract a =>
          cases hc : collapseAbstract xs with
          | nil =>
              simp only [consCollapse, List.countP_cons]
              cases a <;> simp
          | cons y ys =>
              cases y with
              | concrete _ _ _ =>
                  simp only [consCollapse, List.countP_cons]
                  rw [hc, List.countP_cons] at ih
                  cases a <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
              | abstract b =>
                  by_cases hab : a = b
                  . subst hab; simp only [consCollapse, ite_true]
                    rw [hc] at ih
                    cases a <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
                  . simp only [consCollapse, hab, ite_false, List.countP_cons]
                    rw [hc, List.countP_cons] at ih
                    cases a <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

-- Helper: length of `maximalRuns p xs` is at most `xs.countP p`.
private theorem length_maximalRuns_le_countP {alpha : Type} (p : alpha -> Bool) :
    forall xs : List alpha, (maximalRuns p xs).length <= xs.countP p
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := length_maximalRuns_le_countP p xs
      by_cases hpx : p x = true
      . cases xs with
        | nil =>
            rw [maximalRuns_cons_single p x hpx]
            simp [hpx]
        | cons y ys =>
            by_cases hpy : p y = true
            . rw [maximalRuns_cons_true_true p x y ys hpx hpy]
              cases hmr : maximalRuns p (y :: ys) with
              | nil => exact absurd hmr (maximalRuns_ne_nil_of_head p y ys hpy)
              | cons r rs =>
                  rw [hmr] at ih
                  simp only [List.length_cons, List.countP_cons] at ih
                  simp only [List.length_cons, List.countP_cons, hpx, ite_true]
                  omega
            . have hpy' : p y = false := Bool.eq_false_iff.mpr hpy
              rw [maximalRuns_cons_true_false p x y ys hpx hpy']
              simp only [List.length_cons]
              rw [List.countP_cons]
              simp only [hpx, ite_true]
              omega
      . have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
        rw [maximalRuns_cons_false p x xs hpx']
        simp only [List.countP_cons, hpx', Bool.false_eq_true, ite_false]
        omega

/-- `Lemma 18` (Uniform block bound): under `PermInvariant`, `WithoutDataPeeking`,
    `LinearBlowup`, finite `EquivF`, finite `Gamma`, and infinite `D`, there exists a uniform
    constant `B >= 1` bounding the number of left blocks in `f(u | v_bar)`, the number of
    middle blocks in `f(u_bar | (sigma, d) | v_bar)`, and the number of non-right blocks in
    `f(u_bar | (sigma, d)_bar | v_bar)`. -/
theorem lemma18_block_bounds {Sigma Gamma D : Type} [DecidableEq Gamma] [DecidableEq D]
    [Infinite D] [FiniteAlpha Gamma]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (hlb : LinearBlowup f) (hfinF : FiniteIndex (EquivF f)) (E : EqualizingScheme f) :
    Exists fun B : Nat => 0 < B /\
      (forall u v : Dataword Sigma D, (concreteFactoredBlocks (fOutR f u v)).length <= B) /\
      (forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
        (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length <= B) /\
      (forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
        (nonRightSkeleton (fOutAll f u [(sigma, d)] v)).length <= B) := by
  have hfinS := lemma16_equivSuffix_finiteIndex hinv hn hlb hfinF E
  let CS := classSystemOfFiniteIndex (lemma16_equivSuffix_equivalence f E) hfinS
  let MSuf := listMaxNat (CS.reps.map List.length)
  cases hlb with | intro K hK =>
  have hL_bound : forall u v : Dataword Sigma D,
      (concreteFactoredBlocks (fOutR f u v)).length <= MSuf * K + 1 := by
    intro u v
    let u_eq := E.eqWord u
    let v_eq := permWord (E.perm u) v
    let v_rep := CS.reps[CS.repOf v_eq]
    have hlen_perm : (concreteFactoredBlocks (fOutR f u v)).length =
        (concreteFactoredBlocks (fOutR f u_eq v_eq)).length := by
      have h38 : permFactored (E.perm u) (fOutR f u v) = fOutR f u_eq v_eq :=
        lemma38_fOutR_perm hinv (E.perm u) u v
      rw [<- h38, concreteFactoredBlocks_permFactored, List.length_map]
    have heq_rep : fOutR f u_eq v_eq = fOutR f u_eq v_rep := CS.repOf_spec v_eq u
    have hrb := rightAbs_ge_concreteBlocks_sub_one (fOutR f u_eq v_rep)
      (onlyRightAbsLocal_fOutR f u_eq v_rep)
    have hcol := rightAbs_collapseAbstract_le
      ((f.run (u_eq ++ v_rep)).map (maskAtom3 false false true u_eq.length 0))
    change (fOutR f u_eq v_rep).countP _ <= _ at hcol
    have hfiltered_le :
        ((f.run (u_eq ++ v_rep)).map (maskAtom3 false false true u_eq.length 0)).countP
            (fun a => match a with | .abstract .right => true | _ => false) <=
          v_rep.length * K := by
      have hcnt_eq :
          ((f.run (u_eq ++ v_rep)).map (maskAtom3 false false true u_eq.length 0)).countP
              (fun a => match a with | .abstract .right => true | _ => false) =
            ((f.run (u_eq ++ v_rep)).filter (fun t => decide (Not (t.2.2 <= u_eq.length)))).length := by
        clear hlen_perm heq_rep hrb hcol
        induction (f.run (u_eq ++ v_rep)) with
        | nil => rfl
        | cons t ts ih =>
            simp only [List.map_cons, List.countP_cons, List.filter_cons, maskAtom3]
            by_cases h1 : t.2.2 <= u_eq.length
            . simp [h1, ih]
            . simp [h1, ih]
      rw [hcnt_eq]
      let shifted := ((f.run (u_eq ++ v_rep)).filter
        (fun t => decide (Not (t.2.2 <= u_eq.length)))).map (fun t => (t.1, t.2.1, t.2.2 - u_eq.length))
      have hlen_sh : ((f.run (u_eq ++ v_rep)).filter
          (fun t => decide (Not (t.2.2 <= u_eq.length)))).length = shifted.length := (List.length_map ..).symm
      rw [hlen_sh]
      refine length_le_mul_of_originCount (K := K) (fun g d o hm => ?_) (fun o => ?_)
      . simp only [shifted, LMem, List.mem_map] at hm
        cases hm with | intro t ht =>
        have ht_filt := List.mem_filter.mp ht.1
        have hnot : Not (t.2.2 <= u_eq.length) := decide_eq_true_eq.mp ht_filt.2
        have hv := f.origins_valid (u_eq ++ v_rep) t.1 t.2.1 t.2.2 ht_filt.1
        simp only [List.length_append] at hv
        have heq_o : o = t.2.2 - u_eq.length := congrArg (fun p => p.2.2) ht.2.symm
        omega
      . unfold originCount
        have hle_cnt : (shifted.filter (fun t => t.2.2 == o)).length <=
            ((f.run (u_eq ++ v_rep)).filter (fun t => t.2.2 == o + u_eq.length)).length := by
          dsimp only [shifted]
          clear hlen_perm heq_rep hrb hcol hcnt_eq hlen_sh
          induction (f.run (u_eq ++ v_rep)) with
          | nil => exact Nat.le_refl 0
          | cons t ts ih =>
              simp only [List.filter_cons]
              by_cases h1 : Not (t.2.2 <= u_eq.length) <;>
                by_cases h2 : t.2.2 = o + u_eq.length
              . have hb2 : (t.2.2 == o + u_eq.length) = true := beq_iff_eq.mpr h2
                have hb2' : ((t.2.2 - u_eq.length) == o) = true := beq_iff_eq.mpr (by omega)
                simp only [decide_eq_true h1, ite_true, List.map_cons, List.filter_cons,
                  hb2, hb2', List.length_cons]
                exact Nat.add_le_add_right ih 1
              . have hb2 : (t.2.2 == o + u_eq.length) = false := beq_eq_false_iff_ne.mpr h2
                have hb2' : ((t.2.2 - u_eq.length) == o) = false :=
                  beq_eq_false_iff_ne.mpr (by omega)
                simp only [decide_eq_true h1, ite_true, List.map_cons, List.filter_cons,
                  hb2, hb2', Bool.false_eq_true, ite_false]
                exact ih
              . have hb2 : (t.2.2 == o + u_eq.length) = true := beq_iff_eq.mpr h2
                simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, hb2, ite_true, List.length_cons]
                exact Nat.le_trans ih (Nat.le_succ _)
              . have hb2 : (t.2.2 == o + u_eq.length) = false := beq_eq_false_iff_ne.mpr h2
                simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, hb2]
                exact ih
        exact Nat.le_trans hle_cnt (hK (u_eq ++ v_rep) (o + u_eq.length))
    have hv_le : v_rep.length <= MSuf :=
      le_foldl_max _ 0 _ (List.mem_map.mpr (Exists.intro v_rep (And.intro (List.getElem_mem _) rfl)))
    have hmul : v_rep.length * K <= MSuf * K := Nat.mul_le_mul_right K hv_le
    rw [hlen_perm, heq_rep]
    omega
  let B := Nat.max 1 (Nat.max (MSuf * K + 1) K)
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_max_left _ _)
  have hB_L : MSuf * K + 1 <= B :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 1 _)
  have hB_K : K <= B :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)
  refine Exists.intro B (And.intro hB_pos (And.intro ?_ (And.intro ?_ ?_)))
  . intro u v; exact Nat.le_trans (hL_bound u v) hB_L
  . intro u sigma d v
    have hlen_o : (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length =
        (concreteOriginBlocks (fOutMid f u [(sigma, d)] v)).length := by
      simp [concreteOriginBlocks]
    rw [hlen_o, concreteOriginBlocks_fOutMid]
    have hmr := length_maximalRuns_le_countP
      (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + [(sigma, d)].length))
      (f.run (u ++ [(sigma, d)] ++ v))
    have hcnt_le : (f.run (u ++ [(sigma, d)] ++ v)).countP
        (fun t => decide (u.length < t.2.2 /\ t.2.2 <= u.length + [(sigma, d)].length)) <=
        originCount (u.length + 1) (f.run (u ++ [(sigma, d)] ++ v)) := by
      unfold originCount
      clear hmr
      induction (f.run (u ++ [(sigma, d)] ++ v)) with
      | nil => exact Nat.le_refl 0
      | cons t ts ih =>
          simp only [List.countP_cons, List.filter_cons, List.length_singleton]
          by_cases h1 : u.length < t.2.2 /\ t.2.2 <= u.length + 1
          . have h2 : (t.2.2 == u.length + 1) = true := beq_iff_eq.mpr (by omega)
            simp only [decide_eq_true h1, ite_true, h2, List.length_cons]
            exact Nat.add_le_add_right ih 1
          . simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
            by_cases h2 : (t.2.2 == u.length + 1) = true
            . simp only [h2, ite_true, List.length_cons]
              exact Nat.le_trans ih (Nat.le_succ _)
            . simp only [h2, Bool.false_eq_true, ite_false]
              exact ih
    exact Nat.le_trans (Nat.le_trans hmr hcnt_le) (Nat.le_trans (hK _ _) hB_K)
  . intro u sigma d v
    have hprop := prop17_concretize_nonRight f u [(sigma, d)] v
    have hlen_skel : (nonRightSkeleton (fOutAll f u [(sigma, d)] v)).length =
        (concreteOriginBlocks (fOutR f (u ++ [(sigma, d)]) v)).length := by
      have hl := congrArg List.length hprop
      simp only [concretizeBlocks, List.length_map] at hl
      exact hl
    have hlen_cf : (concreteOriginBlocks (fOutR f (u ++ [(sigma, d)]) v)).length =
        (concreteFactoredBlocks (fOutR f (u ++ [(sigma, d)]) v)).length := by
      simp [concreteOriginBlocks]
    rw [hlen_skel, hlen_cf]
    exact Nat.le_trans (hL_bound (u ++ [(sigma, d)]) v) hB_L

end BlockDecomposition


end PNP.Praveen20
