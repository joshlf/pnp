/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore

/-!
# Logic to Nested-Pebble Automata (Engelfriet-Hoogeboom 2007, Section 4)

This module formalizes the logic-to-automata translations of Section 4 of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Lemma 4.1 (`FO+DTC^k <= DPW_k A` with Always-Halting Guarantee):**
   - Inductive compilation `compileDTC` of all `IsDTC` formulas (atoms, Booleans, quantifiers, and
     repaired `3k`-pebble Sipser `tc` handling arbitrary variable aliasing and `maxRank = 0`
     single-node trees), yielding `lemma4_1_foDTC_alwaysHalts` and `lemma4_1_foDTC_subseteq_dpwkA`,
     plus concrete witnesses on `1`-node (`maxRank = 0`) trees and aliased `tc` arguments.
2. **Positive Nondeterministic Translation (`FO+posTC^k <= NPW_k A`):**
   - Nondeterministic block combinators (`blockSeqTOnly`, `blockNDetOr`, `blockNDetLoop`,
     `blockAllScan`) built over `wireBlocks`, inductive compilation `compileNNFPosTC` of
     `IsNNFPosTC` formulas via `2k`-pebble forward path guessing, and composition with `toNNFPosTC`
     to prove `foPosTC_subseteq_npwkA`.
-/

set_option autoImplicit false

namespace PNP.EngelfrietH07LogicToPebbleCore

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore

/-! ## Section 1: Lemma 4.1 (`FO+DTC^k <= DPW_k A` with Always-Halting Guarantee) -/

/-- Stack `alpha` represents `env : Fin n -> Node t` above frozen base `n`. -/
def StackEnv {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) (alpha : PebStack t P) : Prop :=
  StackNodup alpha /\ StackBounded n alpha /\
  forall i : Fin n,
    Membership.mem alpha (Prod.mk (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle)) (env i))

/-- Value-preserving embedding `Fin P1 -> Fin P2` when `P1 <= P2`. -/
def finLift {P1 P2 : Nat} (h : P1 <= P2) (x : Fin P1) : Fin P2 :=
  Fin.mk x.val (Nat.lt_of_lt_of_le x.isLt h)

/-- Canonical stack prefix storing `env 0, ..., env (r - 1)` on pebbles `0..r-1`. -/
def envStackAux {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) : (r : Nat) -> r <= n -> PebStack t P
  | 0, _ => []
  | r + 1, hr =>
    Prod.mk (Fin.mk r (Nat.lt_of_lt_of_le hr hle)) (env (Fin.mk r hr)) ::
      envStackAux hle env r (Nat.le_of_succ_le hr)

/-- Canonical duplicate-free pebble stack representing `env : Fin n -> Node t`. -/
def envStack {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) : PebStack t P :=
  envStackAux hle env n (Nat.le_refl n)

/-- Membership characterization of `envStackAux`. -/
theorem mem_envStackAux_iff {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) :
    forall (r : Nat) (hr : r <= n) (x : Fin P) (w : Node t),
      Membership.mem (envStackAux hle env r hr) (Prod.mk x w) <->
        Exists fun h : x.val < r => w = env (Fin.mk x.val (Nat.lt_of_lt_of_le h hr))
  | 0, _, _, _ =>
    Iff.intro (fun h => by cases h) (fun h => by cases h with | intro hx _ => exact absurd hx (Nat.not_lt_zero _))
  | r + 1, hr, x, w => by
    unfold envStackAux; rw [List.mem_cons, Prod.mk.injEq, mem_envStackAux_iff hle env r (Nat.le_of_succ_le hr)]
    constructor
    . intro h; cases h with
      | inl hh =>
        have hxv : x.val = r := congrArg Fin.val hh.1
        refine Exists.intro (by omega) ?_
        have hfe : Fin.mk x.val (Nat.lt_of_lt_of_le (by omega) hr) = Fin.mk r hr := Fin.ext hxv
        rw [hfe]; exact hh.2
      | inr ht =>
        cases ht with | intro hx hw => exact Exists.intro (Nat.lt_succ_of_lt hx) hw
    . intro h; cases h with | intro hx hw =>
        by_cases hxr : x.val = r
        . refine Or.inl (And.intro (Fin.ext hxr) ?_)
          have hfe : Fin.mk x.val (Nat.lt_of_lt_of_le hx hr) = Fin.mk r hr := Fin.ext hxr
          rw [<- hfe]; exact hw
        . exact Or.inr (Exists.intro (by omega) hw)

/-- `envStackAux` satisfies `StackNodup`. -/
theorem stackNodup_envStackAux {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) :
    forall (r : Nat) (hr : r <= n), StackNodup (envStackAux hle env r hr)
  | 0, _ => List.nodup_nil
  | r + 1, hr => by
    unfold envStackAux StackNodup; simp only [List.map_cons, List.nodup_cons]
    refine And.intro (fun hm => ?_) (stackNodup_envStackAux hle env r (Nat.le_of_succ_le hr))
    cases List.mem_map.mp hm with | intro pair hp =>
      cases (mem_envStackAux_iff hle env r (Nat.le_of_succ_le hr) pair.1 pair.2).mp hp.1 with
      | intro hlt _ => have := congrArg Fin.val hp.2; dsimp only at this; omega

/-- `envStack hle env` satisfies `StackEnv hle env`. -/
theorem stackEnv_envStack {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    (hle : n <= P) (env : Fin n -> Node t) : StackEnv hle env (envStack hle env) := by
  refine And.intro (stackNodup_envStackAux hle env n (Nat.le_refl n)) (And.intro ?_ ?_)
  . intro p w hm
    cases (mem_envStackAux_iff hle env n (Nat.le_refl n) p w).mp hm with | intro hlt _ => exact hlt
  . intro i
    exact (mem_envStackAux_iff hle env n (Nat.le_refl n) _ _).mpr (Exists.intro i.isLt rfl)

/-- Build `StackCompat` from `envStack` into any duplicate-free ambient stack `beta`. -/
theorem stackCompat_of_envStack {A : RankedAlphabet} {t : RankedTree A} {n1 P1 P2 : Nat}
    (hle1 : n1 <= P1) (f : Fin P1 -> Fin P2) (hinj : forall x y, f x = f y -> x = y)
    (env1 : Fin n1 -> Node t) {beta : PebStack t P2} (hnd : StackNodup beta)
    (hmem : forall i : Fin n1,
      Membership.mem beta (Prod.mk (f (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle1))) (env1 i)))
    (hfree : forall x : Fin P1, n1 <= x.val -> Not (Membership.mem (beta.map Prod.fst) (f x))) :
    StackCompat n1 f (envStack hle1 env1) beta := by
  refine And.intro hinj (And.intro (stackEnv_envStack hle1 env1).2.1 (And.intro ?_ hfree))
  intro x hx w
  have hfx : f (Fin.mk x.val (Nat.lt_of_lt_of_le hx hle1)) = f x := congrArg f (Fin.ext rfl)
  have hm := hmem (Fin.mk x.val hx); rw [hfx] at hm
  unfold envStack; rw [mem_envStackAux_iff]
  constructor
  . intro h; cases h with | intro hx' hw =>
      have hfe : Fin.mk x.val (Nat.lt_of_lt_of_le hx' (Nat.le_refl n1)) = Fin.mk x.val hx := rfl
      rw [hw, hfe]; exact hm
  . intro hb; exact Exists.intro hx ((mem_stack_iff_eq hnd hm).mp hb)

/-- Overwriting head `i` twice keeps only the second node. -/
theorem updateHead_twice {A : RankedAlphabet} {t : RankedTree A} {k : Nat}
    (u : Fin k -> Node t) (i : Fin k) (w1 w2 : Node t) :
    updateHead (updateHead u i w1) i w2 = updateHead u i w2 :=
  funext fun h => by unfold updateHead; by_cases hh : h = i <;> simp [hh]

/-- Resetting head `i` of `updateHead (rootTuple t k) i w` back to `rootNode t` recovers `rootTuple t k`. -/
theorem updateHead_rootTuple_reset {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (i : Fin k) (w : Node t) :
    updateHead (updateHead (rootTuple t k) i w) i (rootNode t) = rootTuple t k :=
  funext fun h => by unfold updateHead rootTuple; by_cases hh : h = i <;> simp [hh]

/-- Collapse `RTC (Reach M t)` back to `Reach M t`. -/
theorem rtc_reach_to_reach {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {c1 c2 : Config M t} (h : RTC (Reach M t) c1 c2) : Reach M t c1 c2 := by
  induction h with
  | refl _ => exact RTC.refl _
  | step h1 _ ih => exact RTC.trans h1 ih

/-- Parent step characterization of `IsAncestor` away from the target node. -/
theorem isAncestor_parent_iff {A : RankedAlphabet} {t : RankedTree A} {a par w : Node t}
    {j : Fin A.maxRank} (his : IsChild t j par w) (hne : Not (w = a)) :
    IsAncestor t a w <-> IsAncestor t a par := by
  constructor
  . intro hanc; cases hanc with | intro suf hsuf =>
      cases suf with
      | nil => rw [List.append_nil] at hsuf; exact False.elim (hne (Node.ext hsuf))
      | cons s ss =>
        cases list_eq_append_singleton (s :: ss) (List.cons_ne_nil s ss) with | intro pre hpre =>
          cases hpre with | intro last hlast =>
            have heq : par.val ++ [j.val] = (a.val ++ pre) ++ [last] := by
              rw [<- his, hsuf, hlast, List.append_assoc]
            exact Exists.intro pre (List.append_inj_left' heq rfl)
  . intro hanc; exact isAncestor_trans hanc (isAncestor_of_isChild his)

/-- Save the current head tuple on fresh pebbles `xs`, run `Bbody` from `rootTuple`, restore heads
to `xs`, and retrieve `xs` while preserving `Bbody`'s boolean outcome. -/
def withSavedTuple {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (xs : Fin k -> Fin P) (Bbody : Block A k P) : Block A k P :=
  let restore := blockAnd hA hk (moveTupleToPebbles hA hk xs) (retrieveTuple hA hk xs)
  blockAnd hA hk (dropTuple hA hk xs)
    (blockAnd hA hk (moveAllHeadsToRoot hA hk) (blockBranch hA hk Bbody restore (blockNeg restore)))

/-- `withSavedTuple` preserves `DetWF`. -/
theorem withSavedTuple_detWF {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} {Bbody : Block A k P} {base : Nat}
    (hxs : forall i : Fin k, base <= (xs i).val) (hb : Bbody.DetWF base) :
    (withSavedTuple hA hk xs Bbody).DetWF base := by
  have hres : (blockAnd hA hk (moveTupleToPebbles hA hk xs) (retrieveTuple hA hk xs)).DetWF base :=
    blockAnd_detWF hA hk (moveTupleToPebbles_detWF hA hk xs base) (retrieveTuple_detWF hA hk hxs)
  exact blockAnd_detWF hA hk (dropTuple_detWF hA hk hxs)
    (blockAnd_detWF hA hk (moveAllHeadsToRoot_detWF hA hk base)
      (blockBranch_detWF hA hk hb hres (blockNeg_detWF hres)))

/-- Execution specification of `withSavedTuple`. -/
theorem withSavedTuple_reach {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {xs : Fin k -> Fin P} (hinj : forall i j, xs i = xs j -> i = j) {Bbody : Block A k P}
    (t : RankedTree A) (u : Fin k -> Node t) (alpha : PebStack t P) (hnd : StackNodup alpha)
    (hdisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xs i))) (res : Bool)
    (hbody : Reach Bbody.toNPWA t
      (Config.mk Bbody.entry (rootTuple t k) (pushTuple u xs alpha))
      (Config.mk (if res then Bbody.exitT else Bbody.exitF) (rootTuple t k) (pushTuple u xs alpha))) :
    Reach (withSavedTuple hA hk xs Bbody).toNPWA t
      (Config.mk (withSavedTuple hA hk xs Bbody).entry u alpha)
      (Config.mk (if res then (withSavedTuple hA hk xs Bbody).exitT
        else (withSavedTuple hA hk xs Bbody).exitF) u alpha) := by
  have hnd1 := stackNodup_pushTuple u hinj hnd hdisj
  have hxsMem : forall i : Fin k, Membership.mem (pushTuple u xs alpha) (Prod.mk (xs i) (u i)) :=
    fun i => (mem_pushTuple_iff u xs alpha (xs i) (u i)).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))
  let Bres := blockAnd hA hk (moveTupleToPebbles hA hk xs) (retrieveTuple hA hk xs)
  have hrestore : Reach Bres.toNPWA t
      (Config.mk Bres.entry (rootTuple t k) (pushTuple u xs alpha))
      (Config.mk Bres.exitT u alpha) :=
    blockBranch_reach_true hA hk (res := true) t
      (moveTupleToPebbles_reach hA hk xs t (rootTuple t k) u _ hnd1 hxsMem)
      (retrieveTuple_reach hA hk xs t u u alpha)
  let Bbr := blockBranch hA hk Bbody Bres (blockNeg Bres)
  have hbr : Reach Bbr.toNPWA t (Config.mk Bbr.entry (rootTuple t k) (pushTuple u xs alpha))
      (Config.mk (if res then Bbr.exitT else Bbr.exitF) u alpha) := by
    cases res with
    | true => exact blockBranch_reach_true hA hk (res := true) t hbody hrestore
    | false => exact blockBranch_reach_false hA hk (res := false) t hbody (blockNeg_reach t hrestore)
  exact blockBranch_reach_true hA hk (res := res) t (dropTuple_reach hA hk hinj t u alpha hdisj)
    (blockBranch_reach_true hA hk (res := res) t (moveAllHeadsToRoot_reach hA hk t u _) hbr)

/-- Always-halting deterministic formula automaton realizing `phi : Formula A k n`. -/
structure DetFormulaAut {A : RankedAlphabet} {k n : Nat} (phi : Formula A k n) where
  -- Number of pebbles used by the deterministic block.
  numPebbles : Nat
  -- Free-variable pebbles `0..n-1` fit inside `numPebbles`.
  hle : n <= numPebbles
  -- Deterministic two-exit block deciding `phi`.
  blk : Block A k numPebbles
  -- Deterministic well-formedness above frozen base `n`.
  detWF : blk.DetWF n
  -- Always-halting head- and stack-preserving correctness specification.
  spec : forall (t : RankedTree A) (env : Fin n -> Node t) (alpha : PebStack t numPebbles),
    StackEnv hle env alpha ->
    (evalFormula t phi env ->
      Reach blk.toNPWA t (Config.mk blk.entry (rootTuple t k) alpha)
        (Config.mk blk.exitT (rootTuple t k) alpha)) /\
    (Not (evalFormula t phi env) ->
      Reach blk.toNPWA t (Config.mk blk.entry (rootTuple t k) alpha)
        (Config.mk blk.exitF (rootTuple t k) alpha))

/-- Lift a `DetFormulaAut` to a larger pebble count `P' >= D.numPebbles`. -/
def liftDetAut {A : RankedAlphabet} {k n : Nat} {phi : Formula A k n}
    (D : DetFormulaAut phi) (P' : Nat) (hP : D.numPebbles <= P') : DetFormulaAut phi where
  numPebbles := P'
  hle := Nat.le_trans D.hle hP
  blk := remapPebbles (finLift hP) D.blk
  detWF := remapPebbles_detWF (f := finLift hP) (fun _ hx => hx) D.detWF
  spec := fun t env alpha hse => by
    have hcmp : StackCompat n (finLift hP) (envStack D.hle env) alpha :=
      stackCompat_of_envStack D.hle (finLift hP)
        (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [finLift] at this; exact this))
        env hse.1 (fun i => hse.2.2 i) (fun x hx => not_mem_fst_of_stackBounded hse.2.1 hx)
    have hs := D.spec t env (envStack D.hle env) (stackEnv_envStack D.hle env)
    exact And.intro
      (fun hp => remapPebbles_reach D.detWF.1.2.2.2 t hcmp (hs.1 hp))
      (fun hnp => remapPebbles_reach D.detWF.1.2.2.2 t hcmp (hs.2 hnp))

/-- Preorder existential quantifier scan over `B1` using bound pebble `n` on head `0`. -/
def exScanBlock {A : RankedAlphabet} {k n P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (hle : n + 1 <= P) (B1 : Block A k P) : Block A k P :=
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk n hle
  let toRt := moveHeadToRoot hA hk h0
  let restore := blockAnd hA hk (moveHeadToPebble hA hk h0 xn) (blockOp (.retrieve xn))
  let body := blockAnd hA hk (blockOp (.drop h0 xn))
    (blockAnd hA hk toRt (blockBranch hA hk B1 restore (blockNeg restore)))
  let loop := blockLoop2 hA hk body (moveHeadPreorderSucc hA hk h0)
  blockBranch hA hk loop toRt (blockNeg toRt)

/-- `exScanBlock` preserves `DetWF n` when `B1` is `DetWF (n + 1)`. -/
theorem exScanBlock_detWF {A : RankedAlphabet} {k n P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (hle : n + 1 <= P) {B1 : Block A k P} (h1 : B1.DetWF (n + 1)) :
    (exScanBlock hA hk hle B1).DetWF n := by
  have h1' : B1.DetWF n := Block.detWF_mono (Nat.le_succ n) h1
  have htoRt := moveHeadToRoot_detWF (P := P) hA hk (Fin.mk 0 hk) n
  have hres := blockAnd_detWF hA hk (moveHeadToPebble_detWF hA hk (Fin.mk 0 hk) (Fin.mk n hle) n)
    (blockOp_detWF (.retrieve (Fin.mk n hle)) n (Nat.le_refl n))
  have hbody := blockAnd_detWF hA hk (blockOp_detWF (.drop (Fin.mk 0 hk) (Fin.mk n hle)) n (Nat.le_refl n))
    (blockAnd_detWF hA hk htoRt (blockBranch_detWF hA hk h1' hres (blockNeg_detWF hres)))
  exact blockBranch_detWF hA hk (blockLoop2_detWF hA hk hbody (moveHeadPreorderSucc_detWF hA hk _ n))
    htoRt (blockNeg_detWF htoRt)

/-- Execution specification of `exScanBlock` for any node predicate `Q`. -/
theorem exScanBlock_reach {A : RankedAlphabet} {k n P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (hle : n + 1 <= P) {B1 : Block A k P} (t : RankedTree A) (env : Fin n -> Node t)
    (alpha : PebStack t P) (hse : StackEnv (Nat.le_trans (Nat.le_succ n) hle) env alpha)
    (Q : Node t -> Prop)
    (hB1 : forall w : Node t,
      let alpha' := Prod.mk (Fin.mk n hle) w :: alpha
      (Q w -> Reach B1.toNPWA t (Config.mk B1.entry (rootTuple t k) alpha')
        (Config.mk B1.exitT (rootTuple t k) alpha')) /\
      (Not (Q w) -> Reach B1.toNPWA t (Config.mk B1.entry (rootTuple t k) alpha')
        (Config.mk B1.exitF (rootTuple t k) alpha'))) :
    ((Exists fun w : Node t => Q w) ->
      Reach (exScanBlock hA hk hle B1).toNPWA t
        (Config.mk (exScanBlock hA hk hle B1).entry (rootTuple t k) alpha)
        (Config.mk (exScanBlock hA hk hle B1).exitT (rootTuple t k) alpha)) /\
    ((forall w : Node t, Not (Q w)) ->
      Reach (exScanBlock hA hk hle B1).toNPWA t
        (Config.mk (exScanBlock hA hk hle B1).entry (rootTuple t k) alpha)
        (Config.mk (exScanBlock hA hk hle B1).exitF (rootTuple t k) alpha)) := by
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk n hle
  let toRt := moveHeadToRoot (P := P) hA hk h0
  let restore := blockAnd hA hk (moveHeadToPebble hA hk h0 xn) (blockOp (.retrieve xn))
  let body := blockAnd hA hk (blockOp (.drop h0 xn))
    (blockAnd hA hk toRt (blockBranch hA hk B1 restore (blockNeg restore)))
  let loop := blockLoop2 hA hk body (moveHeadPreorderSucc hA hk h0)
  have hbody : forall w : Node t,
      (Q w -> Reach body.toNPWA t (Config.mk body.entry (updateHead (rootTuple t k) h0 w) alpha)
        (Config.mk body.exitT (updateHead (rootTuple t k) h0 w) alpha)) /\
      (Not (Q w) -> Reach body.toNPWA t (Config.mk body.entry (updateHead (rootTuple t k) h0 w) alpha)
        (Config.mk body.exitF (updateHead (rootTuple t k) h0 w) alpha)) := by
    intro w
    have hnot : Not (Membership.mem (alpha.map Prod.fst) xn) :=
      not_mem_fst_of_stackBounded hse.2.1 (Nat.le_refl n)
    have hnd' : StackNodup (Prod.mk xn w :: alpha) := by
      unfold StackNodup; simp only [List.map_cons, List.nodup_cons]; exact And.intro hnot hse.1
    have hdrop := blockOp_reach_drop h0 xn t (updateHead (rootTuple t k) h0 w) alpha hnot
    simp only [updateHead, ite_true] at hdrop
    have hto := moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w)
      (Prod.mk xn w :: alpha)
    rw [updateHead_rootTuple_reset] at hto
    have hres : Reach restore.toNPWA t (Config.mk restore.entry (rootTuple t k) (Prod.mk xn w :: alpha))
        (Config.mk restore.exitT (updateHead (rootTuple t k) h0 w) alpha) :=
      blockBranch_reach_true hA hk (res := true) t
        (moveHeadToPebble_reach hA hk h0 xn t (rootTuple t k) _ hnd' (List.Mem.head _))
        (blockOp_reach_retrieve xn t _ w alpha)
    constructor
    . intro hq
      exact blockBranch_reach_true hA hk (res := true) t hdrop
        (blockBranch_reach_true hA hk (res := true) t hto
          (blockBranch_reach_true hA hk (res := true) t ((hB1 w).1 hq) hres))
    . intro hnq
      exact blockBranch_reach_true hA hk (res := false) t hdrop
        (blockBranch_reach_true hA hk (res := false) t hto
          (blockBranch_reach_false hA hk (res := false) t ((hB1 w).2 hnq) (blockNeg_reach t hres)))
  have hloop : forall (rem : Nat) (w : Node t), numNodes t - preorderIdx t w = rem ->
      ((Exists fun w' : Node t => preorderIdx t w <= preorderIdx t w' /\ Q w') ->
        Exists fun wHit : Node t =>
          Reach loop.toNPWA t (Config.mk loop.entry (updateHead (rootTuple t k) h0 w) alpha)
            (Config.mk loop.exitT (updateHead (rootTuple t k) h0 wHit) alpha)) /\
      ((forall w' : Node t, preorderIdx t w <= preorderIdx t w' -> Not (Q w')) ->
        Reach loop.toNPWA t (Config.mk loop.entry (updateHead (rootTuple t k) h0 w) alpha)
          (Config.mk loop.exitF (rootTuple t k) alpha)) := by
    intro rem; induction rem with
    | zero => intro w hrem; have := preorderIdx_lt t w; omega
    | succ rem' ih =>
      intro w hrem
      have hsucc := moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha
      simp only [updateHead, ite_true] at hsucc
      constructor
      . intro hex
        by_cases hqw : Q w
        . exact Exists.intro w
            ((blockLoop2_steps hA hk t (u2 := updateHead (rootTuple t k) h0 w) (a2 := alpha)).1 ((hbody w).1 hqw))
        . cases hs : preorderSucc t w with
          | none =>
            have hlast := (preorderSucc_eq_none_iff_idx t w).mp hs
            cases hex with | intro w' hw' =>
              have hlt' := preorderIdx_lt t w'
              have heq : w = w' := preorderIdx_inj t (by omega)
              rw [heq] at hqw; exact False.elim (hqw hw'.2)
          | some w1 =>
            have h1idx := (preorderSucc_eq_some_iff_idx t w w1).mp hs
            have hmv := hsucc.1 w1 hs; rw [updateHead_twice] at hmv
            have hex1 : Exists fun w' : Node t => preorderIdx t w1 <= preorderIdx t w' /\ Q w' := by
              cases hex with | intro w' hw' =>
                by_cases heq : preorderIdx t w' = preorderIdx t w
                . rw [preorderIdx_inj t heq] at hw'; exact False.elim (hqw hw'.2)
                . exact Exists.intro w' (And.intro (by omega) hw'.2)
            cases (ih w1 (by omega)).1 hex1 with | intro wHit hhit =>
              exact Exists.intro wHit (RTC.trans ((blockLoop2_steps hA hk t).2.1 ((hbody w).2 hqw) hmv) hhit)
      . intro hall
        have hnqw : Not (Q w) := hall w (Nat.le_refl _)
        cases hs : preorderSucc t w with
        | none =>
          have hmv := hsucc.2 hs; rw [updateHead_rootTuple_reset] at hmv
          exact (blockLoop2_steps hA hk t).2.2 ((hbody w).2 hnqw) hmv
        | some w1 =>
          have h1idx := (preorderSucc_eq_some_iff_idx t w w1).mp hs
          have hmv := hsucc.1 w1 hs; rw [updateHead_twice] at hmv
          exact RTC.trans ((blockLoop2_steps hA hk t).2.1 ((hbody w).2 hnqw) hmv)
            ((ih w1 (by omega)).2 (fun w' hw' => hall w' (by omega)))
  have hrtEq : updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k :=
    funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]
  have hloop0 := hloop (numNodes t - preorderIdx t (rootNode t)) (rootNode t) rfl
  have hrtIdx : preorderIdx t (rootNode t) = 0 := (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl
  constructor
  . intro hex
    have hex0 : Exists fun w' : Node t => preorderIdx t (rootNode t) <= preorderIdx t w' /\ Q w' := by
      cases hex with | intro w hw => exact Exists.intro w (And.intro (by rw [hrtIdx]; exact Nat.zero_le _) hw)
    cases hloop0.1 hex0 with | intro wHit hhit =>
      rw [hrtEq] at hhit
      have hrt := moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 wHit) alpha
      rw [updateHead_rootTuple_reset] at hrt
      exact blockBranch_reach_true hA hk (res := true) t hhit hrt
  . intro hall
    have hf := hloop0.2 (fun w' _ => hall w'); rw [hrtEq] at hf
    have hrt := moveHeadToRoot_reach (P := P) hA hk h0 t (rootTuple t k) alpha
    rw [show updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k from hrtEq] at hrt
    exact blockBranch_reach_false hA hk (res := false) t hf (blockNeg_reach t hrt)

/-- Pebble map `(env, x', y', scratch) -> (env, x', y', [skip z'], scratch)` for `M_xy`. -/
def tcMapXY (n k P1 : Nat) (x : Fin P1) : Fin (P1 + k) :=
  if hx : x.val < n + 2 * k then Fin.mk x.val (by omega) else Fin.mk (x.val + k) (by omega)

/-- Pebble map `(env, x', y', scratch) -> (env, z', y', scratch)` for `M_zy`. -/
def tcMapZY {n k P1 : Nat} (h1 : n + 2 * k <= P1) (x : Fin P1) : Fin (P1 + k) :=
  if hx1 : x.val < n then Fin.mk x.val (by omega)
  else if hx2 : x.val < n + k then Fin.mk (x.val + 2 * k) (by omega)
  else if hx3 : x.val < n + 2 * k then Fin.mk x.val (by omega)
  else Fin.mk (x.val + k) (by omega)

/-- `tcMapXY` is injective. -/
theorem tcMapXY_inj (n k P1 : Nat) (x y : Fin P1) (h : tcMapXY n k P1 x = tcMapXY n k P1 y) : x = y := by
  have hv := congrArg Fin.val h; unfold tcMapXY at hv
  by_cases hx : x.val < n + 2 * k <;> by_cases hy : y.val < n + 2 * k <;>
    simp only [hx, hy, dite_true, dite_false] at hv <;> exact Fin.ext (by omega)

/-- `tcMapZY` is injective. -/
theorem tcMapZY_inj {n k P1 : Nat} (h1 : n + 2 * k <= P1) (x y : Fin P1)
    (h : tcMapZY h1 x = tcMapZY h1 y) : x = y := by
  have hv := congrArg Fin.val h; unfold tcMapZY at hv
  by_cases hx1 : x.val < n <;> by_cases hx2 : x.val < n + k <;> by_cases hx3 : x.val < n + 2 * k <;>
    by_cases hy1 : y.val < n <;> by_cases hy2 : y.val < n + k <;> by_cases hy3 : y.val < n + 2 * k <;>
    simp only [hx1, hx2, hx3, hy1, hy2, hy3, dite_true, dite_false] at hv <;> exact Fin.ext (by omega)

/-- Repaired `3k`-pebble Sipser `t_k(v)` compilation for `Formula.tc phi u v` (Lemma 4.1). -/
def compileTCDet {A : RankedAlphabet} {k n : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {phi : Formula A k (n + 2 * k)} (D1 : DetFormulaAut phi) (hfunc : IsFunctional phi)
    (u v : Fin k -> Fin n) : DetFormulaAut (Formula.tc phi u v) := by
  let P1 := D1.numPebbles
  let P := P1 + k
  have h1 : n + 2 * k <= P1 := D1.hle
  let uPeb : Fin k -> Fin P := fun i => Fin.mk (u i).val (by have := (u i).isLt; omega)
  let vPeb : Fin k -> Fin P := fun i => Fin.mk (v i).val (by have := (v i).isLt; omega)
  let xPeb : Fin k -> Fin P := fun i => Fin.mk (n + i.val) (by have := i.isLt; omega)
  let yPeb : Fin k -> Fin P := fun i => Fin.mk (n + k + i.val) (by have := i.isLt; omega)
  let zPeb : Fin k -> Fin P := fun i => Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega)
  let Mxy : Block A k P := remapPebbles (tcMapXY n k P1) D1.blk
  let Mzy : Block A k P := remapPebbles (tcMapZY h1) D1.blk
  let BcheckU := checkTupleEqPebbles (P := P) hA hk uPeb
  let BcheckV := checkTupleEqPebbles (P := P) hA hk vPeb
  let predChild := blockAnd hA hk (blockNeg BcheckV) (withSavedTuple hA hk xPeb Mxy)
  let BfirstChild := blockAnd hA hk (dropTuple hA hk yPeb)
    (blockAnd hA hk (moveAllHeadsToRoot hA hk)
      (blockBranch hA hk (lexSearch hA hk predChild)
        (retrieveTuple hA hk yPeb)
        (blockNeg (blockAnd hA hk (moveTupleToPebbles hA hk yPeb) (retrieveTuple hA hk yPeb)))))
  let popYX := blockAnd hA hk (retrieveTuple hA hk yPeb) (retrieveTuple hA hk xPeb)
  let ascendPar := blockAnd hA hk (moveTupleToPebbles hA hk yPeb) popYX
  let predSib := blockAnd hA hk (blockNeg BcheckV) (withSavedTuple hA hk zPeb Mzy)
  let searchSib := blockBranch hA hk (moveTupleToLexSucc hA hk)
    (blockBranch hA hk (lexSearch hA hk predSib) popYX (blockNeg ascendPar))
    (blockNeg ascendPar)
  let afterPar := blockAnd hA hk (dropTuple hA hk yPeb)
    (blockAnd hA hk (moveTupleToPebbles hA hk xPeb) searchSib)
  let BrightSib := blockAnd hA hk (dropTuple hA hk xPeb)
    (blockAnd hA hk (moveAllHeadsToRoot hA hk)
      (blockAnd hA hk (lexSearch hA hk (withSavedTuple hA hk yPeb Mxy)) afterPar))
  let loop := blockSipserLoop hA hk BcheckU BfirstChild BcheckV BrightSib
  let toRoot := moveAllHeadsToRoot (P := P) hA hk
  let B := blockAnd hA hk (moveTupleToPebbles hA hk vPeb)
    (blockBranch hA hk loop toRoot (blockNeg toRoot))
  have hMxyWF : Mxy.DetWF n := Block.detWF_mono (by omega : n <= n + 3 * k)
    (remapPebbles_detWF (f := tcMapXY n k P1) (fun x hx => by
      unfold tcMapXY; simp only [show Not (x.val < n + 2 * k) by omega, dite_false]; omega) D1.detWF)
  have hMzyWF : Mzy.DetWF n := Block.detWF_mono (by omega : n <= n + 3 * k)
    (remapPebbles_detWF (f := tcMapZY h1) (fun x hx => by
      unfold tcMapZY
      simp only [show Not (x.val < n) by omega, show Not (x.val < n + k) by omega,
        show Not (x.val < n + 2 * k) by omega, dite_false]
      omega) D1.detWF)
  have hxGe : forall i : Fin k, n <= (xPeb i).val := fun i => by dsimp only [xPeb]; omega
  have hyGe : forall i : Fin k, n <= (yPeb i).val := fun i => by dsimp only [yPeb]; omega
  have hzGe : forall i : Fin k, n <= (zPeb i).val := fun i => by dsimp only [zPeb]; omega
  have hWF : B.DetWF n := by
    have hCU := checkTupleEqPebbles_detWF hA hk uPeb n
    have hCV := checkTupleEqPebbles_detWF hA hk vPeb n
    have hFC : BfirstChild.DetWF n :=
      blockAnd_detWF hA hk (dropTuple_detWF hA hk hyGe)
        (blockAnd_detWF hA hk (moveAllHeadsToRoot_detWF hA hk n)
          (blockBranch_detWF hA hk (lexSearch_detWF hA hk
            (blockAnd_detWF hA hk (blockNeg_detWF hCV) (withSavedTuple_detWF hA hk hxGe hMxyWF)))
            (retrieveTuple_detWF hA hk hyGe)
            (blockNeg_detWF (blockAnd_detWF hA hk (moveTupleToPebbles_detWF hA hk yPeb n)
              (retrieveTuple_detWF hA hk hyGe)))))
    have hpop : popYX.DetWF n :=
      blockAnd_detWF hA hk (retrieveTuple_detWF hA hk hyGe) (retrieveTuple_detWF hA hk hxGe)
    have hasc : ascendPar.DetWF n := blockAnd_detWF hA hk (moveTupleToPebbles_detWF hA hk yPeb n) hpop
    have hSS : searchSib.DetWF n :=
      blockBranch_detWF hA hk (moveTupleToLexSucc_detWF hA hk n)
        (blockBranch_detWF hA hk (lexSearch_detWF hA hk
          (blockAnd_detWF hA hk (blockNeg_detWF hCV) (withSavedTuple_detWF hA hk hzGe hMzyWF)))
          hpop (blockNeg_detWF hasc))
        (blockNeg_detWF hasc)
    have hRS : BrightSib.DetWF n :=
      blockAnd_detWF hA hk (dropTuple_detWF hA hk hxGe)
        (blockAnd_detWF hA hk (moveAllHeadsToRoot_detWF hA hk n)
          (blockAnd_detWF hA hk (lexSearch_detWF hA hk (withSavedTuple_detWF hA hk hyGe hMxyWF))
            (blockAnd_detWF hA hk (dropTuple_detWF hA hk hyGe)
              (blockAnd_detWF hA hk (moveTupleToPebbles_detWF hA hk xPeb n) hSS))))
    exact blockAnd_detWF hA hk (moveTupleToPebbles_detWF hA hk vPeb n)
      (blockBranch_detWF hA hk (blockSipserLoop_detWF hA hk hCU hFC hCV hRS)
        (moveAllHeadsToRoot_detWF hA hk n) (blockNeg_detWF (moveAllHeadsToRoot_detWF hA hk n)))
  refine DetFormulaAut.mk P (by omega) B hWF (fun t env alpha hse => ?_)
  let R : (Fin k -> Node t) -> (Fin k -> Node t) -> Prop :=
    fun a b => evalFormula t phi (append2k env a b)
  let uVal : Fin k -> Node t := fun i => env (u i)
  let vVal : Fin k -> Node t := fun i => env (v i)
  have hxInj : forall i j : Fin k, xPeb i = xPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [xPeb] at this; omega)
  have hyInj : forall i j : Fin k, yPeb i = yPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [yPeb] at this; omega)
  have hzInj : forall i j : Fin k, zPeb i = zPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [zPeb] at this; omega)
  have hMxy : forall (a b : Fin k -> Node t) (beta : PebStack t P),
      StackNodup beta -> StackBounded (n + 3 * k) beta ->
      (forall i : Fin n, Membership.mem beta (Prod.mk (Fin.mk i.val (by omega)) (env i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (xPeb i) (a i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (yPeb i) (b i))) ->
      (R a b -> Reach Mxy.toNPWA t (Config.mk Mxy.entry (rootTuple t k) beta)
        (Config.mk Mxy.exitT (rootTuple t k) beta)) /\
      (Not (R a b) -> Reach Mxy.toNPWA t (Config.mk Mxy.entry (rootTuple t k) beta)
        (Config.mk Mxy.exitF (rootTuple t k) beta)) := by
    intro a b beta hndB hbdB hE hX hY
    have hcmp : StackCompat (n + 2 * k) (tcMapXY n k P1) (envStack h1 (append2k env a b)) beta := by
      refine stackCompat_of_envStack h1 (tcMapXY n k P1) (tcMapXY_inj n k P1) (append2k env a b) hndB ?_ ?_
      . intro i
        unfold tcMapXY append2k; simp only [i.isLt, dite_true]
        by_cases h1i : i.val < n
        . simp only [h1i, dite_true]; exact hE (Fin.mk i.val h1i)
        . by_cases h2i : i.val < n + k
          . simp only [h1i, h2i, dite_false, dite_true]
            have := hX (Fin.mk (i.val - n) (by omega))
            have hpe : xPeb (Fin.mk (i.val - n) (by omega)) = Fin.mk i.val (by omega) :=
              Fin.ext (by dsimp only [xPeb]; omega)
            rw [hpe] at this; exact this
          . simp only [h1i, h2i, dite_false]
            have := hY (Fin.mk (i.val - (n + k)) (by omega))
            have hpe : yPeb (Fin.mk (i.val - (n + k)) (by omega)) = Fin.mk i.val (by omega) :=
              Fin.ext (by dsimp only [yPeb]; omega)
            rw [hpe] at this; exact this
      . intro x hx
        refine not_mem_fst_of_stackBounded hbdB ?_
        unfold tcMapXY; simp only [show Not (x.val < n + 2 * k) by omega, dite_false]; omega
    have hs := D1.spec t (append2k env a b) (envStack h1 (append2k env a b)) (stackEnv_envStack h1 _)
    exact And.intro (fun hr => remapPebbles_reach D1.detWF.1.2.2.2 t hcmp (hs.1 hr))
      (fun hnr => remapPebbles_reach D1.detWF.1.2.2.2 t hcmp (hs.2 hnr))
  have hMzy : forall (z b : Fin k -> Node t) (beta : PebStack t P),
      StackNodup beta -> StackBounded (n + 3 * k) beta ->
      (forall i : Fin n, Membership.mem beta (Prod.mk (Fin.mk i.val (by omega)) (env i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (zPeb i) (z i))) ->
      (forall i : Fin k, Membership.mem beta (Prod.mk (yPeb i) (b i))) ->
      (R z b -> Reach Mzy.toNPWA t (Config.mk Mzy.entry (rootTuple t k) beta)
        (Config.mk Mzy.exitT (rootTuple t k) beta)) /\
      (Not (R z b) -> Reach Mzy.toNPWA t (Config.mk Mzy.entry (rootTuple t k) beta)
        (Config.mk Mzy.exitF (rootTuple t k) beta)) := by
    intro z b beta hndB hbdB hE hZ hY
    have hcmp : StackCompat (n + 2 * k) (tcMapZY h1) (envStack h1 (append2k env z b)) beta := by
      refine stackCompat_of_envStack h1 (tcMapZY h1) (tcMapZY_inj h1) (append2k env z b) hndB ?_ ?_
      . intro i
        unfold tcMapZY append2k
        by_cases h1i : i.val < n
        . simp only [h1i, dite_true]; exact hE (Fin.mk i.val h1i)
        . by_cases h2i : i.val < n + k
          . simp only [h1i, h2i, dite_false, dite_true]
            have := hZ (Fin.mk (i.val - n) (by omega))
            have hpe : zPeb (Fin.mk (i.val - n) (by omega)) = Fin.mk (i.val + 2 * k) (by omega) :=
              Fin.ext (by dsimp only [zPeb]; omega)
            rw [hpe] at this; exact this
          . simp only [h1i, h2i, i.isLt, dite_false, dite_true]
            have := hY (Fin.mk (i.val - (n + k)) (by omega))
            have hpe : yPeb (Fin.mk (i.val - (n + k)) (by omega)) = Fin.mk i.val (by omega) :=
              Fin.ext (by dsimp only [yPeb]; omega)
            rw [hpe] at this; exact this
      . intro x hx
        refine not_mem_fst_of_stackBounded hbdB ?_
        unfold tcMapZY
        simp only [show Not (x.val < n) by omega, show Not (x.val < n + k) by omega,
          show Not (x.val < n + 2 * k) by omega, dite_false]
        omega
    have hs := D1.spec t (append2k env z b) (envStack h1 (append2k env z b)) (stackEnv_envStack h1 _)
    exact And.intro (fun hr => remapPebbles_reach D1.detWF.1.2.2.2 t hcmp (hs.1 hr))
      (fun hnr => remapPebbles_reach D1.detWF.1.2.2.2 t hcmp (hs.2 hnr))
  have hPushBd : forall {b1 b2 : Nat} {xs : Fin k -> Fin P} {w : Fin k -> Node t} {s : PebStack t P},
      StackBounded b1 s -> b1 <= b2 -> (forall i : Fin k, (xs i).val < b2) ->
      StackBounded b2 (pushTuple w xs s) := fun {b1 b2 xs w s} hs hle hxs p node hm => by
    cases (mem_pushTuple_iff w xs s p node).mp hm with
    | inl hex => cases hex with | intro i hi => rw [hi.1]; exact hxs i
    | inr ha => exact Nat.lt_of_lt_of_le (hs p node ha) hle
  have hFC_spec : forall (cur : Fin k -> Node t),
      (forall c : Fin k -> Node t, Not (c = vVal) -> R c cur ->
        (forall w', tupleRank t w' < tupleRank t c -> Not (Not (w' = vVal) /\ R w' cur)) ->
        Reach BfirstChild.toNPWA t (Config.mk BfirstChild.entry cur alpha)
          (Config.mk BfirstChild.exitT c alpha)) /\
      ((forall w : Fin k -> Node t, Not (Not (w = vVal) /\ R w cur)) ->
        Reach BfirstChild.toNPWA t (Config.mk BfirstChild.entry cur alpha)
          (Config.mk BfirstChild.exitF cur alpha)) := by
    intro cur
    have hyDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_stackBounded hse.2.1 (hyGe i)
    let alphaY := pushTuple cur yPeb alpha
    have hndY := stackNodup_pushTuple cur hyInj hse.1 hyDisj
    have hbdY : StackBounded (n + 2 * k) alphaY :=
      hPushBd hse.2.1 (by omega) (fun i => by dsimp only [yPeb]; omega)
    have hdropY := dropTuple_reach hA hk hyInj t cur alpha hyDisj
    have hpredC : forall w : Fin k -> Node t,
        ((Not (w = vVal) /\ R w cur) ->
          Reach predChild.toNPWA t (Config.mk predChild.entry w alphaY)
            (Config.mk predChild.exitT w alphaY)) /\
        (Not (Not (w = vVal) /\ R w cur) ->
          Reach predChild.toNPWA t (Config.mk predChild.entry w alphaY)
            (Config.mk predChild.exitF w alphaY)) := by
      intro w
      have hchkV := checkTupleEqPebbles_reach hA hk vPeb t w vVal alphaY hndY
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2 (v i))))
      have hxDisjY : forall i : Fin k, Not (Membership.mem (alphaY.map Prod.fst) (xPeb i)) := fun i hm => by
        cases List.mem_map.mp hm with | intro pair hp =>
          cases (mem_pushTuple_iff cur yPeb alpha pair.1 pair.2).mp hp.1 with
          | inl hex => cases hex with | intro j hj =>
              have := congrArg Fin.val (hj.1.symm.trans hp.2); dsimp only [yPeb, xPeb] at this; omega
          | inr ha => have := hse.2.1 pair.1 pair.2 ha; rw [hp.2] at this; dsimp only [xPeb] at this; omega
      let alphaXY := pushTuple w xPeb alphaY
      have hndXY := stackNodup_pushTuple w hxInj hndY hxDisjY
      have hbdXY : StackBounded (n + 3 * k) alphaXY :=
        hPushBd hbdY (by omega) (fun i => by dsimp only [xPeb]; omega)
      have hxy := hMxy w cur alphaXY hndXY hbdXY
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2 i)))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
      constructor
      . intro hp
        exact blockBranch_reach_true hA hk (res := true) t (blockNeg_reach t (hchkV.2 hp.1))
          (withSavedTuple_reach hA hk hxInj t w alphaY hndY hxDisjY true (hxy.1 hp.2))
      . intro hnp
        by_cases hwv : w = vVal
        . exact blockBranch_reach_false hA hk (res := false) t (blockNeg_reach t (hchkV.1 hwv)) (RTC.refl _)
        . have hnr : Not (R w cur) := fun hr => hnp (And.intro hwv hr)
          exact blockBranch_reach_true hA hk (res := false) t (blockNeg_reach t (hchkV.2 hwv))
            (withSavedTuple_reach hA hk hxInj t w alphaY hndY hxDisjY false (hxy.2 hnr))
    have hlex := lexSearch_reach hA hk t alphaY (fun w => Not (w = vVal) /\ R w cur) hpredC (rootTuple t k)
    have hr0 : tupleRank t (rootTuple t k) = 0 := tupleRank_rootTuple t k
    constructor
    . intro c hnv hrc hmin
      have hsrch := hlex.1 c (by rw [hr0]; exact Nat.zero_le _) (And.intro hnv hrc)
        (fun w' _ hlt => hmin w' hlt)
      exact blockBranch_reach_true hA hk (res := true) t hdropY
        (blockBranch_reach_true hA hk (res := true) t (moveAllHeadsToRoot_reach hA hk t cur alphaY)
          (blockBranch_reach_true hA hk (res := true) t hsrch (retrieveTuple_reach hA hk yPeb t c cur alpha)))
    . intro hno
      have hsrch := hlex.2 (fun w _ => hno w)
      have hrest := blockBranch_reach_true hA hk (B2 := blockConst false) (res := true) t
        (moveTupleToPebbles_reach hA hk yPeb t (rootTuple t k) cur alphaY hndY
          (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
        (retrieveTuple_reach hA hk yPeb t cur cur alpha)
      exact blockBranch_reach_true hA hk (res := false) t hdropY
        (blockBranch_reach_true hA hk (res := false) t (moveAllHeadsToRoot_reach hA hk t cur alphaY)
          (blockBranch_reach_false hA hk (res := false) t hsrch (blockNeg_reach t hrest)))
  have hRS_spec : forall (cur par : Fin k -> Node t), R cur par ->
      (forall s : Fin k -> Node t, tupleRank t cur < tupleRank t s -> Not (s = vVal) -> R s par ->
        (forall w', tupleRank t cur < tupleRank t w' -> tupleRank t w' < tupleRank t s ->
          Not (Not (w' = vVal) /\ R w' par)) ->
        Reach BrightSib.toNPWA t (Config.mk BrightSib.entry cur alpha)
          (Config.mk BrightSib.exitT s alpha)) /\
      ((forall w : Fin k -> Node t, tupleRank t cur < tupleRank t w -> Not (Not (w = vVal) /\ R w par)) ->
        Reach BrightSib.toNPWA t (Config.mk BrightSib.entry cur alpha)
          (Config.mk BrightSib.exitF par alpha)) := by
    intro cur par hRcp
    have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
      fun i => not_mem_fst_of_stackBounded hse.2.1 (hxGe i)
    let alphaX := pushTuple cur xPeb alpha
    have hndX := stackNodup_pushTuple cur hxInj hse.1 hxDisj
    have hbdX : StackBounded (n + k) alphaX :=
      hPushBd hse.2.1 (by omega) (fun i => by dsimp only [xPeb]; omega)
    have hyDisjX : forall i : Fin k, Not (Membership.mem (alphaX.map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_stackBounded hbdX (by dsimp only [yPeb]; omega)
    let alphaXY := pushTuple par yPeb alphaX
    have hndXY := stackNodup_pushTuple par hyInj hndX hyDisjX
    have hbdXY : StackBounded (n + 2 * k) alphaXY :=
      hPushBd hbdX (by omega) (fun i => by dsimp only [yPeb]; omega)
    have hParPred : forall w : Fin k -> Node t,
        (R cur w -> Reach (withSavedTuple hA hk yPeb Mxy).toNPWA t
          (Config.mk (withSavedTuple hA hk yPeb Mxy).entry w alphaX)
          (Config.mk (withSavedTuple hA hk yPeb Mxy).exitT w alphaX)) /\
        (Not (R cur w) -> Reach (withSavedTuple hA hk yPeb Mxy).toNPWA t
          (Config.mk (withSavedTuple hA hk yPeb Mxy).entry w alphaX)
          (Config.mk (withSavedTuple hA hk yPeb Mxy).exitF w alphaX)) := by
      intro w
      let s := pushTuple w yPeb alphaX
      have hndS := stackNodup_pushTuple w hyInj hndX hyDisjX
      have hbdS : StackBounded (n + 3 * k) s :=
        hPushBd hbdX (by omega) (fun i => by dsimp only [yPeb]; omega)
      have hxy := hMxy cur w s hndS hbdS
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2 i)))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
      exact And.intro (fun hr => withSavedTuple_reach hA hk hyInj t w alphaX hndX hyDisjX true (hxy.1 hr))
        (fun hnr => withSavedTuple_reach hA hk hyInj t w alphaX hndX hyDisjX false (hxy.2 hnr))
    have hFindPar := (lexSearch_reach hA hk t alphaX (fun w => R cur w) hParPred (rootTuple t k)).1
      par (by rw [tupleRank_rootTuple]; exact Nat.zero_le _) hRcp
      (fun w' _ hlt hrc => by
        have := hfunc t env cur w' par hrc hRcp; subst this; exact Nat.lt_irrefl _ hlt)
    have hAscPar : forall u0 : Fin k -> Node t,
        Reach ascendPar.toNPWA t (Config.mk ascendPar.entry u0 alphaXY)
          (Config.mk ascendPar.exitT par alpha) := fun u0 =>
      blockBranch_reach_true hA hk (res := true) t
        (moveTupleToPebbles_reach hA hk yPeb t u0 par alphaXY hndXY
          (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
        (blockBranch_reach_true hA hk (res := true) t
          (retrieveTuple_reach hA hk yPeb t par par alphaX)
          (retrieveTuple_reach hA hk xPeb t par cur alpha))
    have hPop : forall s : Fin k -> Node t,
        Reach popYX.toNPWA t (Config.mk popYX.entry s alphaXY) (Config.mk popYX.exitT s alpha) := fun s =>
      blockBranch_reach_true hA hk (res := true) t
        (retrieveTuple_reach hA hk yPeb t s par alphaX)
        (retrieveTuple_reach hA hk xPeb t s cur alpha)
    have hPredSib : forall w : Fin k -> Node t,
        ((Not (w = vVal) /\ R w par) ->
          Reach predSib.toNPWA t (Config.mk predSib.entry w alphaXY)
            (Config.mk predSib.exitT w alphaXY)) /\
        (Not (Not (w = vVal) /\ R w par) ->
          Reach predSib.toNPWA t (Config.mk predSib.entry w alphaXY)
            (Config.mk predSib.exitF w alphaXY)) := by
      intro w
      have hchkV := checkTupleEqPebbles_reach hA hk vPeb t w vVal alphaXY hndXY
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2 (v i))))))
      have hzDisj : forall i : Fin k, Not (Membership.mem (alphaXY.map Prod.fst) (zPeb i)) :=
        fun i => not_mem_fst_of_stackBounded hbdXY (by dsimp only [zPeb]; omega)
      let alphaXYZ := pushTuple w zPeb alphaXY
      have hndXYZ := stackNodup_pushTuple w hzInj hndXY hzDisj
      have hbdXYZ : StackBounded (n + 3 * k) alphaXYZ :=
        hPushBd hbdXY (by omega) (fun i => by dsimp only [zPeb]; omega)
      have hzy := hMzy w par alphaXYZ hndXYZ hbdXYZ
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr
          (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2 i)))))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))
        (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr
          ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
      constructor
      . intro hp
        exact blockBranch_reach_true hA hk (res := true) t (blockNeg_reach t (hchkV.2 hp.1))
          (withSavedTuple_reach hA hk hzInj t w alphaXY hndXY hzDisj true (hzy.1 hp.2))
      . intro hnp
        by_cases hwv : w = vVal
        . exact blockBranch_reach_false hA hk (res := false) t (blockNeg_reach t (hchkV.1 hwv)) (RTC.refl _)
        . have hnr : Not (R w par) := fun hr => hnp (And.intro hwv hr)
          exact blockBranch_reach_true hA hk (res := false) t (blockNeg_reach t (hchkV.2 hwv))
            (withSavedTuple_reach hA hk hzInj t w alphaXY hndXY hzDisj false (hzy.2 hnr))
    have hToCur := moveTupleToPebbles_reach hA hk xPeb t par cur alphaXY hndXY
      (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr
        ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl))))))
    have hWrap : forall (res : Bool) (uOut : Fin k -> Node t),
        Reach searchSib.toNPWA t (Config.mk searchSib.entry cur alphaXY)
          (Config.mk (if res then searchSib.exitT else searchSib.exitF) uOut alpha) ->
        Reach BrightSib.toNPWA t (Config.mk BrightSib.entry cur alpha)
          (Config.mk (if res then BrightSib.exitT else BrightSib.exitF) uOut alpha) := fun res uOut hsr =>
      blockBranch_reach_true hA hk (res := res) t (dropTuple_reach hA hk hxInj t cur alpha hxDisj)
        (blockBranch_reach_true hA hk (res := res) t (moveAllHeadsToRoot_reach hA hk t cur alphaX)
          (blockBranch_reach_true hA hk (res := res) t hFindPar
            (blockBranch_reach_true hA hk (res := res) t (dropTuple_reach hA hk hyInj t par alphaX hyDisjX)
              (blockBranch_reach_true hA hk (res := res) t hToCur hsr))))
    constructor
    . intro s hlt hnv hrs hmin
      cases tupleLexSucc_minimal t ((tupleLt_iff_tupleRank_lt t cur s).mpr hlt) with | intro u1 hu1 =>
        have hr1 := tupleLexSucc_rank t hu1.1
        have hlex := (lexSearch_reach hA hk t alphaXY (fun w => Not (w = vVal) /\ R w par) hPredSib u1).1
          s (by omega) (And.intro hnv hrs) (fun w' h1' h2' => hmin w' (by omega) h2')
        exact hWrap true s (blockBranch_reach_true hA hk (res := true) t
          ((moveTupleToLexSucc_reach hA hk t cur alphaXY).1 u1 hu1.1)
          (blockBranch_reach_true hA hk (res := true) t hlex (hPop s)))
    . intro hno
      cases hs : tupleLexSucc t cur with
      | none =>
        exact hWrap false par (blockBranch_reach_false hA hk (res := false) t
          ((moveTupleToLexSucc_reach hA hk t cur alphaXY).2 hs) (blockNeg_reach t (hAscPar (rootTuple t k))))
      | some u1 =>
        have hr1 := tupleLexSucc_rank t hs
        have hlex := (lexSearch_reach hA hk t alphaXY (fun w => Not (w = vVal) /\ R w par) hPredSib u1).2
          (fun w hw => hno w (by omega))
        exact hWrap false par (blockBranch_reach_true hA hk (res := false) t
          ((moveTupleToLexSucc_reach hA hk t cur alphaXY).1 u1 hs)
          (blockBranch_reach_false hA hk (res := false) t hlex (blockNeg_reach t (hAscPar (rootTuple t k)))))
  have hDFS := sipser_dfs_generic t (Reach loop.toNPWA t)
    (fun w => Config.mk loop.entry w alpha)
    (fun w => Config.mk (blockSipserLoop_ascendState hA hk BcheckU BfirstChild BcheckV BrightSib) w alpha)
    (Config.mk loop.exitT uVal alpha) (Config.mk loop.exitF vVal alpha)
    R (fun a b1 b2 h1' h2' => hfunc t env a b1 b2 h1' h2') uVal vVal
    (fun cur heq => by
      subst heq
      exact (blockSipserLoop_descend_steps hA hk t (u2 := uVal) (a2 := alpha)).1
        ((checkTupleEqPebbles_reach hA hk uPeb t uVal uVal alpha hse.1 (fun i => hse.2.2 (u i))).1 rfl))
    (fun cur c hne hnv hrc hmin =>
      (blockSipserLoop_descend_steps hA hk t).2.1
        ((checkTupleEqPebbles_reach hA hk uPeb t cur uVal alpha hse.1 (fun i => hse.2.2 (u i))).2 hne)
        ((hFC_spec cur).1 c hnv hrc hmin))
    (fun cur hne hno =>
      (blockSipserLoop_descend_steps hA hk t).2.2
        ((checkTupleEqPebbles_reach hA hk uPeb t cur uVal alpha hse.1 (fun i => hse.2.2 (u i))).2 hne)
        ((hFC_spec cur).2 hno))
    ((blockSipserLoop_ascend_steps hA hk t (u2 := vVal) (a2 := alpha)).1
      ((checkTupleEqPebbles_reach hA hk vPeb t vVal vVal alpha hse.1 (fun i => hse.2.2 (v i))).1 rfl))
    (fun cur par s hnv hrcp hlt hsv hrsp hmin =>
      (blockSipserLoop_ascend_steps hA hk t).2.1
        ((checkTupleEqPebbles_reach hA hk vPeb t cur vVal alpha hse.1 (fun i => hse.2.2 (v i))).2 hnv)
        ((hRS_spec cur par hrcp).1 s hlt hsv hrsp hmin))
    (fun cur par hnv hrcp hno =>
      (blockSipserLoop_ascend_steps hA hk t).2.2
        ((checkTupleEqPebbles_reach hA hk vPeb t cur vVal alpha hse.1 (fun i => hse.2.2 (v i))).2 hnv)
        ((hRS_spec cur par hrcp).2 hno))
  have hInit := moveTupleToPebbles_reach hA hk vPeb t (rootTuple t k) vVal alpha hse.1 (fun i => hse.2.2 (v i))
  constructor
  . intro hrtc
    exact blockBranch_reach_true hA hk (res := true) t hInit
      (blockBranch_reach_true hA hk (res := true) t (rtc_reach_to_reach (hDFS.1 hrtc))
        (moveAllHeadsToRoot_reach hA hk t uVal alpha))
  . intro hnrtc
    exact blockBranch_reach_true hA hk (res := false) t hInit
      (blockBranch_reach_false hA hk (res := false) t (rtc_reach_to_reach (hDFS.2 hnrtc))
        (blockNeg_reach t (moveAllHeadsToRoot_reach hA hk t vVal alpha)))

/-- Inductive compilation of every `IsDTC` formula into a deterministic always-halting block. -/
def compileDTC {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) :
    forall {n : Nat} (phi : Formula A k n), IsDTC phi -> DetFormulaAut phi
  | n, .ff, _ => DetFormulaAut.mk n (Nat.le_refl n) (blockConst false) (blockConst_detWF false n)
      (fun _ _ _ _ => And.intro False.elim (fun _ => RTC.refl _))
  | n, .tt, _ => DetFormulaAut.mk n (Nat.le_refl n) (blockConst true) (blockConst_detWF true n)
      (fun _ _ _ _ => And.intro (fun _ => RTC.refl _) (fun h => absurd trivial h))
  | n, .lab sigma x, _ =>
    let h0 : Fin k := Fin.mk 0 hk
    let toRt := moveHeadToRoot (P := n) hA hk h0
    let B := blockAnd hA hk (moveHeadToPebble hA hk h0 x)
      (blockBranch hA hk (blockTest (.lab h0 sigma)) toRt (blockNeg toRt))
    DetFormulaAut.mk n (Nat.le_refl n) B
      (blockAnd_detWF hA hk (moveHeadToPebble_detWF hA hk h0 x n)
        (blockBranch_detWF hA hk (blockTest_detWF _ n)
          (moveHeadToRoot_detWF hA hk h0 n) (blockNeg_detWF (moveHeadToRoot_detWF hA hk h0 n))))
      (fun t env alpha hse => by
        have hmv := moveHeadToPebble_reach hA hk h0 x t (rootTuple t k) alpha hse.1 (hse.2.2 x)
        have hrt := moveHeadToRoot_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 (env x)) alpha
        rw [updateHead_rootTuple_reset] at hrt
        constructor
        . intro hl
          have hll : nodeLabel t (env x) = sigma := hl
          exact blockBranch_reach_true hA hk (res := true) t hmv
            (blockBranch_reach_true hA hk (res := true) t
              (blockTest_reach_true (.lab h0 sigma) t _ alpha (by
                have hu : updateHead (rootTuple t k) h0 (env x) h0 = env x := by simp [updateHead]
                dsimp only [evalTest]; rw [hu]; exact hll)) hrt)
        . intro hnl
          have hnll : Not (nodeLabel t (env x) = sigma) := hnl
          exact blockBranch_reach_true hA hk (res := false) t hmv
            (blockBranch_reach_false hA hk (res := false) t
              (blockTest_reach_false (.lab h0 sigma) t _ alpha (by
                have hu : updateHead (rootTuple t k) h0 (env x) h0 = env x := by simp [updateHead]
                dsimp only [evalTest]; rw [hu]; exact hnll))
              (blockNeg_reach t hrt)))
  | n, .eq x y, _ =>
    let h0 : Fin k := Fin.mk 0 hk
    let toRt := moveHeadToRoot (P := n) hA hk h0
    let B := blockAnd hA hk (moveHeadToPebble hA hk h0 x)
      (blockBranch hA hk (blockTest (.peb h0 y)) toRt (blockNeg toRt))
    DetFormulaAut.mk n (Nat.le_refl n) B
      (blockAnd_detWF hA hk (moveHeadToPebble_detWF hA hk h0 x n)
        (blockBranch_detWF hA hk (blockTest_detWF _ n)
          (moveHeadToRoot_detWF hA hk h0 n) (blockNeg_detWF (moveHeadToRoot_detWF hA hk h0 n))))
      (fun t env alpha hse => by
        have hmv := moveHeadToPebble_reach hA hk h0 x t (rootTuple t k) alpha hse.1 (hse.2.2 x)
        have hrt := moveHeadToRoot_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 (env x)) alpha
        rw [updateHead_rootTuple_reset] at hrt
        constructor
        . intro heq
          have heq' : env x = env y := heq
          exact blockBranch_reach_true hA hk (res := true) t hmv
            (blockBranch_reach_true hA hk (res := true) t
              (blockTest_reach_true (.peb h0 y) t _ alpha (by
                have hu : updateHead (rootTuple t k) h0 (env x) h0 = env y := by simp [updateHead, heq']
                dsimp only [evalTest]; rw [hu]; exact hse.2.2 y)) hrt)
        . intro hne
          exact blockBranch_reach_true hA hk (res := false) t hmv
            (blockBranch_reach_false hA hk (res := false) t
              (blockTest_reach_false (.peb h0 y) t _ alpha (fun hm => by
                simp only [evalTest, updateHead, ite_true] at hm
                exact hne ((mem_stack_iff_eq hse.1 (hse.2.2 y)).mp hm)))
              (blockNeg_reach t hrt)))
  | n, .edg j x y, _ =>
    let h0 : Fin k := Fin.mk 0 hk
    let toRt := moveHeadToRoot (P := n) hA hk h0
    let stepJ := branchOnLabel (P := n) hA hk h0 (fun sigma =>
      if _ : j.val < A.rank sigma then blockAnd hA hk (blockOp (.down h0 j)) (blockTest (.peb h0 y))
      else blockConst false)
    let B := blockAnd hA hk (moveHeadToPebble hA hk h0 x)
      (blockBranch hA hk stepJ toRt (blockNeg toRt))
    have hStepWF : stepJ.DetWF n := by
      apply branchOnLabel_detWF hA hk h0 _ n; intro sigma
      by_cases hj : j.val < A.rank sigma
      . simp only [hj, dite_true]
        exact blockAnd_detWF hA hk (blockOp_detWF _ n trivial) (blockTest_detWF _ n)
      . simp only [hj, dite_false]; exact blockConst_detWF false n
    DetFormulaAut.mk n (Nat.le_refl n) B
      (blockAnd_detWF hA hk (moveHeadToPebble_detWF hA hk h0 x n)
        (blockBranch_detWF hA hk hStepWF
          (moveHeadToRoot_detWF hA hk h0 n) (blockNeg_detWF (moveHeadToRoot_detWF hA hk h0 n))))
      (fun t env alpha hse => by
        have hmv := moveHeadToPebble_reach hA hk h0 x t (rootTuple t k) alpha hse.1 (hse.2.2 x)
        let uX := updateHead (rootTuple t k) h0 (env x)
        have hlbl : nodeLabel t (uX h0) = nodeLabel t (env x) := by simp [uX, updateHead]
        constructor
        . intro his
          have hch := (childNode?_eq_some_iff t (env x) (env y) j).mpr his
          have hjlt : j.val < A.rank (nodeLabel t (uX h0)) := by
            rw [hlbl]; exact (childNode?_isSome_iff t (env x) j).mp (Exists.intro (env y) hch)
          have hdown := blockOp_reach_down (P := n) h0 j t uX alpha (ch := env y)
            (by simp only [uX, updateHead, ite_true]; exact hch)
          rw [updateHead_twice] at hdown
          have hstep : Reach stepJ.toNPWA t (Config.mk stepJ.entry uX alpha)
              (Config.mk stepJ.exitT (updateHead (rootTuple t k) h0 (env y)) alpha) := by
            apply branchOnLabel_reach hA hk h0 _ t uX _ alpha alpha true
            dsimp only
            refine dite_true_motive hjlt (fun Bl : Block A k n =>
              Reach Bl.toNPWA t (Config.mk Bl.entry uX alpha)
                (Config.mk Bl.exitT (updateHead (rootTuple t k) h0 (env y)) alpha)) ?_
            exact blockBranch_reach_true hA hk (res := true) t hdown
              (blockTest_reach_true (.peb h0 y) t _ alpha (by simp [evalTest, updateHead, hse.2.2 y]))
          have hrt := moveHeadToRoot_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 (env y)) alpha
          rw [updateHead_rootTuple_reset] at hrt
          exact blockBranch_reach_true hA hk (res := true) t hmv
            (blockBranch_reach_true hA hk (res := true) t hstep hrt)
        . intro hnis
          by_cases hjlt : j.val < A.rank (nodeLabel t (env x))
          . cases (childNode?_isSome_iff t (env x) j).mpr hjlt with | intro ch hch =>
              have hjlt' : j.val < A.rank (nodeLabel t (uX h0)) := by rw [hlbl]; exact hjlt
              have hne : Not (ch = env y) := fun heq => by
                rw [heq] at hch; exact hnis ((childNode?_eq_some_iff t (env x) (env y) j).mp hch)
              have hdown := blockOp_reach_down (P := n) h0 j t uX alpha (ch := ch)
                (by simp only [uX, updateHead, ite_true]; exact hch)
              rw [updateHead_twice] at hdown
              have hstep : Reach stepJ.toNPWA t (Config.mk stepJ.entry uX alpha)
                  (Config.mk stepJ.exitF (updateHead (rootTuple t k) h0 ch) alpha) := by
                apply branchOnLabel_reach hA hk h0 _ t uX _ alpha alpha false
                dsimp only
                refine dite_true_motive hjlt' (fun Bl : Block A k n =>
                  Reach Bl.toNPWA t (Config.mk Bl.entry uX alpha)
                    (Config.mk Bl.exitF (updateHead (rootTuple t k) h0 ch) alpha)) ?_
                exact blockBranch_reach_true hA hk (res := false) t hdown
                  (blockTest_reach_false (.peb h0 y) t _ alpha (fun hm => by
                    simp only [evalTest, updateHead, ite_true] at hm
                    exact hne ((mem_stack_iff_eq hse.1 (hse.2.2 y)).mp hm)))
              have hrt := moveHeadToRoot_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 ch) alpha
              rw [updateHead_rootTuple_reset] at hrt
              exact blockBranch_reach_true hA hk (res := false) t hmv
                (blockBranch_reach_false hA hk (res := false) t hstep (blockNeg_reach t hrt))
          . have hjlt' : Not (j.val < A.rank (nodeLabel t (uX h0))) := by rw [hlbl]; exact hjlt
            have hstep : Reach stepJ.toNPWA t (Config.mk stepJ.entry uX alpha)
                (Config.mk stepJ.exitF uX alpha) := by
              apply branchOnLabel_reach hA hk h0 _ t uX uX alpha alpha false
              dsimp only
              exact dite_false_motive hjlt' (fun Bl : Block A k n =>
                Reach Bl.toNPWA t (Config.mk Bl.entry uX alpha) (Config.mk Bl.exitF uX alpha)) (RTC.refl _)
            have hrt := moveHeadToRoot_reach (P := n) hA hk h0 t uX alpha
            rw [updateHead_rootTuple_reset] at hrt
            exact blockBranch_reach_true hA hk (res := false) t hmv
              (blockBranch_reach_false hA hk (res := false) t hstep (blockNeg_reach t hrt)))
  | n, .anc x y, _ =>
    let h0 : Fin k := Fin.mk 0 hk
    let toRt := moveHeadToRoot (P := n) hA hk h0
    let upStep := blockAnd hA hk (blockNeg (isRootBlock hA hk h0)) (blockOp (.up h0))
    let loop := blockLoop2 hA hk (blockTest (.peb h0 x)) upStep
    let B := blockAnd hA hk (moveHeadToPebble hA hk h0 y)
      (blockBranch hA hk loop toRt (blockNeg toRt))
    DetFormulaAut.mk n (Nat.le_refl n) B
      (blockAnd_detWF hA hk (moveHeadToPebble_detWF hA hk h0 y n)
        (blockBranch_detWF hA hk
          (blockLoop2_detWF hA hk (blockTest_detWF _ n)
            (blockAnd_detWF hA hk (blockNeg_detWF (isRootBlock_detWF hA hk h0 n))
              (blockOp_detWF (.up h0) n trivial)))
          (moveHeadToRoot_detWF hA hk h0 n) (blockNeg_detWF (moveHeadToRoot_detWF hA hk h0 n))))
      (fun t env alpha hse => by
        have hloop : forall (d : Nat) (w : Node t), w.val.length = d ->
            (IsAncestor t (env x) w ->
              Reach loop.toNPWA t (Config.mk loop.entry (updateHead (rootTuple t k) h0 w) alpha)
                (Config.mk loop.exitT (updateHead (rootTuple t k) h0 (env x)) alpha)) /\
            (Not (IsAncestor t (env x) w) ->
              Reach loop.toNPWA t (Config.mk loop.entry (updateHead (rootTuple t k) h0 w) alpha)
                (Config.mk loop.exitF (rootTuple t k) alpha)) := by
          intro d; induction d with
          | zero =>
            intro w hlen
            have hrt : w = rootNode t := Node.ext ((List.eq_nil_of_length_eq_zero hlen).trans (rootNode_val t).symm)
            have huRt : updateHead (rootTuple t k) h0 w = rootTuple t k := by
              rw [hrt]; exact funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]
            have hchkRt := isRootBlock_reach (P := n) hA hk h0 t (rootTuple t k) alpha
            simp only [rootTuple, ite_true] at hchkRt
            constructor
            . intro hanc
              have heq : w = env x := (isAncestor_antisymm hanc (by rw [hrt]; exact rootNode_isAncestor t _)).symm
              rw [<- heq]
              exact (blockLoop2_steps hA hk t (u2 := updateHead (rootTuple t k) h0 w) (a2 := alpha)).1
                (blockTest_reach_true (.peb h0 x) t _ alpha (by
                  have hu : updateHead (rootTuple t k) h0 w h0 = env x := by simp [updateHead, heq]
                  dsimp only [evalTest]; rw [hu]; exact hse.2.2 x))
            . intro hnanc
              have hne : Not (w = env x) := fun heq => hnanc (by rw [heq]; exact isAncestor_refl t _)
              have hupF : Reach upStep.toNPWA t (Config.mk upStep.entry (updateHead (rootTuple t k) h0 w) alpha)
                  (Config.mk upStep.exitF (rootTuple t k) alpha) := by
                rw [huRt]
                exact blockBranch_reach_false hA hk (res := false) t (blockNeg_reach t hchkRt) (RTC.refl _)
              exact (blockLoop2_steps hA hk t).2.2
                (blockTest_reach_false (.peb h0 x) t _ alpha (fun hm => by
                  simp only [evalTest, updateHead, ite_true] at hm
                  exact hne ((mem_stack_iff_eq hse.1 (hse.2.2 x)).mp hm))) hupF
          | succ d' ih =>
            intro w hlen
            have hnotRt : Not (w = rootNode t) := fun hrt => by
              have : w.val.length = 0 := by rw [hrt, rootNode_val]; rfl
              omega
            cases hp : parentNode? t w with
            | none => exact absurd ((parentNode?_eq_none_iff t w).mp hp) hnotRt
            | some par =>
              cases (parentNode?_eq_some_iff t w par).mp hp with | intro j his =>
                have hparLen : par.val.length = d' := by
                  have h2 := congrArg List.length his
                  simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega
                have hup : Reach upStep.toNPWA t (Config.mk upStep.entry (updateHead (rootTuple t k) h0 w) alpha)
                    (Config.mk upStep.exitT (updateHead (rootTuple t k) h0 par) alpha) := by
                  have hchk := isRootBlock_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha
                  simp only [updateHead, ite_true, hnotRt, ite_false] at hchk
                  have hop := blockOp_reach_up (P := n) h0 t (updateHead (rootTuple t k) h0 w) alpha (par := par)
                    (by simp [updateHead, hp])
                  rw [updateHead_twice] at hop
                  exact blockBranch_reach_true hA hk (res := true) t (blockNeg_reach t hchk) hop
                constructor
                . intro hanc
                  by_cases hwx : w = env x
                  . rw [<- hwx]
                    exact (blockLoop2_steps hA hk t (u2 := updateHead (rootTuple t k) h0 w) (a2 := alpha)).1
                      (blockTest_reach_true (.peb h0 x) t _ alpha (by simp [evalTest, updateHead, hwx, hse.2.2 x]))
                  . exact RTC.trans ((blockLoop2_steps hA hk t).2.1
                      (blockTest_reach_false (.peb h0 x) t _ alpha (fun hm => by
                        simp only [evalTest, updateHead, ite_true] at hm
                        exact hwx ((mem_stack_iff_eq hse.1 (hse.2.2 x)).mp hm))) hup)
                      ((ih par hparLen).1 ((isAncestor_parent_iff his hwx).mp hanc))
                . intro hnanc
                  have hwx : Not (w = env x) := fun heq => hnanc (by rw [heq]; exact isAncestor_refl t _)
                  have hnp : Not (IsAncestor t (env x) par) := fun h => hnanc ((isAncestor_parent_iff his hwx).mpr h)
                  exact RTC.trans ((blockLoop2_steps hA hk t).2.1
                    (blockTest_reach_false (.peb h0 x) t _ alpha (fun hm => by
                      simp only [evalTest, updateHead, ite_true] at hm
                      exact hwx ((mem_stack_iff_eq hse.1 (hse.2.2 x)).mp hm))) hup)
                    ((ih par hparLen).2 hnp)
        have hmv := moveHeadToPebble_reach hA hk h0 y t (rootTuple t k) alpha hse.1 (hse.2.2 y)
        have hl := hloop (env y).val.length (env y) rfl
        have hrtX := moveHeadToRoot_reach (P := n) hA hk h0 t (updateHead (rootTuple t k) h0 (env x)) alpha
        rw [updateHead_rootTuple_reset] at hrtX
        have hrt0 := moveHeadToRoot_reach (P := n) hA hk h0 t (rootTuple t k) alpha
        rw [show updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k from
          funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]] at hrt0
        exact And.intro
          (fun hanc => blockBranch_reach_true hA hk (res := true) t hmv
            (blockBranch_reach_true hA hk (res := true) t (hl.1 hanc) hrtX))
          (fun hnanc => blockBranch_reach_true hA hk (res := false) t hmv
            (blockBranch_reach_false hA hk (res := false) t (hl.2 hnanc) (blockNeg_reach t hrt0))))
  | _, .neg phi, hdtc =>
    let D1 := compileDTC hA hk phi hdtc
    DetFormulaAut.mk D1.numPebbles D1.hle (blockNeg D1.blk) (blockNeg_detWF D1.detWF)
      (fun t env alpha hse =>
        let hs := D1.spec t env alpha hse
        And.intro (fun hn => blockNeg_reach t (hs.2 hn))
          (fun hnn => blockNeg_reach t (hs.1 (Classical.byContradiction hnn))))
  | _, .conj phi psi, hdtc =>
    let D1 := compileDTC hA hk phi hdtc.1
    let D2 := compileDTC hA hk psi hdtc.2
    let P := Nat.max D1.numPebbles D2.numPebbles
    let L1 := liftDetAut D1 P (Nat.le_max_left _ _)
    let L2 := liftDetAut D2 P (Nat.le_max_right _ _)
    DetFormulaAut.mk P L1.hle (blockAnd hA hk L1.blk L2.blk) (blockAnd_detWF hA hk L1.detWF L2.detWF)
      (fun t env alpha hse => by
        have h1 := L1.spec t env alpha hse
        have h2 := L2.spec t env alpha hse
        constructor
        . intro hp; exact blockBranch_reach_true hA hk (res := true) t (h1.1 hp.1) (h2.1 hp.2)
        . intro hnp
          cases Classical.em (evalFormula t phi env) with
          | inl hp1 =>
            exact blockBranch_reach_true hA hk (res := false) t (h1.1 hp1) (h2.2 (fun hp2 => hnp (And.intro hp1 hp2)))
          | inr hnp1 => exact blockBranch_reach_false hA hk (res := false) t (h1.2 hnp1) (RTC.refl _))
  | _, .disj phi psi, hdtc =>
    let D1 := compileDTC hA hk phi hdtc.1
    let D2 := compileDTC hA hk psi hdtc.2
    let P := Nat.max D1.numPebbles D2.numPebbles
    let L1 := liftDetAut D1 P (Nat.le_max_left _ _)
    let L2 := liftDetAut D2 P (Nat.le_max_right _ _)
    DetFormulaAut.mk P L1.hle (blockOr hA hk L1.blk L2.blk) (blockOr_detWF hA hk L1.detWF L2.detWF)
      (fun t env alpha hse => by
        have h1 := L1.spec t env alpha hse
        have h2 := L2.spec t env alpha hse
        constructor
        . intro hp
          cases Classical.em (evalFormula t phi env) with
          | inl hp1 => exact blockBranch_reach_true hA hk (res := true) t (h1.1 hp1) (RTC.refl _)
          | inr hnp1 =>
            cases hp with
            | inl hp1 => exact absurd hp1 hnp1
            | inr hp2 => exact blockBranch_reach_false hA hk (res := true) t (h1.2 hnp1) (h2.1 hp2)
        . intro hnp
          exact blockBranch_reach_false hA hk (res := false) t (h1.2 (fun h => hnp (Or.inl h)))
            (h2.2 (fun h => hnp (Or.inr h))))
  | n, .ex phi, hdtc =>
    let D1 := compileDTC hA hk phi hdtc
    DetFormulaAut.mk D1.numPebbles (Nat.le_trans (Nat.le_succ n) D1.hle)
      (exScanBlock hA hk D1.hle D1.blk) (exScanBlock_detWF hA hk D1.hle D1.detWF)
      (fun t env alpha hse => by
        have hscan := exScanBlock_reach hA hk D1.hle t env alpha hse
          (fun w => evalFormula t phi (snocEnv env w)) (fun w => by
            have hse' : StackEnv D1.hle (snocEnv env w) (Prod.mk (Fin.mk n D1.hle) w :: alpha) := by
              have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := Fin.mk n D1.hle) (Nat.le_refl n)
              refine And.intro (by
                unfold StackNodup; simp only [List.map_cons, List.nodup_cons]; exact And.intro hnot hse.1)
                (And.intro (fun p nd hm => by
                  cases List.mem_cons.mp hm with
                  | inl hh => rw [(Prod.mk.inj hh).1]; exact Nat.lt_succ_self n
                  | inr ht => exact Nat.lt_succ_of_lt (hse.2.1 p nd ht)) (fun i => by
                  unfold snocEnv
                  by_cases hi : i.val < n
                  . simp only [hi, dite_true]; exact List.Mem.tail _ (hse.2.2 (Fin.mk i.val hi))
                  . simp only [hi, dite_false]
                    have heq : Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt D1.hle) = Fin.mk n D1.hle :=
                      Fin.ext (by dsimp only; have := i.isLt; omega)
                    rw [heq]; exact List.Mem.head _))
            exact D1.spec t (snocEnv env w) _ hse')
        exact And.intro hscan.1 (fun hnex => hscan.2 (fun w hw => hnex (Exists.intro w hw))))
  | n, .all phi, hdtc =>
    let D1 := compileDTC hA hk phi hdtc
    DetFormulaAut.mk D1.numPebbles (Nat.le_trans (Nat.le_succ n) D1.hle)
      (blockNeg (exScanBlock hA hk D1.hle (blockNeg D1.blk)))
      (blockNeg_detWF (exScanBlock_detWF hA hk D1.hle (blockNeg_detWF D1.detWF)))
      (fun t env alpha hse => by
        have hscan := exScanBlock_reach hA hk D1.hle t env alpha hse
          (fun w => Not (evalFormula t phi (snocEnv env w))) (fun w => by
            have hse' : StackEnv D1.hle (snocEnv env w) (Prod.mk (Fin.mk n D1.hle) w :: alpha) := by
              have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := Fin.mk n D1.hle) (Nat.le_refl n)
              refine And.intro (by
                unfold StackNodup; simp only [List.map_cons, List.nodup_cons]; exact And.intro hnot hse.1)
                (And.intro (fun p nd hm => by
                  cases List.mem_cons.mp hm with
                  | inl hh => rw [(Prod.mk.inj hh).1]; exact Nat.lt_succ_self n
                  | inr ht => exact Nat.lt_succ_of_lt (hse.2.1 p nd ht)) (fun i => by
                  unfold snocEnv
                  by_cases hi : i.val < n
                  . simp only [hi, dite_true]; exact List.Mem.tail _ (hse.2.2 (Fin.mk i.val hi))
                  . simp only [hi, dite_false]
                    have heq : Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt D1.hle) = Fin.mk n D1.hle :=
                      Fin.ext (by dsimp only; have := i.isLt; omega)
                    rw [heq]; exact List.Mem.head _))
            have hs := D1.spec t (snocEnv env w) _ hse'
            exact And.intro (fun hnp => blockNeg_reach t (hs.2 hnp))
              (fun hnnp => blockNeg_reach t (hs.1 (Classical.byContradiction hnnp))))
        constructor
        . intro hall; exact blockNeg_reach t (hscan.2 (fun w hn => hn (hall w)))
        . intro hnall
          have hex : Exists fun w : Node t => Not (evalFormula t phi (snocEnv env w)) :=
            Classical.byContradiction fun hne =>
              hnall fun w => Classical.byContradiction fun hnw => hne (Exists.intro w hnw)
          exact blockNeg_reach t (hscan.1 hex))
  | _, .tc phi u v, hdtc =>
    compileTCDet hA hk (compileDTC hA hk phi hdtc.1) hdtc.2 u v

/-- Trivial 1-state 0-pebble deterministic automaton used when `A.numSyms = 0` (`RankedTree A` empty). -/
def emptyAlphaDetNPWA (A : RankedAlphabet) (k : Nat) : NPWA A k :=
  NPWA.mk 1 0 (Fin.mk 0 (by decide)) (fun _ => false) []

/-- Lemma 4.1 (Engelfriet-Hoogeboom 2007, Section 4, pp. 8-10): every closed `FO+DTC^k` formula
(`k >= 1`) is decided by a deterministic, always-halting `k`-head nested-pebble automaton. -/
theorem lemma4_1_foDTC_alwaysHalts {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (phi : Formula A k 0) (hdtc : IsDTC phi) :
    Exists fun M : NPWA A k =>
      M.IsDet /\ AlwaysHalts M /\ forall t : RankedTree A, Accepts M t <-> FormulaLang phi t := by
  by_cases hA : 0 < A.numSyms
  . let D := compileDTC hA hk phi hdtc
    refine Exists.intro D.blk.toNPWA (And.intro D.detWF.2 (And.intro ?_ ?_))
    . intro t
      have hse0 : StackEnv D.hle (emptyEnv (alpha := Node t)) ([] : PebStack t D.numPebbles) :=
        And.intro List.nodup_nil (And.intro (fun _ _ hm => by cases hm) (fun i => Fin.elim0 i))
      have hs := D.spec t emptyEnv [] hse0
      cases Classical.em (FormulaLang phi t) with
      | inl hp =>
        exact Exists.intro (Config.mk D.blk.exitT (rootTuple t k) [])
          (And.intro (hs.1 hp) (And.intro (Block.isHalting_of_noOutgoing t D.detWF.1.2.1) (And.intro rfl rfl)))
      | inr hnp =>
        exact Exists.intro (Config.mk D.blk.exitF (rootTuple t k) [])
          (And.intro (hs.2 hnp) (And.intro (Block.isHalting_of_noOutgoing t D.detWF.1.2.2.1) (And.intro rfl rfl)))
    . intro t
      have hse0 : StackEnv D.hle (emptyEnv (alpha := Node t)) ([] : PebStack t D.numPebbles) :=
        And.intro List.nodup_nil (And.intro (fun _ _ hm => by cases hm) (fun i => Fin.elim0 i))
      have hs := D.spec t emptyEnv [] hse0
      constructor
      . intro hacc; cases hacc with | intro c hc =>
          cases Classical.em (FormulaLang phi t) with
          | inl hp => exact hp
          | inr hnp =>
            have hcf := reach_halting_unique (M := D.blk.toNPWA) D.detWF.2 t hc.1 hc.2.1 (hs.2 hnp)
              (Block.isHalting_of_noOutgoing t D.detWF.1.2.2.1)
            have haccEq := hc.2.2.2.2; rw [hcf] at haccEq
            have : D.blk.exitF = D.blk.exitT := of_decide_eq_true haccEq
            exact False.elim (D.detWF.1.1 this.symm)
      . intro hp
        exact Exists.intro (Config.mk D.blk.exitT (rootTuple t k) [])
          (And.intro (hs.1 hp) (And.intro (Block.isHalting_of_noOutgoing t D.detWF.1.2.1)
            (And.intro rfl (And.intro rfl (decide_eq_true rfl)))))
  . refine Exists.intro (emptyAlphaDetNPWA A k)
      (And.intro (fun _ _ h => by cases h) (And.intro ?_ ?_))
    . intro t; exact Fin.elim0 (Fin.mk t.rootLabel.val (by have := t.rootLabel.isLt; omega))
    . intro t; exact Fin.elim0 (Fin.mk t.rootLabel.val (by have := t.rootLabel.isLt; omega))

/-- Lemma 4.1 language-class inclusion: `FO+DTC^k <= DPW_k A` for all `k >= 1`. -/
theorem lemma4_1_foDTC_subseteq_dpwkA {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InFODTC A k L) : InDPWkA A k L := by
  cases hL with | intro phi hphi =>
    cases lemma4_1_foDTC_alwaysHalts hk phi hphi.1 with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (fun t => (hM.2.2 t).trans (hphi.2 t)))

/-- Ranked alphabet with a single rank-`0` symbol (`maxRank = 0`), exercising empty `Fin A.maxRank`. -/
def singleNodeAlphabet : RankedAlphabet where
  -- Single nullary symbol.
  numSyms := 1
  -- Rank `0` for the sole symbol.
  rank := fun _ => 0

/-- `singleNodeAlphabet.maxRank = 0`. -/
theorem singleNodeAlphabet_maxRank : singleNodeAlphabet.maxRank = 0 := rfl

/-- The unique 1-node tree over `singleNodeAlphabet`. -/
def singleNodeTree : RankedTree singleNodeAlphabet :=
  leafTree (Fin.mk 0 (by decide)) rfl

/-- Aliased `FO+DTC^1` sentence `exists x, (tc(a, b) (a = b))(x, x)` exercising `u = v` aliasing
and `maxRank = 0` simultaneously. -/
def aliasedTCSentence : Formula singleNodeAlphabet 1 0 :=
  .ex (.tc (.eq (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide)))
    (fun _ => Fin.mk 0 (by decide)) (fun _ => Fin.mk 0 (by decide)))

/-- `aliasedTCSentence` belongs to `IsDTC`. -/
theorem aliasedTCSentence_isDTC : IsDTC aliasedTCSentence :=
  And.intro trivial (fun _ _ _ b1 b2 h1 h2 =>
    funext fun i => by
      have hi : i = Fin.mk 0 (by decide) := Fin.ext (by have := i.isLt; omega)
      subst hi; exact h1.symm.trans h2)

/-- Concrete witness: `lemma4_1_foDTC_alwaysHalts` yields a deterministic always-halting `DPW_1`
accepting `singleNodeTree` (`maxRank = 0`) for the aliased `tc` sentence `u = v`. -/
theorem lemma4_1_maxRank0_aliased_witness :
    singleNodeAlphabet.maxRank = 0 /\
    Exists fun M : NPWA singleNodeAlphabet 1 =>
      M.IsDet /\ AlwaysHalts M /\ Accepts M singleNodeTree := by
  refine And.intro singleNodeAlphabet_maxRank ?_
  cases lemma4_1_foDTC_alwaysHalts (Nat.le_refl 1) aliasedTCSentence aliasedTCSentence_isDTC with
  | intro M hM =>
    refine Exists.intro M (And.intro hM.1 (And.intro hM.2.1 ((hM.2.2 singleNodeTree).mpr ?_)))
    exact Exists.intro (rootNode singleNodeTree) (RTC.refl _)

/-! ## Section 2: Positive Nondeterministic Translation (`FO+posTC^k <= NPW_k A`) -/

/-- Any `ReachN` run starting at a state with `NoOutgoing` must take zero steps. -/
theorem reachN_from_noOutgoing_eq {A : RankedAlphabet} {k P : Nat} {B : Block A k P}
    {t : RankedTree A} {n : Nat} {q : Fin B.numStates} {u : Fin k -> Node t}
    {alpha : PebStack t P} {c2 : Config B.toNPWA t}
    (hno : B.NoOutgoing q) (hr : ReachN B.toNPWA t n (Config.mk q u alpha) c2) :
    c2 = Config.mk q u alpha := by
  cases hr with
  | zero _ => rfl
  | succ hst _ => exact False.elim (Block.isHalting_of_noOutgoing t hno _ hst)

/-- Extract head-tuple equality from a `Config` equality on a `Block`. -/
theorem config_heads_eq {A : RankedAlphabet} {k P : Nat} {B : Block A k P} {t : RankedTree A}
    {s1 s2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {a1 a2 : PebStack t P}
    (h : Config.mk (M := B.toNPWA) s1 u1 a1 = Config.mk (M := B.toNPWA) s2 u2 a2) : u1 = u2 :=
  congrArg Config.heads h

/-- Extract pebble-stack equality from a `Config` equality on a `Block`. -/
theorem config_stack_eq {A : RankedAlphabet} {k P : Nat} {B : Block A k P} {t : RankedTree A}
    {s1 s2 : Fin B.numStates} {u1 u2 : Fin k -> Node t} {a1 a2 : PebStack t P}
    (h : Config.mk (M := B.toNPWA) s1 u1 a1 = Config.mk (M := B.toNPWA) s2 u2 a2) : a1 = a2 :=
  congrArg Config.stack h

/-- Any `ReachN` run in `wireBlocks` from a wire source `s` to outer `exitT` begins with a wire step. -/
theorem wireBlocks_from_src_exitT_inv {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {Bs : Fin m -> Block A k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat} (hwf : forall r : Fin m, (Bs r).WF base)
    {t : RankedTree A} {n : Nat} {s : WireSrc m} {u u' : Fin k -> Node t} {alpha alpha' : PebStack t P}
    (hr : ReachN (wireBlocks hA hk m Bs wires).toNPWA t n
      (Config.mk (wireSrcState Bs s) u alpha)
      (Config.mk (wireBlocks hA hk m Bs wires).exitT u' alpha')) :
    Exists fun n' : Nat => n' < n /\
      Exists fun d : WireDst m => Membership.mem wires (Prod.mk s d) /\
        ReachN (wireBlocks hA hk m Bs wires).toNPWA t n'
          (Config.mk (wireDstState Bs d) u alpha)
          (Config.mk (wireBlocks hA hk m Bs wires).exitT u' alpha') := by
  generalize hc1 : Config.mk (M := (wireBlocks hA hk m Bs wires).toNPWA) (wireSrcState Bs s) u alpha = c1 at hr
  generalize hc2 : Config.mk (M := (wireBlocks hA hk m Bs wires).toNPWA)
      (wireBlocks hA hk m Bs wires).exitT u' alpha' = c2 at hr
  cases hr with
  | zero _ =>
    have hEq : (wireSrcState Bs s) = (wireBlocks hA hk m Bs wires).exitT :=
      congrArg Config.state (hc1.trans hc2.symm)
    have hv := congrArg Fin.val hEq
    cases s with
    | entryNode => dsimp only [wireSrcState, wireBlocks] at hv; omega
    | subExit r b =>
      cases b with
      | false =>
        dsimp only [wireSrcState, wireSubState, wireBlocks] at hv
        have := blockOffset_sub_le Bs r; have := (Bs r).exitF.isLt; omega
      | true =>
        dsimp only [wireSrcState, wireSubState, wireBlocks] at hv
        have := blockOffset_sub_le Bs r; have := (Bs r).exitT.isLt; omega
  | @succ n' _ cMid _ hst hrTail =>
    subst hc1; subst hc2
    cases wireBlocks_step_from_src_inv hA hk hwf hst with | intro d hd =>
      rw [hd.2] at hrTail
      exact Exists.intro n' (And.intro (Nat.lt_succ_self n') (Exists.intro d (And.intro hd.1 hrTail)))

/-- Any `ReachN` run in `wireBlocks` from sub-block `r`'s entry to outer `exitT` exits `r` via a wire. -/
theorem wireBlocks_from_sub_exitT_inv {A : RankedAlphabet} {k P m : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {Bs : Fin m -> Block A k P}
    {wires : List (Prod (WireSrc m) (WireDst m))} {base : Nat} (hwf : forall r : Fin m, (Bs r).WF base)
    (r : Fin m) {t : RankedTree A} {n : Nat} {u u' : Fin k -> Node t} {alpha alpha' : PebStack t P}
    (hr : ReachN (wireBlocks hA hk m Bs wires).toNPWA t n
      (Config.mk (wireSubState Bs r (Bs r).entry) u alpha)
      (Config.mk (wireBlocks hA hk m Bs wires).exitT u' alpha')) :
    Exists fun b : Bool => Exists fun uMid : Fin k -> Node t => Exists fun alphaMid : PebStack t P =>
      Exists fun n' : Nat => n' < n /\
        Reach (Bs r).toNPWA t (Config.mk (Bs r).entry u alpha)
          (Config.mk (if b then (Bs r).exitT else (Bs r).exitF) uMid alphaMid) /\
        Exists fun d : WireDst m => Membership.mem wires (Prod.mk (.subExit r b) d) /\
          ReachN (wireBlocks hA hk m Bs wires).toNPWA t n'
            (Config.mk (wireDstState Bs d) uMid alphaMid)
            (Config.mk (wireBlocks hA hk m Bs wires).exitT u' alpha') := by
  have hnotInt : forall q' : Fin (Bs r).numStates,
      (wireBlocks hA hk m Bs wires).exitT = wireSubState Bs r q' ->
      q' = (Bs r).exitT \/ q' = (Bs r).exitF := fun q' he => by
    have hv := congrArg Fin.val he; dsimp only [wireBlocks, wireSubState] at hv
    have := blockOffset_sub_le Bs r; have := q'.isLt; omega
  cases reachN_exit_slice (wireBlocks_closedSlice hA hk Bs wires r) t hr (Bs r).entry rfl hnotInt with
  | intro qExit hqExit =>
    cases hqExit.2 with | intro uMid huMid => cases huMid with | intro alphaMid hmid =>
      cases hmid with | intro n2 hn2 =>
        cases hqExit.1 with
        | inl ht =>
          subst ht
          cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .subExit r true) hn2.2.2 with | intro n' hn' =>
            exact Exists.intro true (Exists.intro uMid (Exists.intro alphaMid
              (Exists.intro n' (And.intro (Nat.lt_of_lt_of_le hn'.1 hn2.1) (And.intro hn2.2.1 hn'.2)))))
        | inr hf =>
          subst hf
          cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .subExit r false) hn2.2.2 with | intro n' hn' =>
            exact Exists.intro false (Exists.intro uMid (Exists.intro alphaMid
              (Exists.intro n' (And.intro (Nat.lt_of_lt_of_le hn'.1 hn2.1) (And.intro hn2.2.1 hn'.2)))))

/-- Wiring table for `blockSeqTOnly` (`exitF` exits are unwired dead ends). -/
def seqTOnlyWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Sequential composition on `exitT` only (`exitF` dead-ends so failing branches halt without accepting). -/
def blockSeqTOnly {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B0 B1 : Block A k P) : Block A k P :=
  wireBlocks hA hk 2 (fin2Vec B0 B1) seqTOnlyWires

/-- `blockSeqTOnly` preserves `WF`. -/
theorem blockSeqTOnly_wf {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (blockSeqTOnly hA hk B0 B1).WF base :=
  wireBlocks_wf hA hk (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution of `blockSeqTOnly`. -/
theorem blockSeqTOnly_fwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} (t : RankedTree A)
    {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P}
    (h0 : Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1))
    (h1 : Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2)) :
    Reach (blockSeqTOnly hA hk B0 B1).toNPWA t
      (Config.mk (blockSeqTOnly hA hk B0 B1).entry u0 a0)
      (Config.mk (blockSeqTOnly hA hk B0 B1).exitT u2 a2) := by
  let Bs := fin2Vec B0 B1
  exact RTC.step (wireBlocks_wireStep hA hk Bs seqTOnlyWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
    (by decide) t u0 a0)
    (RTC.trans (wireBlocks_embed hA hk Bs seqTOnlyWires (Fin.mk 0 (by decide)) t h0)
      (RTC.step (wireBlocks_wireStep hA hk Bs seqTOnlyWires (.subExit (Fin.mk 0 (by decide)) true)
          (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
        (RTC.step_right (wireBlocks_embed hA hk Bs seqTOnlyWires (Fin.mk 1 (by decide)) t h1)
          (wireBlocks_wireStep hA hk Bs seqTOnlyWires (.subExit (Fin.mk 1 (by decide)) true)
            (.outExit true) (by decide) t u2 a2))))

/-- Backward inversion of `blockSeqTOnly` on runs reaching `exitT`. -/
theorem blockSeqTOnly_bwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {t : RankedTree A}
    {u0 u2 : Fin k -> Node t} {a0 a2 : PebStack t P}
    (hr : Reach (blockSeqTOnly hA hk B0 B1).toNPWA t
      (Config.mk (blockSeqTOnly hA hk B0 B1).entry u0 a0)
      (Config.mk (blockSeqTOnly hA hk B0 B1).exitT u2 a2)) :
    Exists fun u1 : Fin k -> Node t => Exists fun a1 : PebStack t P =>
      Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) /\
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases reachN_of_reach hr with | intro n hn =>
    cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .entryNode) hn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [seqTOnlyWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2
          rw [hd0Eq] at hd0
          cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b0 hb0 =>
            cases hb0 with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
              cases ha1 with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1
                | inr hr1 => cases hr1 with
                  | inl he1 =>
                    have hb0t : b0 = true := by cases he1.1; rfl
                    have hd1Eq : d1 = .subEntry (Fin.mk 1 (by decide)) := he1.2
                    subst hb0t; rw [hd1Eq] at hd1
                    cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 1 (by decide)) hd1.2 with | intro b1 hb1 =>
                      cases hb1 with | intro uMid huMid => cases huMid with | intro aMid haMid =>
                        cases haMid with | intro n3 hn3 => cases hn3.2.2 with | intro d2 hd2 =>
                          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd2
                          cases hd2.1 with
                          | inl hc => cases hc.1
                          | inr hr2 => cases hr2 with
                            | inl hc => cases hc.1
                            | inr he2 =>
                              have hb1t : b1 = true := by cases he2.1; rfl
                              have hd2Eq : d2 = .outExit true := he2.2
                              subst hb1t; rw [hd2Eq] at hd2
                              have hEq := reachN_from_noOutgoing_eq (wireBlocks_wf hA hk hwf).2.1 hd2.2
                              have huEq : u2 = uMid := config_heads_eq hEq
                              have haEq : a2 = aMid := config_stack_eq hEq
                              rw [huEq, haEq]
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 hn3.2.1))
                  | inr hc => cases hc.1
        | inr hr0 => cases hr0 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for nondeterministic disjunction `blockNDetOr`. -/
def ndetOrWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk .entryNode (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.outExit true),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Nondeterministic disjunction combinator branching to `B0` or `B1` at `entry`. -/
def blockNDetOr {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (B0 B1 : Block A k P) : Block A k P :=
  wireBlocks hA hk 2 (fin2Vec B0 B1) ndetOrWires

/-- `blockNDetOr` preserves `WF`. -/
theorem blockNDetOr_wf {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (blockNDetOr hA hk B0 B1).WF base :=
  wireBlocks_wf hA hk (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution of `blockNDetOr` via either branch. -/
theorem blockNDetOr_fwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} (t : RankedTree A)
    {u0 u1 : Fin k -> Node t} {a0 a1 : PebStack t P} :
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach (blockNDetOr hA hk B0 B1).toNPWA t
        (Config.mk (blockNDetOr hA hk B0 B1).entry u0 a0)
        (Config.mk (blockNDetOr hA hk B0 B1).exitT u1 a1)) /\
    (Reach B1.toNPWA t (Config.mk B1.entry u0 a0) (Config.mk B1.exitT u1 a1) ->
      Reach (blockNDetOr hA hk B0 B1).toNPWA t
        (Config.mk (blockNDetOr hA hk B0 B1).entry u0 a0)
        (Config.mk (blockNDetOr hA hk B0 B1).exitT u1 a1)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h0
    exact RTC.step (wireBlocks_wireStep hA hk Bs ndetOrWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.step_right (wireBlocks_embed hA hk Bs ndetOrWires (Fin.mk 0 (by decide)) t h0)
        (wireBlocks_wireStep hA hk Bs ndetOrWires (.subExit (Fin.mk 0 (by decide)) true) (.outExit true)
          (by decide) t u1 a1))
  . intro h1
    exact RTC.step (wireBlocks_wireStep hA hk Bs ndetOrWires .entryNode (.subEntry (Fin.mk 1 (by decide)))
      (by decide) t u0 a0)
      (RTC.step_right (wireBlocks_embed hA hk Bs ndetOrWires (Fin.mk 1 (by decide)) t h1)
        (wireBlocks_wireStep hA hk Bs ndetOrWires (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)
          (by decide) t u1 a1))

/-- Backward inversion of `blockNDetOr` on runs reaching `exitT`. -/
theorem blockNDetOr_bwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {t : RankedTree A}
    {u0 u1 : Fin k -> Node t} {a0 a1 : PebStack t P}
    (hr : Reach (blockNDetOr hA hk B0 B1).toNPWA t
      (Config.mk (blockNDetOr hA hk B0 B1).entry u0 a0)
      (Config.mk (blockNDetOr hA hk B0 B1).exitT u1 a1)) :
    Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) \/
    Reach B1.toNPWA t (Config.mk B1.entry u0 a0) (Config.mk B1.exitT u1 a1) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases reachN_of_reach hr with | intro n hn =>
    cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .entryNode) hn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [ndetOrWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
          cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b hb =>
            cases hb with | intro uM huM => cases huM with | intro aM haM =>
              cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                  | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                    | inl he1 =>
                      have hbt : b = true := by cases he1.1; rfl
                      have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                      have hEq := reachN_from_noOutgoing_eq (wireBlocks_wf hA hk hwf).2.1 hd1.2
                      rw [config_heads_eq hEq, config_stack_eq hEq]; exact Or.inl hn2.2.1
                    | inr hc => cases hc.1
        | inr hr0 => cases hr0 with
          | inl he =>
            have hd0Eq : d0 = .subEntry (Fin.mk 1 (by decide)) := he.2; rw [hd0Eq] at hd0
            cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 1 (by decide)) hd0.2 with | intro b hb =>
              cases hb with | intro uM huM => cases huM with | intro aM haM =>
                cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                  cases hd1.1 with
                  | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                    | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                      | inl hc => cases hc.1 | inr he1 =>
                        have hbt : b = true := by cases he1.1; rfl
                        have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                        have hEq := reachN_from_noOutgoing_eq (wireBlocks_wf hA hk hwf).2.1 hd1.2
                        rw [config_heads_eq hEq, config_stack_eq hEq]; exact Or.inr hn2.2.1
          | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for nondeterministic iteration `blockNDetLoop`. -/
def ndetLoopWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk .entryNode (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)]

/-- Nondeterministic iteration combinator: execute `Bstep` zero or more times, then `Bdone`. -/
def blockNDetLoop {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bstep Bdone : Block A k P) : Block A k P :=
  wireBlocks hA hk 2 (fin2Vec Bstep Bdone) ndetLoopWires

/-- `blockNDetLoop` preserves `WF`. -/
theorem blockNDetLoop_wf {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (blockNDetLoop hA hk B0 B1).WF base :=
  wireBlocks_wf hA hk (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward execution rules of `blockNDetLoop`. -/
theorem blockNDetLoop_fwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} (t : RankedTree A)
    {u0 u1 u2 : Fin k -> Node t} {a0 a1 a2 : PebStack t P} :
    (Reach B1.toNPWA t (Config.mk B1.entry u0 a0) (Config.mk B1.exitT u1 a1) ->
      Reach (blockNDetLoop hA hk B0 B1).toNPWA t
        (Config.mk (blockNDetLoop hA hk B0 B1).entry u0 a0)
        (Config.mk (blockNDetLoop hA hk B0 B1).exitT u1 a1)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach (blockNDetLoop hA hk B0 B1).toNPWA t
        (Config.mk (blockNDetLoop hA hk B0 B1).entry u1 a1)
        (Config.mk (blockNDetLoop hA hk B0 B1).exitT u2 a2) ->
      Reach (blockNDetLoop hA hk B0 B1).toNPWA t
        (Config.mk (blockNDetLoop hA hk B0 B1).entry u0 a0)
        (Config.mk (blockNDetLoop hA hk B0 B1).exitT u2 a2)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h1
    exact RTC.step (wireBlocks_wireStep hA hk Bs ndetLoopWires .entryNode (.subEntry (Fin.mk 1 (by decide)))
      (by decide) t u0 a0)
      (RTC.step_right (wireBlocks_embed hA hk Bs ndetLoopWires (Fin.mk 1 (by decide)) t h1)
        (wireBlocks_wireStep hA hk Bs ndetLoopWires (.subExit (Fin.mk 1 (by decide)) true) (.outExit true)
          (by decide) t u1 a1))
  . intro h0 hr
    exact RTC.step (wireBlocks_wireStep hA hk Bs ndetLoopWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs ndetLoopWires (Fin.mk 0 (by decide)) t h0)
        (RTC.step (wireBlocks_wireStep hA hk Bs ndetLoopWires (.subExit (Fin.mk 0 (by decide)) true) .entryNode
          (by decide) t u1 a1) hr))

/-- Backward inversion of `blockNDetLoop`: every run reaching `exitT` unwinds into an `RTC` of
`Bstep` iterations followed by a single `Bdone` run. -/
theorem blockNDetLoop_bwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {t : RankedTree A}
    {u0 u2 : Fin k -> Node t} {a0 a2 : PebStack t P}
    (hr : Reach (blockNDetLoop hA hk B0 B1).toNPWA t
      (Config.mk (blockNDetLoop hA hk B0 B1).entry u0 a0)
      (Config.mk (blockNDetLoop hA hk B0 B1).exitT u2 a2)) :
    Exists fun u1 : Fin k -> Node t => Exists fun a1 : PebStack t P =>
      RTC (fun p q : Prod (Fin k -> Node t) (PebStack t P) =>
        Reach B0.toNPWA t (Config.mk B0.entry p.1 p.2) (Config.mk B0.exitT q.1 q.2))
        (Prod.mk u0 a0) (Prod.mk u1 a1) /\
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  suffices forall (bound n : Nat) (u : Fin k -> Node t) (a : PebStack t P), n <= bound ->
      ReachN (blockNDetLoop hA hk B0 B1).toNPWA t n
        (Config.mk (blockNDetLoop hA hk B0 B1).entry u a)
        (Config.mk (blockNDetLoop hA hk B0 B1).exitT u2 a2) ->
      Exists fun u1 : Fin k -> Node t => Exists fun a1 : PebStack t P =>
        RTC (fun p q : Prod (Fin k -> Node t) (PebStack t P) =>
          Reach B0.toNPWA t (Config.mk B0.entry p.1 p.2) (Config.mk B0.exitT q.1 q.2))
          (Prod.mk u a) (Prod.mk u1 a1) /\
        Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) by
    cases reachN_of_reach hr with | intro n hn => exact this n n u0 a0 (Nat.le_refl n) hn
  intro bound; induction bound with
  | zero =>
    intro n u a hle hrn
    cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .entryNode) hrn with | intro n1 hn1 => omega
  | succ b' ih =>
    intro n u a hle hrn
    cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .entryNode) hrn with | intro n1 hn1 =>
      cases hn1.2 with | intro d0 hd0 =>
        simp only [ndetLoopWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
        cases hd0.1 with
        | inl he =>
          have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
          cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b hb =>
            cases hb with | intro uM huM => cases huM with | intro aM haM =>
              cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                cases hd1.1 with
                | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                  | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                    | inl he1 =>
                      have hbt : b = true := by cases he1.1; rfl
                      have hd1Eq : d1 = .entryNode := he1.2; subst hbt; rw [hd1Eq] at hd1
                      cases ih n2 uM aM (by omega) hd1.2 with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
                        exact Exists.intro u1 (Exists.intro a1
                          (And.intro (RTC.step (y := Prod.mk uM aM) hn2.2.1 ha1.1) ha1.2))
                    | inr hc => cases hc.1
        | inr hr0 => cases hr0 with
          | inl he =>
            have hd0Eq : d0 = .subEntry (Fin.mk 1 (by decide)) := he.2; rw [hd0Eq] at hd0
            cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 1 (by decide)) hd0.2 with | intro b hb =>
              cases hb with | intro uM huM => cases huM with | intro aM haM =>
                cases haM with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
                  cases hd1.1 with
                  | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                    | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                      | inl hc => cases hc.1 | inr he1 =>
                        have hbt : b = true := by cases he1.1; rfl
                        have hd1Eq : d1 = .outExit true := he1.2; subst hbt; rw [hd1Eq] at hd1
                        have hEq := reachN_from_noOutgoing_eq (wireBlocks_wf hA hk hwf).2.1 hd1.2
                        rw [config_heads_eq hEq, config_stack_eq hEq]
                        exact Exists.intro u (Exists.intro a (And.intro (RTC.refl _) hn2.2.1))
          | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc => cases hc.1

/-- Wiring table for universal preorder scan `blockAllScan` (`Bcheck.exitF` is unwired). -/
def allScanWires : List (Prod (WireSrc 2) (WireDst 2)) :=
  [Prod.mk .entryNode (.subEntry (Fin.mk 0 (by decide))),
   Prod.mk (.subExit (Fin.mk 0 (by decide)) true) (.subEntry (Fin.mk 1 (by decide))),
   Prod.mk (.subExit (Fin.mk 1 (by decide)) true) .entryNode,
   Prod.mk (.subExit (Fin.mk 1 (by decide)) false) (.outExit true)]

/-- Universal scan combinator: run `Bcheck`; on `exitT` run `Badv` (`exitT` loops, `exitF` accepts). -/
def blockAllScan {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) (Bcheck Badv : Block A k P) : Block A k P :=
  wireBlocks hA hk 2 (fin2Vec Bcheck Badv) allScanWires

/-- `blockAllScan` preserves `WF`. -/
theorem blockAllScan_wf {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) : (blockAllScan hA hk B0 B1).WF base :=
  wireBlocks_wf hA hk (fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega)

/-- Forward step rules of `blockAllScan`. -/
theorem blockAllScan_fwd {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} (t : RankedTree A)
    {u0 u1 u2 u3 : Fin k -> Node t} {a0 a1 a2 a3 : PebStack t P} :
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitF u2 a2) ->
      Reach (blockAllScan hA hk B0 B1).toNPWA t
        (Config.mk (blockAllScan hA hk B0 B1).entry u0 a0)
        (Config.mk (blockAllScan hA hk B0 B1).exitT u2 a2)) /\
    (Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) ->
      Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) ->
      Reach (blockAllScan hA hk B0 B1).toNPWA t
        (Config.mk (blockAllScan hA hk B0 B1).entry u2 a2)
        (Config.mk (blockAllScan hA hk B0 B1).exitT u3 a3) ->
      Reach (blockAllScan hA hk B0 B1).toNPWA t
        (Config.mk (blockAllScan hA hk B0 B1).entry u0 a0)
        (Config.mk (blockAllScan hA hk B0 B1).exitT u3 a3)) := by
  let Bs := fin2Vec B0 B1
  constructor
  . intro h0 h1
    exact RTC.step (wireBlocks_wireStep hA hk Bs allScanWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs allScanWires (Fin.mk 0 (by decide)) t h0)
        (RTC.step (wireBlocks_wireStep hA hk Bs allScanWires (.subExit (Fin.mk 0 (by decide)) true)
            (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.step_right (wireBlocks_embed hA hk Bs allScanWires (Fin.mk 1 (by decide)) t h1)
            (wireBlocks_wireStep hA hk Bs allScanWires (.subExit (Fin.mk 1 (by decide)) false)
              (.outExit true) (by decide) t u2 a2))))
  . intro h0 h1 hr
    exact RTC.step (wireBlocks_wireStep hA hk Bs allScanWires .entryNode (.subEntry (Fin.mk 0 (by decide)))
      (by decide) t u0 a0)
      (RTC.trans (wireBlocks_embed hA hk Bs allScanWires (Fin.mk 0 (by decide)) t h0)
        (RTC.step (wireBlocks_wireStep hA hk Bs allScanWires (.subExit (Fin.mk 0 (by decide)) true)
            (.subEntry (Fin.mk 1 (by decide))) (by decide) t u1 a1)
          (RTC.trans (wireBlocks_embed hA hk Bs allScanWires (Fin.mk 1 (by decide)) t h1)
            (RTC.step (wireBlocks_wireStep hA hk Bs allScanWires (.subExit (Fin.mk 1 (by decide)) true)
              .entryNode (by decide) t u2 a2) hr))))

/-- One-iteration backward inversion for `blockAllScan` on step-indexed runs reaching `exitT`. -/
theorem blockAllScan_reachN_inv {A : RankedAlphabet} {k P : Nat}
    (hA : 0 < A.numSyms) (hk : 1 <= k) {B0 B1 : Block A k P} {base : Nat}
    (h0 : B0.WF base) (h1 : B1.WF base) {t : RankedTree A} {n : Nat}
    {u0 uOut : Fin k -> Node t} {a0 aOut : PebStack t P}
    (hr : ReachN (blockAllScan hA hk B0 B1).toNPWA t n
      (Config.mk (blockAllScan hA hk B0 B1).entry u0 a0)
      (Config.mk (blockAllScan hA hk B0 B1).exitT uOut aOut)) :
    Exists fun u1 : Fin k -> Node t => Exists fun a1 : PebStack t P =>
      Reach B0.toNPWA t (Config.mk B0.entry u0 a0) (Config.mk B0.exitT u1 a1) /\
      (Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitF uOut aOut) \/
        Exists fun u2 : Fin k -> Node t => Exists fun a2 : PebStack t P =>
          Exists fun n2 : Nat => n2 < n /\
            Reach B1.toNPWA t (Config.mk B1.entry u1 a1) (Config.mk B1.exitT u2 a2) /\
            ReachN (blockAllScan hA hk B0 B1).toNPWA t n2
              (Config.mk (blockAllScan hA hk B0 B1).entry u2 a2)
              (Config.mk (blockAllScan hA hk B0 B1).exitT uOut aOut)) := by
  have hwf : forall r : Fin 2, (fin2Vec B0 B1 r).WF base := fun r => by
    cases r with | mk v hv =>
      cases v with | zero => exact h0 | succ v' => cases v' with | zero => exact h1 | succ _ => omega
  cases wireBlocks_from_src_exitT_inv hA hk hwf (s := .entryNode) hr with | intro n1 hn1 =>
    cases hn1.2 with | intro d0 hd0 =>
      simp only [allScanWires, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd0
      cases hd0.1 with
      | inl he =>
        have hd0Eq : d0 = .subEntry (Fin.mk 0 (by decide)) := he.2; rw [hd0Eq] at hd0
        cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 0 (by decide)) hd0.2 with | intro b0 hb0 =>
          cases hb0 with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
            cases ha1 with | intro n2 hn2 => cases hn2.2.2 with | intro d1 hd1 =>
              simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd1
              cases hd1.1 with
              | inl hc => cases hc.1 | inr hr1 => cases hr1 with
                | inl he1 =>
                  have hb0t : b0 = true := by cases he1.1; rfl
                  have hd1Eq : d1 = .subEntry (Fin.mk 1 (by decide)) := he1.2; subst hb0t; rw [hd1Eq] at hd1
                  cases wireBlocks_from_sub_exitT_inv hA hk hwf (Fin.mk 1 (by decide)) hd1.2 with | intro b1 hb1 =>
                    cases hb1 with | intro u2 hu2 => cases hu2 with | intro a2 ha2 =>
                      cases ha2 with | intro n3 hn3 => cases hn3.2.2 with | intro d2 hd2 =>
                        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hd2
                        cases hd2.1 with
                        | inl hc => cases hc.1 | inr hr2 => cases hr2 with
                          | inl hc => cases hc.1 | inr hr3 => cases hr3 with
                            | inl he2 =>
                              have hb1t : b1 = true := by cases he2.1; rfl
                              have hd2Eq : d2 = .entryNode := he2.2; subst hb1t; rw [hd2Eq] at hd2
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 (Or.inr
                                (Exists.intro u2 (Exists.intro a2 (Exists.intro n3
                                  (And.intro (by omega) (And.intro hn3.2.1 hd2.2))))))))
                            | inr he2 =>
                              have hb1f : b1 = false := by cases he2.1; rfl
                              have hd2Eq : d2 = .outExit true := he2.2; subst hb1f; rw [hd2Eq] at hd2
                              have hEq := reachN_from_noOutgoing_eq (wireBlocks_wf hA hk hwf).2.1 hd2.2
                              rw [config_heads_eq hEq, config_stack_eq hEq]
                              exact Exists.intro u1 (Exists.intro a1 (And.intro hn2.2.1 (Or.inl hn3.2.1)))
                | inr hr2 => cases hr2 with | inl hc => cases hc.1 | inr hc => cases hc.1
      | inr hr0 => cases hr0 with | inl hc => cases hc.1 | inr hr1 => cases hr1 with | inl hc => cases hc.1 | inr hc =>
          cases hc.1

/-- Nondeterministic formula automaton realizing a positive NNF formula `phi : Formula A k n`. -/
structure PosFormulaAut {A : RankedAlphabet} {k n : Nat} (phi : Formula A k n) where
  -- Number of pebbles available to the nondeterministic block.
  numPebbles : Nat
  -- Free-variable pebbles `0..n-1` fit inside `numPebbles`.
  hle : n <= numPebbles
  -- Underlying nondeterministic two-exit block.
  blk : Block A k numPebbles
  -- Structural well-formedness above frozen base `n`.
  wf : blk.WF n
  -- Completeness: if `phi` holds, `blk` can reach `exitT` restoring heads and stack.
  fwd : forall (t : RankedTree A) (env : Fin n -> Node t) (alpha : PebStack t numPebbles),
    StackEnv hle env alpha -> evalFormula t phi env ->
    Reach blk.toNPWA t (Config.mk blk.entry (rootTuple t k) alpha)
      (Config.mk blk.exitT (rootTuple t k) alpha)
  -- Soundness: any run reaching `exitT` restores heads and stack and witnesses `phi`.
  bwd : forall (t : RankedTree A) (env : Fin n -> Node t) (alpha alpha' : PebStack t numPebbles)
      (u' : Fin k -> Node t),
    StackEnv hle env alpha ->
    Reach blk.toNPWA t (Config.mk blk.entry (rootTuple t k) alpha) (Config.mk blk.exitT u' alpha') ->
    u' = rootTuple t k /\ alpha' = alpha /\ evalFormula t phi env

/-- Convert any deterministic `DetFormulaAut` into a `PosFormulaAut`. -/
def detToPosAut {A : RankedAlphabet} {k n : Nat} {phi : Formula A k n}
    (D : DetFormulaAut phi) : PosFormulaAut phi where
  numPebbles := D.numPebbles
  hle := D.hle
  blk := D.blk
  wf := D.detWF.1
  fwd := fun t env alpha hse hp => (D.spec t env alpha hse).1 hp
  bwd := fun t env alpha alpha' u' hse hr => by
    have hs := D.spec t env alpha hse
    cases Classical.em (evalFormula t phi env) with
    | inl hp =>
      have hEq := det_reach_exit_unique D.detWF t hr (Or.inl rfl) (hs.1 hp) (Or.inl rfl)
      exact And.intro (config_heads_eq hEq) (And.intro (config_stack_eq hEq) hp)
    | inr hnp =>
      have hEq := det_reach_exit_unique D.detWF t hr (Or.inl rfl) (hs.2 hnp) (Or.inr rfl)
      exact False.elim (D.detWF.1.1 (congrArg Config.state hEq))

/-- Lift a `PosFormulaAut` to a larger pebble count `P' >= PA.numPebbles`. -/
def liftPosAut {A : RankedAlphabet} {k n : Nat} {phi : Formula A k n}
    (PA : PosFormulaAut phi) (P' : Nat) (hP : PA.numPebbles <= P') : PosFormulaAut phi where
  numPebbles := P'
  hle := Nat.le_trans PA.hle hP
  blk := remapPebbles (finLift hP) PA.blk
  wf := remapPebbles_wf (f := finLift hP) (fun _ hx => hx) PA.wf
  fwd := fun t env alpha hse hp => by
    have hcmp : StackCompat n (finLift hP) (envStack PA.hle env) alpha :=
      stackCompat_of_envStack PA.hle (finLift hP)
        (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [finLift] at this; exact this))
        env hse.1 (fun i => hse.2.2 i) (fun x hx => not_mem_fst_of_stackBounded hse.2.1 hx)
    exact remapPebbles_reach PA.wf.2.2.2 t hcmp (PA.fwd t env (envStack PA.hle env) (stackEnv_envStack PA.hle env) hp)
  bwd := fun t env alpha alpha' u' hse hr => by
    have hcmp : StackCompat n (finLift hP) (envStack PA.hle env) alpha :=
      stackCompat_of_envStack PA.hle (finLift hP)
        (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [finLift] at this; exact this))
        env hse.1 (fun i => hse.2.2 i) (fun x hx => not_mem_fst_of_stackBounded hse.2.1 hx)
    cases remapPebbles_reach_inv PA.wf.2.2.2 t hcmp hr with | intro g2 hg2 =>
      have hb := PA.bwd t env (envStack PA.hle env) (g2 ++ envStack PA.hle env) u' (stackEnv_envStack PA.hle env) hg2.2
      have hnil : g2 = [] := by
        cases g2 with
        | nil => rfl
        | cons _ _ =>
          have hl := congrArg List.length hb.2.1; simp only [List.length_cons, List.length_append] at hl; omega
      rw [hnil, mapStackPeb, List.map_nil, List.nil_append] at hg2
      exact And.intro hb.1 (And.intro hg2.1 hb.2.2)

/-- Every atomic formula belongs to `IsDTC`. -/
theorem isDTC_of_isAtom {A : RankedAlphabet} {k n : Nat} (phi : Formula A k n) (h : IsAtom phi) :
    IsDTC phi := by
  cases phi with
  | ff | tt | lab _ _ | edg _ _ _ | anc _ _ | eq _ _ => trivial
  | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim h

/-- Nondeterministic node guesser moving head `0` from `rootNode t` to any node `w : Node t`. -/
def guessNodeBlock {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) : Block A k P :=
  blockNDetLoop hA hk (moveHeadPreorderSucc hA hk (Fin.mk 0 hk)) (blockConst true)

/-- Completeness and stack/head preservation of `guessNodeBlock`. -/
theorem guessNodeBlock_spec {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (t : RankedTree A) (alpha : PebStack t P) :
    (forall w : Node t,
      Reach (guessNodeBlock hA hk).toNPWA t (Config.mk (guessNodeBlock hA hk).entry (rootTuple t k) alpha)
        (Config.mk (guessNodeBlock hA hk).exitT (updateHead (rootTuple t k) (Fin.mk 0 hk) w) alpha)) /\
    (forall u' alpha',
      Reach (guessNodeBlock hA hk).toNPWA t (Config.mk (guessNodeBlock hA hk).entry (rootTuple t k) alpha)
        (Config.mk (guessNodeBlock hA hk).exitT u' alpha') ->
      alpha' = alpha /\ Exists fun w : Node t => u' = updateHead (rootTuple t k) (Fin.mk 0 hk) w) := by
  let h0 : Fin k := Fin.mk 0 hk
  constructor
  . intro w
    suffices forall (rem : Nat) (v : Node t), preorderIdx t w - preorderIdx t v = rem ->
        preorderIdx t v <= preorderIdx t w ->
        Reach (guessNodeBlock hA hk).toNPWA t
          (Config.mk (guessNodeBlock hA hk).entry (updateHead (rootTuple t k) h0 v) alpha)
          (Config.mk (guessNodeBlock hA hk).exitT (updateHead (rootTuple t k) h0 w) alpha) by
      have hrtEq : updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k :=
        funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]
      have hr0 : preorderIdx t (rootNode t) = 0 := (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl
      have hrun := this (preorderIdx t w) (rootNode t) (by rw [hr0]; omega) (by rw [hr0]; exact Nat.zero_le _)
      rw [hrtEq] at hrun; exact hrun
    intro rem; induction rem with
    | zero =>
      intro v hrem hle
      have heq : v = w := preorderIdx_inj t (by omega)
      subst heq; exact (blockNDetLoop_fwd hA hk t (u2 := updateHead (rootTuple t k) h0 v) (a2 := alpha)).1 (RTC.refl _)
    | succ rem' ih =>
      intro v hrem hle
      have hltN : preorderIdx t v + 1 < numNodes t := Nat.lt_of_le_of_lt (by omega) (preorderIdx_lt t w)
      let v1 := nodeOfIdx t (preorderIdx t v + 1) hltN
      have hv1 : preorderIdx t v1 = preorderIdx t v + 1 := preorderIdx_nodeOfIdx t _ hltN
      have hstep := (moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 v) alpha).1 v1
        ((preorderSucc_eq_some_iff_idx t _ v1).mpr (by simp [updateHead, hv1]))
      rw [updateHead_twice] at hstep
      exact (blockNDetLoop_fwd hA hk t).2 hstep (ih v1 (by omega) (by omega))
  . intro u' alpha' hr
    cases blockNDetLoop_bwd hA hk (moveHeadPreorderSucc_detWF hA hk h0 0).1 (blockConst_detWF true 0).1 hr with
    | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
      have hconst := det_reach_exit_unique (blockConst_detWF true 0) t ha1.2 (Or.inl rfl) (RTC.refl _) (Or.inl rfl)
      have hu1Eq : u' = u1 := config_heads_eq hconst
      have ha1Eq : alpha' = a1 := config_stack_eq hconst
      rw [hu1Eq, ha1Eq]
      have hinv : forall p q : Prod (Fin k -> Node t) (PebStack t P),
          RTC (fun x y : Prod (Fin k -> Node t) (PebStack t P) =>
            Reach (moveHeadPreorderSucc hA hk h0).toNPWA t
              (Config.mk (moveHeadPreorderSucc hA hk h0).entry x.1 x.2)
              (Config.mk (moveHeadPreorderSucc hA hk h0).exitT y.1 y.2)) p q ->
          p.2 = alpha -> (Exists fun w : Node t => p.1 = updateHead (rootTuple t k) h0 w) ->
          q.2 = alpha /\ Exists fun w : Node t => q.1 = updateHead (rootTuple t k) h0 w := by
        intro p q hrtc; induction hrtc with
        | refl _ => intro ha hw; exact And.intro ha hw
        | @step p1 p2 _ hst _ ih =>
          intro ha hw; cases hw with | intro w hw =>
            cases hs : preorderSucc t w with
            | none =>
              have hfwd :=
                (moveHeadPreorderSucc_reach (P := P) hA hk h0 t p1.1 p1.2).2 (by rw [hw]; simp [updateHead, hs])
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 0) t hst (Or.inl rfl) hfwd (Or.inr rfl)
              exact False.elim ((moveHeadPreorderSucc_detWF hA hk h0 0).1.1 (congrArg Config.state hEq))
            | some w1 =>
              have hfwd :=
                (moveHeadPreorderSucc_reach (P := P) hA hk h0 t p1.1 p1.2).1 w1 (by rw [hw]; simp [updateHead, hs])
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 0) t hst (Or.inl rfl) hfwd (Or.inl rfl)
              exact ih ((config_stack_eq hEq).trans ha)
                (Exists.intro w1 (by rw [config_heads_eq hEq, hw, updateHead_twice]))
      exact hinv _ _ ha1.1 rfl (Exists.intro (rootNode t)
        (funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]))

/-- Nondeterministic `k`-tuple guesser moving heads from `rootTuple t k` to any `w : Fin k -> Node t`. -/
def guessTupleBlock {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) : Block A k P :=
  blockNDetLoop hA hk (moveTupleToLexSucc hA hk) (blockConst true)

/-- Completeness and stack preservation of `guessTupleBlock`. -/
theorem guessTupleBlock_spec {A : RankedAlphabet} {k P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (t : RankedTree A) (alpha : PebStack t P) :
    (forall w : Fin k -> Node t,
      Reach (guessTupleBlock hA hk).toNPWA t (Config.mk (guessTupleBlock hA hk).entry (rootTuple t k) alpha)
        (Config.mk (guessTupleBlock hA hk).exitT w alpha)) /\
    (forall u' alpha',
      Reach (guessTupleBlock hA hk).toNPWA t (Config.mk (guessTupleBlock hA hk).entry (rootTuple t k) alpha)
        (Config.mk (guessTupleBlock hA hk).exitT u' alpha') -> alpha' = alpha) := by
  constructor
  . intro w
    suffices forall (rem : Nat) (v : Fin k -> Node t), tupleRank t w - tupleRank t v = rem ->
        tupleRank t v <= tupleRank t w ->
        Reach (guessTupleBlock hA hk).toNPWA t (Config.mk (guessTupleBlock hA hk).entry v alpha)
          (Config.mk (guessTupleBlock hA hk).exitT w alpha) from
      this (tupleRank t w) (rootTuple t k)
        (by rw [tupleRank_rootTuple]; omega) (by rw [tupleRank_rootTuple]; exact Nat.zero_le _)
    intro rem; induction rem with
    | zero =>
      intro v hrem hle
      have heq : v = w := tupleRank_inj t (by omega)
      subst heq; exact (blockNDetLoop_fwd hA hk t (u2 := v) (a2 := alpha)).1 (RTC.refl _)
    | succ rem' ih =>
      intro v hrem hle
      cases tupleLexSucc_minimal t ((tupleLt_iff_tupleRank_lt t v w).mpr (by omega)) with | intro v1 hv1 =>
        have hr1 := tupleLexSucc_rank t hv1.1
        exact (blockNDetLoop_fwd hA hk t).2 ((moveTupleToLexSucc_reach hA hk t v alpha).1 v1 hv1.1)
          (ih v1 (by omega) (by omega))
  . intro u' alpha' hr
    cases blockNDetLoop_bwd hA hk (moveTupleToLexSucc_detWF hA hk 0).1 (blockConst_detWF true 0).1 hr with
    | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
      have hconst := det_reach_exit_unique (blockConst_detWF true 0) t ha1.2 (Or.inl rfl) (RTC.refl _) (Or.inl rfl)
      rw [config_stack_eq hconst]
      have hinv : forall p q : Prod (Fin k -> Node t) (PebStack t P),
          RTC (fun x y : Prod (Fin k -> Node t) (PebStack t P) =>
            Reach (moveTupleToLexSucc hA hk).toNPWA t
              (Config.mk (moveTupleToLexSucc hA hk).entry x.1 x.2)
              (Config.mk (moveTupleToLexSucc hA hk).exitT y.1 y.2)) p q -> p.2 = q.2 := by
        intro p q hrtc; induction hrtc with
        | refl _ => rfl
        | @step p1 p2 _ hst _ ih =>
          cases hs : tupleLexSucc t p1.1 with
          | none =>
            have hEq := det_reach_exit_unique (moveTupleToLexSucc_detWF hA hk 0) t hst (Or.inl rfl)
              ((moveTupleToLexSucc_reach hA hk t p1.1 p1.2).2 hs) (Or.inr rfl)
            exact False.elim ((moveTupleToLexSucc_detWF hA hk 0).1.1 (congrArg Config.state hEq))
          | some v1 =>
            have hEq := det_reach_exit_unique (moveTupleToLexSucc_detWF hA hk 0) t hst (Or.inl rfl)
              ((moveTupleToLexSucc_reach hA hk t p1.1 p1.2).1 v1 hs) (Or.inl rfl)
            exact (config_stack_eq hEq).symm.trans ih
      exact (hinv _ _ ha1.1).symm

/-- Extend `StackEnv` by pushing a single bound variable `n` mapped to `w`. -/
theorem stackEnv_snoc {A : RankedAlphabet} {t : RankedTree A} {n P : Nat}
    {hle : n + 1 <= P} {env : Fin n -> Node t} {alpha : PebStack t P}
    (hse : StackEnv (Nat.le_trans (Nat.le_succ n) hle) env alpha) (w : Node t) :
    StackEnv hle (snocEnv env w) (Prod.mk (Fin.mk n hle) w :: alpha) := by
  have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := Fin.mk n hle) (Nat.le_refl n)
  refine And.intro (by unfold StackNodup; simp only [List.map_cons, List.nodup_cons]; exact And.intro hnot hse.1)
    (And.intro (fun p nd hm => by
      cases List.mem_cons.mp hm with
      | inl hh => rw [(Prod.mk.inj hh).1]; exact Nat.lt_succ_self n
      | inr ht => exact Nat.lt_succ_of_lt (hse.2.1 p nd ht)) (fun i => by
      unfold snocEnv
      by_cases hi : i.val < n
      . simp only [hi, dite_true]; exact List.Mem.tail _ (hse.2.2 (Fin.mk i.val hi))
      . simp only [hi, dite_false]
        have heq : Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hle) = Fin.mk n hle :=
          Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [heq]; exact List.Mem.head _))

/-- Nondeterministic existential compilation helper for `compileNNFPosTC`. -/
def compileExPos {A : RankedAlphabet} {k n : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {phi : Formula A k (n + 1)} (P1 : PosFormulaAut phi) : PosFormulaAut (Formula.ex phi) :=
  let P := P1.numPebbles
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk n P1.hle
  let Bstep1 := blockSeqTOnly hA hk (guessNodeBlock hA hk) (blockOp (.drop h0 xn))
  let Bstep2 := blockSeqTOnly hA hk (moveHeadToRoot hA hk h0) (blockSeqTOnly hA hk P1.blk (blockOp (.retrieve xn)))
  let B := blockSeqTOnly hA hk Bstep1 Bstep2
  have hWF1 : Bstep1.WF n := blockSeqTOnly_wf hA hk
    (blockNDetLoop_wf hA hk (moveHeadPreorderSucc_detWF hA hk h0 n).1 (blockConst_detWF true n).1)
    (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n)).1
  have hWF2 : Bstep2.WF n := blockSeqTOnly_wf hA hk (moveHeadToRoot_detWF hA hk h0 n).1
    (blockSeqTOnly_wf hA hk (Block.wf_mono (Nat.le_succ n) P1.wf)
      (blockOp_detWF (.retrieve xn) n (Nat.le_refl n)).1)
  PosFormulaAut.mk P (Nat.le_trans (Nat.le_succ n) P1.hle) B (blockSeqTOnly_wf hA hk hWF1 hWF2)
    (fun t env alpha hse hex => by
      cases hex with | intro w hw =>
        have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := xn) (Nat.le_refl n)
        have hdrop := blockOp_reach_drop h0 xn t (updateHead (rootTuple t k) h0 w) alpha hnot
        simp only [updateHead, ite_true] at hdrop
        have hrt := moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) (Prod.mk xn w :: alpha)
        rw [updateHead_rootTuple_reset] at hrt
        exact blockSeqTOnly_fwd hA hk t
          (blockSeqTOnly_fwd hA hk t ((guessNodeBlock_spec hA hk t alpha).1 w) hdrop)
          (blockSeqTOnly_fwd hA hk t hrt
            (blockSeqTOnly_fwd hA hk t (P1.fwd t (snocEnv env w) _ (stackEnv_snoc hse w) hw)
              (blockOp_reach_retrieve xn t (rootTuple t k) w alpha))))
    (fun t env alpha alpha' u' hse hr => by
      have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := xn) (Nat.le_refl n)
      cases blockSeqTOnly_bwd hA hk hWF1 hWF2 hr with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
        cases blockSeqTOnly_bwd hA hk
            (blockNDetLoop_wf hA hk (moveHeadPreorderSucc_detWF hA hk h0 n).1 (blockConst_detWF true n).1)
            (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n)).1 ha1.1 with | intro uG huG =>
          cases huG with | intro aG haG =>
            have hg := (guessNodeBlock_spec hA hk t alpha).2 uG aG haG.1
            cases hg.2 with | intro w hw =>
              rw [hg.1, hw] at haG
              have hdrop := blockOp_reach_drop h0 xn t (updateHead (rootTuple t k) h0 w) alpha hnot
              simp only [updateHead, ite_true] at hdrop
              have hEqD := det_reach_exit_unique (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n))
                t haG.2 (Or.inl rfl) hdrop (Or.inl rfl)
              rw [config_heads_eq hEqD, config_stack_eq hEqD] at ha1
              cases blockSeqTOnly_bwd hA hk (moveHeadToRoot_detWF hA hk h0 n).1
                  (blockSeqTOnly_wf hA hk (Block.wf_mono (Nat.le_succ n) P1.wf)
                    (blockOp_detWF (.retrieve xn) n (Nat.le_refl n)).1) ha1.2 with | intro uR huR =>
                cases huR with | intro aR haR =>
                  have hrt :=
                    moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) (Prod.mk xn w :: alpha)
                  rw [updateHead_rootTuple_reset] at hrt
                  have hEqR :=
                    det_reach_exit_unique (moveHeadToRoot_detWF hA hk h0 n) t haR.1 (Or.inl rfl) hrt (Or.inl rfl)
                  rw [config_heads_eq hEqR, config_stack_eq hEqR] at haR
                  cases blockSeqTOnly_bwd hA hk (Block.wf_mono (Nat.le_succ n) P1.wf)
                      (blockOp_detWF (.retrieve xn) n (Nat.le_refl n)).1 haR.2 with | intro uP huP =>
                    cases huP with | intro aP haP =>
                      have hP1 := P1.bwd t (snocEnv env w) _ aP uP (stackEnv_snoc hse w) haP.1
                      rw [hP1.1, hP1.2.1] at haP
                      have hEqRet := det_reach_exit_unique (blockOp_detWF (.retrieve xn) n (Nat.le_refl n))
                        t haP.2 (Or.inl rfl) (blockOp_reach_retrieve xn t (rootTuple t k) w alpha) (Or.inl rfl)
                      exact And.intro (config_heads_eq hEqRet)
                        (And.intro (config_stack_eq hEqRet) (Exists.intro w hP1.2.2)))

/-- Nondeterministic universal compilation helper for `compileNNFPosTC`. -/
def compileAllPos {A : RankedAlphabet} {k n : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {phi : Formula A k (n + 1)} (P1 : PosFormulaAut phi) : PosFormulaAut (Formula.all phi) :=
  let P := P1.numPebbles
  let h0 : Fin k := Fin.mk 0 hk
  let xn : Fin P := Fin.mk n P1.hle
  let Bpre := blockSeqTOnly hA hk (blockOp (.drop h0 xn)) (moveHeadToRoot hA hk h0)
  let Bpost := blockSeqTOnly hA hk (moveHeadToPebble hA hk h0 xn) (blockOp (.retrieve xn))
  let Bchk := blockSeqTOnly hA hk Bpre (blockSeqTOnly hA hk P1.blk Bpost)
  let B := blockAllScan hA hk Bchk (moveHeadPreorderSucc hA hk h0)
  have hWFpre : Bpre.WF n := blockSeqTOnly_wf hA hk
    (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n)).1 (moveHeadToRoot_detWF hA hk h0 n).1
  have hWFpost : Bpost.WF n := blockSeqTOnly_wf hA hk
    (moveHeadToPebble_detWF hA hk h0 xn n).1 (blockOp_detWF (.retrieve xn) n (Nat.le_refl n)).1
  have hWFchk : Bchk.WF n := blockSeqTOnly_wf hA hk hWFpre
    (blockSeqTOnly_wf hA hk (Block.wf_mono (Nat.le_succ n) P1.wf) hWFpost)
  have hWF : B.WF n := blockAllScan_wf hA hk hWFchk (moveHeadPreorderSucc_detWF hA hk h0 n).1
  PosFormulaAut.mk P (Nat.le_trans (Nat.le_succ n) P1.hle) B hWF
    (fun t env alpha hse hall => by
      have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := xn) (Nat.le_refl n)
      have hChk : forall w : Node t,
          Reach Bchk.toNPWA t (Config.mk Bchk.entry (updateHead (rootTuple t k) h0 w) alpha)
            (Config.mk Bchk.exitT (updateHead (rootTuple t k) h0 w) alpha) := fun w => by
        have hnd' : StackNodup (Prod.mk xn w :: alpha) := (stackEnv_snoc hse w).1
        have hdrop := blockOp_reach_drop h0 xn t (updateHead (rootTuple t k) h0 w) alpha hnot
        simp only [updateHead, ite_true] at hdrop
        have hrt := moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) (Prod.mk xn w :: alpha)
        rw [updateHead_rootTuple_reset] at hrt
        exact blockSeqTOnly_fwd hA hk t (blockSeqTOnly_fwd hA hk t hdrop hrt)
          (blockSeqTOnly_fwd hA hk t (P1.fwd t (snocEnv env w) _ (stackEnv_snoc hse w) (hall w))
            (blockSeqTOnly_fwd hA hk t
              (moveHeadToPebble_reach hA hk h0 xn t (rootTuple t k) _ hnd' (List.Mem.head _))
              (blockOp_reach_retrieve xn t _ w alpha)))
      suffices forall (rem : Nat) (w : Node t), numNodes t - preorderIdx t w = rem ->
          Reach B.toNPWA t (Config.mk B.entry (updateHead (rootTuple t k) h0 w) alpha)
            (Config.mk B.exitT (rootTuple t k) alpha) by
        have hrtEq : updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k :=
          funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]
        have h0r := this (numNodes t - preorderIdx t (rootNode t)) (rootNode t) rfl
        rw [hrtEq] at h0r; exact h0r
      intro rem; induction rem with
      | zero => intro w hrem; have := preorderIdx_lt t w; omega
      | succ rem' ih =>
        intro w hrem
        have hsucc := moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha
        simp only [updateHead, ite_true] at hsucc
        cases hs : preorderSucc t w with
        | none =>
          have hmv := hsucc.2 hs; rw [updateHead_rootTuple_reset] at hmv
          exact (blockAllScan_fwd hA hk t (u3 := rootTuple t k) (a3 := alpha)).1 (hChk w) hmv
        | some w1 =>
          have h1idx := (preorderSucc_eq_some_iff_idx t w w1).mp hs
          have hmv := hsucc.1 w1 hs; rw [updateHead_twice] at hmv
          exact (blockAllScan_fwd hA hk t).2 (hChk w) hmv (ih w1 (by omega)))
    (fun t env alpha alpha' u' hse hr => by
      have hnot := not_mem_fst_of_stackBounded hse.2.1 (x := xn) (Nat.le_refl n)
      have hChkBwd : forall (w : Node t) uM aM,
          Reach Bchk.toNPWA t (Config.mk Bchk.entry (updateHead (rootTuple t k) h0 w) alpha)
            (Config.mk Bchk.exitT uM aM) ->
          uM = updateHead (rootTuple t k) h0 w /\ aM = alpha /\ evalFormula t phi (snocEnv env w) := by
        intro w uM aM hrc
        have hnd' : StackNodup (Prod.mk xn w :: alpha) := (stackEnv_snoc hse w).1
        cases blockSeqTOnly_bwd hA hk hWFpre
            (blockSeqTOnly_wf hA hk (Block.wf_mono (Nat.le_succ n) P1.wf) hWFpost) hrc with
        | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
          cases blockSeqTOnly_bwd hA hk (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n)).1
              (moveHeadToRoot_detWF hA hk h0 n).1 ha1.1 with | intro uD huD =>
            cases huD with | intro aD haD =>
              have hdrop := blockOp_reach_drop h0 xn t (updateHead (rootTuple t k) h0 w) alpha hnot
              simp only [updateHead, ite_true] at hdrop
              have hEqD := det_reach_exit_unique (blockOp_detWF (.drop h0 xn) n (Nat.le_refl n))
                t haD.1 (Or.inl rfl) hdrop (Or.inl rfl)
              rw [config_heads_eq hEqD, config_stack_eq hEqD] at haD
              have hrt :=
                moveHeadToRoot_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) (Prod.mk xn w :: alpha)
              rw [updateHead_rootTuple_reset] at hrt
              have hEqR := det_reach_exit_unique (moveHeadToRoot_detWF hA hk h0 n) t haD.2 (Or.inl rfl) hrt (Or.inl rfl)
              rw [config_heads_eq hEqR, config_stack_eq hEqR] at ha1
              cases blockSeqTOnly_bwd hA hk (Block.wf_mono (Nat.le_succ n) P1.wf) hWFpost ha1.2 with
              | intro uP huP => cases huP with | intro aP haP =>
                have hP1 := P1.bwd t (snocEnv env w) _ aP uP (stackEnv_snoc hse w) haP.1
                rw [hP1.1, hP1.2.1] at haP
                cases blockSeqTOnly_bwd hA hk (moveHeadToPebble_detWF hA hk h0 xn n).1
                    (blockOp_detWF (.retrieve xn) n (Nat.le_refl n)).1 haP.2 with | intro uT huT =>
                  cases huT with | intro aT haT =>
                    have hEqT := det_reach_exit_unique (moveHeadToPebble_detWF hA hk h0 xn n) t haT.1 (Or.inl rfl)
                      (moveHeadToPebble_reach hA hk h0 xn t (rootTuple t k) _ hnd' (List.Mem.head _)) (Or.inl rfl)
                    rw [config_heads_eq hEqT, config_stack_eq hEqT] at haT
                    have hEqRet := det_reach_exit_unique (blockOp_detWF (.retrieve xn) n (Nat.le_refl n))
                      t haT.2 (Or.inl rfl) (blockOp_reach_retrieve xn t _ w alpha) (Or.inl rfl)
                    exact And.intro (config_heads_eq hEqRet) (And.intro (config_stack_eq hEqRet) hP1.2.2)
      suffices forall (bound nSteps : Nat) (w : Node t), nSteps <= bound ->
          ReachN B.toNPWA t nSteps (Config.mk B.entry (updateHead (rootTuple t k) h0 w) alpha)
            (Config.mk B.exitT u' alpha') ->
          u' = rootTuple t k /\ alpha' = alpha /\
            forall w' : Node t, preorderIdx t w <= preorderIdx t w' -> evalFormula t phi (snocEnv env w') by
        cases reachN_of_reach hr with | intro ns hns =>
          have hrtEq : updateHead (rootTuple t k) h0 (rootNode t) = rootTuple t k :=
            funext fun h => by unfold updateHead rootTuple; by_cases hh : h = h0 <;> simp [hh]
          rw [<- hrtEq] at hns
          have hres := this ns ns (rootNode t) (Nat.le_refl ns) hns
          have hr0 : preorderIdx t (rootNode t) = 0 := (preorderIdx_eq_zero_iff t (rootNode t)).mpr rfl
          exact And.intro hres.1 (And.intro hres.2.1 (fun w' => hres.2.2 w' (by rw [hr0]; exact Nat.zero_le _)))
      intro bound; induction bound with
      | zero =>
        intro ns w hle hns
        cases blockAllScan_reachN_inv hA hk hWFchk (moveHeadPreorderSucc_detWF hA hk h0 n).1 hns with
        | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
          have hc := hChkBwd w u1 a1 ha1.1; rw [hc.1, hc.2.1] at ha1
          cases ha1.2 with
          | inl hfin =>
            cases hs : preorderSucc t w with
            | none =>
              have hmv := (moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha).2
                (by simp [updateHead, hs])
              rw [updateHead_rootTuple_reset] at hmv
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hfin (Or.inr rfl) hmv (Or.inr rfl)
              have hlast := (preorderSucc_eq_none_iff_idx t w).mp hs
              refine And.intro (config_heads_eq hEq) (And.intro (config_stack_eq hEq) (fun w' hw' => ?_))
              have hlt' := preorderIdx_lt t w'; rw [preorderIdx_inj t (by omega : preorderIdx t w' = preorderIdx t w)]
              exact hc.2.2
            | some w1 =>
              have hmv := (moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha).1 w1
                (by simp [updateHead, hs])
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hfin (Or.inr rfl) hmv (Or.inl rfl)
              exact False.elim ((moveHeadPreorderSucc_detWF hA hk h0 n).1.1 (congrArg Config.state hEq).symm)
          | inr hcont => cases hcont with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro n2 hn2 =>
              omega
      | succ b' ih =>
        intro ns w hle hns
        cases blockAllScan_reachN_inv hA hk hWFchk (moveHeadPreorderSucc_detWF hA hk h0 n).1 hns with
        | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
          have hc := hChkBwd w u1 a1 ha1.1; rw [hc.1, hc.2.1] at ha1
          cases hs : preorderSucc t w with
          | none =>
            have hmv := (moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha).2
              (by simp [updateHead, hs])
            rw [updateHead_rootTuple_reset] at hmv
            cases ha1.2 with
            | inl hfin =>
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hfin (Or.inr rfl) hmv (Or.inr rfl)
              have hlast := (preorderSucc_eq_none_iff_idx t w).mp hs
              refine And.intro (config_heads_eq hEq) (And.intro (config_stack_eq hEq) (fun w' hw' => ?_))
              have hlt' := preorderIdx_lt t w'; rw [preorderIdx_inj t (by omega : preorderIdx t w' = preorderIdx t w)]
              exact hc.2.2
            | inr hcont =>
              cases hcont with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ hn2 =>
                have hEq :=
                  det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hn2.2.1 (Or.inl rfl) hmv (Or.inr rfl)
                exact False.elim ((moveHeadPreorderSucc_detWF hA hk h0 n).1.1 (congrArg Config.state hEq))
          | some w1 =>
            have h1idx := (preorderSucc_eq_some_iff_idx t w w1).mp hs
            have hmv := (moveHeadPreorderSucc_reach (P := P) hA hk h0 t (updateHead (rootTuple t k) h0 w) alpha).1 w1
              (by simp [updateHead, hs])
            rw [updateHead_twice] at hmv
            cases ha1.2 with
            | inl hfin =>
              have hEq :=
                det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hfin (Or.inr rfl) hmv (Or.inl rfl)
              exact False.elim ((moveHeadPreorderSucc_detWF hA hk h0 n).1.1 (congrArg Config.state hEq).symm)
            | inr hcont =>
              cases hcont with | intro u2 h1 => cases h1 with | intro a2 h2 => cases h2 with | intro n2 hn2 =>
                have hEq :=
                  det_reach_exit_unique (moveHeadPreorderSucc_detWF hA hk h0 n) t hn2.2.1 (Or.inl rfl) hmv (Or.inl rfl)
                have hnext := hn2.2.2; rw [config_heads_eq hEq, config_stack_eq hEq] at hnext
                have hrec := ih n2 w1 (by omega) hnext
                refine And.intro hrec.1 (And.intro hrec.2.1 (fun w' hw' => ?_))
                by_cases heq : preorderIdx t w' = preorderIdx t w
                . rw [preorderIdx_inj t heq]; exact hc.2.2
                . exact hrec.2.2 w' (by omega))

/-- Nondeterministic `2k`-pebble forward path-guessing compilation for `Formula.tc`. -/
def compileTCPos {A : RankedAlphabet} {k n : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {phi : Formula A k (n + 2 * k)} (P1 : PosFormulaAut phi) (u v : Fin k -> Fin n) :
    PosFormulaAut (Formula.tc phi u v) :=
  let P := P1.numPebbles
  have h1 : n + 2 * k <= P := P1.hle
  let uPeb : Fin k -> Fin P := fun i => Fin.mk (u i).val (by have := (u i).isLt; omega)
  let vPeb : Fin k -> Fin P := fun i => Fin.mk (v i).val (by have := (v i).isLt; omega)
  let xPeb : Fin k -> Fin P := fun i => Fin.mk (n + i.val) (by have := i.isLt; omega)
  let yPeb : Fin k -> Fin P := fun i => Fin.mk (n + k + i.val) (by have := i.isLt; omega)
  have hxGe : forall i : Fin k, n <= (xPeb i).val := fun i => by dsimp only [xPeb]; omega
  have hyGe : forall i : Fin k, n <= (yPeb i).val := fun i => by dsimp only [yPeb]; omega
  let Bdone := blockSeqTOnly hA hk (checkTupleEqPebbles hA hk vPeb) (moveAllHeadsToRoot hA hk)
  let Bpre1 := blockSeqTOnly hA hk (dropTuple hA hk xPeb) (moveAllHeadsToRoot hA hk)
  let Bpre2 :=
    blockSeqTOnly hA hk (guessTupleBlock hA hk) (blockSeqTOnly hA hk (dropTuple hA hk yPeb) (moveAllHeadsToRoot hA hk))
  let Bpost := blockSeqTOnly hA hk (moveTupleToPebbles hA hk yPeb)
    (blockSeqTOnly hA hk (retrieveTuple hA hk yPeb) (retrieveTuple hA hk xPeb))
  let Bstep := blockSeqTOnly hA hk (blockSeqTOnly hA hk Bpre1 Bpre2) (blockSeqTOnly hA hk P1.blk Bpost)
  let B := blockSeqTOnly hA hk (moveTupleToPebbles hA hk uPeb) (blockNDetLoop hA hk Bstep Bdone)
  have hWFdone : Bdone.WF n := blockSeqTOnly_wf hA hk
    (checkTupleEqPebbles_detWF hA hk vPeb n).1 (moveAllHeadsToRoot_detWF hA hk n).1
  have hWFpre1 : Bpre1.WF n :=
    blockSeqTOnly_wf hA hk (dropTuple_detWF hA hk hxGe).1 (moveAllHeadsToRoot_detWF hA hk n).1
  have hWFguess : (guessTupleBlock (P := P) hA hk).WF n :=
    blockNDetLoop_wf hA hk (moveTupleToLexSucc_detWF hA hk n).1 (blockConst_detWF true n).1
  have hWFpre2 : Bpre2.WF n := blockSeqTOnly_wf hA hk hWFguess
    (blockSeqTOnly_wf hA hk (dropTuple_detWF hA hk hyGe).1 (moveAllHeadsToRoot_detWF hA hk n).1)
  have hWFpost : Bpost.WF n := blockSeqTOnly_wf hA hk (moveTupleToPebbles_detWF hA hk yPeb n).1
    (blockSeqTOnly_wf hA hk (retrieveTuple_detWF hA hk hyGe).1 (retrieveTuple_detWF hA hk hxGe).1)
  have hWFstep : Bstep.WF n := blockSeqTOnly_wf hA hk (blockSeqTOnly_wf hA hk hWFpre1 hWFpre2)
    (blockSeqTOnly_wf hA hk (Block.wf_mono (by omega : n <= n + 2 * k) P1.wf) hWFpost)
  have hWF : B.WF n := blockSeqTOnly_wf hA hk (moveTupleToPebbles_detWF hA hk uPeb n).1
    (blockNDetLoop_wf hA hk hWFstep hWFdone)
  have hxInj : forall i j : Fin k, xPeb i = xPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [xPeb] at this; omega)
  have hyInj : forall i j : Fin k, yPeb i = yPeb j -> i = j :=
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [yPeb] at this; omega)
  have hStackXY : forall {t : RankedTree A} (env : Fin n -> Node t) (alpha : PebStack t P)
      (hse : StackEnv (by omega : n <= P) env alpha) (a b : Fin k -> Node t),
      StackEnv h1 (append2k env a b) (pushTuple b yPeb (pushTuple a xPeb alpha)) := by
    intro t env alpha hse a b
    have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
      fun i => not_mem_fst_of_stackBounded hse.2.1 (hxGe i)
    have hndX := stackNodup_pushTuple a hxInj hse.1 hxDisj
    have hbdX : StackBounded (n + k) (pushTuple a xPeb alpha) := fun p nd hm => by
      cases (mem_pushTuple_iff a xPeb alpha p nd).mp hm with
      | inl hex => cases hex with | intro i hi => rw [hi.1]; dsimp only [xPeb]; omega
      | inr ha => exact Nat.lt_of_lt_of_le (hse.2.1 p nd ha) (by omega)
    have hyDisj : forall i : Fin k, Not (Membership.mem ((pushTuple a xPeb alpha).map Prod.fst) (yPeb i)) :=
      fun i => not_mem_fst_of_stackBounded hbdX (by dsimp only [yPeb]; omega)
    refine And.intro (stackNodup_pushTuple b hyInj hndX hyDisj) (And.intro (fun p nd hm => by
      cases (mem_pushTuple_iff b yPeb _ p nd).mp hm with
      | inl hex => cases hex with | intro i hi => rw [hi.1]; dsimp only [yPeb]; omega
      | inr ha => exact Nat.lt_of_lt_of_le (hbdX p nd ha) (by omega)) (fun i => by
      unfold append2k
      by_cases h1i : i.val < n
      . simp only [h1i, dite_true]
        exact (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr (hse.2.2
          (Fin.mk i.val h1i)))))
      . by_cases h2i : i.val < n + k
        . simp only [h1i, h2i, dite_false, dite_true]
          have hpe : Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt h1) = xPeb (Fin.mk (i.val - n) (by omega)) :=
            Fin.ext (by dsimp only [xPeb]; omega)
          rw [hpe]
          exact (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inr ((mem_pushTuple_iff _ _ _ _ _).mpr
            (Or.inl (Exists.intro (Fin.mk (i.val - n) (by omega)) (And.intro rfl rfl)))))
        . simp only [h1i, h2i, dite_false]
          have hpe : Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt h1) = yPeb (Fin.mk (i.val - (n + k)) (by omega)) :=
            Fin.ext (by dsimp only [yPeb]; omega)
          rw [hpe]
          exact (mem_pushTuple_iff _ _ _ _ _).mpr
            (Or.inl (Exists.intro (Fin.mk (i.val - (n + k)) (by omega)) (And.intro rfl rfl)))))
  PosFormulaAut.mk P (by omega) B hWF
    (fun t env alpha hse hrtc => by
      have hStepFwd : forall a b : Fin k -> Node t, evalFormula t phi (append2k env a b) ->
          Reach Bstep.toNPWA t (Config.mk Bstep.entry a alpha) (Config.mk Bstep.exitT b alpha) := fun a b hab => by
        have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
          fun i => not_mem_fst_of_stackBounded hse.2.1 (hxGe i)
        have hbdX : StackBounded (n + k) (pushTuple a xPeb alpha) := fun p nd hm => by
          cases (mem_pushTuple_iff a xPeb alpha p nd).mp hm with
          | inl hex => cases hex with | intro i hi => rw [hi.1]; dsimp only [xPeb]; omega
          | inr ha => exact Nat.lt_of_lt_of_le (hse.2.1 p nd ha) (by omega)
        have hyDisj : forall i : Fin k, Not (Membership.mem ((pushTuple a xPeb alpha).map Prod.fst) (yPeb i)) :=
          fun i => not_mem_fst_of_stackBounded hbdX (by dsimp only [yPeb]; omega)
        have hseXY := hStackXY env alpha hse a b
        exact blockSeqTOnly_fwd hA hk t
          (blockSeqTOnly_fwd hA hk t
            (blockSeqTOnly_fwd hA hk t (dropTuple_reach hA hk hxInj t a alpha hxDisj)
              (moveAllHeadsToRoot_reach hA hk t a _))
            (blockSeqTOnly_fwd hA hk t ((guessTupleBlock_spec hA hk t _).1 b)
              (blockSeqTOnly_fwd hA hk t (dropTuple_reach hA hk hyInj t b _ hyDisj)
                (moveAllHeadsToRoot_reach hA hk t b _))))
          (blockSeqTOnly_fwd hA hk t (P1.fwd t (append2k env a b) _ hseXY hab)
            (blockSeqTOnly_fwd hA hk t
              (moveTupleToPebbles_reach hA hk yPeb t (rootTuple t k) b _ hseXY.1
                (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i (And.intro rfl rfl)))))
              (blockSeqTOnly_fwd hA hk t (retrieveTuple_reach hA hk yPeb t b b _)
                (retrieveTuple_reach hA hk xPeb t b a alpha))))
      have hLoop : forall a b : Fin k -> Node t,
          RTC (fun x y => evalFormula t phi (append2k env x y)) a b -> b = (fun i => env (v i)) ->
          Reach (blockNDetLoop hA hk Bstep Bdone).toNPWA t
            (Config.mk (blockNDetLoop hA hk Bstep Bdone).entry a alpha)
            (Config.mk (blockNDetLoop hA hk Bstep Bdone).exitT (rootTuple t k) alpha) := by
        intro a b hr; induction hr with
        | refl x =>
          intro hxv; rw [hxv]
          exact (blockNDetLoop_fwd hA hk t (u2 := rootTuple t k) (a2 := alpha)).1
            (blockSeqTOnly_fwd hA hk t
              ((checkTupleEqPebbles_reach hA hk vPeb t (fun i => env (v i)) (fun i => env (v i)) alpha hse.1
                (fun i => hse.2.2 (v i))).1 rfl)
              (moveAllHeadsToRoot_reach hA hk t _ alpha))
        | step hab _ ih =>
          intro hcv; exact (blockNDetLoop_fwd hA hk t).2 (hStepFwd _ _ hab) (ih hcv)
      exact blockSeqTOnly_fwd hA hk t
        (moveTupleToPebbles_reach hA hk uPeb t (rootTuple t k) (fun i => env (u i)) alpha hse.1 (fun i => hse.2.2
          (u i)))
        (hLoop _ _ hrtc rfl))
    (fun t env alpha alpha' u' hse hr => by
      cases blockSeqTOnly_bwd hA hk (moveTupleToPebbles_detWF hA hk uPeb n).1
        (blockNDetLoop_wf hA hk hWFstep hWFdone) hr with
      | intro u0 hu0 => cases hu0 with | intro a0 ha0 =>
        have hEqU := det_reach_exit_unique (moveTupleToPebbles_detWF hA hk uPeb n) t ha0.1 (Or.inl rfl)
          (moveTupleToPebbles_reach hA hk uPeb t (rootTuple t k) (fun i => env (u i)) alpha hse.1 (fun i => hse.2.2
            (u i)))
          (Or.inl rfl)
        rw [config_heads_eq hEqU, config_stack_eq hEqU] at ha0
        cases blockNDetLoop_bwd hA hk hWFstep hWFdone ha0.2 with | intro uEnd huEnd =>
          cases huEnd with | intro aEnd haEnd =>
            have hStepBwd : forall p q : Prod (Fin k -> Node t) (PebStack t P),
                p.2 = alpha -> Reach Bstep.toNPWA t (Config.mk Bstep.entry p.1 p.2) (Config.mk Bstep.exitT q.1 q.2) ->
                q.2 = alpha /\ evalFormula t phi (append2k env p.1 q.1) := by
              intro p q hp hst; rw [hp] at hst
              have hxDisj : forall i : Fin k, Not (Membership.mem (alpha.map Prod.fst) (xPeb i)) :=
                fun i => not_mem_fst_of_stackBounded hse.2.1 (hxGe i)
              have hbdX : StackBounded (n + k) (pushTuple p.1 xPeb alpha) := fun px nd hm => by
                cases (mem_pushTuple_iff p.1 xPeb alpha px nd).mp hm with
                | inl hex => cases hex with | intro i hi => rw [hi.1]; dsimp only [xPeb]; omega
                | inr ha => exact Nat.lt_of_lt_of_le (hse.2.1 px nd ha) (by omega)
              have hyDisj : forall i : Fin k, Not (Membership.mem ((pushTuple p.1 xPeb alpha).map Prod.fst) (yPeb i)) :=
                fun i => not_mem_fst_of_stackBounded hbdX (by dsimp only [yPeb]; omega)
              cases blockSeqTOnly_bwd hA hk (blockSeqTOnly_wf hA hk hWFpre1 hWFpre2)
                  (blockSeqTOnly_wf hA hk (Block.wf_mono (by omega : n <= n + 2 * k) P1.wf) hWFpost) hst with
              | intro uMid huMid => cases huMid with | intro aMid haMid =>
                cases blockSeqTOnly_bwd hA hk hWFpre1 hWFpre2 haMid.1 with | intro u1 hu1 =>
                  cases hu1 with | intro a1 ha1 =>
                    cases blockSeqTOnly_bwd hA hk (dropTuple_detWF hA hk hxGe).1
                      (moveAllHeadsToRoot_detWF hA hk n).1 ha1.1 with
                    | intro uD1 huD1 => cases huD1 with | intro aD1 haD1 =>
                      have hEqD1 := det_reach_exit_unique (dropTuple_detWF hA hk hxGe) t haD1.1 (Or.inl rfl)
                        (dropTuple_reach hA hk hxInj t p.1 alpha hxDisj) (Or.inl rfl)
                      rw [config_heads_eq hEqD1, config_stack_eq hEqD1] at haD1
                      have hEqR1 := det_reach_exit_unique (moveAllHeadsToRoot_detWF hA hk n) t haD1.2 (Or.inl rfl)
                        (moveAllHeadsToRoot_reach hA hk t p.1 _) (Or.inl rfl)
                      rw [config_heads_eq hEqR1, config_stack_eq hEqR1] at ha1
                      cases blockSeqTOnly_bwd hA hk hWFguess
                          (blockSeqTOnly_wf hA hk (dropTuple_detWF hA hk hyGe).1
                            (moveAllHeadsToRoot_detWF hA hk n).1) ha1.2 with
                      | intro uG huG => cases huG with | intro aG haG =>
                        have haGEq := (guessTupleBlock_spec hA hk t (pushTuple p.1 xPeb alpha)).2 uG aG haG.1
                        rw [haGEq] at haG
                        cases blockSeqTOnly_bwd hA hk (dropTuple_detWF hA hk hyGe).1
                          (moveAllHeadsToRoot_detWF hA hk n).1 haG.2 with
                        | intro uD2 huD2 => cases huD2 with | intro aD2 haD2 =>
                          have hEqD2 := det_reach_exit_unique (dropTuple_detWF hA hk hyGe) t haD2.1 (Or.inl rfl)
                            (dropTuple_reach hA hk hyInj t uG _ hyDisj) (Or.inl rfl)
                          rw [config_heads_eq hEqD2, config_stack_eq hEqD2] at haD2
                          have hEqR2 := det_reach_exit_unique (moveAllHeadsToRoot_detWF hA hk n) t haD2.2 (Or.inl rfl)
                            (moveAllHeadsToRoot_reach hA hk t uG _) (Or.inl rfl)
                          rw [config_heads_eq hEqR2, config_stack_eq hEqR2] at haMid
                          cases blockSeqTOnly_bwd hA hk (Block.wf_mono
                            (by omega : n <= n + 2 * k) P1.wf) hWFpost haMid.2 with
                          | intro uP huP => cases huP with | intro aP haP =>
                            have hseXY := hStackXY env alpha hse p.1 uG
                            have hP1 := P1.bwd t (append2k env p.1 uG) _ aP uP hseXY haP.1
                            rw [hP1.1, hP1.2.1] at haP
                            cases blockSeqTOnly_bwd hA hk (moveTupleToPebbles_detWF hA hk yPeb n).1
                                (blockSeqTOnly_wf hA hk (retrieveTuple_detWF hA hk hyGe).1
                                  (retrieveTuple_detWF hA hk hxGe).1) haP.2 with
                            | intro uT huT => cases huT with | intro aT haT =>
                              have hEqT :=
                                det_reach_exit_unique (moveTupleToPebbles_detWF hA hk yPeb n) t haT.1 (Or.inl rfl)
                                (moveTupleToPebbles_reach hA hk yPeb t (rootTuple t k) uG _ hseXY.1
                                  (fun i => (mem_pushTuple_iff _ _ _ _ _).mpr (Or.inl (Exists.intro i
                                    (And.intro rfl rfl)))))
                                (Or.inl rfl)
                              rw [config_heads_eq hEqT, config_stack_eq hEqT] at haT
                              cases blockSeqTOnly_bwd hA hk (retrieveTuple_detWF hA hk hyGe).1
                                (retrieveTuple_detWF hA hk hxGe).1 haT.2 with
                              | intro uRy huRy => cases huRy with | intro aRy haRy =>
                                have hEqRy :=
                                  det_reach_exit_unique (retrieveTuple_detWF hA hk hyGe) t haRy.1 (Or.inl rfl)
                                  (retrieveTuple_reach hA hk yPeb t uG uG _) (Or.inl rfl)
                                rw [config_heads_eq hEqRy, config_stack_eq hEqRy] at haRy
                                have hEqRx :=
                                  det_reach_exit_unique (retrieveTuple_detWF hA hk hxGe) t haRy.2 (Or.inl rfl)
                                  (retrieveTuple_reach hA hk xPeb t uG p.1 alpha) (Or.inl rfl)
                                have hq1 : q.1 = uG := config_heads_eq hEqRx
                                have hq2 : q.2 = alpha := config_stack_eq hEqRx
                                rw [hq1]; exact And.intro hq2 hP1.2.2
            have hLift : forall p q : Prod (Fin k -> Node t) (PebStack t P),
                RTC (fun x y : Prod (Fin k -> Node t) (PebStack t P) =>
                  Reach Bstep.toNPWA t (Config.mk Bstep.entry x.1 x.2) (Config.mk Bstep.exitT y.1 y.2)) p q ->
                p.2 = alpha -> q.2 = alpha /\ RTC (fun a b => evalFormula t phi (append2k env a b)) p.1 q.1 := by
              intro p q hrtc; induction hrtc with
              | refl _ => intro hp; exact And.intro hp (RTC.refl _)
              | step hst _ ih =>
                intro hp; have hs := hStepBwd _ _ hp hst
                have hrest := ih hs.1
                exact And.intro hrest.1 (RTC.step hs.2 hrest.2)
            have hPath := hLift _ _ haEnd.1 rfl
            have haEndEq : aEnd = alpha := hPath.1
            rw [haEndEq] at haEnd
            cases blockSeqTOnly_bwd hA hk (checkTupleEqPebbles_detWF hA hk vPeb n).1
              (moveAllHeadsToRoot_detWF hA hk n).1 haEnd.2 with
            | intro uC huC => cases huC with | intro aC haC =>
              by_cases heqv : uEnd = (fun i => env (v i))
              . have hEqC := det_reach_exit_unique (checkTupleEqPebbles_detWF hA hk vPeb n) t haC.1 (Or.inl rfl)
                  ((checkTupleEqPebbles_reach hA hk vPeb t uEnd (fun i => env (v i)) alpha hse.1
                    (fun i => hse.2.2 (v i))).1 heqv) (Or.inl rfl)
                rw [config_heads_eq hEqC, config_stack_eq hEqC] at haC
                have hEqR := det_reach_exit_unique (moveAllHeadsToRoot_detWF hA hk n) t haC.2 (Or.inl rfl)
                  (moveAllHeadsToRoot_reach hA hk t uEnd alpha) (Or.inl rfl)
                rw [heqv] at hPath
                exact And.intro (config_heads_eq hEqR) (And.intro (config_stack_eq hEqR) hPath.2)
              . have hEqC := det_reach_exit_unique (checkTupleEqPebbles_detWF hA hk vPeb n) t haC.1 (Or.inl rfl)
                  ((checkTupleEqPebbles_reach hA hk vPeb t uEnd (fun i => env (v i)) alpha hse.1
                    (fun i => hse.2.2 (v i))).2 heqv) (Or.inr rfl)
                exact False.elim ((checkTupleEqPebbles_detWF hA hk vPeb n).1.1 (congrArg Config.state hEqC)))

/-- Inductive compilation of every `IsNNFPosTC` formula into a nondeterministic `PosFormulaAut`
(Engelfriet-Hoogeboom 2007, Section 4, p. 11). -/
def compileNNFPosTC {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) :
    forall {n : Nat} (phi : Formula A k n), IsNNFPosTC phi -> PosFormulaAut phi
  | _, .ff, _ => detToPosAut (compileDTC hA hk .ff trivial)
  | _, .tt, _ => detToPosAut (compileDTC hA hk .tt trivial)
  | _, .lab s x, _ => detToPosAut (compileDTC hA hk (.lab s x) trivial)
  | _, .edg j x y, _ => detToPosAut (compileDTC hA hk (.edg j x y) trivial)
  | _, .anc x y, _ => detToPosAut (compileDTC hA hk (.anc x y) trivial)
  | _, .eq x y, _ => detToPosAut (compileDTC hA hk (.eq x y) trivial)
  | _, .neg psi, hat => detToPosAut (compileDTC hA hk (.neg psi) (isDTC_of_isAtom psi hat))
  | _, .conj phi psi, hnnf =>
    let P1 := compileNNFPosTC hA hk phi hnnf.1
    let P2 := compileNNFPosTC hA hk psi hnnf.2
    let P := Nat.max P1.numPebbles P2.numPebbles
    let L1 := liftPosAut P1 P (Nat.le_max_left _ _)
    let L2 := liftPosAut P2 P (Nat.le_max_right _ _)
    PosFormulaAut.mk P L1.hle (blockSeqTOnly hA hk L1.blk L2.blk) (blockSeqTOnly_wf hA hk L1.wf L2.wf)
      (fun t env alpha hse hp => blockSeqTOnly_fwd hA hk t (L1.fwd t env alpha hse hp.1) (L2.fwd t env alpha hse hp.2))
      (fun t env alpha alpha' u' hse hr => by
        cases blockSeqTOnly_bwd hA hk L1.wf L2.wf hr with | intro u1 hu1 => cases hu1 with | intro a1 ha1 =>
          have h1 := L1.bwd t env alpha a1 u1 hse ha1.1
          rw [h1.1, h1.2.1] at ha1
          have h2 := L2.bwd t env alpha alpha' u' hse ha1.2
          exact And.intro h2.1 (And.intro h2.2.1 (And.intro h1.2.2 h2.2.2)))
  | _, .disj phi psi, hnnf =>
    let P1 := compileNNFPosTC hA hk phi hnnf.1
    let P2 := compileNNFPosTC hA hk psi hnnf.2
    let P := Nat.max P1.numPebbles P2.numPebbles
    let L1 := liftPosAut P1 P (Nat.le_max_left _ _)
    let L2 := liftPosAut P2 P (Nat.le_max_right _ _)
    PosFormulaAut.mk P L1.hle (blockNDetOr hA hk L1.blk L2.blk) (blockNDetOr_wf hA hk L1.wf L2.wf)
      (fun t env alpha hse hp => by
        cases hp with
        | inl h1 => exact (blockNDetOr_fwd hA hk t).1 (L1.fwd t env alpha hse h1)
        | inr h2 => exact (blockNDetOr_fwd hA hk t).2 (L2.fwd t env alpha hse h2))
      (fun t env alpha alpha' u' hse hr => by
        cases blockNDetOr_bwd hA hk L1.wf L2.wf hr with
        | inl h1 =>
          have hb := L1.bwd t env alpha alpha' u' hse h1
          exact And.intro hb.1 (And.intro hb.2.1 (Or.inl hb.2.2))
        | inr h2 =>
          have hb := L2.bwd t env alpha alpha' u' hse h2
          exact And.intro hb.1 (And.intro hb.2.1 (Or.inr hb.2.2)))
  | _, .ex phi, hnnf => compileExPos hA hk (compileNNFPosTC hA hk phi hnnf)
  | _, .all phi, hnnf => compileAllPos hA hk (compileNNFPosTC hA hk phi hnnf)
  | _, .tc phi u v, hnnf => compileTCPos hA hk (compileNNFPosTC hA hk phi hnnf) u v

/-- Positive transitive-closure inclusion (Engelfriet-Hoogeboom 2007, Section 4, p. 11):
`FO+posTC^k <= NPW_k A` for all `k >= 1`. -/
theorem foPosTC_subseteq_npwkA {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InFOposTC A k L) : InNPWkA A k L := by
  by_cases hA : 0 < A.numSyms
  . cases hL with | intro phi hphi =>
      let psi := toNNFPosTC true phi
      let PA := compileNNFPosTC hA hk psi (toNNFPosTC_isNNF true phi)
      refine Exists.intro PA.blk.toNPWA (fun t => ?_)
      have hse0 : StackEnv PA.hle (emptyEnv (alpha := Node t)) ([] : PebStack t PA.numPebbles) :=
        And.intro List.nodup_nil (And.intro (fun _ _ hm => by cases hm) (fun i => Fin.elim0 i))
      have heqNNF : evalFormula t psi emptyEnv <-> FormulaLang phi t := by
        have h1 := evalFormula_toNNFPosTC true phi hphi.1 t emptyEnv
        simp only [ite_true] at h1; exact h1
      constructor
      . intro hacc; cases hacc with | intro c hc =>
          cases c with | mk cs ch cst =>
            have hst : cs = PA.blk.exitT := of_decide_eq_true hc.2.2.2.2
            subst hst
            exact (hphi.2 t).mp (heqNNF.mp (PA.bwd t emptyEnv [] cst ch hse0 hc.1).2.2)
      . intro ht
        have hpsi : evalFormula t psi emptyEnv := heqNNF.mpr ((hphi.2 t).mpr ht)
        exact Exists.intro (Config.mk PA.blk.exitT (rootTuple t k) [])
          (And.intro (PA.fwd t emptyEnv [] hse0 hpsi)
            (And.intro (Block.isHalting_of_noOutgoing t PA.wf.2.1)
              (And.intro rfl (And.intro rfl (decide_eq_true rfl)))))
  . refine Exists.intro (emptyAlphaDetNPWA A k) (fun t => ?_)
    exact Fin.elim0 (Fin.mk t.rootLabel.val (by have := t.rootLabel.isLt; omega))

end PNP.EngelfrietH07LogicToPebbleCore
