/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20BacktranslationCore

/-!
# Convolution, Regular Relations, and Automatic Storage (`Engelfriet20AutomaticStorageCore`)

Self-contained zero-Mathlib, zero-black-box formalization of Section 7.2 (part 2:
two-tape padded convolution, regular relations, and automatic storage types) of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

- **Convolution, Regular Relations, and Automatic Storage (`Theorem 7.4`):**
  - Two-tape padded convolution `conv2`, `conv2_inj`, `RegularRel`, `AutomaticStorageType`,
    prefix-aligned pair graph formula `pPairFormula` with multi-instruction `d_theta` exclusion,
    `thm7_4_regular_rel_expressible`, and `thm7_4_automatic_expressible`.
-/

namespace PNP.Engelfriet20

open List

universe u v

/-! ### Section 2: Convolution, Regular Relations, and Automatic Storage (`Theorem 7.4`) -/

/-- Two-tape padded convolution `conv2 u v` over `(Option B) x (Option B)`. -/
def conv2 {B : Type} : List B -> List B -> List (Prod (Option B) (Option B))
  | [], [] => []
  | a :: u, [] => (Option.some a, Option.none) :: conv2 u []
  | [], b :: v => (Option.none, Option.some b) :: conv2 [] v
  | a :: u, b :: v => (Option.some a, Option.some b) :: conv2 u v

/-- Length of `conv2 u v` equals `max u.length v.length`. -/
theorem conv2_length {B : Type} :
    forall u v : List B, (conv2 u v).length = max u.length v.length
  | [], [] => by simp [conv2]
  | _ :: u, [] => by
      simp only [conv2, List.length_cons]; rw [conv2_length u []]; simp only [List.length_nil]; omega
  | [], _ :: v => by
      simp only [conv2, List.length_cons]; rw [conv2_length [] v]; simp only [List.length_nil]; omega
  | _ :: u, _ :: v => by
      simp only [conv2, List.length_cons]
      rw [conv2_length u v]
      omega

/-- Exact element indexing of `conv2 u v`. -/
theorem conv2_getElem {B : Type} :
    forall (i : Nat) (u v : List B) (hi : i < (conv2 u v).length),
      (conv2 u v)[i]'hi =
        (if hu : i < u.length then Option.some (u[i]'hu) else Option.none,
         if hv : i < v.length then Option.some (v[i]'hv) else Option.none) := by
  intro i
  induction i with
  | zero =>
      intro u v hi
      cases u with
      | nil =>
          cases v with
          | nil => simp [conv2] at hi
          | cons _ _ => simp [conv2]
      | cons _ _ =>
          cases v with
          | nil => simp [conv2]
          | cons _ _ => simp [conv2]
  | succ j ih =>
      intro u v hi
      cases u with
      | nil =>
          cases v with
          | nil => simp [conv2] at hi
          | cons _ v =>
              have hi' : j < (conv2 [] v).length := by
                simp only [conv2, List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
              simp only [conv2, List.getElem_cons_succ, List.length_nil, List.length_cons,
                Nat.not_lt_zero, dite_false, Nat.succ_lt_succ_iff]
              have h1 := ih [] v hi'
              simp only [List.length_nil, Nat.not_lt_zero, dite_false] at h1
              exact h1
      | cons _ u =>
          cases v with
          | nil =>
              have hi' : j < (conv2 u []).length := by
                simp only [conv2, List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
              simp only [conv2, List.getElem_cons_succ, List.length_nil, List.length_cons,
                Nat.not_lt_zero, dite_false, Nat.succ_lt_succ_iff]
              have h1 := ih u [] hi'
              simp only [List.length_nil, Nat.not_lt_zero, dite_false] at h1
              exact h1
          | cons _ v =>
              have hi' : j < (conv2 u v).length := by
                simp only [conv2, List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
              simp only [conv2, List.getElem_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
              exact ih u v hi'

/-- Injectivity of `conv2`. -/
theorem conv2_inj {B : Type} :
    forall {u1 v1 u2 v2 : List B}, conv2 u1 v1 = conv2 u2 v2 -> u1 = u2 /\ v1 = v2
  | [], [], [], [], _ => And.intro rfl rfl
  | _ :: _, [], [], [], h => by simp [conv2] at h
  | [], _ :: _, [], [], h => by simp [conv2] at h
  | _ :: _, _ :: _, [], [], h => by simp [conv2] at h
  | [], [], _ :: _, [], h => by simp [conv2] at h
  | [], [], [], _ :: _, h => by simp [conv2] at h
  | [], [], _ :: _, _ :: _, h => by simp [conv2] at h
  | _ :: _, [], [], _ :: _, h => by simp [conv2] at h
  | [], _ :: _, _ :: _, [], h => by simp [conv2] at h
  | a1 :: u1, [], a2 :: u2, [], h => by
      simp only [conv2, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
      have ih := conv2_inj h.2
      exact And.intro (by rw [h.1.1, ih.1]) rfl
  | _ :: _, [], _ :: _, _ :: _, h => by simp [conv2] at h
  | [], b1 :: v1, [], b2 :: v2, h => by
      simp only [conv2, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
      have ih := conv2_inj h.2
      exact And.intro rfl (by rw [h.1.2, ih.2])
  | [], _ :: _, _ :: _, _ :: _, h => by simp [conv2] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [conv2] at h
  | _ :: _, _ :: _, [], _ :: _, h => by simp [conv2] at h
  | a1 :: u1, b1 :: v1, a2 :: u2, b2 :: v2, h => by
      simp only [conv2, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
      have ih := conv2_inj h.2
      exact And.intro (by rw [h.1.1, ih.1]) (by rw [h.1.2, ih.2])

/-- Regular binary relation on strings via 2-tape convolution (`conv2`). -/
def RegularRel (B : Type) (R : List B -> List B -> Prop) : Prop :=
  RegLang (Prod (Option B) (Option B)) (fun w => exists u v, R u v /\ w = conv2 u v)

/-- Automatic storage type (`S_A`): regular configuration language over `B` and regular binary instructions. -/
structure AutomaticStorageType where
  -- Alphabet for string configurations.
  B : Type
  -- Finite alphabet witness for `B`.
  finB : FinAlpha B
  -- Decidable equality for `B`.
  decB : DecidableEq B
  -- Regular language of valid configurations.
  L_C : List B -> Prop
  -- Regularity proof of `L_C`.
  regC : RegLang B L_C
  -- Initial configuration word.
  w_in : List B
  -- Initial configuration belongs to `L_C`.
  hw_in : L_C w_in
  -- Finite instruction alphabet.
  Theta : Type
  -- Finite alphabet witness for `Theta`.
  finTheta : FinAlpha Theta
  -- Decidable equality for `Theta`.
  decTheta : DecidableEq Theta
  -- Binary instruction relations on `List B`.
  instRel : Theta -> List B -> List B -> Prop
  -- Regularity of each instruction relation via `conv2`.
  regInst : forall t, RegularRel B (instRel t)
  -- Closure of `L_C` under every instruction.
  closedInst : forall t u v, instRel t u v -> L_C u /\ L_C v

/-- Underlying `StorageType` of an `AutomaticStorageType`. -/
def AutomaticStorageType.toStorageType (A : AutomaticStorageType) :
    StorageType { w : List A.B // A.L_C w } A.Theta where
  c_in := Subtype.mk A.w_in A.hw_in
  m t c1 c2 := A.instRel t c1.1 c2.1

/-- First-order predicate testing membership in `V1` of a pair graph via `Sum.inr ()` `e`-edges. -/
def inPairV1 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum Gamma Unit) :=
  .exNode (x + 1) (.edge (Sum.inr ()) x (x + 1))

/-- First-order predicate testing membership in `V2` of a pair graph via `Sum.inr ()` `e`-edges. -/
def inPairV2 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum Gamma Unit) :=
  .exNode (x + 1) (.edge (Sum.inr ()) (x + 1) x)

/-- Free first-order variable characterization of `inPairV1 x`. -/
theorem freeF_inPairV1 {Sigma Gamma : Type} (x z : FVar) :
    Membership.mem (FreeF (inPairV1 (Sigma := Sigma) (Gamma := Gamma) x)) z <-> z = x := by
  simp only [inPairV1, FreeF, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  . intro h; cases h.1 with | inl heq => exact heq | inr heq => exact False.elim (bne_iff_ne.mp h.2 heq)
  . intro heq; subst heq; exact And.intro (Or.inl rfl) (bne_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self z)))

/-- `inPairV1 x` has no free set variables. -/
theorem freeS_inPairV1 {Sigma Gamma : Type} (x : FVar) :
    FreeS (inPairV1 (Sigma := Sigma) (Gamma := Gamma) x) = [] := rfl

/-- Free first-order variable characterization of `inPairV2 x`. -/
theorem freeF_inPairV2 {Sigma Gamma : Type} (x z : FVar) :
    Membership.mem (FreeF (inPairV2 (Sigma := Sigma) (Gamma := Gamma) x)) z <-> z = x := by
  simp only [inPairV2, FreeF, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  . intro h; cases h.1 with | inl heq => exact False.elim (bne_iff_ne.mp h.2 heq) | inr heq => exact heq
  . intro heq; subst heq; exact And.intro (Or.inr rfl) (bne_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self z)))

/-- `inPairV2 x` has no free set variables. -/
theorem freeS_inPairV2 {Sigma Gamma : Type} (x : FVar) :
    FreeS (inPairV2 (Sigma := Sigma) (Gamma := Gamma) x) = [] := rfl

/-- Semantics of `inPairV1 x` matches `pairV1 h (rho.fn x)`. -/
theorem eval_inPairV1_iff {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (rho : Valuation h) (x : FVar) : eval h rho (inPairV1 x) <-> pairV1 h (rho.fn x) := by
  dsimp only [pairV1]
  simp only [inPairV1, eval, Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x), ite_false]

/-- Semantics of `inPairV2 x` matches `pairV2 h (rho.fn x)`. -/
theorem eval_inPairV2_iff {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (rho : Valuation h) (x : FVar) : eval h rho (inPairV2 x) <-> pairV2 h (rho.fn x) := by
  dsimp only [pairV2]
  simp only [inPairV2, eval, Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x), ite_false]

/-- Disjunction checking whether `(x, y)` has any `B`-labeled edge (lifted by `liftB`). -/
def hasAnyBEdge {B : Type} [FinAlpha B] {k : Nat} (x y : FVar) :
    MSOFormula Unit (Sum (Sum B (Fin k)) Unit) :=
  bigOr (FinAlpha.univ : List B) (fun b => .edge (Sum.inl (Sum.inl b)) x y)

/-- Formula checking `x` has no incoming `B`-labeled edge (`z` must be `> x`). -/
def firstNodeInPair {B : Type} [FinAlpha B] {k : Nat} (x : FVar) :
    MSOFormula Unit (Sum (Sum B (Fin k)) Unit) :=
  .neg (.exNode (x + 1) (hasAnyBEdge (x + 1) x))

/-- Free first-order variables of `hasAnyBEdge x y` lie in `{x, y}`. -/
theorem freeF_hasAnyBEdge {B : Type} [FinAlpha B] {k : Nat} (x y z : FVar) :
    Membership.mem (FreeF (hasAnyBEdge (B := B) (k := k) x y)) z -> z = x \/ z = y := by
  intro hz; cases mem_freeF_bigOr hz with | intro b hb =>
  simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hb; exact hb.2

/-- `hasAnyBEdge x y` has no free set variables. -/
theorem freeS_hasAnyBEdge {B : Type} [FinAlpha B] {k : Nat} (x y : FVar) :
    FreeS (hasAnyBEdge (B := B) (k := k) x y) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr; intro Z hZ
  cases mem_freeS_bigOr hZ with | intro b hb => simp [FreeS] at hb

/-- Free first-order variables of `firstNodeInPair x` equal `x`. -/
theorem freeF_firstNodeInPair {B : Type} [FinAlpha B] {k : Nat} (x z : FVar) :
    Membership.mem (FreeF (firstNodeInPair (B := B) (k := k) x)) z -> z = x := by
  intro hz; simp only [firstNodeInPair, FreeF, List.mem_filter] at hz
  cases freeF_hasAnyBEdge (x + 1) x z hz.1 with
  | inl heq => exact False.elim (bne_iff_ne.mp hz.2 heq) | inr heq => exact heq

/-- `firstNodeInPair x` has no free set variables. -/
theorem freeS_firstNodeInPair {B : Type} [FinAlpha B] {k : Nat} (x : FVar) :
    FreeS (firstNodeInPair (B := B) (k := k) x) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr; intro Z hZ
  dsimp only [firstNodeInPair] at hZ; simp only [FreeS] at hZ; rw [freeS_hasAnyBEdge] at hZ; exact nomatch hZ

/-- Constructive pair-graph transducer interpreting `edGr (conv2 u v)` inside `edGr u (+) edGr v`
with `k` available inter-component `d_j` labels, selecting `d_i` and excluding all `d_j` (`j != i`). -/
def pPairTransducer (B : Type) [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k) :
    SimpleNoncopyingTransducer Unit (Sum (Sum B (Fin k)) Unit) Unit (Prod (Option B) (Option B)) where
  finSigmaIn := inferInstance
  decSigmaIn := inferInstance
  finGammaIn := inferInstance
  decGammaIn := inferInstance
  finSigmaOut := inferInstance
  decSigmaOut := inferInstance
  finGammaOut := inferInstance
  decGammaOut := inferInstance
  chi :=
    let liftB : B -> Sum (Sum B (Fin k)) Unit := fun b => Sum.inl (Sum.inl b)
    let dEdge : Fin k -> Sum (Sum B (Fin k)) Unit := fun j => Sum.inl (Sum.inr j)
    let Y1 : SVar := maxAllS (stringFormula (Sigma := Unit) (Gamma := B)) + 1
    let noCross :=
      allNode 0 (allNode 1 (conj
        (bigAnd (FinAlpha.univ : List (Fin k)) (fun j =>
          imp (.edge (dEdge j) 0 1)
            (if j = i then conj (inPairV1 0) (inPairV2 1) else msoFalse)))
        (bigAnd (FinAlpha.univ : List B) (fun b =>
          imp (.edge (liftB b) 0 1)
            (.disj (conj (inPairV1 0) (inPairV1 1)) (conj (inPairV2 0) (inPairV2 1)))))))
    let comp1String :=
      .exSet Y1 (conj (allNode 0 (iff (.mem 0 Y1) (inPairV1 0)))
        (relativize Y1 (mapEdge liftB (stringFormula (Sigma := Unit) (Gamma := B)))))
    let comp2String :=
      .exSet Y1 (conj (allNode 0 (iff (.mem 0 Y1) (inPairV2 0)))
        (relativize Y1 (mapEdge liftB (stringFormula (Sigma := Unit) (Gamma := B)))))
    let firstPaired :=
      allNode 0 (allNode 2 (imp
        (conj (inPairV1 0) (conj (inPairV2 2) (conj (firstNodeInPair 0) (firstNodeInPair 2))))
        (.edge (dEdge i) 0 2)))
    let stepForward :=
      allNode 0 (allNode 2 (allNode 4 (allNode 6 (imp
        (conj (inPairV1 0) (conj (inPairV1 2) (conj (inPairV2 4) (conj (inPairV2 6)
          (conj (hasAnyBEdge 0 2) (conj (hasAnyBEdge 4 6) (.edge (dEdge i) 0 4)))))))
        (.edge (dEdge i) 2 6)))))
    let stepBackward :=
      allNode 2 (allNode 6 (imp (conj (inPairV1 2) (conj (inPairV2 6) (.edge (dEdge i) 2 6)))
        (.disj (conj (firstNodeInPair 2) (firstNodeInPair 6))
          (.exNode 0 (.exNode 4 (conj (inPairV1 0) (conj (inPairV2 4)
            (conj (hasAnyBEdge 0 2) (conj (hasAnyBEdge 4 6) (.edge (dEdge i) 0 4))))))))))
    conj pairGraphFormula
      (conj noCross (conj comp1String (conj comp2String
        (conj firstPaired (conj stepForward stepBackward)))))
  chi_closed := by
    refine And.intro ?_ ?_
    . apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [mem_freeF_conj] at hz
      rcases hz with hpg | hnc | h1 | h2 | hfp | hsf | hsb
      . rw [pairGraphFormula_closed.1] at hpg; exact nomatch hpg
      . have hnc1 := (mem_freeF_allNode.mp hnc).1; have h0 := (mem_freeF_allNode.mp hnc).2
        have hnc2 := (mem_freeF_allNode.mp hnc1).1; have h1 := (mem_freeF_allNode.mp hnc1).2
        rcases mem_freeF_conj.mp hnc2 with hA | hB
        . cases mem_freeF_bigAnd hA with | intro j hj =>
          rcases mem_freeF_imp.mp hj.2 with hL | hR
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl; exact absurd rfl (bne_iff_ne.mp h0); exact absurd rfl (bne_iff_ne.mp h1)
          . by_cases hji : j = i
            . simp only [hji, ite_true, mem_freeF_conj] at hR
              rcases hR with hR0 | hR1
              . rw [freeF_inPairV1] at hR0; subst hR0; simp at h0
              . rw [freeF_inPairV2] at hR1; subst hR1; simp at h1
            . simp only [hji, ite_false] at hR
              simp [msoFalse, msoTrue, FreeF] at hR
        . cases mem_freeF_bigAnd hB with | intro b hb =>
          rcases mem_freeF_imp.mp hb.2 with hL | hR
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl; exact absurd rfl (bne_iff_ne.mp h0); exact absurd rfl (bne_iff_ne.mp h1)
          . simp only [FreeF, List.mem_append, mem_freeF_conj] at hR
            rcases hR with (hR0 | hR1) | (hR0 | hR1) <;> first
              | (rw [freeF_inPairV1] at hR0; subst hR0; simp at h0)
              | (rw [freeF_inPairV1] at hR1; subst hR1; simp at h1)
              | (rw [freeF_inPairV2] at hR0; subst hR0; simp at h0)
              | (rw [freeF_inPairV2] at hR1; subst hR1; simp at h1)
      . simp only [FreeF, mem_freeF_conj] at h1
        rcases h1 with hL | hR
        . have h1a := mem_freeF_allNode.mp hL
          rcases mem_freeF_iff.mp h1a.1 with hm | hp
          . simp only [FreeF, List.mem_singleton] at hm; subst hm; simp at h1a
          . rw [freeF_inPairV1] at hp; subst hp; simp at h1a
        . have h2a := freeF_relativize _ _ z hR
          rw [freeF_mapEdge, stringFormula_closed.1] at h2a; exact nomatch h2a
      . simp only [FreeF, mem_freeF_conj] at h2
        rcases h2 with hL | hR
        . have h1a := mem_freeF_allNode.mp hL
          rcases mem_freeF_iff.mp h1a.1 with hm | hp
          . simp only [FreeF, List.mem_singleton] at hm; subst hm; simp at h1a
          . rw [freeF_inPairV2] at hp; subst hp; simp at h1a
        . have h2a := freeF_relativize _ _ z hR
          rw [freeF_mapEdge, stringFormula_closed.1] at h2a; exact nomatch h2a
      . have hz1 := (mem_freeF_allNode.mp hfp).1; have h0 := (mem_freeF_allNode.mp hfp).2
        have hz2 := (mem_freeF_allNode.mp hz1).1; have h2 := (mem_freeF_allNode.mp hz1).2
        rcases mem_freeF_imp.mp hz2 with hL | hR
        . simp only [mem_freeF_conj] at hL
          rcases hL with hl | (hl | (hl | hl)) <;> first
            | (rw [freeF_inPairV1] at hl; subst hl; simp at h0)
            | (rw [freeF_inPairV2] at hl; subst hl; simp at h2)
            | (have := freeF_firstNodeInPair 0 z hl; subst this; simp at h0)
            | (have := freeF_firstNodeInPair 2 z hl; subst this; simp at h2)
        . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl; simp at h0; simp at h2
      . have hz1 := (mem_freeF_allNode.mp hsf).1; have h0 := (mem_freeF_allNode.mp hsf).2
        have hz2 := (mem_freeF_allNode.mp hz1).1; have h2 := (mem_freeF_allNode.mp hz1).2
        have hz3 := (mem_freeF_allNode.mp hz2).1; have h4 := (mem_freeF_allNode.mp hz2).2
        have hz4 := (mem_freeF_allNode.mp hz3).1; have h6 := (mem_freeF_allNode.mp hz3).2
        rcases mem_freeF_imp.mp hz4 with hL | hR
        . simp only [mem_freeF_conj] at hL
          rcases hL with hl | hl | hl | hl | hl | hl | hl
          . rw [freeF_inPairV1] at hl; subst hl; simp at h0
          . rw [freeF_inPairV1] at hl; subst hl; simp at h2
          . rw [freeF_inPairV2] at hl; subst hl; simp at h4
          . rw [freeF_inPairV2] at hl; subst hl; simp at h6
          . rcases freeF_hasAnyBEdge (B := B) (k := k) 0 2 z hl with rfl | rfl
            . simp at h0
            . simp at h2
          . rcases freeF_hasAnyBEdge (B := B) (k := k) 4 6 z hl with rfl | rfl
            . simp at h4
            . simp at h6
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            . simp at h0
            . simp at h4
        . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl; simp at h2; simp at h6
      . have hz1 := (mem_freeF_allNode.mp hsb).1; have h2 := (mem_freeF_allNode.mp hsb).2
        have hz2 := (mem_freeF_allNode.mp hz1).1; have h6 := (mem_freeF_allNode.mp hz1).2
        rcases mem_freeF_imp.mp hz2 with hL | hR
        . simp only [mem_freeF_conj] at hL
          rcases hL with hl | (hl | hl)
          . rw [freeF_inPairV1] at hl; subst hl; simp at h2
          . rw [freeF_inPairV2] at hl; subst hl; simp at h6
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl; simp at h2; simp at h6
        . simp only [FreeF, List.mem_append, mem_freeF_conj] at hR
          rcases hR with (hl | hl) | hEx
          . have := freeF_firstNodeInPair 2 z hl; subst this; simp at h2
          . have := freeF_firstNodeInPair 6 z hl; subst this; simp at h6
          . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hEx
            have h0 := hEx.2; have h4 := hEx.1.2
            rcases hEx.1.1 with hl | (hl | (hl | (hl | hl)))
            . rw [freeF_inPairV1] at hl; subst hl; simp at h0
            . rw [freeF_inPairV2] at hl; subst hl; simp at h4
            . rcases freeF_hasAnyBEdge (B := B) (k := k) 0 2 z hl with rfl | rfl
              . simp at h0
              . simp at h2
            . rcases freeF_hasAnyBEdge (B := B) (k := k) 4 6 z hl with rfl | rfl
              . simp at h4
              . simp at h6
            . simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              . simp at h0
              . simp at h4
    . apply List.eq_nil_iff_forall_not_mem.mpr
      intro Z hZ
      simp only [mem_freeS_conj] at hZ
      rcases hZ with hpg | hnc | h1 | h2 | hfp | hsf | hsb
      . rw [pairGraphFormula_closed.2] at hpg; exact nomatch hpg
      . rcases mem_freeS_conj.mp hnc with hA | hB
        . cases mem_freeS_bigAnd hA with | intro j hj =>
          rcases mem_freeS_imp.mp hj.2 with hL | hR
          . simp [FreeS] at hL
          . by_cases hji : j = i
            . simp only [hji, ite_true, mem_freeS_conj, freeS_inPairV1, freeS_inPairV2,
                List.not_mem_nil, or_self] at hR
            . simp only [hji, ite_false] at hR
              simp [msoFalse, msoTrue, FreeS] at hR
        . cases mem_freeS_bigAnd hB with | intro b hb =>
          rcases mem_freeS_imp.mp hb.2 with hL | hR
          . simp [FreeS] at hL
          . simp only [FreeS, List.mem_append, mem_freeS_conj, freeS_inPairV1, freeS_inPairV2,
              List.not_mem_nil, or_self] at hR
      . simp only [FreeS, List.mem_filter, mem_freeS_conj] at h1
        rcases h1.1 with hL | hR
        . rcases mem_freeS_iff.mp hL with hm | hp
          . simp only [FreeS, List.mem_singleton] at hm; subst hm; simp at h1
          . rw [freeS_inPairV1] at hp; exact nomatch hp
        . rcases freeS_relativize _ _ Z hR with rfl | hm
          . simp at h1
          . rw [freeS_mapEdge, stringFormula_closed.2] at hm; exact nomatch hm
      . simp only [FreeS, List.mem_filter, mem_freeS_conj] at h2
        rcases h2.1 with hL | hR
        . rcases mem_freeS_iff.mp hL with hm | hp
          . simp only [FreeS, List.mem_singleton] at hm; subst hm; simp at h2
          . rw [freeS_inPairV2] at hp; exact nomatch hp
        . rcases freeS_relativize _ _ Z hR with rfl | hm
          . simp at h2
          . rw [freeS_mapEdge, stringFormula_closed.2] at hm; exact nomatch hm
      . simp only [mem_freeS_allNode, mem_freeS_imp, mem_freeS_conj, freeS_inPairV1,
          freeS_inPairV2, freeS_firstNodeInPair, FreeS, List.not_mem_nil, or_self] at hfp
      . simp only [mem_freeS_allNode, mem_freeS_imp, mem_freeS_conj, freeS_inPairV1,
          freeS_inPairV2, freeS_hasAnyBEdge, FreeS, List.not_mem_nil, or_self] at hsf
      . simp only [mem_freeS_allNode, mem_freeS_imp, FreeS, List.mem_append, mem_freeS_conj,
          freeS_inPairV1, freeS_inPairV2, freeS_firstNodeInPair, freeS_hasAnyBEdge,
          List.not_mem_nil, or_self] at hsb
  dom :=
    .disj (inPairV1 0)
      (conj (inPairV2 0) (.neg (.exNode 1 (conj (inPairV1 1) (.edge (Sum.inl (Sum.inr i)) 1 0)))))
  dom_freeF := fun z hz => by
    simp only [FreeF, mem_freeF_conj, List.mem_append] at hz
    rcases hz with h1 | (h2 | h3)
    . exact (freeF_inPairV1 0 z).mp h1
    . exact (freeF_inPairV2 0 z).mp h2
    . simp only [FreeF, List.mem_filter, mem_freeF_conj] at h3
      rcases h3.1 with h3a | h3b
      . rw [freeF_inPairV1] at h3a; subst h3a; simp at h3
      . simp only [List.mem_cons, List.not_mem_nil, or_false] at h3b
        rcases h3b with rfl | rfl; simp at h3; rfl
  dom_freeS := rfl
  phi := fun p => match p with
    | (Option.none, Option.none) => msoFalse
    | (Option.some a, Option.some b) =>
        conj (inPairV1 0) (conj (inPairV1 1) (conj (.edge (Sum.inl (Sum.inl a)) 0 1)
          (.exNode 2 (.exNode 3 (conj (inPairV2 2) (conj (inPairV2 3)
            (conj (.edge (Sum.inl (Sum.inr i)) 0 2) (conj (.edge (Sum.inl (Sum.inr i)) 1 3)
              (.edge (Sum.inl (Sum.inl b)) 2 3)))))))))
    | (Option.some a, Option.none) =>
        conj (inPairV1 0) (conj (inPairV1 1) (conj (.edge (Sum.inl (Sum.inl a)) 0 1)
          (.neg (.exNode 2 (conj (inPairV2 2) (.edge (Sum.inl (Sum.inr i)) 1 2))))))
    | (Option.none, Option.some b) =>
        .disj
          (conj (inPairV1 0) (conj (inPairV2 1)
            (conj (.exNode 2 (conj (inPairV2 2)
              (conj (.edge (Sum.inl (Sum.inr i)) 0 2) (.edge (Sum.inl (Sum.inl b)) 2 1))))
              (.neg (.exNode 2 (conj (inPairV1 2) (.edge (Sum.inl (Sum.inr i)) 2 1)))))))
          (conj (inPairV2 0) (conj (inPairV2 1)
            (conj (.neg (.exNode 2 (conj (inPairV1 2) (.edge (Sum.inl (Sum.inr i)) 2 0))))
              (conj (.neg (.exNode 2 (conj (inPairV1 2) (.edge (Sum.inl (Sum.inr i)) 2 1))))
                (.edge (Sum.inl (Sum.inl b)) 0 1)))))
  phi_freeF := fun c z hz => by
    cases c with | mk ca cb =>
    cases ca <;> cases cb
    . simp [msoFalse, msoTrue, FreeF] at hz
    . simp only [FreeF, List.mem_append, mem_freeF_conj] at hz
      rcases hz with (h0 | (h1 | (hex | hneg))) | (h0 | (h1 | (hneg0 | (hneg1 | heb))))
      . exact Or.inl ((freeF_inPairV1 0 z).mp h0)
      . exact Or.inr ((freeF_inPairV2 1 z).mp h1)
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hex; have hne := hex.2
        rcases hex.1 with hp2 | (hd | heb)
        . rw [freeF_inPairV2] at hp2; subst hp2; simp at hne
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> first | exact Or.inl rfl | (simp at hne)
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
          rcases heb with rfl | rfl <;> first | exact Or.inr rfl | (simp at hne)
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hneg; have hne := hneg.2
        rcases hneg.1 with hp2 | hd
        . rw [freeF_inPairV1] at hp2; subst hp2; simp at hne
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> first | exact Or.inr rfl | (simp at hne)
      . exact Or.inl ((freeF_inPairV2 0 z).mp h0)
      . exact Or.inr ((freeF_inPairV2 1 z).mp h1)
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hneg0; have hne := hneg0.2
        rcases hneg0.1 with hp2 | hd
        . rw [freeF_inPairV1] at hp2; subst hp2; simp at hne
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> first | exact Or.inl rfl | (simp at hne)
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hneg1; have hne := hneg1.2
        rcases hneg1.1 with hp2 | hd
        . rw [freeF_inPairV1] at hp2; subst hp2; simp at hne
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> first | exact Or.inr rfl | (simp at hne)
      . simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
        rcases heb with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    . simp only [mem_freeF_conj] at hz
      rcases hz with h0 | (h1 | (hea | hneg))
      . exact Or.inl ((freeF_inPairV1 0 z).mp h0)
      . exact Or.inr ((freeF_inPairV1 1 z).mp h1)
      . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hea
        rcases hea with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hneg; have hne := hneg.2
        rcases hneg.1 with hp2 | hd
        . rw [freeF_inPairV2] at hp2; subst hp2; simp at hne
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> first | exact Or.inr rfl | (simp at hne)
    . simp only [mem_freeF_conj] at hz
      rcases hz with h0 | (h1 | (hea | hex))
      . exact Or.inl ((freeF_inPairV1 0 z).mp h0)
      . exact Or.inr ((freeF_inPairV1 1 z).mp h1)
      . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hea
        rcases hea with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      . simp only [FreeF, List.mem_filter, mem_freeF_conj] at hex; have h2 := hex.2; have h3 := hex.1.2
        rcases hex.1.1 with hp2 | (hp3 | (hd0 | (hd1 | heb)))
        . rw [freeF_inPairV2] at hp2; subst hp2; simp at h2
        . rw [freeF_inPairV2] at hp3; subst hp3; simp at h3
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd0
          rcases hd0 with rfl | rfl <;> first | exact Or.inl rfl | (simp at h2)
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1
          rcases hd1 with rfl | rfl <;> first | exact Or.inr rfl | (simp at h3)
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
          rcases heb with rfl | rfl <;> first | (simp at h2; done) | (simp at h3)
  phi_freeS := fun c => by
    cases c with | mk ca cb => cases ca <;> cases cb <;>
      simp [msoFalse, msoTrue, conj, FreeS, freeS_inPairV1, freeS_inPairV2]
  psi := fun _ => msoTrue
  psi_freeF := fun _ _ h => nomatch h
  psi_freeS := fun _ => rfl

private theorem list_getElem_eq_of_idx {B : Type} {l : List B} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : i = j) : l[i]'hi = l[j]'hj := by
  subst heq; rfl

private theorem eval_mapEdge_bij {Sigma G1 G2 : Type} (f : G1 -> G2)
    (g1 : FinGraph Sigma G1) (g2 : FinGraph Sigma G2)
    (toFun : g1.V -> g2.V) (invFun : g2.V -> g1.V)
    (hleft : forall u, invFun (toFun u) = u) (hright : forall v, toFun (invFun v) = v) :
    forall (p : MSOFormula Sigma G1) (rho1 : Valuation g1) (rho2 : Valuation g2),
      (forall u v c, g1.edge u c v <-> g2.edge (toFun u) (f c) (toFun v)) ->
      (forall u, g1.label u = g2.label (toFun u)) ->
      (forall x, toFun (rho1.fn x) = rho2.fn x) ->
      (forall X u, rho1.fs X u <-> rho2.fs X (toFun u)) ->
      (eval g1 rho1 p <-> eval g2 rho2 (mapEdge f p)) := by
  intro p
  induction p with
  | lab s x => intro rho1 rho2 _ hlab hfn _; simp only [mapEdge, eval]; rw [hlab (rho1.fn x), hfn x]
  | edge c x y =>
      intro rho1 rho2 hedge _ hfn _; simp only [mapEdge, eval]; rw [hedge (rho1.fn x) (rho1.fn y) c, hfn x, hfn y]
  | mem x X => intro rho1 rho2 _ _ hfn hfs; simp only [mapEdge, eval]; rw [hfs X (rho1.fn x), hfn x]
  | neg p ih =>
      intro rho1 rho2 hedge hlab hfn hfs; simp only [mapEdge, eval]
      exact not_congr (ih rho1 rho2 hedge hlab hfn hfs)
  | disj p q ihp ihq =>
      intro rho1 rho2 hedge hlab hfn hfs; simp only [mapEdge, eval]
      exact or_congr (ihp rho1 rho2 hedge hlab hfn hfs) (ihq rho1 rho2 hedge hlab hfn hfs)
  | exNode x p ih =>
      intro rho1 rho2 hedge hlab hfn hfs
      simp only [mapEdge, eval]
      constructor
      . intro hex; cases hex with | intro u hu =>
        refine Exists.intro (toFun u) ((ih (rho1.updN x u) (rho2.updN x (toFun u))
          hedge hlab ?_ hfs).mp hu)
        intro z; simp only [Valuation.updN]; by_cases hzx : z = x
        . subst hzx; simp only [ite_true]
        . simp only [hzx, ite_false]; exact hfn z
      . intro hex; cases hex with | intro v hv =>
        refine Exists.intro (invFun v) ((ih (rho1.updN x (invFun v)) (rho2.updN x v)
          hedge hlab ?_ hfs).mpr hv)
        intro z; simp only [Valuation.updN]; by_cases hzx : z = x
        . subst hzx; simp only [ite_true]; exact hright v
        . simp only [hzx, ite_false]; exact hfn z
  | exSet X p ih =>
      intro rho1 rho2 hedge hlab hfn hfs
      simp only [mapEdge, eval]
      constructor
      . intro hex; cases hex with | intro S hS =>
        refine Exists.intro (fun v => S (invFun v))
          ((ih (rho1.updS X S) (rho2.updS X (fun v => S (invFun v))) hedge hlab hfn ?_).mp hS)
        intro Z u; simp only [Valuation.updS]; by_cases hZX : Z = X
        . subst hZX; simp only [ite_true, hleft]
        . simp only [hZX, ite_false]; exact hfs Z u
      . intro hex; cases hex with | intro S hS =>
        refine Exists.intro (fun u => S (toFun u))
          ((ih (rho1.updS X (fun u => S (toFun u))) (rho2.updS X S) hedge hlab hfn ?_).mpr hS)
        intro Z u; simp only [Valuation.updS]; by_cases hZX : Z = X
        . subst hZX; simp only [ite_true]
        . simp only [hZX, ite_false]; exact hfs Z u

private theorem eval_hasAnyBEdge_iff {B : Type} [FinAlpha B] {k : Nat}
    {h : FinGraph Unit (Sum (Sum B (Fin k)) Unit)} (rho : Valuation h) (x y : FVar) :
    eval h rho (hasAnyBEdge (B := B) (k := k) x y) <->
      exists b : B, h.edge (rho.fn x) (Sum.inl (Sum.inl b)) (rho.fn y) := by
  dsimp only [hasAnyBEdge]
  rw [eval_bigOr]
  constructor
  . intro hex; cases hex with | intro b hb => exact Exists.intro b hb.2
  . intro hex; cases hex with | intro b hb => exact Exists.intro b (And.intro (FinAlpha.mem_univ b) hb)

private theorem eval_firstNodeInPair_iff {B : Type} [FinAlpha B] {k : Nat}
    {h : FinGraph Unit (Sum (Sum B (Fin k)) Unit)} (rho : Valuation h) (x : FVar) :
    eval h rho (firstNodeInPair (B := B) (k := k) x) <->
      forall (z : h.V) (b : B), Not (h.edge z (Sum.inl (Sum.inl b)) (rho.fn x)) := by
  dsimp only [firstNodeInPair]
  simp only [eval]
  constructor
  . intro hnot z b he
    apply hnot
    refine Exists.intro z ((eval_hasAnyBEdge_iff _ (x + 1) x).mpr (Exists.intro b ?_))
    simpa [Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x)] using he
  . intro hno hex
    cases hex with | intro z hz =>
    cases (eval_hasAnyBEdge_iff (rho.updN (x + 1) z) (x + 1) x).mp hz with | intro b hb =>
    simp only [Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x), ite_false] at hb
    exact hno z b hb

private theorem eval_dom_pPair_iff {B : Type} [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k)
    {h : FinGraph Unit (Sum (Sum B (Fin k)) Unit)} (x : h.V) :
    eval h ((defaultValuation h).updN 0 x) (pPairTransducer B k i).dom <->
      pairV1 h x \/ (pairV2 h x /\ forall z, pairV1 h z -> Not (h.edge z (Sum.inl (Sum.inr i)) x)) := by
  dsimp only [pPairTransducer]
  rw [eval, eval_conj]
  simp only [eval_inPairV1_iff, eval_inPairV2_iff, Valuation.updN, ite_true]
  constructor
  . intro hd
    cases hd with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
        refine Or.inr (And.intro h2.1 (fun z hz hze => h2.2 ?_))
        refine Exists.intro z (by
          rw [eval_conj]; simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 1)), ite_false]
          exact And.intro hz hze)
  . intro hd
    cases hd with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
        refine Or.inr (And.intro h2.1 (fun hex => ?_))
        cases hex with | intro z hz =>
        rw [eval_conj] at hz
        simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 1)), ite_false] at hz
        exact h2.2 z hz.1 hz.2

/-- Well-formedness of `pPairTransducer B k i` on graphs satisfying `chi`. -/
theorem pPairTransducer_wf (B : Type) [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k) :
    SimpleWellFormed (pPairTransducer B k i) := by
  intro h hchi
  dsimp only [pPairTransducer, evalClosed] at hchi
  rw [eval_conj] at hchi
  have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hchi.1
  have hcomp := isPairGraph_components hp
  refine And.intro ?_ (And.intro ?_ ?_)
  . cases hp with | intro V1 h1 => cases h1 with | intro V2 h2 =>
    cases h2.1 with | intro u0 hu0 => cases h2.2.1 with | intro v0 hv0 =>
    refine Exists.intro u0 ((eval_dom_pPair_iff k i u0).mpr (Or.inl ?_))
    exact Exists.intro v0 ((h2.2.2.2 u0 v0).mpr (And.intro hu0 hv0))
  . intro x _
    refine Exists.intro () (And.intro ((eval_msoTrue _).mpr True.intro) (fun s' _ => Subsingleton.elim _ _))
  . intro c x y he
    cases c with | mk ca cb =>
    cases ca <;> cases cb
    . dsimp only [pPairTransducer] at he; rw [eval_msoFalse] at he; exact False.elim he
    . dsimp only [pPairTransducer] at he
      rw [eval] at he
      cases he with
      | inl hbr1 =>
          rw [eval_conj, eval_conj, eval_conj] at hbr1
          simp only [eval_inPairV1_iff, eval_inPairV2_iff, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 1)), ite_false] at hbr1
          have hx1 : pairV1 h x := hbr1.1
          have hy2 : pairV2 h y := hbr1.2.1
          have hne : Not (x = y) := fun hxy => (hcomp.2.2.1 x).2 (And.intro hx1 (by rw [hxy]; exact hy2))
          refine And.intro hne (And.intro ((eval_dom_pPair_iff k i x).mpr (Or.inl hx1))
            ((eval_dom_pPair_iff k i y).mpr (Or.inr (And.intro hy2 (fun z hz hze => hbr1.2.2.2 ?_)))))
          refine Exists.intro z (by
            rw [eval_conj]; simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false]
            exact And.intro hz hze)
      | inr hbr2 =>
          rw [eval_conj, eval_conj, eval_conj, eval_conj] at hbr2
          simp only [eval_inPairV2_iff, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 1)), ite_false] at hbr2
          have hx2 : pairV2 h x := hbr2.1
          have hy2 : pairV2 h y := hbr2.2.1
          have hne : Not (x = y) := fun hxy => by subst hxy; exact h.loopless x _ hbr2.2.2.2.2
          refine And.intro hne (And.intro ?_ ?_)
          . refine (eval_dom_pPair_iff k i x).mpr (Or.inr (And.intro hx2 (fun z hz hze => hbr2.2.2.1 ?_)))
            refine Exists.intro z (by
              rw [eval_conj]; simp only [eval_inPairV1_iff, eval, ite_true,
                (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false]
              exact And.intro hz hze)
          . refine (eval_dom_pPair_iff k i y).mpr (Or.inr (And.intro hy2 (fun z hz hze => hbr2.2.2.2.1 ?_)))
            refine Exists.intro z (by
              rw [eval_conj]; simp only [eval_inPairV1_iff, eval, ite_true,
                (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false]
              exact And.intro hz hze)
    . dsimp only [pPairTransducer] at he
      rw [eval_conj, eval_conj, eval_conj] at he
      simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), ite_false] at he
      have hne : Not (x = y) := fun hxy => by subst hxy; exact h.loopless x _ he.2.2.1
      exact And.intro hne (And.intro ((eval_dom_pPair_iff k i x).mpr (Or.inl he.1))
        ((eval_dom_pPair_iff k i y).mpr (Or.inl he.2.1)))
    . dsimp only [pPairTransducer] at he
      rw [eval_conj, eval_conj, eval_conj] at he
      simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), ite_false] at he
      have hne : Not (x = y) := fun hxy => by subst hxy; exact h.loopless x _ he.2.2.1
      exact And.intro hne (And.intro ((eval_dom_pPair_iff k i x).mpr (Or.inl he.1))
        ((eval_dom_pPair_iff k i y).mpr (Or.inl he.2.1)))

/-- Unpack component string graphs, `d_j` exclusivity, and exact prefix alignment from `chi`. -/
private theorem pPairTransducer_chi_elim {B : Type} [FinAlpha B] [DecidableEq B]
    (k : Nat) (i : Fin k) (h : FinGraph Unit (Sum (Sum B (Fin k)) Unit))
    (hchi : evalClosed (pPairTransducer B k i).chi h) :
    exists (hp : IsPairGraph h) (u v : List B)
      (iso1 : GraphIso (dropDeltaComp1 hp) (edGr u))
      (iso2 : GraphIso (dropDeltaComp2 hp) (edGr v)),
      (forall a b (j : Fin k), h.edge a (Sum.inl (Sum.inr j)) b ->
        j = i /\ pairV1 h a /\ pairV2 h b) /\
      (forall a b (c : B), h.edge a (Sum.inl (Sum.inl c)) b ->
        (pairV1 h a /\ pairV1 h b) \/ (pairV2 h a /\ pairV2 h b)) /\
      (forall (m : Fin (u.length + 1)) (n : Fin (v.length + 1)),
        h.edge (iso1.invFun m).1 (Sum.inl (Sum.inr i)) (iso2.invFun n).1 <-> m.val = n.val) := by
  dsimp only [pPairTransducer, evalClosed] at hchi
  rw [eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj] at hchi
  have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hchi.1
  have hnc := hchi.2.1
  have hc1 := hchi.2.2.1
  have hc2 := hchi.2.2.2.1
  have hfp := hchi.2.2.2.2.1
  have hsf := hchi.2.2.2.2.2.1
  have hsb := hchi.2.2.2.2.2.2
  have hcomp := isPairGraph_components hp
  have hd_excl : forall a b (j : Fin k), h.edge a (Sum.inl (Sum.inr j)) b ->
      j = i /\ pairV1 h a /\ pairV2 h b := by
    simp only [eval_allNode, eval_conj, eval_bigAnd, eval_imp, eval, Valuation.updN, ite_true,
      (by decide : Not ((0 : FVar) = 1)), ite_false] at hnc
    intro a b j he
    have hj := (hnc a b).1 j (FinAlpha.mem_univ j) he
    by_cases hji : j = i
    . simp only [hji, ite_true, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
        (by decide : Not ((0 : FVar) = 1)), ite_false] at hj
      exact And.intro hji hj
    . rw [ite_eq_right hji, eval_msoFalse] at hj; exact False.elim hj
  have hb_noCross : forall a b (c : B), h.edge a (Sum.inl (Sum.inl c)) b ->
      (pairV1 h a /\ pairV1 h b) \/ (pairV2 h a /\ pairV2 h b) := by
    simp only [eval_allNode, eval_conj, eval_bigAnd, eval_imp, eval, eval_inPairV1_iff,
      eval_inPairV2_iff, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
      ite_false] at hnc
    intro a b c he
    exact (hnc a b).2 c (FinAlpha.mem_univ c) he
  have hne1 : exists x : h.V, pairV1 h x := hcomp.1
  have hne2 : exists y : h.V, pairV2 h y := hcomp.2.1
  have hstr1 : evalClosed (stringFormula : MSOFormula Unit B) (dropDeltaComp1 hp) := by
    rw [eval] at hc1
    cases hc1 with | intro S1 hS1 =>
    rw [eval_conj] at hS1
    simp only [eval_allNode, eval_iff, eval, eval_inPairV1_iff, Valuation.updS, Valuation.updN,
      ite_true] at hS1
    have hS1_eq : forall x, S1 x <-> pairV1 h x := hS1.1
    have hY_fresh : Not (Membership.mem (AllS (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
        Sum (Sum B (Fin k)) Unit)) (stringFormula : MSOFormula Unit B)))
        (maxAllS (stringFormula : MSOFormula Unit B) + 1)) := by
      intro hm
      have h1 := le_maxAllS _ (maxAllS (stringFormula : MSOFormula Unit B) + 1) hm
      rw [maxAllS_mapEdge] at h1
      exact absurd h1 (Nat.not_succ_le_self _)
    have hmapcl : Closed (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
        Sum (Sum B (Fin k)) Unit)) (stringFormula : MSOFormula Unit B)) :=
      closed_mapEdge _ stringFormula_closed
    have hrel := (relativize_evalClosed_iff (S := pairV1 h) hne1 hmapcl hY_fresh
      ((defaultValuation h).updS (maxAllS (stringFormula : MSOFormula Unit B) + 1) S1)
      (fun v => by simp only [Valuation.updS, ite_true]; exact hS1_eq v)).mpr hS1.2
    refine (eval_mapEdge_bij (fun b : B => (Sum.inl (Sum.inl b) : Sum (Sum B (Fin k)) Unit))
      (dropDeltaComp1 hp) (h.inducedSubgraph (pairV1 h) hne1) id id (fun _ => rfl) (fun _ => rfl)
      (stringFormula : MSOFormula Unit B) (defaultValuation _) (defaultValuation _)
      (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl)).mpr hrel
  have hstr2 : evalClosed (stringFormula : MSOFormula Unit B) (dropDeltaComp2 hp) := by
    rw [eval] at hc2
    cases hc2 with | intro S2 hS2 =>
    rw [eval_conj] at hS2
    simp only [eval_allNode, eval_iff, eval, eval_inPairV2_iff, Valuation.updS, Valuation.updN,
      ite_true] at hS2
    have hS2_eq : forall x, S2 x <-> pairV2 h x := hS2.1
    have hY_fresh : Not (Membership.mem (AllS (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
        Sum (Sum B (Fin k)) Unit)) (stringFormula : MSOFormula Unit B)))
        (maxAllS (stringFormula : MSOFormula Unit B) + 1)) := by
      intro hm
      have h1 := le_maxAllS _ (maxAllS (stringFormula : MSOFormula Unit B) + 1) hm
      rw [maxAllS_mapEdge] at h1
      exact absurd h1 (Nat.not_succ_le_self _)
    have hmapcl : Closed (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
        Sum (Sum B (Fin k)) Unit)) (stringFormula : MSOFormula Unit B)) :=
      closed_mapEdge _ stringFormula_closed
    have hrel := (relativize_evalClosed_iff (S := pairV2 h) hne2 hmapcl hY_fresh
      ((defaultValuation h).updS (maxAllS (stringFormula : MSOFormula Unit B) + 1) S2)
      (fun v => by simp only [Valuation.updS, ite_true]; exact hS2_eq v)).mpr hS2.2
    refine (eval_mapEdge_bij (fun b : B => (Sum.inl (Sum.inl b) : Sum (Sum B (Fin k)) Unit))
      (dropDeltaComp2 hp) (h.inducedSubgraph (pairV2 h) hne2) id id (fun _ => rfl) (fun _ => rfl)
      (stringFormula : MSOFormula Unit B) (defaultValuation _) (defaultValuation _)
      (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl)).mpr hrel
  cases (evalClosed_stringFormula_edGr_iff (dropDeltaComp1 hp)).mp hstr1 with | intro u hu =>
  cases hu with | intro iso1 =>
  cases (evalClosed_stringFormula_edGr_iff (dropDeltaComp2 hp)).mp hstr2 with | intro v hv =>
  cases hv with | intro iso2 =>
  have he1 : forall (m m' : Fin (u.length + 1)) (b : B),
      h.edge (iso1.invFun m).1 (Sum.inl (Sum.inl b)) (iso1.invFun m').1 <->
        exists hlt : m.val < u.length, m'.val = m.val + 1 /\ u[m.val]'hlt = b := by
    intro m m' b
    change (dropDeltaComp1 hp).edge (iso1.invFun m) b (iso1.invFun m') <-> _
    have hr1 := iso1.right_inv m; have hr2 := iso1.right_inv m'
    rw [iso1.map_edge, hr1, hr2]
    exact Iff.rfl
  have he2 : forall (n n' : Fin (v.length + 1)) (b : B),
      h.edge (iso2.invFun n).1 (Sum.inl (Sum.inl b)) (iso2.invFun n').1 <->
        exists hlt : n.val < v.length, n'.val = n.val + 1 /\ v[n.val]'hlt = b := by
    intro n n' b
    change (dropDeltaComp2 hp).edge (iso2.invFun n) b (iso2.invFun n') <-> _
    have hr1 := iso2.right_inv n; have hr2 := iso2.right_inv n'
    rw [iso2.map_edge, hr1, hr2]
    exact Iff.rfl
  have hf1_0 : forall z (b : B), Not (h.edge z (Sum.inl (Sum.inl b)) (iso1.invFun (Fin.mk 0
      (Nat.zero_lt_succ _))).1) := by
    intro z b he
    have hz1 := ((hb_noCross z _ b he).resolve_right (fun h2 => (hcomp.2.2.1 _).2
      (And.intro (iso1.invFun (Fin.mk 0 (Nat.zero_lt_succ _))).2 h2.2))).1
    let mz := iso1.toFun (Subtype.mk z hz1)
    have hzm : (iso1.invFun mz).1 = z := congrArg Subtype.val (iso1.left_inv (Subtype.mk z hz1))
    rw [<- hzm] at he
    have hstep := (he1 mz (Fin.mk 0 (Nat.zero_lt_succ _)) b).mp he
    cases hstep with | intro _ hs => exact absurd hs.1 (Nat.succ_ne_zero _).symm
  have hf2_0 : forall z (b : B), Not (h.edge z (Sum.inl (Sum.inl b)) (iso2.invFun (Fin.mk 0
      (Nat.zero_lt_succ _))).1) := by
    intro z b he
    have hz2 := ((hb_noCross z _ b he).resolve_left (fun h1 => (hcomp.2.2.1 _).2
      (And.intro h1.2 (iso2.invFun (Fin.mk 0 (Nat.zero_lt_succ _))).2))).1
    let nz := iso2.toFun (Subtype.mk z hz2)
    have hzn : (iso2.invFun nz).1 = z := congrArg Subtype.val (iso2.left_inv (Subtype.mk z hz2))
    rw [<- hzn] at he
    have hstep := (he2 nz (Fin.mk 0 (Nat.zero_lt_succ _)) b).mp he
    cases hstep with | intro _ hs => exact absurd hs.1 (Nat.succ_ne_zero _).symm
  have halign_aux : forall (a : Nat) (ha : a <= u.length) (n : Fin (v.length + 1)),
      h.edge (iso1.invFun (Fin.mk a (Nat.lt_succ_of_le ha))).1 (Sum.inl (Sum.inr i)) (iso2.invFun n).1 <->
        a = n.val := by
    intro a
    induction a with
    | zero =>
        intro ha n
        constructor
        . intro he
          simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
            eval, Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 6)), ite_false] at hsb
          have hsb0 := hsb (iso1.invFun (Fin.mk 0 (Nat.lt_succ_of_le ha))).1 (iso2.invFun n).1
            (And.intro (iso1.invFun _).2 (And.intro (iso2.invFun n).2 he))
          cases hsb0 with
          | inl hfirst =>
              have hfn2 := (eval_firstNodeInPair_iff _ 6).mp (by
                simpa [Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 6)), ite_false] using hfirst.2)
              cases n with | mk nv hn =>
              cases nv with
              | zero => rfl
              | succ n' =>
                  exfalso
                  have hnv : n' < v.length := by omega
                  have hprev : h.edge (iso2.invFun (Fin.mk n' (by omega))).1
                      (Sum.inl (Sum.inl (v[n']'hnv))) (iso2.invFun (Fin.mk (n' + 1) hn)).1 :=
                    (he2 _ _ _).mpr (Exists.intro hnv (And.intro rfl rfl))
                  exact hfn2 _ _ hprev
          | inr hex =>
              cases hex with | intro x0 hx0 => cases hx0 with | intro y4 hy4 =>
              simp only [(by decide : Not ((0 : FVar) = 4)), ite_false] at hy4
              have hbx := (eval_hasAnyBEdge_iff _ 0 2).mp (by
                simpa [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 4)),
                  (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((2 : FVar) = 4)),
                  (by decide : Not ((2 : FVar) = 6)), ite_false] using hy4.2.2.1)
              cases hbx with | intro b hb => exact False.elim (hf1_0 x0 b hb)
        . intro h0
          have hn0 : n = (Fin.mk 0 (Nat.zero_lt_succ _)) := Fin.ext h0.symm
          rw [hn0]
          simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
            eval, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false] at hfp
          refine hfp _ _ (And.intro (iso1.invFun _).2 (And.intro (iso2.invFun _).2 (And.intro ?_ ?_)))
          . refine (eval_firstNodeInPair_iff _ 0).mpr (fun z b he => ?_)
            dsimp only at he; rw [ite_eq_right (by decide : Not ((0 : FVar) = 2)), ite_eq_left rfl] at he
            exact hf1_0 z b he
          . refine (eval_firstNodeInPair_iff _ 2).mpr (fun z b he => ?_)
            dsimp only at he; rw [ite_eq_left rfl] at he
            exact hf2_0 z b he
    | succ a' ih =>
        intro ha n
        have ha' : a' < u.length := Nat.lt_of_succ_le ha
        have ha'_le : a' <= u.length := Nat.le_of_lt ha'
        constructor
        . intro he
          simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
            eval, Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 6)), ite_false] at hsb
          have hsb0 := hsb (iso1.invFun (Fin.mk (a' + 1) (Nat.lt_succ_of_le ha))).1 (iso2.invFun n).1
            (And.intro (iso1.invFun _).2 (And.intro (iso2.invFun n).2 he))
          cases hsb0 with
          | inl hfirst =>
              have hfn1 := (eval_firstNodeInPair_iff _ 2).mp (by
                simpa [Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 6)), ite_false] using hfirst.1)
              have hprev : h.edge (iso1.invFun (Fin.mk a' (Nat.lt_succ_of_le ha'_le))).1
                  (Sum.inl (Sum.inl (u[a']'ha')))
                  (iso1.invFun (Fin.mk (a' + 1) (Nat.lt_succ_of_le ha))).1 :=
                (he1 _ _ _).mpr (Exists.intro ha' (And.intro rfl rfl))
              exact False.elim (hfn1 _ _ hprev)
          | inr hex =>
              cases hex with | intro x0 hx0 => cases hx0 with | intro y4 hy4 =>
              simp only [(by decide : Not ((0 : FVar) = 4)), ite_false] at hy4
              have hbx := (eval_hasAnyBEdge_iff _ 0 2).mp (by
                simpa [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 4)),
                  (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((2 : FVar) = 4)),
                  (by decide : Not ((2 : FVar) = 6)), ite_false] using hy4.2.2.1)
              have hby := (eval_hasAnyBEdge_iff _ 4 6).mp (by
                simpa [Valuation.updN, ite_true, (by decide : Not ((4 : FVar) = 6)),
                  (by decide : Not ((2 : FVar) = 4)), (by decide : Not ((0 : FVar) = 4)),
                  (by decide : Not ((0 : FVar) = 6)), ite_false] using hy4.2.2.2.1)
              cases hbx with | intro bx hbx' =>
              cases hby with | intro by' hby' =>
              let mx := iso1.toFun (Subtype.mk x0 hy4.1)
              have hxm : (iso1.invFun mx).1 = x0 := congrArg Subtype.val (iso1.left_inv (Subtype.mk x0 hy4.1))
              rw [<- hxm] at hbx'
              have hmx := (he1 mx (Fin.mk (a' + 1) (Nat.lt_succ_of_le ha)) bx).mp hbx'
              cases hmx with | intro _ hmxs =>
              have hmx_eq : mx = Fin.mk a' (Nat.lt_succ_of_le ha'_le) := by
                apply Fin.ext; have hmxv : a' + 1 = mx.val + 1 := hmxs.1; dsimp only; omega
              let ny := iso2.toFun (Subtype.mk y4 hy4.2.1)
              have hyn : (iso2.invFun ny).1 = y4 := congrArg Subtype.val (iso2.left_inv (Subtype.mk y4 hy4.2.1))
              rw [<- hyn] at hby'
              have hny := (he2 ny n by').mp hby'
              have he_prev : h.edge (iso1.invFun (Fin.mk a' (Nat.lt_succ_of_le ha'_le))).1
                  (Sum.inl (Sum.inr i)) (iso2.invFun ny).1 := by
                rw [<- hmx_eq, hxm, hyn]; exact hy4.2.2.2.2
              have ha_eq := (ih ha'_le ny).mp he_prev
              cases hny with | intro _ hs => omega
        . intro hsucc
          have hn' : a' < v.length := by omega
          have he_prev : h.edge (iso1.invFun (Fin.mk a' (Nat.lt_succ_of_le ha'_le))).1
              (Sum.inl (Sum.inr i)) (iso2.invFun (Fin.mk a' (Nat.lt_succ_of_le (Nat.le_of_lt hn')))).1 :=
            (ih ha'_le _).mpr rfl
          have hn_eq : n = (Fin.mk (a' + 1) (Nat.lt_succ_of_le hn')) := Fin.ext hsucc.symm
          rw [hn_eq]
          simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
            eval, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)),
            (by decide : Not ((0 : FVar) = 4)), (by decide : Not ((0 : FVar) = 6)),
            (by decide : Not ((2 : FVar) = 4)), (by decide : Not ((2 : FVar) = 6)),
            (by decide : Not ((4 : FVar) = 6)), ite_false] at hsf
          refine hsf (iso1.invFun (Fin.mk a' _)).1 (iso1.invFun (Fin.mk (a' + 1) _)).1
            (iso2.invFun (Fin.mk a' _)).1 (iso2.invFun (Fin.mk (a' + 1) _)).1
            (And.intro (iso1.invFun _).2 (And.intro (iso1.invFun _).2 (And.intro (iso2.invFun _).2
              (And.intro (iso2.invFun _).2 (And.intro ?_ (And.intro ?_ he_prev))))))
          . refine (eval_hasAnyBEdge_iff _ 0 2).mpr (Exists.intro (u[a']'ha') ?_)
            simp only [ite_true, (by decide : Not ((0 : FVar) = 2)),
              (by decide : Not ((0 : FVar) = 4)), (by decide : Not ((0 : FVar) = 6)),
              (by decide : Not ((2 : FVar) = 4)), (by decide : Not ((2 : FVar) = 6)), ite_false]
            exact (he1 _ _ _).mpr (Exists.intro ha' (And.intro rfl rfl))
          . refine (eval_hasAnyBEdge_iff _ 4 6).mpr (Exists.intro (v[a']'hn') ?_)
            simp only [ite_true, (by decide : Not ((4 : FVar) = 6)), ite_false]
            exact (he2 _ _ _).mpr (Exists.intro hn' (And.intro rfl rfl))
  refine Exists.intro hp (Exists.intro u (Exists.intro v (Exists.intro iso1 (Exists.intro iso2
    (And.intro hd_excl (And.intro hb_noCross (fun m n => halign_aux m.val (Nat.le_of_lt_succ m.isLt) n)))))))

/-- Canonical `GraphIso` between `pPairTransducer.outGraph` and `edGr (conv2 u v)`. -/
private theorem pPairTransducer_outGraph_iso {B : Type} [FinAlpha B] [DecidableEq B]
    (k : Nat) (i : Fin k) (h : FinGraph Unit (Sum (Sum B (Fin k)) Unit))
    (hchi : evalClosed (pPairTransducer B k i).chi h) :
    exists (hp : IsPairGraph h) (u v : List B),
      Nonempty (GraphIso (dropDeltaComp1 hp) (edGr u)) /\
      Nonempty (GraphIso (dropDeltaComp2 hp) (edGr v)) /\
      Nonempty (GraphIso ((pPairTransducer B k i).outGraph (pPairTransducer_wf B k i) h hchi)
        (edGr (conv2 u v))) := by
  cases pPairTransducer_chi_elim k i h hchi with | intro hp h1 =>
  cases h1 with | intro u h2 => cases h2 with | intro v h3 =>
  cases h3 with | intro iso1 h4 => cases h4 with | intro iso2 h5 =>
  have hd_excl := h5.1; have _hb_noCross := h5.2.1; have halign := h5.2.2
  have hcomp := isPairGraph_components hp
  let gOut := (pPairTransducer B k i).outGraph (pPairTransducer_wf B k i) h hchi
  have hdom_v : forall w : gOut.V, pairV1 h w.1 \/
      (pairV2 h w.1 /\ forall z, pairV1 h z -> Not (h.edge z (Sum.inl (Sum.inr i)) w.1)) :=
    fun w => (eval_dom_pPair_iff k i w.1).mp w.2
  let toFun : gOut.V -> Fin ((conv2 u v).length + 1) := fun w =>
    @dite (Fin ((conv2 u v).length + 1)) (pairV1 h w.1) (Classical.propDecidable (pairV1 h w.1))
      (fun hw1 =>
        let m := iso1.toFun (Subtype.mk w.1 hw1)
        Fin.mk m.val (by
          rw [conv2_length]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.isLt) (Nat.le_max_left _ _))))
      (fun hw1 =>
        let hw2 : pairV2 h w.1 := (hdom_v w).resolve_left hw1 |>.1
        let n := iso2.toFun (Subtype.mk w.1 hw2)
        Fin.mk n.val (by
          rw [conv2_length]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ n.isLt) (Nat.le_max_right _ _))))
  let invFun : Fin ((conv2 u v).length + 1) -> gOut.V := fun r =>
    if hr : r.val <= u.length then
      let u1 := iso1.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr))
      Subtype.mk u1.1 ((eval_dom_pPair_iff k i u1.1).mpr (Or.inl u1.2))
    else
      have hr2 : r.val <= v.length := by
        have hlen : r.val < max u.length v.length + 1 :=
          Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
        omega
      let v2 := iso2.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr2))
      Subtype.mk v2.1 ((eval_dom_pPair_iff k i v2.1).mpr (Or.inr (And.intro v2.2 (fun z hz hze => by
        let mz := iso1.toFun (Subtype.mk z hz)
        have hzm : (iso1.invFun mz).1 = z := congrArg Subtype.val (iso1.left_inv (Subtype.mk z hz))
        rw [<- hzm] at hze
        have heq := (halign mz (Fin.mk r.val (Nat.lt_succ_of_le hr2))).mp hze
        dsimp only at heq
        exact absurd heq (by have := mz.isLt; omega)))))
  have hto_1 : forall (w : gOut.V) (hw1 : pairV1 h w.1),
      (toFun w).val = (iso1.toFun (Subtype.mk w.1 hw1)).val := by
    intro w hw1; dsimp only [toFun]; rw [dite_eq_left hw1]
  have hto_2 : forall (w : gOut.V) (hw1 : Not (pairV1 h w.1)) (hw2 : pairV2 h w.1),
      (toFun w).val = (iso2.toFun (Subtype.mk w.1 hw2)).val := by
    intro w hw1 _hw2; dsimp only [toFun]; rw [dite_eq_right hw1]
  have hinv_le : forall (r : Fin ((conv2 u v).length + 1)) (hr : r.val <= u.length),
      (invFun r).1 = (iso1.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr))).1 := by
    intro r hr; dsimp only [invFun]
    cases Nat.decLe r.val u.length with | isTrue _ => rfl | isFalse hn => exact absurd hr hn
  have hinv_gt : forall (r : Fin ((conv2 u v).length + 1)) (hr : Not (r.val <= u.length)) (hr2 : r.val <= v.length),
      (invFun r).1 = (iso2.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr2))).1 := by
    intro r hr _hr2; dsimp only [invFun]
    cases Nat.decLe r.val u.length with | isTrue ht => exact absurd ht hr | isFalse _ => rfl
  have hleft : forall w : gOut.V, invFun (toFun w) = w := by
    intro w
    apply Subtype.ext
    by_cases hw1 : pairV1 h w.1
    . have hm_eq := hto_1 w hw1
      have hm : (toFun w).val <= u.length := by rw [hm_eq]; exact Nat.le_of_lt_succ (iso1.toFun _).isLt
      rw [hinv_le (toFun w) hm]
      have hfin : (Fin.mk (toFun w).val (Nat.lt_succ_of_le hm) : Fin (u.length + 1)) =
          iso1.toFun (Subtype.mk w.1 hw1) := Fin.ext hm_eq
      rw [hfin]
      exact congrArg Subtype.val (iso1.left_inv (Subtype.mk w.1 hw1))
    . have hdom2 := (hdom_v w).resolve_left hw1
      have hn_eq := hto_2 w hw1 hdom2.1
      have hn_le : (toFun w).val <= v.length := by rw [hn_eq]; exact Nat.le_of_lt_succ (iso2.toFun _).isLt
      have hgt : Not ((toFun w).val <= u.length) := by
        intro hle
        rw [hn_eq] at hle
        let u1 := iso1.invFun (Fin.mk (iso2.toFun (Subtype.mk w.1 hdom2.1)).val (Nat.lt_succ_of_le hle))
        have hed : h.edge u1.1 (Sum.inl (Sum.inr i)) (iso2.invFun (iso2.toFun (Subtype.mk w.1 hdom2.1))).1 :=
          (halign _ _).mpr rfl
        have hwn : (iso2.invFun (iso2.toFun (Subtype.mk w.1 hdom2.1))).1 = w.1 :=
          congrArg Subtype.val (iso2.left_inv (Subtype.mk w.1 hdom2.1))
        rw [hwn] at hed
        exact hdom2.2 u1.1 u1.2 hed
      rw [hinv_gt (toFun w) hgt hn_le]
      have hfin : (Fin.mk (toFun w).val (Nat.lt_succ_of_le hn_le) : Fin (v.length + 1)) =
          iso2.toFun (Subtype.mk w.1 hdom2.1) := Fin.ext hn_eq
      rw [hfin]
      exact congrArg Subtype.val (iso2.left_inv (Subtype.mk w.1 hdom2.1))
  have hright : forall r : Fin ((conv2 u v).length + 1), toFun (invFun r) = r := by
    intro r
    apply Fin.ext
    by_cases hr : r.val <= u.length
    . have hinv := hinv_le r hr
      let u1 := iso1.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr))
      have hw1 : pairV1 h (invFun r).1 := by rw [hinv]; exact u1.2
      rw [hto_1 (invFun r) hw1]
      have hsub : Subtype.mk (invFun r).1 hw1 = u1 := Subtype.ext hinv
      rw [hsub]
      exact congrArg Fin.val (iso1.right_inv (Fin.mk r.val (Nat.lt_succ_of_le hr)))
    . have hr2 : r.val <= v.length := by
        have hlen : r.val < max u.length v.length + 1 :=
          Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
        omega
      have hinv := hinv_gt r hr hr2
      let v2 := iso2.invFun (Fin.mk r.val (Nat.lt_succ_of_le hr2))
      have hnot1 : Not (pairV1 h (invFun r).1) := by
        rw [hinv]; exact fun h1 => (hcomp.2.2.1 v2.1).2 (And.intro h1 v2.2)
      have hw2 : pairV2 h (invFun r).1 := by rw [hinv]; exact v2.2
      rw [hto_2 (invFun r) hnot1 hw2]
      have hsub : Subtype.mk (invFun r).1 hw2 = v2 := Subtype.ext hinv
      rw [hsub]
      exact congrArg Fin.val (iso2.right_inv (Fin.mk r.val (Nat.lt_succ_of_le hr2)))
  have he1 : forall (m m' : Fin (u.length + 1)) (b : B),
      h.edge (iso1.invFun m).1 (Sum.inl (Sum.inl b)) (iso1.invFun m').1 <->
        exists hlt : m.val < u.length, m'.val = m.val + 1 /\ u[m.val]'hlt = b := by
    intro m m' b
    change (dropDeltaComp1 hp).edge (iso1.invFun m) b (iso1.invFun m') <-> _
    have hr1 := iso1.right_inv m; have hr2 := iso1.right_inv m'
    rw [iso1.map_edge, hr1, hr2]
    exact Iff.rfl
  have he2 : forall (n n' : Fin (v.length + 1)) (b : B),
      h.edge (iso2.invFun n).1 (Sum.inl (Sum.inl b)) (iso2.invFun n').1 <->
        exists hlt : n.val < v.length, n'.val = n.val + 1 /\ v[n.val]'hlt = b := by
    intro n n' b
    change (dropDeltaComp2 hp).edge (iso2.invFun n) b (iso2.invFun n') <-> _
    have hr1 := iso2.right_inv n; have hr2 := iso2.right_inv n'
    rw [iso2.map_edge, hr1, hr2]
    exact Iff.rfl
  have hmap_inv : forall (r s : Fin ((conv2 u v).length + 1)) (c : Prod (Option B) (Option B)),
      gOut.edge (invFun r) c (invFun s) <-> (edGr (conv2 u v)).edge r c s := by
    intro r s c
    cases c with | mk ca cb =>
    cases ca <;> cases cb
    . constructor
      . intro hed; dsimp only [gOut, SimpleNoncopyingTransducer.outGraph, pPairTransducer] at hed
        rw [eval_msoFalse] at hed; exact False.elim hed
      . intro hed; cases hed with | intro hlt hc =>
        have hge := conv2_getElem r.val u v hlt
        rw [hc.2] at hge
        by_cases hru : r.val < u.length
        . simp [hru] at hge
        . by_cases hrv : r.val < v.length
          . simp [hru, hrv] at hge
          . have hlen : r.val < max u.length v.length :=
              Nat.lt_of_lt_of_eq hlt (conv2_length u v)
            omega
    . rename_i b
      dsimp only [gOut, SimpleNoncopyingTransducer.outGraph, pPairTransducer, edGr, FinGraph.stringGraph]
      constructor
      . intro hed
        rw [eval] at hed
        cases hed with
        | inl hbr1 =>
            rw [eval_conj, eval_conj, eval_conj] at hbr1
            simp only [eval_inPairV1_iff, eval_inPairV2_iff, eval, Valuation.updN, ite_true,
              (by decide : Not ((0 : FVar) = 1)), ite_false] at hbr1
            have hrl := Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
            have hsl := Nat.lt_of_lt_of_eq s.isLt (congrArg Nat.succ (conv2_length u v))
            have hr_le : r.val <= u.length := by
              by_cases hr : r.val <= u.length; exact hr
              rw [hinv_gt r hr (by omega)] at hbr1
              exact False.elim ((hcomp.2.2.1 _).2 (And.intro hbr1.1 (iso2.invFun _).2))
            have hs_gt : Not (s.val <= u.length) := by
              intro hs; rw [hinv_le s hs] at hbr1
              exact (hcomp.2.2.1 _).2 (And.intro (iso1.invFun _).2 hbr1.2.1)
            have hs_le : s.val <= v.length := by omega
            rw [hinv_le r hr_le, hinv_gt s hs_gt hs_le] at hbr1
            cases hbr1.2.2.1 with | intro u2 hu2 =>
            rw [eval_conj, eval_conj] at hu2
            simp only [eval_inPairV2_iff, eval, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false] at hu2
            let n2 := iso2.toFun (Subtype.mk u2 hu2.1)
            have hun : (iso2.invFun n2).1 = u2 := congrArg Subtype.val (iso2.left_inv (Subtype.mk u2 hu2.1))
            have hed2 := hu2.2.1; have heb2 := hu2.2.2
            rw [<- hun] at hed2 heb2
            have hrn : r.val = n2.val := (halign _ n2).mp hed2
            have hstep := (he2 n2 (Fin.mk s.val (Nat.lt_succ_of_le hs_le)) b).mp heb2
            cases hstep with | intro hrv hseq =>
            dsimp only at hseq
            have hlt : r.val < (conv2 u v).length :=
              Nat.lt_of_lt_of_eq (by omega : r.val < max u.length v.length) (conv2_length u v).symm
            refine Exists.intro hlt (And.intro (by omega) ?_)
            rw [conv2_getElem r.val u v hlt]
            have hru_n : Not (r.val < u.length) := by omega
            have hrv' : r.val < v.length := by omega
            simp only [hru_n, hrv', dite_false, dite_true]
            have hveq : v[r.val]'hrv' = b := (list_getElem_eq_of_idx hrv' hrv hrn).trans hseq.2
            rw [hveq]
        | inr hbr2 =>
            rw [eval_conj, eval_conj, eval_conj, eval_conj] at hbr2
            simp only [eval_inPairV2_iff, eval, Valuation.updN, ite_true,
              (by decide : Not ((0 : FVar) = 1)), ite_false] at hbr2
            have hrl := Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
            have hsl := Nat.lt_of_lt_of_eq s.isLt (congrArg Nat.succ (conv2_length u v))
            have hr_gt : Not (r.val <= u.length) := by
              intro hr; rw [hinv_le r hr] at hbr2
              exact (hcomp.2.2.1 _).2 (And.intro (iso1.invFun _).2 hbr2.1)
            have hs_gt : Not (s.val <= u.length) := by
              intro hs; rw [hinv_le s hs] at hbr2
              exact (hcomp.2.2.1 _).2 (And.intro (iso1.invFun _).2 hbr2.2.1)
            have hr_le : r.val <= v.length := by omega
            have hs_le : s.val <= v.length := by omega
            rw [hinv_gt r hr_gt hr_le, hinv_gt s hs_gt hs_le] at hbr2
            have hstep := Iff.mp (he2 (Fin.mk r.val (Nat.lt_succ_of_le hr_le))
              (Fin.mk s.val (Nat.lt_succ_of_le hs_le)) b) hbr2.2.2.2.2
            cases hstep with | intro hrv hseq =>
            dsimp only at hrv hseq
            have hlt : r.val < (conv2 u v).length :=
              Nat.lt_of_lt_of_eq (by omega : r.val < max u.length v.length) (conv2_length u v).symm
            refine Exists.intro hlt (And.intro hseq.1 ?_)
            rw [conv2_getElem r.val u v hlt]
            have hru_n : Not (r.val < u.length) := by omega
            simp only [hru_n, hrv, dite_false, dite_true, hseq.2]
      . intro hed
        cases hed with | intro hlt hget =>
        have hge := conv2_getElem r.val u v hlt
        rw [hget.2] at hge
        have hru : Not (r.val < u.length) := by
          intro hr'; simp [hr'] at hge
        have hrv : r.val < v.length := by
          by_cases hrv' : r.val < v.length
          . exact hrv'
          . simp [hru, hrv'] at hge
        have hvb : v[r.val]'hrv = b := by
          rw [dite_eq_right hru, dite_eq_left hrv] at hge
          exact (Option.some.inj (Prod.mk.inj hge).2).symm
        have hs_gt : Not (s.val <= u.length) := by omega
        have hs_le : s.val <= v.length := by omega
        rw [eval]
        by_cases hru_eq : r.val <= u.length
        . apply Or.inl
          rw [hinv_le r hru_eq, hinv_gt s hs_gt hs_le]
          have hno_s : Not (exists z, pairV1 h z /\
              h.edge z (Sum.inl (Sum.inr i)) (iso2.invFun (Fin.mk s.val (Nat.lt_succ_of_le hs_le))).1) := by
            intro hex; cases hex with | intro z hz =>
            let mz := iso1.toFun (Subtype.mk z hz.1)
            have hzm : (iso1.invFun mz).1 = z := congrArg Subtype.val (iso1.left_inv (Subtype.mk z hz.1))
            have hze := hz.2; rw [<- hzm] at hze
            have heq := (halign mz _).mp hze; dsimp only at heq
            have := mz.isLt; omega
          rw [eval_conj, eval_conj, eval_conj]
          simp only [eval_inPairV1_iff, eval_inPairV2_iff, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 1)), ite_false]
          refine And.intro (iso1.invFun _).2 (And.intro (iso2.invFun _).2 (And.intro ?_ ?_))
          . let u2 := iso2.invFun (Fin.mk r.val (Nat.lt_succ_of_le (Nat.le_of_lt hrv)))
            refine Exists.intro u2.1 ?_
            rw [eval_conj, eval_conj]
            simp only [eval_inPairV2_iff, eval, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false]
            refine And.intro u2.2 (And.intro ((halign _ _).mpr rfl) ?_)
            exact (he2 _ _ b).mpr (Exists.intro hrv (And.intro hget.1 hvb))
          . intro hex; apply hno_s
            cases hex with | intro z hz =>
            rw [eval_conj] at hz
            simp only [eval_inPairV1_iff, eval, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false] at hz
            exact Exists.intro z hz
        . apply Or.inr
          rw [hinv_gt r hru_eq (Nat.le_of_lt hrv), hinv_gt s hs_gt hs_le]
          have hno_node : forall (t : Fin ((conv2 u v).length + 1)) (ht1 : Not (t.val <= u.length))
              (ht2 : t.val <= v.length), Not (exists z, pairV1 h z /\
                h.edge z (Sum.inl (Sum.inr i)) (iso2.invFun (Fin.mk t.val (Nat.lt_succ_of_le ht2))).1) := by
            intro t ht1 ht2 hex; cases hex with | intro z hz =>
            let mz := iso1.toFun (Subtype.mk z hz.1)
            have hzm : (iso1.invFun mz).1 = z := congrArg Subtype.val (iso1.left_inv (Subtype.mk z hz.1))
            have hze := hz.2; rw [<- hzm] at hze
            have heq := (halign mz _).mp hze; dsimp only at heq
            have := mz.isLt; omega
          rw [eval_conj, eval_conj, eval_conj, eval_conj]
          simp only [eval_inPairV2_iff, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 1)), ite_false]
          refine And.intro (iso2.invFun _).2 (And.intro (iso2.invFun _).2 (And.intro ?_ (And.intro ?_ ?_)))
          . intro hex; apply hno_node r hru_eq (Nat.le_of_lt hrv)
            cases hex with | intro z hz =>
            rw [eval_conj] at hz
            simp only [eval_inPairV1_iff, eval, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false] at hz
            exact Exists.intro z hz
          . intro hex; apply hno_node s hs_gt hs_le
            cases hex with | intro z hz =>
            rw [eval_conj] at hz
            simp only [eval_inPairV1_iff, eval, ite_true,
              (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false] at hz
            exact Exists.intro z hz
          . exact (he2 _ _ b).mpr (Exists.intro hrv (And.intro hget.1 hvb))
    . rename_i a
      dsimp only [gOut, SimpleNoncopyingTransducer.outGraph, pPairTransducer, edGr, FinGraph.stringGraph]
      constructor
      . intro hed
        rw [eval_conj, eval_conj, eval_conj] at hed
        simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 1)), ite_false] at hed
        have hrl := Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
        have hsl := Nat.lt_of_lt_of_eq s.isLt (congrArg Nat.succ (conv2_length u v))
        have hr_le : r.val <= u.length := by
          by_cases hr : r.val <= u.length; exact hr
          rw [hinv_gt r hr (by omega)] at hed
          exact False.elim ((hcomp.2.2.1 _).2 (And.intro hed.1 (iso2.invFun _).2))
        have hs_le : s.val <= u.length := by
          by_cases hs : s.val <= u.length; exact hs
          rw [hinv_gt s hs (by omega)] at hed
          exact False.elim ((hcomp.2.2.1 _).2 (And.intro hed.2.1 (iso2.invFun _).2))
        rw [hinv_le r hr_le, hinv_le s hs_le] at hed
        have hstep := Iff.mp (he1 (Fin.mk r.val (Nat.lt_succ_of_le hr_le))
          (Fin.mk s.val (Nat.lt_succ_of_le hs_le)) a) hed.2.2.1
        cases hstep with | intro hru hseq =>
        dsimp only at hseq
        have hrv_n : Not (r.val < v.length) := by
          intro hrv
          apply hed.2.2.2
          let v2 := iso2.invFun (Fin.mk s.val (Nat.lt_succ_of_le (by omega)))
          refine Exists.intro v2.1 ?_
          rw [eval_conj]
          simp only [eval_inPairV2_iff, eval, ite_true,
            (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false]
          exact And.intro v2.2 ((halign _ _).mpr rfl)
        have hlt : r.val < (conv2 u v).length :=
          Nat.lt_of_lt_of_eq (by omega : r.val < max u.length v.length) (conv2_length u v).symm
        refine Exists.intro hlt (And.intro hseq.1 ?_)
        rw [conv2_getElem r.val u v hlt]
        simp only [hru, hrv_n, dite_true, dite_false, hseq.2]
      . intro hed
        cases hed with | intro hlt hget =>
        have hge := conv2_getElem r.val u v hlt
        rw [hget.2] at hge
        have hru : r.val < u.length := by
          by_cases hru' : r.val < u.length; exact hru'; simp [hru'] at hge
        have hrv_n : Not (r.val < v.length) := by
          intro hrv; simp [hru, hrv] at hge
        have hua : u[r.val]'hru = a := by
          rw [dite_eq_left hru, dite_eq_right hrv_n] at hge
          exact (Option.some.inj (Prod.mk.inj hge).1).symm
        have hr_le : r.val <= u.length := Nat.le_of_lt hru
        have hs_le : s.val <= u.length := by omega
        rw [hinv_le r hr_le, hinv_le s hs_le]
        rw [eval_conj, eval_conj, eval_conj]
        simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 1)), ite_false]
        refine And.intro (iso1.invFun _).2 (And.intro (iso1.invFun _).2 (And.intro ?_ ?_))
        . exact (he1 _ _ a).mpr (Exists.intro hru (And.intro hget.1 hua))
        . intro hex; cases hex with | intro z hz =>
          rw [eval_conj] at hz
          simp only [eval_inPairV2_iff, eval, ite_true,
            (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)), ite_false] at hz
          let nz := iso2.toFun (Subtype.mk z hz.1)
          have hzn : (iso2.invFun nz).1 = z := congrArg Subtype.val (iso2.left_inv (Subtype.mk z hz.1))
          have hze := hz.2; rw [<- hzn] at hze
          have heq := (halign _ nz).mp hze; dsimp only at heq
          have := nz.isLt; omega
    . rename_i a b
      dsimp only [gOut, SimpleNoncopyingTransducer.outGraph, pPairTransducer, edGr, FinGraph.stringGraph]
      constructor
      . intro hed
        rw [eval_conj, eval_conj, eval_conj] at hed
        simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 1)), ite_false] at hed
        have hrl := Nat.lt_of_lt_of_eq r.isLt (congrArg Nat.succ (conv2_length u v))
        have hsl := Nat.lt_of_lt_of_eq s.isLt (congrArg Nat.succ (conv2_length u v))
        have hr_le : r.val <= u.length := by
          by_cases hr : r.val <= u.length; exact hr
          rw [hinv_gt r hr (by omega)] at hed
          exact False.elim ((hcomp.2.2.1 _).2 (And.intro hed.1 (iso2.invFun _).2))
        have hs_le : s.val <= u.length := by
          by_cases hs : s.val <= u.length; exact hs
          rw [hinv_gt s hs (by omega)] at hed
          exact False.elim ((hcomp.2.2.1 _).2 (And.intro hed.2.1 (iso2.invFun _).2))
        rw [hinv_le r hr_le, hinv_le s hs_le] at hed
        have hstep1 := Iff.mp (he1 (Fin.mk r.val (Nat.lt_succ_of_le hr_le))
          (Fin.mk s.val (Nat.lt_succ_of_le hs_le)) a) hed.2.2.1
        cases hstep1 with | intro hru hseq1 =>
        dsimp only at hseq1
        cases hed.2.2.2 with | intro v2 hv2 => cases hv2 with | intro v3 hv3 =>
        rw [eval_conj, eval_conj, eval_conj, eval_conj] at hv3
        simp only [eval_inPairV2_iff, eval, ite_true,
          (by decide : Not ((2 : FVar) = 3)), (by decide : Not ((3 : FVar) = 2)),
          (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)),
          (by decide : Not ((3 : FVar) = 0)), (by decide : Not ((3 : FVar) = 1)), ite_false] at hv3
        let n2 := iso2.toFun (Subtype.mk v2 hv3.1)
        let n3 := iso2.toFun (Subtype.mk v3 hv3.2.1)
        have h2n : (iso2.invFun n2).1 = v2 := congrArg Subtype.val (iso2.left_inv (Subtype.mk v2 hv3.1))
        have h3n : (iso2.invFun n3).1 = v3 := congrArg Subtype.val (iso2.left_inv (Subtype.mk v3 hv3.2.1))
        have hed02 := hv3.2.2.1; have hed13 := hv3.2.2.2.1; have heb23 := hv3.2.2.2.2
        rw [<- h2n] at hed02 heb23; rw [<- h3n] at hed13 heb23
        have hn2 : r.val = n2.val := (halign _ n2).mp hed02
        have hn3 : s.val = n3.val := (halign _ n3).mp hed13
        have hstep2 := (he2 n2 n3 b).mp heb23
        cases hstep2 with | intro hrv' hseq2 =>
        have hrv : r.val < v.length := by omega
        have hlt : r.val < (conv2 u v).length :=
          Nat.lt_of_lt_of_eq (by omega : r.val < max u.length v.length) (conv2_length u v).symm
        refine Exists.intro hlt (And.intro hseq1.1 ?_)
        rw [conv2_getElem r.val u v hlt]
        simp only [hru, hrv, dite_true, hseq1.2]
        have hvb : v[r.val]'hrv = b := (list_getElem_eq_of_idx hrv hrv' hn2).trans hseq2.2
        rw [hvb]
      . intro hed
        cases hed with | intro hlt hget =>
        have hge := conv2_getElem r.val u v hlt
        rw [hget.2] at hge
        have hru : r.val < u.length := by
          by_cases hru' : r.val < u.length; exact hru'; simp [hru'] at hge
        have hrv : r.val < v.length := by
          by_cases hrv' : r.val < v.length; exact hrv'; simp [hru, hrv'] at hge
        have hge' := hge
        rw [dite_eq_left hru, dite_eq_left hrv] at hge'
        have hua : u[r.val]'hru = a := (Option.some.inj (Prod.mk.inj hge').1).symm
        have hvb : v[r.val]'hrv = b := (Option.some.inj (Prod.mk.inj hge').2).symm
        have hr_le : r.val <= u.length := Nat.le_of_lt hru
        have hs_le : s.val <= u.length := by omega
        rw [hinv_le r hr_le, hinv_le s hs_le]
        rw [eval_conj, eval_conj, eval_conj]
        simp only [eval_inPairV1_iff, eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 1)), ite_false]
        refine And.intro (iso1.invFun _).2 (And.intro (iso1.invFun _).2 (And.intro
          ((he1 _ _ a).mpr (Exists.intro hru (And.intro hget.1 hua))) ?_))
        let v2 := iso2.invFun (Fin.mk r.val (Nat.lt_succ_of_le (Nat.le_of_lt hrv)))
        let v3 := iso2.invFun (Fin.mk s.val (Nat.lt_succ_of_le (by omega)))
        refine Exists.intro v2.1 (Exists.intro v3.1 ?_)
        rw [eval_conj, eval_conj, eval_conj, eval_conj]
        simp only [eval_inPairV2_iff, eval, ite_true,
          (by decide : Not ((2 : FVar) = 3)), (by decide : Not ((3 : FVar) = 2)),
          (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)),
          (by decide : Not ((3 : FVar) = 0)), (by decide : Not ((3 : FVar) = 1)), ite_false]
        exact And.intro v2.2 (And.intro v3.2 (And.intro ((halign _ _).mpr rfl)
          (And.intro ((halign _ _).mpr rfl) ((he2 _ _ b).mpr (Exists.intro hrv (And.intro hget.1 hvb))))))
  refine Exists.intro hp (Exists.intro u (Exists.intro v (And.intro (Nonempty.intro iso1)
    (And.intro (Nonempty.intro iso2) (Nonempty.intro {
      toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_edge := fun w1 c w2 => by
        have hl1 := hleft w1; have hl2 := hleft w2
        have hm := hmap_inv (toFun w1) (toFun w2) c
        rw [hl1, hl2] at hm
        exact hm
      map_label := fun _ => rfl
    })))))

/-- Pair-graph MSO formula `pPairFormula` with multi-instruction `d_theta` exclusion (`Theorem 7.4`). -/
def pPairFormula (B : Type) [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k)
    (phi_conv : MSOFormula Unit (Prod (Option B) (Option B))) :
    MSOFormula Unit (Sum (Sum B (Fin k)) Unit) :=
  back (pPairTransducer B k i) phi_conv

/-- `pPairFormula` is closed whenever `phi_conv` is closed. -/
theorem pPairFormula_closed (B : Type) [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k)
    {phi_conv : MSOFormula Unit (Prod (Option B) (Option B))} (hcl : Closed phi_conv) :
    Closed (pPairFormula B k i phi_conv) :=
  closed_back (pPairTransducer B k i) hcl

/-- Multi-instruction `d_theta` exclusion guarantee on any graph satisfying `pPairFormula`. -/
theorem pPairFormula_multi_exclusive (B : Type) [FinAlpha B] [DecidableEq B] (k : Nat) (i : Fin k)
    {phi_conv : MSOFormula Unit (Prod (Option B) (Option B))} (hcl : Closed phi_conv)
    (h : FinGraph Unit (Sum (Sum B (Fin k)) Unit))
    (hev : evalClosed (pPairFormula B k i phi_conv) h) :
    exists _hp : IsPairGraph h,
      (forall a b (j : Fin k), j != i -> Not (h.edge a (Sum.inl (Sum.inr j)) b)) /\
      (forall u v (j : Fin k), h.edge u (Sum.inl (Sum.inr j)) v ->
        Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v)) := by
  have hb := (evalClosed_back_iff (pPairTransducer B k i) (pPairTransducer_wf B k i) phi_conv hcl h).mp hev
  cases hb with | intro hchi _ =>
  cases pPairTransducer_chi_elim k i h hchi with | intro hp h1 =>
  cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
  cases h3 with | intro _ h4 => cases h4 with | intro _ h5 =>
  have hd_excl := h5.1; have hcomp := isPairGraph_components hp
  refine Exists.intro hp (And.intro ?_ ?_)
  . intro a b j hj he; exact bne_iff_ne.mp hj (hd_excl a b j he).1
  . intro u v j he
    have huv := hd_excl u v j he
    exact And.intro (fun hpv => (hcomp.2.2.1 v).2 (And.intro hpv.2 huv.2.2))
      (fun hpv => (hcomp.2.2.1 u).2 (And.intro huv.2.1 hpv.1))

/-- Canonical disjoint pair graph of `edGr u` and `edGr v` with aligned `d_i` edges. -/
private def canonicalPPairGraph {B : Type} (k : Nat) (i : Fin k) (u v : List B) :
    FinGraph Unit (Sum (Sum B (Fin k)) Unit) where
  V := Sum (Fin (u.length + 1)) (Fin (v.length + 1))
  finV := (edGr u).finV.sum (edGr v).finV
  edge a c b :=
    match a, c, b with
    | Sum.inl a1, Sum.inl (Sum.inl x), Sum.inl a2 => (edGr u).edge a1 x a2
    | Sum.inr b1, Sum.inl (Sum.inl x), Sum.inr b2 => (edGr v).edge b1 x b2
    | Sum.inl a1, Sum.inl (Sum.inr j), Sum.inr b2 => j = i /\ a1.val = b2.val
    | Sum.inl _, Sum.inr (), Sum.inr _ => True
    | _, _, _ => False
  loopless a c he := by
    rcases a with a1 | b1 <;> rcases c with (x | _) | _
    . exact (edGr u).loopless a1 x he
    . exact he
    . exact he
    . exact (edGr v).loopless b1 x he
    . exact he
    . exact he
  label _ := ()

/-- Any regular binary string relation is an MSO-expressible graph relation over `edGr` (`Theorem 7.4`). -/
theorem thm7_4_regular_rel_expressible (B : Type) [FinAlpha B] [DecidableEq B]
    (R : List B -> List B -> Prop) (hreg : RegularRel B R) :
    MSOExpressibleRel (Sigma := Unit) (Gamma := B)
      (fun G1 G2 => exists u v, R u v /\ G1 = Quotient.mk _ (edGr u) /\ G2 = Quotient.mk _ (edGr v)) := by
  have hbet := (prop2_2_bet_strings (fun w => exists u v, R u v /\ w = conv2 u v)).mp hreg
  cases hbet with | intro phi_conv hpc =>
  have hcl := hpc.1
  have hiff := hpc.2
  let i0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  refine Exists.intro 1 (Exists.intro (pPairFormula B 1 i0 phi_conv)
    (And.intro (pPairFormula_closed B 1 i0 hcl) (And.intro ?_ ?_)))
  -- Direction 1: `evalClosed (pPairFormula ...) h -> ...`
  . intro h hev
    have hme := pPairFormula_multi_exclusive B 1 i0 hcl h hev
    cases hme with | intro hp1 hp_props =>
    have hb := (evalClosed_back_iff (pPairTransducer B 1 i0) (pPairTransducer_wf B 1 i0) phi_conv hcl h).mp hev
    cases hb with | intro hchi hphi =>
    cases pPairTransducer_outGraph_iso 1 i0 h hchi with | intro hp hrem =>
    cases hrem with | intro u hrem1 => cases hrem1 with | intro v hrem2 =>
    have hiso1 := hrem2.1
    have hiso2 := hrem2.2.1
    cases hrem2.2.2 with | intro isoOut =>
    have hconv_ev : evalClosed phi_conv (edGr (conv2 u v)) :=
      (graphIso_evalClosed_iff isoOut hcl).mp hphi
    cases (hiff (edGr (conv2 u v))).mp hconv_ev with | intro w hw =>
    cases hw.1 with | intro u' hu' => cases hu' with | intro v' hv' =>
    have hiso_w : Nonempty (GraphIso (edGr (conv2 u v)) (edGr (conv2 u' v'))) := by
      rw [<- hv'.2]; exact hw.2
    have hconv_eq := (edGr_iso_iff (conv2 u v) (conv2 u' v')).mp hiso_w
    have huv := conv2_inj hconv_eq
    have hruv : R u v := by rw [huv.1, huv.2]; exact hv'.1
    have hp_eq : hp = hp1 := Subsingleton.elim _ _
    subst hp_eq
    refine Exists.intro hp (And.intro hp_props.2 (Exists.intro u (Exists.intro v (And.intro hruv
      (And.intro ?_ ?_)))))
    . exact Quotient.sound (s := graphIsoSetoid Unit B) hiso1
    . exact Quotient.sound (s := graphIsoSetoid Unit B) hiso2
  -- Direction 2: `... -> exists h, evalClosed ...`
  . intro G1 G2 hR
    cases hR with | intro u hR1 => cases hR1 with | intro v hR2 =>
    have huv := hR2.1; rw [hR2.2.1, hR2.2.2]
    let h := canonicalPPairGraph 1 i0 u v
    have hp : IsPairGraph h := by
      refine Exists.intro (fun a => match a with | Sum.inl _ => True | Sum.inr _ => False)
        (Exists.intro (fun a => match a with | Sum.inl _ => False | Sum.inr _ => True)
          (And.intro (Exists.intro (Sum.inl (edGr u).finV.nonempty_witness) True.intro)
            (And.intro (Exists.intro (Sum.inr (edGr v).finV.nonempty_witness) True.intro)
              (And.intro ?_ ?_))))
      . intro a; cases a with
        | inl _ => exact And.intro (Or.inl True.intro) (fun hf => hf.2)
        | inr _ => exact And.intro (Or.inr True.intro) (fun hf => hf.1)
      . intro a b; cases a <;> cases b <;> simp [h, canonicalPPairGraph]
    have hcomp := isPairGraph_components hp
    have hpV1 : forall a : h.V, pairV1 h a <-> exists a1, a = Sum.inl a1 := by
      intro a; constructor
      . intro hex; cases hex with | intro b hb =>
        cases a with
        | inl a1 => exact Exists.intro a1 rfl
        | inr _ => cases b <;> exact False.elim hb
      . intro hex; cases hex with | intro a1 ha1 =>
        subst ha1; exact Exists.intro (Sum.inr (edGr v).finV.nonempty_witness) True.intro
    have hpV2 : forall b : h.V, pairV2 h b <-> exists b2, b = Sum.inr b2 := by
      intro b; constructor
      . intro hex; cases hex with | intro a ha =>
        cases b with
        | inl _ => cases a <;> exact False.elim ha
        | inr b2 => exact Exists.intro b2 rfl
      . intro hex; cases hex with | intro b2 hb2 =>
        subst hb2; exact Exists.intro (Sum.inl (edGr u).finV.nonempty_witness) True.intro
    have hbad1 : forall {x : h.V} {b1 : Fin (v.length + 1)}, pairV1 h x -> x = Sum.inr b1 -> False := by
      intro x b1 hpv hx; cases (hpV1 x).mp hpv with | intro _ hc => rw [hx] at hc; cases hc
    have hbad2 : forall {x : h.V} {a1 : Fin (u.length + 1)}, pairV2 h x -> x = Sum.inl a1 -> False := by
      intro x a1 hpv hx; cases (hpV2 x).mp hpv with | intro _ hc => rw [hx] at hc; cases hc
    let hiso1 : GraphIso (dropDeltaComp1 hp) (edGr u) := {
      toFun := fun a => match a with
        | Subtype.mk (Sum.inl a1) _ => a1
        | Subtype.mk (Sum.inr _) ha => False.elim (hbad1 ha rfl)
      invFun := fun a1 => Subtype.mk (Sum.inl a1) ((hpV1 _).mpr (Exists.intro a1 rfl))
      left_inv := fun a => by cases a with | mk av ap => cases av with
        | inl _ => rfl
        | inr _ => exact False.elim (hbad1 ap rfl)
      right_inv := fun _ => rfl
      map_edge := fun a c b => by cases a with | mk av ap => cases av with
        | inr _ => exact False.elim (hbad1 ap rfl)
        | inl _ => cases b with | mk bv bp => cases bv with
          | inr _ => exact False.elim (hbad1 bp rfl)
          | inl _ => exact Iff.rfl
      map_label := fun _ => rfl
    }
    let hiso2 : GraphIso (dropDeltaComp2 hp) (edGr v) := {
      toFun := fun b => match b with
        | Subtype.mk (Sum.inr b2) _ => b2
        | Subtype.mk (Sum.inl _) hb => False.elim (hbad2 hb rfl)
      invFun := fun b2 => Subtype.mk (Sum.inr b2) ((hpV2 _).mpr (Exists.intro b2 rfl))
      left_inv := fun b => by cases b with | mk bv bp => cases bv with
        | inl _ => exact False.elim (hbad2 bp rfl)
        | inr _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun a c b => by cases a with | mk av ap => cases av with
        | inl _ => exact False.elim (hbad2 ap rfl)
        | inr _ => cases b with | mk bv bp => cases bv with
          | inl _ => exact False.elim (hbad2 bp rfl)
          | inr _ => exact Iff.rfl
      map_label := fun _ => rfl
    }
    have hchi : evalClosed (pPairTransducer B 1 i0).chi h := by
      dsimp only [pPairTransducer, evalClosed]
      rw [eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj]
      refine And.intro ((evalClosed_pairGraphFormula_iff h).mpr hp)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      -- 1. `noCross`
      . simp only [eval_allNode, eval_conj, eval_bigAnd, eval_imp, eval, eval_inPairV1_iff,
          eval_inPairV2_iff, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
        intro a b
        constructor
        . intro j _ he
          cases a with
          | inr _ => cases b <;> exact False.elim he
          | inl a1 => cases b with
            | inl _ => exact False.elim he
            | inr b2 =>
                have hji : j = i0 := (he : j = i0 /\ a1.val = b2.val).1
                simp only [hji, ite_true]
                rw [eval_conj]
                simp only [eval_inPairV1_iff, eval_inPairV2_iff, (by decide : Not ((0 : FVar) = 1))]
                exact And.intro ((hpV1 _).mpr (Exists.intro a1 rfl)) ((hpV2 _).mpr (Exists.intro b2 rfl))
        . intro b' _ he
          cases a with
          | inl a1 => cases b with
            | inl a2 => exact Or.inl (And.intro ((hpV1 _).mpr (Exists.intro a1 rfl))
                ((hpV1 _).mpr (Exists.intro a2 rfl)))
            | inr _ => exact False.elim he
          | inr b1 => cases b with
            | inl _ => exact False.elim he
            | inr b2 => exact Or.inr (And.intro ((hpV2 _).mpr (Exists.intro b1 rfl))
                ((hpV2 _).mpr (Exists.intro b2 rfl)))
      -- 2. `comp1String`
      . rw [eval]
        refine Exists.intro (pairV1 h) (by
          rw [eval_conj]
          refine And.intro ?_ ?_
          . simp only [eval_allNode, eval_iff, eval, eval_inPairV1_iff, Valuation.updS,
              Valuation.updN, ite_true]
            intro _; exact True.intro
          . have hY_fresh : Not (Membership.mem (AllS (mapEdge (fun b : B =>
                (Sum.inl (Sum.inl b) : Sum (Sum B (Fin 1)) Unit)) (stringFormula : MSOFormula Unit B)))
                (maxAllS (stringFormula : MSOFormula Unit B) + 1)) := by
              intro hm; have h1 := le_maxAllS _ (maxAllS (stringFormula : MSOFormula Unit B) + 1) hm
              rw [maxAllS_mapEdge] at h1; exact absurd h1 (Nat.not_succ_le_self _)
            have hmapcl : Closed (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
                Sum (Sum B (Fin 1)) Unit)) (stringFormula : MSOFormula Unit B)) :=
              closed_mapEdge _ stringFormula_closed
            refine (relativize_evalClosed_iff (S := pairV1 h) hcomp.1 hmapcl hY_fresh
              ((defaultValuation h).updS (maxAllS (stringFormula : MSOFormula Unit B) + 1) (pairV1 h))
              (fun _ => by simp only [Valuation.updS, ite_true])).mp ?_
            refine (eval_mapEdge_bij (fun b : B => (Sum.inl (Sum.inl b) : Sum (Sum B (Fin 1)) Unit))
              (dropDeltaComp1 hp) (h.inducedSubgraph (pairV1 h) hcomp.1) id id (fun _ => rfl) (fun _ => rfl)
              (stringFormula : MSOFormula Unit B) (defaultValuation _) (defaultValuation _)
              (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl)).mp ?_
            exact (evalClosed_stringFormula_edGr_iff (dropDeltaComp1 hp)).mpr
              (Exists.intro u (Nonempty.intro hiso1)))
      -- 3. `comp2String`
      . rw [eval]
        refine Exists.intro (pairV2 h) (by
          rw [eval_conj]
          refine And.intro ?_ ?_
          . simp only [eval_allNode, eval_iff, eval, eval_inPairV2_iff, Valuation.updS,
              Valuation.updN, ite_true]
            intro _; exact True.intro
          . have hY_fresh : Not (Membership.mem (AllS (mapEdge (fun b : B =>
                (Sum.inl (Sum.inl b) : Sum (Sum B (Fin 1)) Unit)) (stringFormula : MSOFormula Unit B)))
                (maxAllS (stringFormula : MSOFormula Unit B) + 1)) := by
              intro hm; have h1 := le_maxAllS _ (maxAllS (stringFormula : MSOFormula Unit B) + 1) hm
              rw [maxAllS_mapEdge] at h1; exact absurd h1 (Nat.not_succ_le_self _)
            have hmapcl : Closed (mapEdge (fun b : B => (Sum.inl (Sum.inl b) :
                Sum (Sum B (Fin 1)) Unit)) (stringFormula : MSOFormula Unit B)) :=
              closed_mapEdge _ stringFormula_closed
            refine (relativize_evalClosed_iff (S := pairV2 h) hcomp.2.1 hmapcl hY_fresh
              ((defaultValuation h).updS (maxAllS (stringFormula : MSOFormula Unit B) + 1) (pairV2 h))
              (fun _ => by simp only [Valuation.updS, ite_true])).mp ?_
            refine (eval_mapEdge_bij (fun b : B => (Sum.inl (Sum.inl b) : Sum (Sum B (Fin 1)) Unit))
              (dropDeltaComp2 hp) (h.inducedSubgraph (pairV2 h) hcomp.2.1) id id (fun _ => rfl) (fun _ => rfl)
              (stringFormula : MSOFormula Unit B) (defaultValuation _) (defaultValuation _)
              (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl)).mp ?_
            exact (evalClosed_stringFormula_edGr_iff (dropDeltaComp2 hp)).mpr
              (Exists.intro v (Nonempty.intro hiso2)))
      -- 4. `firstPaired`
      . simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
          eval, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false]
        intro a b hpre
        cases (hpV1 a).mp hpre.1 with | intro a1 ha1 =>
        subst ha1
        cases (hpV2 b).mp hpre.2.1 with | intro b2 hb2 =>
        subst hb2
        have hfa := (eval_firstNodeInPair_iff _ 0).mp (by
          simpa [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false] using hpre.2.2.1)
        have hfb := (eval_firstNodeInPair_iff _ 2).mp (by
          simpa [Valuation.updN, ite_true] using hpre.2.2.2)
        have ha0 : a1.val = 0 := by
          cases ha' : a1.val with
          | zero => rfl
          | succ k1 =>
              exfalso
              have hk1 : k1 < u.length := by have := a1.isLt; omega
              exact hfa (Sum.inl (Fin.mk k1 (Nat.lt_succ_of_le (Nat.le_of_lt hk1)))) (u[k1]'hk1)
                (Exists.intro hk1 (And.intro ha' rfl))
        have hb0 : b2.val = 0 := by
          cases hb' : b2.val with
          | zero => rfl
          | succ k2 =>
              exfalso
              have hk2 : k2 < v.length := by have := b2.isLt; omega
              exact hfb (Sum.inr (Fin.mk k2 (Nat.lt_succ_of_le (Nat.le_of_lt hk2)))) (v[k2]'hk2)
                (Exists.intro hk2 (And.intro hb' rfl))
        exact And.intro rfl (ha0.trans hb0.symm)
      -- 5. `stepForward`
      . simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
          eval, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)),
          (by decide : Not ((0 : FVar) = 4)), (by decide : Not ((0 : FVar) = 6)),
          (by decide : Not ((2 : FVar) = 4)), (by decide : Not ((2 : FVar) = 6)),
          (by decide : Not ((4 : FVar) = 6)), ite_false]
        intro a0 a2 b4 b6 hpre
        cases (hpV1 a0).mp hpre.1 with | intro x0 hx0 =>
        subst hx0
        cases (hpV1 a2).mp hpre.2.1 with | intro x2 hx2 =>
        subst hx2
        cases (hpV2 b4).mp hpre.2.2.1 with | intro y4 hy4 =>
        subst hy4
        cases (hpV2 b6).mp hpre.2.2.2.1 with | intro y6 hy6 =>
        subst hy6
        have hbx := (eval_hasAnyBEdge_iff _ 0 2).mp (by
          simpa [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)),
            (by decide : Not ((0 : FVar) = 4)), (by decide : Not ((2 : FVar) = 4)),
            (by decide : Not ((2 : FVar) = 6)), ite_false] using hpre.2.2.2.2.1)
        have hby := (eval_hasAnyBEdge_iff _ 4 6).mp (by
          simpa [Valuation.updN, ite_true, (by decide : Not ((4 : FVar) = 6)), ite_false] using hpre.2.2.2.2.2.1)
        cases hbx with | intro bx hbx' => cases hby with | intro by' hby' =>
        cases hbx' with | intro _ hx => cases hby' with | intro _ hy =>
        have heq := hpre.2.2.2.2.2.2.2
        exact And.intro rfl (by omega)
      -- 6. `stepBackward`
      . simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
          eval, Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 6)), ite_false]
        intro a2 b6 hpre
        cases (hpV1 a2).mp hpre.1 with | intro x2 hx2 =>
        subst hx2
        cases (hpV2 b6).mp hpre.2.1 with | intro y6 hy6 =>
        subst hy6
        have heq : x2.val = y6.val := hpre.2.2.2
        cases hx' : x2.val with
        | zero =>
            apply Or.inl
            have hy0 : y6.val = 0 := heq.symm.trans hx'
            refine And.intro ?_ ?_
            . refine (eval_firstNodeInPair_iff _ 2).mpr (fun z b he => ?_)
              simp only [(by decide : Not ((2 : Nat) = 6))] at he
              cases z with
              | inr _ => exact he
              | inl z1 => cases he with | intro _ h1 => omega
            . refine (eval_firstNodeInPair_iff _ 6).mpr (fun z b he => ?_)
              simp only at he
              cases z with
              | inl _ => exact he
              | inr z2 => cases he with | intro _ h1 => omega
        | succ m' =>
            apply Or.inr
            have hm_u : m' < u.length := by have := x2.isLt; omega
            have hm_v : m' < v.length := by have := y6.isLt; omega
            let x0 : Fin (u.length + 1) := (Fin.mk m' (Nat.lt_succ_of_le (Nat.le_of_lt hm_u)))
            let y4 : Fin (v.length + 1) := (Fin.mk m' (Nat.lt_succ_of_le (Nat.le_of_lt hm_v)))
            refine Exists.intro (Sum.inl x0) (Exists.intro (Sum.inr y4) ?_)
            simp only [(by decide : Not ((0 : FVar) = 4))]
            refine And.intro ((hpV1 _).mpr (Exists.intro x0 rfl))
              (And.intro ((hpV2 _).mpr (Exists.intro y4 rfl)) (And.intro ?_ (And.intro ?_ (And.intro rfl rfl))))
            . refine (eval_hasAnyBEdge_iff _ 0 2).mpr (Exists.intro (u[m']'hm_u) ?_)
              simp only [(by decide : Not ((0 : FVar) = 4)), (by decide : Not ((0 : FVar) = 2)),
                (by decide : Not ((2 : FVar) = 4)), (by decide : Not ((2 : FVar) = 6))]
              exact Exists.intro hm_u (And.intro hx' rfl)
            . refine (eval_hasAnyBEdge_iff _ 4 6).mpr (Exists.intro (v[m']'hm_v) ?_)
              simp only [(by decide : Not ((4 : FVar) = 6))]
              exact Exists.intro hm_v (And.intro (heq.symm.trans hx') rfl)
    cases pPairTransducer_outGraph_iso 1 i0 h hchi with | intro hp' hrem =>
    cases hrem with | intro u' hrem1 => cases hrem1 with | intro v' hrem2 =>
    have hiso1' := hrem2.1
    have hiso2' := hrem2.2.1
    cases hrem2.2.2 with | intro isoOut =>
    have hp_eq : hp = hp' := Subsingleton.elim _ _
    have hiso1_p : GraphIso (dropDeltaComp1 hp') (edGr u) := by cases hp_eq; exact hiso1
    have hiso2_p : GraphIso (dropDeltaComp2 hp') (edGr v) := by cases hp_eq; exact hiso2
    have hu_eq : u' = u := by
      cases hiso1' with | intro i1 =>
      exact (edGr_iso_iff u' u).mp (Nonempty.intro {
        toFun := fun x => hiso1_p.toFun (i1.invFun x)
        invFun := fun x => i1.toFun (hiso1_p.invFun x)
        left_inv := fun x => by rw [hiso1_p.left_inv, i1.right_inv]
        right_inv := fun x => by rw [i1.left_inv, hiso1_p.right_inv]
        map_edge := fun a c b => by
          have ha := i1.right_inv a; have hb := i1.right_inv b
          have hm := i1.map_edge (i1.invFun a) c (i1.invFun b)
          rw [ha, hb] at hm
          rw [<- hiso1_p.map_edge]
          exact hm.symm
        map_label := fun _ => rfl
      })
    have hv_eq : v' = v := by
      cases hiso2' with | intro i2 =>
      exact (edGr_iso_iff v' v).mp (Nonempty.intro {
        toFun := fun x => hiso2_p.toFun (i2.invFun x)
        invFun := fun x => i2.toFun (hiso2_p.invFun x)
        left_inv := fun x => by rw [hiso2_p.left_inv, i2.right_inv]
        right_inv := fun x => by rw [i2.left_inv, hiso2_p.right_inv]
        map_edge := fun a c b => by
          have ha := i2.right_inv a; have hb := i2.right_inv b
          have hm := i2.map_edge (i2.invFun a) c (i2.invFun b)
          rw [ha, hb] at hm
          rw [<- hiso2_p.map_edge]
          exact hm.symm
        map_label := fun _ => rfl
      })
    subst hu_eq; subst hv_eq
    have hphi_ed : evalClosed phi_conv (edGr (conv2 u' v')) :=
      (hiff (edGr (conv2 u' v'))).mpr (Exists.intro (conv2 u' v')
        (And.intro (Exists.intro u' (Exists.intro v' (And.intro huv rfl))) (Nonempty.intro (GraphIso.refl _))))
    have hphi_out : evalClosed phi_conv ((pPairTransducer B 1 i0).outGraph (pPairTransducer_wf B 1 i0) h hchi) :=
      (graphIso_evalClosed_iff isoOut hcl).mpr hphi_ed
    have hev_back : evalClosed (pPairFormula B 1 i0 phi_conv) h :=
      (evalClosed_back_iff (pPairTransducer B 1 i0) (pPairTransducer_wf B 1 i0) phi_conv hcl h).mpr
        (Exists.intro hchi hphi_out)
    exact Exists.intro h (And.intro hev_back (Exists.intro hp' (And.intro
      (Quotient.sound (s := graphIsoSetoid Unit B) (Nonempty.intro hiso1_p))
      (Quotient.sound (s := graphIsoSetoid Unit B) (Nonempty.intro hiso2_p)))))

/-- Theorem 7.4: every automatic storage type is MSO-expressible. -/
theorem thm7_4_automatic_expressible (A : AutomaticStorageType) :
    IsMSOExpressibleStorage A.toStorageType := by
  letI := A.finB
  letI := A.decB
  letI := A.finTheta
  letI := A.decTheta
  have hbetC := (prop2_2_bet_strings A.L_C).mp A.regC
  cases hbetC with | intro phi_C hpc =>
  have hclC := hpc.1
  have hiffC := hpc.2
  have hgin : evalClosed phi_C (edGr A.w_in) :=
    (hiffC (edGr A.w_in)).mpr (Exists.intro A.w_in (And.intro A.hw_in (Nonempty.intro (GraphIso.refl _))))
  let m_rel : A.Theta -> AbstractGraph Unit A.B -> AbstractGraph Unit A.B -> Prop :=
    fun t G1 G2 => exists u v, A.instRel t u v /\ G1 = Quotient.mk _ (edGr u) /\ G2 = Quotient.mk _ (edGr v)
  have hm_cfg : forall t G1 G2, m_rel t G1 G2 -> evalAbs phi_C hclC G1 /\ evalAbs phi_C hclC G2 := by
    intro t G1 G2 hm
    cases hm with | intro u hm1 => cases hm1 with | intro v hm2 =>
    have hcl := A.closedInst t u v hm2.1
    rw [hm2.2.1, hm2.2.2]
    exact And.intro
      ((hiffC (edGr u)).mpr (Exists.intro u (And.intro hcl.1 (Nonempty.intro (GraphIso.refl _)))))
      ((hiffC (edGr v)).mpr (Exists.intro v (And.intro hcl.2 (Nonempty.intro (GraphIso.refl _)))))
  have hm_exp : forall t : A.Theta, MSOExpressibleRel (m_rel t) :=
    fun t => thm7_4_regular_rel_expressible A.B (A.instRel t) (A.regInst t)
  cases obs3_2_disjointify phi_C hclC (edGr A.w_in) hgin m_rel hm_cfg hm_exp with | intro Sigma' h1 =>
  cases h1 with | intro Gamma' h2 => cases h2 with | intro M' h3 => cases h3 with | intro iso2 =>
  let CfgG := { G : AbstractGraph Unit A.B // evalAbs phi_C hclC G }
  let SCfg : StorageType CfgG A.Theta := {
    c_in := Subtype.mk (Quotient.mk _ (edGr A.w_in)) hgin
    m := fun t c1 c2 => m_rel t c1.1 c2.1
  }
  have hw_ex : forall c : CfgG, exists w : List A.B, A.L_C w /\ c.1 = Quotient.mk _ (edGr w) := by
    intro c
    cases c with | mk G hG =>
    induction G using Quotient.ind with
    | _ g =>
        have hev : evalClosed phi_C g := hG
        cases (hiffC g).mp hev with | intro w hw =>
        exact Exists.intro w (And.intro hw.1 (Quotient.sound (s := graphIsoSetoid Unit A.B) hw.2))
  let iso1 : StorageIso A.toStorageType SCfg := {
    eCfg := {
      toFun := fun w => Subtype.mk (Quotient.mk _ (edGr w.1))
        ((hiffC (edGr w.1)).mpr (Exists.intro w.1 (And.intro w.2 (Nonempty.intro (GraphIso.refl _)))))
      invFun := fun c => Subtype.mk (Classical.choose (hw_ex c)) (Classical.choose_spec (hw_ex c)).1
      left_inv := fun w => by
        apply Subtype.ext
        let c : CfgG := Subtype.mk (Quotient.mk _ (edGr w.1))
          ((hiffC (edGr w.1)).mpr (Exists.intro w.1 (And.intro w.2 (Nonempty.intro (GraphIso.refl _)))))
        have hspec := (Classical.choose_spec (hw_ex c)).2
        have hiso : Nonempty (GraphIso (edGr w.1) (edGr (Classical.choose (hw_ex c)))) :=
          Quotient.exact (s := graphIsoSetoid Unit A.B) hspec
        exact ((edGr_iso_iff w.1 _).mp hiso).symm
      right_inv := fun c => by
        apply Subtype.ext
        exact (Classical.choose_spec (hw_ex c)).2.symm
    }
    eTheta := { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    map_init := rfl
    map_m := fun t c1 c2 => by
      dsimp only [AutomaticStorageType.toStorageType, SCfg, m_rel]
      constructor
      . intro hr
        exact Exists.intro c1.1 (Exists.intro c2.1 (And.intro hr (And.intro rfl rfl)))
      . intro hex
        cases hex with | intro u h1 => cases h1 with | intro v h2 =>
        have hu : c1.1 = u := (edGr_iso_iff c1.1 u).mp (Quotient.exact (s := graphIsoSetoid Unit A.B) h2.2.1)
        have hv : c2.1 = v := (edGr_iso_iff c2.1 v).mp (Quotient.exact (s := graphIsoSetoid Unit A.B) h2.2.2)
        rw [hu, hv]; exact h2.1
  }
  exact Exists.intro Sigma' (Exists.intro Gamma' (Exists.intro M'
    (Nonempty.intro (StorageIso.trans iso1 iso2))))

end PNP.Engelfriet20
