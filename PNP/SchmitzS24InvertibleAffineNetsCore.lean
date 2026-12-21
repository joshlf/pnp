/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchmitzS24OrderIdealsAndThinnessCore
import PNP.SchmitzS24StronglyMonotoneChainsTheorem

/-!
# Backward Coverability for WSTS, VAS, and Invertible Affine Nets

This module formalizes Section 4 (Subsections 4.1, 4.2, and 4.3 through Corollary 4.12,
plus Claim 4.16 for strictly increasing affine nets) of:
- Sylvain Schmitz and Lia Schutze,
  *"On the Length of Strongly Monotone Descending Chains over N^d"*,
  *51st International Colloquium on Automata, Languages, and Programming (ICALP 2024)*,
  LIPIcs Vol. 297, Article 153 (`doi:10.4230/LIPIcs.ICALP.2024.153`, `arXiv:2310.02847v2`).

## Contents

1. **Norm Bounds on Canonical Decompositions (Section 1):**
   - Self-contained proof of all four parts of Lazic and Schmitz (2021, Lemma 3.8):
     complement of a principal filter (`lem3_8_part1_norm_le`, `lem3_8_part1_norm_lt`),
     canonical intersection (`lem3_8_part2_inter_norm`), minimal elements of the complement
     (`lem3_8_part3_min_compl_norm`), and complement of a finite basis
     (`lem3_8_part4_complBasis_norm`).
2. **Abstract WSTS, Backward Coverability, and Fact 4.9 (Section 2):**
   - `WSTS`, `preExists`, `preForall`, `postExists`, `downClose`, `upClose`,
     Galois adjunction (`postExists_subset_iff_subset_preForall`,
     `downClose_postExists_subset_iff`), reachability (`ReachN`, `ReachLe`, `CoversIn`, `Covers`),
     backward coverability sequences (`bcUp`, `bcDown`, `bcUp_iff_coversIn`, `bcUp_stabilize_iff`),
     and the Galois-adjunction proof of Fact 4.9 (`fact4_9_proper_ideal_post`).
3. **Affine Nets, Extended Arithmetic, Control, Strictly Increasing Nets, and VAS (Section 3):**
   - `Mat`, `AffineRule`, `AffineNet`, `matVecMul`, `AffineNet.Step`, `AffineNet.compatible`,
     `AffineNet.wsts`, `AffineNet.norm`, Claim 4.8 (`claim4_8_pre_min_norm`),
     constructive finite minimal bases (`boxVec`, `anBackUpList`, `anBackMinBasis`, `anBackDown`,
     `anBackChain`), and Proposition 4.7 (`proposition4_7_affine_control`).
   - Extended arithmetic `NatOmega.add`, `NatOmega.subNat`, `NatOmega.scaleNat`
     (with `0 * omega = 0` and `c * omega = omega` for `c > 0`), `Ideal.applyRule`,
     `Ideal.postIdeals`, exact characterization `downPost_ideal_eq_applyRules`,
     Claim 4.16 (`claim4_16_sian_omega_monotone`), and the VAS embedding yielding Fact 4.1
     (`fact4_1_vas_controlled_and_omega_monotone`), Theorem 4.2 (`theorem4_2_vas_termination`),
     and Corollary 4.5 (`corollary4_5_vas_basis_and_ideal_bounds`).
4. **Two Standalone Proofs of Proposition 4.10 (Section 4):**
   - Pure-integer Leibniz determinant pigeonhole (`leibnizDet`, `leibnizDet_eq_zero_of_zero_block`,
     `proposition4_10_via_leibniz_det`).
   - Exact rational Gaussian elimination left-kernel without division (`matMulRat`,
     `matMulRat_right_inv_rows_indep`, `rat_gaussian_left_kernel`,
     `proposition4_10_via_gl_rat`).
5. **Theorem 4.11 and Corollary 4.12 for Invertible Affine Nets (Section 5):**
   - Stabilization length `ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`
     (`theorem4_11_invertible_rat`, `theorem4_11_invertible_det`,
     `theorem4_11_strictly_increasing`), primal/dual basis size and norm bounds, and
     correctness of the nearly-thin / thin enumeration steps (`anPrimalEnumStep`,
     `anDualEnumStep`, `corollary4_12_invertible_rat`, `corollary4_12_invertible_det`,
     `corollary4_12_strictly_increasing`).
-/

set_option autoImplicit false

namespace PNP.SchmitzS24InvertibleAffineNetsCore

open PNP.SchmitzS24OrderIdealsAndThinnessCore
open PNP.SchmitzS24StronglyMonotoneChainsTheorem

/-! ## Section 1: Norm Bounds on Canonical Decompositions (Lazic-Schmitz 2021, Lemma 3.8) -/

/-- Norm bound for a single-coordinate cap ideal `Ideal.coordCap i c`. -/
theorem Ideal.coordCap_norm_le {d : Nat} (i : Fin d) (c : Nat) :
    (Ideal.coordCap i c).norm <= c := by
  rw [Ideal.norm_le_iff]
  intro j hj
  unfold Ideal.coordCap at hj |-
  by_cases hji : j = i
  . subst hji; simp [NatOmega.val]
  . simp [hji, Ideal.isFin, NatOmega.isFin] at hj

/-- Norm bound for the top order ideal `(omega, ..., omega)`. -/
theorem Ideal.top_norm (d : Nat) : (Ideal.top d).norm = 0 := by
  have hle : (Ideal.top d).norm <= 0 := by
    rw [Ideal.norm_le_iff]
    intro j hj
    simp [Ideal.top, Ideal.isFin, NatOmega.isFin] at hj
  omega

/-- Two canonical decompositions denoting the same set have identical norms. -/
theorem canonical_norm_eq {d : Nat} {D1 D2 : List (Ideal d)}
    (h1 : IsCanonicalDecomp D1) (h2 : IsCanonicalDecomp D2)
    (heq : forall v : Vec d, DCSet.denote D1 v <-> DCSet.denote D2 v) :
    DCSet.norm D1 = DCSet.norm D2 := by
  have hmem := canonical_ext h1 h2 heq
  have hle1 : DCSet.norm D1 <= DCSet.norm D2 := by
    rw [DCSet.norm_le_iff]
    intro I hI
    exact DCSet.ideal_norm_le ((hmem I).mp hI)
  have hle2 : DCSet.norm D2 <= DCSet.norm D1 := by
    rw [DCSet.norm_le_iff]
    intro I hI
    exact DCSet.ideal_norm_le ((hmem I).mpr hI)
  omega

/-- Lemma 3.8 Part 1 (truncated `Nat` subtraction form): `||N^d \ up(t)|| <= ||t|| - 1`. -/
theorem lem3_8_part1_norm_sub {d : Nat} (t : Vec d) :
    DCSet.norm (DCSet.complFilter t) <= Vec.norm t - 1 := by
  rw [DCSet.norm_le_iff]
  intro I hI
  unfold DCSet.complFilter at hI
  match List.mem_map.mp hI with
  | Exists.intro i (And.intro _ hEq) =>
    rw [<- hEq]
    have hci : t i <= Vec.norm t := Vec.coord_le_norm t i
    exact Nat.le_trans (Ideal.coordCap_norm_le i (t i - 1)) (by omega)

/-- Lemma 3.8 Part 1 (unconditional form): `||N^d \ up(t)|| <= ||t||` for all `t : Vec d`,
including `t = 0` where `||t|| - 1` would be negative over `Z`. -/
theorem lem3_8_part1_norm_le {d : Nat} (t : Vec d) :
    DCSet.norm (DCSet.complFilter t) <= Vec.norm t :=
  Nat.le_trans (lem3_8_part1_norm_sub t) (Nat.sub_le (Vec.norm t) 1)

/-- Lemma 3.8 Part 1 (strict form for nonzero target): when `0 < ||t||`,
`||N^d \ up(t)|| + 1 <= ||t||`. -/
theorem lem3_8_part1_norm_lt {d : Nat} {t : Vec d} (hpos : 0 < Vec.norm t) :
    DCSet.norm (DCSet.complFilter t) + 1 <= Vec.norm t := by
  have h := lem3_8_part1_norm_sub t
  omega

/-- At the zero target `t = 0`, `DCSet.complFilter (Vec.zero d)` is empty with norm `0`,
witnessing that the strict integer inequality `||D_0|| <= ||t|| - 1` requires `||t|| > 0`. -/
theorem lem3_8_part1_zero_boundary (d : Nat) :
    DCSet.complFilter (Vec.zero d) = [] /\
    DCSet.norm (DCSet.complFilter (Vec.zero d)) = 0 /\
    Vec.norm (Vec.zero d) = 0 := by
  have hcf : DCSet.complFilter (Vec.zero d) = [] := by
    unfold DCSet.complFilter Vec.zero
    have hfilt : (List.finRange d).filter (fun _ => decide (0 < 0)) = [] := by
      have hsub : forall x, Not (Membership.mem ((List.finRange d).filter (fun _ => decide (0 < 0))) x) := by
        intro x hx
        have h2 := (List.mem_filter.mp hx).2
        simp at h2
      cases hfl : (List.finRange d).filter (fun _ => decide (0 < 0)) with
      | nil => rfl
      | cons a _ => exact False.elim (hsub a (by rw [hfl]; exact List.mem_cons_self))
    rw [hfilt]
    rfl
  have hvn : Vec.norm (Vec.zero d) = 0 := by
    have hle : Vec.norm (Vec.zero d) <= 0 := (Vec.norm_le_iff (Vec.zero d) 0).mpr (fun _ => Nat.le_refl 0)
    omega
  refine And.intro hcf (And.intro ?_ hvn)
  rw [hcf]
  rfl

/-- Lemma 3.8 Part 2: canonical intersection satisfies `||D1 cap D2|| <= max(||D1||, ||D2||)`. -/
theorem lem3_8_part2_inter_norm {d : Nat} (D1 D2 : List (Ideal d)) :
    DCSet.norm (DCSet.inter D1 D2) <= Nat.max (DCSet.norm D1) (DCSet.norm D2) := by
  unfold DCSet.inter
  refine Nat.le_trans (canonicalize_norm_le _) ?_
  rw [DCSet.norm_le_iff]
  intro K hK
  match List.mem_flatMap.mp hK with
  | Exists.intro I (And.intro hI hK') =>
    match List.mem_map.mp hK' with
    | Exists.intro J (And.intro hJ hEq) =>
      rw [<- hEq]
      have h1 : I.norm <= DCSet.norm D1 := DCSet.ideal_norm_le hI
      have h2 : J.norm <= DCSet.norm D2 := DCSet.ideal_norm_le hJ
      have hinf := Ideal.norm_inf_le I J
      exact Nat.le_trans hinf
        (Nat.max_le.mpr (And.intro (Nat.le_trans h1 (Nat.le_max_left _ _)) (Nat.le_trans h2 (Nat.le_max_right _ _))))

/-- Lemma 3.8 Part 3: every minimal element `u` of `N^d \ D` satisfies `||u|| <= ||D|| + 1`. -/
theorem lem3_8_part3_min_compl_norm {d : Nat} {D : List (Ideal d)} {u : Vec d}
    (hmin : IsMinimal (fun w => Not (DCSet.denote D w)) u) :
    Vec.norm u <= DCSet.norm D + 1 := by
  rw [Vec.norm_le_iff]
  intro i
  exact Classical.byContradiction fun hgt => by
    have hlt : DCSet.norm D + 1 < u i := Nat.lt_of_not_le hgt
    let u' : Vec d := fun j => if j = i then DCSet.norm D + 1 else u j
    have hle : Vec.le u' u := by
      intro j
      by_cases hji : j = i
      . subst hji; simp only [u', ite_true]; omega
      . simp only [u', hji, ite_false]; exact Nat.le_refl _
    have hne : Not (u' = u) := by
      intro hEq
      have hi : u' i = u i := congrArg (fun f => f i) hEq
      simp only [u', ite_true] at hi
      omega
    have hden' : DCSet.denote D u' :=
      Classical.byContradiction fun hnot => hne (hmin.2 u' hnot hle)
    match hden' with
    | Exists.intro I (And.intro hI hu'I) =>
      have huI : Ideal.mem u I := by
        intro j
        by_cases hji : j = i
        . subst hji
          have hmi := hu'I j
          simp only [u', ite_true] at hmi
          cases hIj : I j with
          | omega => simp [NatOmega.le]
          | fin c =>
            rw [hIj] at hmi
            simp only [NatOmega.le] at hmi
            have hcn : c <= I.norm := by
              have hval := Ideal.val_le_norm I j
              rw [hIj] at hval
              exact hval
            have hIn : I.norm <= DCSet.norm D := DCSet.ideal_norm_le hI
            omega
        . have hmj := hu'I j
          simp only [u', hji, ite_false] at hmj
          exact hmj
      exact hmin.1 (Exists.intro I (And.intro hI huI))

/-- Lemma 3.8 Part 4 (truncated `Nat` subtraction form): if every `u in B` has `||u|| <= M`,
then `||N^d \ up(B)|| <= M - 1`. -/
theorem lem3_8_part4_complBasis_norm_sub {d : Nat} {B : List (Vec d)} {M : Nat}
    (hB : forall u, Membership.mem B u -> Vec.norm u <= M) :
    DCSet.norm (DCSet.complBasis B) <= M - 1 := by
  induction B with
  | nil =>
    rw [DCSet.norm_le_iff]
    intro I hI
    simp only [DCSet.complBasis, List.mem_singleton] at hI
    rw [hI, Ideal.top_norm]
    exact Nat.zero_le _
  | cons v vs ih =>
    simp only [DCSet.complBasis]
    have hv : Vec.norm v <= M := hB v List.mem_cons_self
    have hvs : DCSet.norm (DCSet.complBasis vs) <= M - 1 :=
      ih (fun u hu => hB u (List.mem_cons_of_mem v hu))
    have h1 : DCSet.norm (DCSet.complFilter v) <= M - 1 :=
      Nat.le_trans (lem3_8_part1_norm_sub v) (by omega)
    have h2 := lem3_8_part2_inter_norm (DCSet.complFilter v) (DCSet.complBasis vs)
    exact Nat.le_trans h2 (Nat.max_le.mpr (And.intro h1 hvs))

/-- Lemma 3.8 Part 4 (unconditional and positive-`M` forms): if every `u in B` has `||u|| <= M`,
then `||N^d \ up(B)|| <= M` and, for `0 < M`, `||N^d \ up(B)|| + 1 <= M`. -/
theorem lem3_8_part4_complBasis_norm {d : Nat} {B : List (Vec d)} {M : Nat}
    (hB : forall u, Membership.mem B u -> Vec.norm u <= M) :
    DCSet.norm (DCSet.complBasis B) <= M /\
    (0 < M -> DCSet.norm (DCSet.complBasis B) + 1 <= M) := by
  have h := lem3_8_part4_complBasis_norm_sub hB
  exact And.intro (Nat.le_trans h (Nat.sub_le M 1)) (fun hpos => by omega)

/-! ## Section 2: Abstract WSTS, Backward Coverability, and Fact 4.9 -/

/-- A well-structured transition system `(X, step, le)` with monotone compatibility. -/
structure WSTS (X : Type) : Type where
  -- Quasi-order on configurations.
  le : X -> X -> Prop
  -- One-step transition relation.
  step : X -> X -> Prop
  -- Reflexivity of `le`.
  le_refl : forall x, le x x
  -- Transitivity of `le`.
  le_trans : forall x y z, le x y -> le y z -> le x z
  -- Upward compatibility of transitions with `le`.
  compat : forall x x' y, le x x' -> step x y -> exists y', le y y' /\ step x' y'

/-- Existential one-step predecessor `Pre_exists(S)`. -/
def preExists {X : Type} (step : X -> X -> Prop) (S : X -> Prop) (x : X) : Prop :=
  exists y, S y /\ step x y

/-- Universal one-step predecessor `Pre_forall(S)`. -/
def preForall {X : Type} (step : X -> X -> Prop) (S : X -> Prop) (x : X) : Prop :=
  forall y, step x y -> S y

/-- Existential one-step successor `Post_exists(S)`. -/
def postExists {X : Type} (step : X -> X -> Prop) (S : X -> Prop) (y : X) : Prop :=
  exists x, S x /\ step x y

/-- Downward closure `down(S)` with respect to `le`. -/
def downClose {X : Type} (le : X -> X -> Prop) (S : X -> Prop) (y : X) : Prop :=
  exists z, S z /\ le y z

/-- Upward closure `up(S)` with respect to `le`. -/
def upClose {X : Type} (le : X -> X -> Prop) (S : X -> Prop) (x : X) : Prop :=
  exists z, S z /\ le z x

/-- Galois adjunction between `Post_exists` and `Pre_forall`:
`Post_exists(A) subseteq B <-> A subseteq Pre_forall(B)`. -/
theorem postExists_subset_iff_subset_preForall {X : Type} (step : X -> X -> Prop)
    (A B : X -> Prop) :
    (forall y, postExists step A y -> B y) <-> (forall x, A x -> preForall step B x) := by
  constructor
  . intro h x hx y hxy
    exact h y (Exists.intro x (And.intro hx hxy))
  . intro h y hy
    match hy with
    | Exists.intro x (And.intro hx hxy) => exact h x hx y hxy

/-- Galois adjunction with downward closure when `B` is downward-closed:
`down(Post_exists(A)) subseteq B <-> A subseteq Pre_forall(B)`. -/
theorem downClose_postExists_subset_iff {X : Type} {le : X -> X -> Prop}
    (hleRefl : forall x, le x x)
    (step : X -> X -> Prop) (A B : X -> Prop)
    (hBdown : forall u v, le u v -> B v -> B u) :
    (forall y, downClose le (postExists step A) y -> B y) <->
    (forall x, A x -> preForall step B x) := by
  constructor
  . intro h x hx y hxy
    exact h y (Exists.intro y (And.intro (Exists.intro x (And.intro hx hxy)) (hleRefl y)))
  . intro h y hy
    match hy with
    | Exists.intro z (And.intro (Exists.intro x (And.intro hx hxz)) hyz) =>
      exact hBdown y z hyz (h x hx z hxz)

/-- Complement duality: `Pre_forall(X \ U) = X \ Pre_exists(U)`. -/
theorem preForall_compl_iff {X : Type} (step : X -> X -> Prop) (U : X -> Prop) (x : X) :
    preForall step (fun y => Not (U y)) x <-> Not (preExists step U x) := by
  constructor
  . intro h hpre
    match hpre with
    | Exists.intro y (And.intro hy hxy) => exact h y hxy hy
  . intro h y hxy hy
    exact h (Exists.intro y (And.intro hy hxy))

/-- Exact `k`-step reachability relation `x ->^k y`. -/
def ReachN {X : Type} (step : X -> X -> Prop) : Nat -> X -> X -> Prop
  | 0, x, y => x = y
  | k + 1, x, y => exists z, step x z /\ ReachN step k z y

/-- Bounded-length reachability `x ->^{<= k} y`. -/
def ReachLe {X : Type} (step : X -> X -> Prop) (k : Nat) (x y : X) : Prop :=
  exists j, j <= k /\ ReachN step j x y

/-- `s` covers `t` within at most `k` steps in `W`. -/
def CoversIn {X : Type} (W : WSTS X) (k : Nat) (s t : X) : Prop :=
  exists t', W.le t t' /\ ReachLe W.step k s t'

/-- `s` covers `t` in `W` (`exists t' >= t, s ->* t'`). -/
def Covers {X : Type} (W : WSTS X) (s t : X) : Prop :=
  exists k, CoversIn W k s t

/-- Upward-closed backward coverability sequence `U_0 = up(t)`, `U_{k+1} = U_k union Pre_exists(U_k)`. -/
def bcUp {X : Type} (W : WSTS X) (t : X) : Nat -> X -> Prop
  | 0 => fun x => W.le t x
  | k + 1 => fun x => bcUp W t k x \/ preExists W.step (bcUp W t k) x

/-- Dual downward-closed backward coverability sequence `D_0 = X \ up(t)`,
`D_{k+1} = D_k cap Pre_forall(D_k)`. -/
def bcDown {X : Type} (W : WSTS X) (t : X) : Nat -> X -> Prop
  | 0 => fun x => Not (W.le t x)
  | k + 1 => fun x => bcDown W t k x /\ preForall W.step (bcDown W t k) x

/-- Complement duality between `bcDown` and `bcUp`: `D_k = X \ U_k` for every `k`. -/
theorem bcDown_iff_not_bcUp {X : Type} (W : WSTS X) (t : X) :
    forall (k : Nat) (x : X), bcDown W t k x <-> Not (bcUp W t k x) := by
  intro k
  induction k with
  | zero =>
    intro x
    exact Iff.rfl
  | succ k ih =>
    intro x
    simp only [bcDown, bcUp]
    constructor
    . intro h hup
      cases hup with
      | inl hk => exact (ih x).mp h.1 hk
      | inr hpre =>
        match hpre with
        | Exists.intro y (And.intro hy hxy) => exact (ih y).mp (h.2 y hxy) hy
    . intro hnot
      refine And.intro ((ih x).mpr (fun hk => hnot (Or.inl hk))) ?_
      intro y hxy
      exact (ih y).mpr (fun hy => hnot (Or.inr (Exists.intro y (And.intro hy hxy))))

/-- Monotonicity of `bcUp` in the step index. -/
theorem bcUp_mono_le {X : Type} (W : WSTS X) (t : X) {j k : Nat} (hjk : j <= k) {x : X}
    (hx : bcUp W t j x) : bcUp W t k x := by
  induction hjk with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

/-- Every `bcUp W t k` is upward-closed under `W.le`. -/
theorem bcUp_upward {X : Type} (W : WSTS X) (t : X) :
    forall (k : Nat) {x x' : X}, W.le x x' -> bcUp W t k x -> bcUp W t k x' := by
  intro k
  induction k with
  | zero =>
    intro x x' hle hx
    exact W.le_trans t x x' hx hle
  | succ k ih =>
    intro x x' hle hx
    cases hx with
    | inl hk => exact Or.inl (ih hle hk)
    | inr hpre =>
      match hpre with
      | Exists.intro y (And.intro hy hxy) =>
        match W.compat x x' y hle hxy with
        | Exists.intro y' (And.intro hyy' hx'y') =>
          exact Or.inr (Exists.intro y' (And.intro (ih hyy' hy) hx'y'))

/-- Every `bcDown W t k` is downward-closed under `W.le`. -/
theorem bcDown_downward {X : Type} (W : WSTS X) (t : X) (k : Nat) {x' x : X}
    (hle : W.le x' x) (hx : bcDown W t k x) : bcDown W t k x' :=
  (bcDown_iff_not_bcUp W t k x').mpr (fun hup => (bcDown_iff_not_bcUp W t k x).mp hx (bcUp_upward W t k hle hup))

/-- Exact characterization `bcUp W t k s <-> CoversIn W k s t`:
`U_k` is the set of configurations that cover `t` in at most `k` steps. -/
theorem bcUp_iff_coversIn {X : Type} (W : WSTS X) (t : X) :
    forall (k : Nat) (s : X), bcUp W t k s <-> CoversIn W k s t := by
  intro k
  induction k with
  | zero =>
    intro s
    constructor
    . intro hle
      exact Exists.intro s (And.intro hle (Exists.intro 0 (And.intro (Nat.le_refl 0) rfl)))
    . intro hcov
      match hcov with
      | Exists.intro t' (And.intro hle (Exists.intro j (And.intro hj hreach))) =>
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [ReachN] at hreach
        rw [hreach]
        exact hle
  | succ k ih =>
    intro s
    constructor
    . intro hup
      cases hup with
      | inl hk =>
        match (ih s).mp hk with
        | Exists.intro t' (And.intro hle (Exists.intro j (And.intro hj hr))) =>
          exact Exists.intro t' (And.intro hle (Exists.intro j (And.intro (Nat.le_succ_of_le hj) hr)))
      | inr hpre =>
        match hpre with
        | Exists.intro y (And.intro hy hsy) =>
          match (ih y).mp hy with
          | Exists.intro t' (And.intro hle (Exists.intro j (And.intro hj hr))) =>
            exact Exists.intro t'
              (And.intro hle
                (Exists.intro (j + 1) (And.intro (Nat.succ_le_succ hj) (Exists.intro y (And.intro hsy hr)))))
    . intro hcov
      match hcov with
      | Exists.intro t' (And.intro hle (Exists.intro j (And.intro hj hr))) =>
        cases j with
        | zero =>
          exact Or.inl ((ih s).mpr (Exists.intro t' (And.intro hle (Exists.intro 0 (And.intro (Nat.zero_le k) hr)))))
        | succ j' =>
          match hr with
          | Exists.intro z (And.intro hsz hrz) =>
            have hz : bcUp W t k z :=
              (ih z).mpr (Exists.intro t' (And.intro hle (Exists.intro j' (And.intro (Nat.le_of_succ_le_succ hj) hrz))))
            exact Or.inr (Exists.intro z (And.intro hz hsz))

/-- Stabilization of `bcUp`: if `U_{ell+1} subseteq U_ell`, then `U_{ell+m} = U_ell` for all `m`,
and `Covers W s t <-> bcUp W t ell s`. -/
theorem bcUp_stabilize_iff {X : Type} (W : WSTS X) (t : X) {ell : Nat}
    (hstab : forall x, bcUp W t (ell + 1) x -> bcUp W t ell x) :
    (forall m x, bcUp W t (ell + m) x <-> bcUp W t ell x) /\
    (forall k x, bcUp W t k x <-> bcUp W t (Nat.min k ell) x) /\
    (forall s, Covers W s t <-> bcUp W t ell s) := by
  have hall : forall m x, bcUp W t (ell + m) x -> bcUp W t ell x := by
    intro m
    induction m with
    | zero => intro x hx; exact hx
    | succ m ih =>
      intro x hx
      cases hx with
      | inl hm => exact ih x hm
      | inr hpre =>
        match hpre with
        | Exists.intro y (And.intro hy hxy) =>
          exact hstab x (Or.inr (Exists.intro y (And.intro (ih y hy) hxy)))
  have hiff1 : forall m x, bcUp W t (ell + m) x <-> bcUp W t ell x := by
    intro m x
    exact Iff.intro (hall m x) (bcUp_mono_le W t (Nat.le_add_right ell m))
  have hiff2 : forall k x, bcUp W t k x <-> bcUp W t (Nat.min k ell) x := by
    intro k x
    by_cases hk : k <= ell
    . have hmin : Nat.min k ell = k := Nat.min_eq_left hk
      rw [hmin]
    . have hle : ell <= k := by omega
      have hmin : Nat.min k ell = ell := Nat.min_eq_right hle
      rw [hmin]
      have hkEq : ell + (k - ell) = k := by omega
      rw [<- hkEq]
      exact hiff1 (k - ell) x
  refine And.intro hiff1 (And.intro hiff2 (fun s => ?_))
  constructor
  . intro hcov
    match hcov with
    | Exists.intro k hk =>
      have hup := (bcUp_iff_coversIn W t k s).mpr hk
      have hmin := (hiff2 k s).mp hup
      exact bcUp_mono_le W t (Nat.min_le_right k ell) hmin
  . intro hup
    exact Exists.intro ell ((bcUp_iff_coversIn W t ell s).mp hup)

/-- Dual stabilization equivalence: `U_{ell+1} subseteq U_ell <-> D_ell subseteq D_{ell+1}`. -/
theorem bcDown_stabilize_iff {X : Type} (W : WSTS X) (t : X) (ell : Nat) :
    (forall x, bcUp W t (ell + 1) x -> bcUp W t ell x) <->
    (forall x, bcDown W t ell x -> bcDown W t (ell + 1) x) := by
  constructor
  . intro h x hx
    exact (bcDown_iff_not_bcUp W t (ell + 1) x).mpr
      (fun hup => (bcDown_iff_not_bcUp W t ell x).mp hx (h x hup))
  . intro h x hup
    exact Classical.byContradiction fun hnot =>
      (bcDown_iff_not_bcUp W t (ell + 1) x).mp
        (h x ((bcDown_iff_not_bcUp W t ell x).mpr hnot)) hup

/-- Fact 4.9 (Lazic and Schmitz 2021, Claim 4.2), proved via the Galois adjunction between
`down(Post_exists)` and `Pre_forall`: if `C` is a canonical descending chain satisfying the dual
backward coverability recurrence `D_{k+1} = D_k cap Pre_forall(D_k)`, `I_next` is proper at step
`k + 1`, and `P` is a finite ideal decomposition of `down(Post_exists(I_next))`, then there exist
`I in P` and an ideal `I_k` proper at step `k` with `I <= I_k`. -/
theorem fact4_9_proper_ideal_post {d : Nat} (step : Vec d -> Vec d -> Prop)
    (C : DescendingChain d)
    (hrec : forall (k : Nat) (hk : k < C.len) (v : Vec d),
      DCSet.denote (C.layer (k + 1) hk) v <->
      DCSet.denote (C.layer k (Nat.le_of_lt hk)) v /\
      preForall step (DCSet.denote (C.layer k (Nat.le_of_lt hk))) v)
    {k : Nat} (hk : k + 1 < C.len) {I_next : Ideal d}
    (hprop : IsProperAt C (k + 1) hk I_next)
    {P : List (Ideal d)}
    (hP : forall y : Vec d,
      DCSet.denote P y <-> downClose Vec.le (postExists step (fun x => Ideal.mem x I_next)) y) :
    exists I : Ideal d, Membership.mem P I /\
      exists I_k : Ideal d, IsProperAt C k (Nat.lt_of_succ_lt hk) I_k /\ Ideal.le I I_k := by
  have hsub_k : forall y : Vec d, DCSet.denote P y -> DCSet.denote (C.layer k (by omega)) y := by
    intro y hy
    have hpre : forall x, Ideal.mem x I_next ->
        preForall step (DCSet.denote (C.layer k (by omega))) x := by
      intro x hx
      have hx1 : DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hk)) x :=
        Exists.intro I_next (And.intro hprop.1 hx)
      exact ((hrec k (Nat.lt_of_succ_lt hk) x).mp hx1).2
    exact (downClose_postExists_subset_iff Vec.le_refl step
      (fun x => Ideal.mem x I_next) (DCSet.denote (C.layer k (by omega)))
      (fun u v huv hv => dcset_denote_downward _ u v huv hv)).mpr hpre y ((hP y).mp hy)
  have hnot_pre : Not (forall x, Ideal.mem x I_next ->
      preForall step (DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hk))) x) := by
    intro hall
    have hsub2 : forall x : Vec d, DCSet.denote [I_next] x -> DCSet.denote (C.layer (k + 2) hk) x := by
      intro x hx
      match hx with
      | Exists.intro J (And.intro hJ hxJ) =>
        simp only [List.mem_singleton] at hJ
        rw [hJ] at hxJ
        exact (hrec (k + 1) hk x).mpr
          (And.intro (Exists.intro I_next (And.intro hprop.1 hxJ)) (hall x hxJ))
    match (dcset_denote_subset_iff [I_next] (C.layer (k + 2) hk)).mp hsub2 I_next List.mem_cons_self with
    | Exists.intro J (And.intro hJ hleIJ) =>
      match C.dom_of_le (Nat.le_succ (k + 1)) hk hJ with
      | Exists.intro K (And.intro hK hleJK) =>
        have hEqK : I_next = K :=
          (C.layer_canonical (k + 1) (Nat.le_of_lt hk)).2 I_next hprop.1 K hK (Ideal.le_trans hleIJ hleJK)
        subst hEqK
        have hEqJ : I_next = J := Ideal.le_antisymm hleIJ hleJK
        rw [hEqJ] at hprop
        exact hprop.2 hJ
  have hnot_sub : Not (forall y, DCSet.denote P y -> DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hk)) y) := by
    intro hsub
    apply hnot_pre
    exact (downClose_postExists_subset_iff Vec.le_refl step
      (fun x => Ideal.mem x I_next) (DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hk)))
      (fun u v huv hv => dcset_denote_downward _ u v huv hv)).mp (fun y hy => hsub y ((hP y).mpr hy))
  have hex_y : exists y : Vec d,
      DCSet.denote P y /\ Not (DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hk)) y) :=
    Classical.byContradiction fun hno =>
      hnot_sub (fun y hy =>
        Classical.byContradiction fun hny => hno (Exists.intro y (And.intro hy hny)))
  match hex_y with
  | Exists.intro y (And.intro hyP hny1) =>
    match hyP with
    | Exists.intro I (And.intro hIP hyI) =>
      match (dcset_denote_subset_iff P (C.layer k (by omega))).mp hsub_k I hIP with
      | Exists.intro I_k (And.intro hIk hleIIk) =>
        refine Exists.intro I (And.intro hIP (Exists.intro I_k (And.intro ?_ hleIIk)))
        refine And.intro hIk (fun hIk1 => ?_)
        have hyIk : Ideal.mem y I_k := (ideal_subset_iff_le I I_k).mpr hleIIk y hyI
        exact hny1 (Exists.intro I_k (And.intro hIk1 hyIk))

/-! ## Section 3: Affine Nets, `NatOmega` Arithmetic, Control, Strictly Increasing Nets, and VAS -/

/-- Natural-number `d x d` matrix. -/
abbrev Mat (d : Nat) : Type := Fin d -> Fin d -> Nat

/-- Identity matrix `I_d` over `Nat`. -/
def Mat.id (d : Nat) : Mat d :=
  fun i j => if i = j then 1 else 0

/-- An affine net transition rule `(a, A, b) in N^d x N^{d x d} x N^d`. -/
structure AffineRule (d : Nat) : Type where
  -- Precondition / subtraction vector `a`.
  a : Vec d
  -- Linear transformation matrix `A`.
  mat : Mat d
  -- Post-addition vector `b`.
  b : Vec d

/-- A `d`-dimensional affine net, represented as a finite list of transition rules. -/
abbrev AffineNet (d : Nat) : Type := List (AffineRule d)

/-- Finite sum `sum_{j : Fin d} f j` over `Nat`. -/
def natSumFin {d : Nat} (f : Fin d -> Nat) : Nat :=
  listSum ((List.finRange d).map f)

private theorem listSum_mono {alpha : Type} (l : List alpha) (f g : alpha -> Nat)
    (h : forall x, Membership.mem l x -> f x <= g x) :
    listSum (l.map f) <= listSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem listSum_congr {alpha : Type} (l : List alpha) (f g : alpha -> Nat)
    (h : forall x, Membership.mem l x -> f x = g x) :
    listSum (l.map f) = listSum (l.map g) := by
  have h1 := listSum_mono l f g (fun x hx => Nat.le_of_eq (h x hx))
  have h2 := listSum_mono l g f (fun x hx => Nat.le_of_eq (h x hx).symm)
  omega

private theorem le_listSum_map {alpha : Type} (l : List alpha) (f : alpha -> Nat) {x : alpha}
    (hx : Membership.mem l x) : f x <= listSum (l.map f) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    cases List.mem_cons.mp hx with
    | inl hEq => subst hEq; omega
    | inr hmem =>
      have h := ih hmem
      omega

private theorem listSum_zero {alpha : Type} (l : List alpha) (f : alpha -> Nat)
    (h : forall x, Membership.mem l x -> f x = 0) : listSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSum_single_nodup {alpha : Type} [DecidableEq alpha]
    (l : List alpha) (hnd : l.Nodup) (x : alpha) (hx : Membership.mem l x) (c : Nat) :
    listSum (l.map (fun y => if y = x then c else 0)) = c := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    have hcons := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hx with
    | inl hEq =>
      subst hEq
      simp only [ite_true]
      have hz : listSum (as.map (fun y => if y = x then c else 0)) = 0 := by
        apply listSum_zero
        intro y hy
        have hne : Not (y = x) := fun h => hcons.1 (by rw [<- h]; exact hy)
        simp only [hne, ite_false]
      omega
    | inr hmem =>
      have hne : Not (a = x) := fun h => hcons.1 (by rw [h]; exact hmem)
      simp only [hne, ite_false]
      have hrec := ih hcons.2 hmem
      omega

/-- Pointwise monotonicity of `natSumFin`. -/
theorem natSumFin_mono {d : Nat} (f g : Fin d -> Nat) (h : forall i, f i <= g i) :
    natSumFin f <= natSumFin g :=
  listSum_mono (List.finRange d) f g (fun i _ => h i)

/-- Pointwise congruence of `natSumFin`. -/
theorem natSumFin_congr {d : Nat} (f g : Fin d -> Nat) (h : forall i, f i = g i) :
    natSumFin f = natSumFin g :=
  listSum_congr (List.finRange d) f g (fun i _ => h i)

/-- Any single term is bounded by `natSumFin`. -/
theorem term_le_natSumFin {d : Nat} (f : Fin d -> Nat) (i : Fin d) :
    f i <= natSumFin f :=
  le_listSum_map (List.finRange d) f (mem_finRange i)

/-- Matrix-vector product `A * x` over `Nat`. -/
def matVecMul {d : Nat} (A : Mat d) (x : Vec d) : Vec d :=
  fun i => natSumFin (fun j => A i j * x j)

/-- Identity matrix multiplication leaves every vector unchanged. -/
theorem matVecMul_id {d : Nat} (x : Vec d) : matVecMul (Mat.id d) x = x := by
  funext i
  unfold matVecMul Mat.id natSumFin
  have hEq : listSum ((List.finRange d).map (fun j => (if i = j then 1 else 0) * x j)) =
      listSum ((List.finRange d).map (fun j => if j = i then x i else 0)) := by
    apply listSum_congr
    intro j _
    by_cases hji : j = i
    . subst hji; simp
    . have hij : Not (i = j) := fun h => hji h.symm
      simp [hji, hij]
  rw [hEq]
  exact listSum_single_nodup (List.finRange d) (nodup_finRange d) i (mem_finRange i) (x i)

/-- Component-wise truncated subtraction on `Vec d`. -/
def Vec.sub {d : Nat} (u v : Vec d) : Vec d :=
  fun i => u i - v i

/-- Component-wise addition on `Vec d`. -/
def Vec.add {d : Nat} (u v : Vec d) : Vec d :=
  fun i => u i + v i

/-- Apply an affine rule `(a, A, b)` to a vector `u`: `A * (u - a) + b`. -/
def AffineRule.apply {d : Nat} (r : AffineRule d) (u : Vec d) : Vec d :=
  Vec.add (matVecMul r.mat (Vec.sub u r.a)) r.b

/-- One-step transition relation `u ->_N v` of an affine net `N`. -/
def AffineNet.Step {d : Nat} (N : AffineNet d) (u v : Vec d) : Prop :=
  exists r : AffineRule d, Membership.mem N r /\ Vec.le r.a u /\ v = r.apply u

/-- Monotonicity of `AffineRule.apply` under `Vec.le`. -/
theorem AffineRule.apply_mono {d : Nat} (r : AffineRule d) {u u' : Vec d} (hle : Vec.le u u') :
    Vec.le (r.apply u) (r.apply u') := by
  intro i
  unfold AffineRule.apply Vec.add matVecMul Vec.sub
  apply Nat.add_le_add_right
  apply natSumFin_mono
  intro j
  have hsub : u j - r.a j <= u' j - r.a j := Nat.sub_le_sub_right (hle j) (r.a j)
  exact Nat.mul_le_mul_left (r.mat i j) hsub

/-- Affine nets satisfy WSTS compatibility. -/
theorem AffineNet.compatible {d : Nat} (N : AffineNet d) {u u' v : Vec d}
    (hle : Vec.le u u') (hstep : AffineNet.Step N u v) :
    exists v' : Vec d, Vec.le v v' /\ AffineNet.Step N u' v' := by
  match hstep with
  | Exists.intro r (And.intro hr (And.intro hau hv)) =>
    subst hv
    refine Exists.intro (r.apply u') (And.intro (r.apply_mono hle) ?_)
    exact Exists.intro r (And.intro hr (And.intro (Vec.le_trans hau hle) rfl))

/-- WSTS instance induced by an affine net `N` on `(Vec d, Vec.le)`. -/
def AffineNet.wsts {d : Nat} (N : AffineNet d) : WSTS (Vec d) :=
  { le := Vec.le
    step := AffineNet.Step N
    le_refl := Vec.le_refl
    le_trans := fun _ _ _ => Vec.le_trans
    compat := fun _ _ _ hle hs => AffineNet.compatible N hle hs }

/-- Norm of an affine net: `||N|| = max { ||a|| | (a, A, b) in N }` (independent of `A` and `b`). -/
def AffineNet.norm {d : Nat} (N : AffineNet d) : Nat :=
  listMax (N.map (fun r => Vec.norm r.a))

/-- Every rule `(a, A, b)` in `N` satisfies `||a|| <= ||N||`. -/
theorem AffineNet.rule_a_norm_le {d : Nat} {N : AffineNet d} {r : AffineRule d}
    (hr : Membership.mem N r) : Vec.norm r.a <= AffineNet.norm N :=
  le_listMax (List.mem_map_of_mem hr)

/-- Claim 4.8: every `u' in min_<= Pre_exists(up(u))` in an affine net `N` satisfies
`||u'|| <= ||u|| + ||N||`. -/
theorem claim4_8_pre_min_norm {d : Nat} (N : AffineNet d) (u u' : Vec d)
    (hmin : IsMinimal (preExists (AffineNet.Step N) (fun w => Vec.le u w)) u') :
    Vec.norm u' <= Vec.norm u + AffineNet.norm N := by
  match hmin.1 with
  | Exists.intro w (And.intro huw (Exists.intro r (And.intro hr (And.intro hau' hw)))) =>
    subst hw
    let x : Vec d := Vec.sub u' r.a
    let y : Vec d := fun i => u i - r.b i
    have hyNorm : Vec.norm y <= Vec.norm u := by
      rw [Vec.norm_le_iff]
      intro i
      have hci := Vec.coord_le_norm u i
      simp only [y]
      omega
    have hxSol : Vec.le y (matVecMul r.mat x) := by
      intro i
      have hwi := huw i
      simp only [AffineRule.apply, Vec.add, x, y] at hwi |-
      omega
    have hxNorm : Vec.norm x <= Vec.norm y := by
      rw [Vec.norm_le_iff]
      intro j
      exact Classical.byContradiction fun hgt => by
        have hlt : Vec.norm y < x j := Nat.lt_of_not_le hgt
        let x' : Vec d := fun k => if k = j then Vec.norm y else x k
        let u'' : Vec d := Vec.add x' r.a
        have hle : Vec.le u'' u' := by
          intro k
          have hk := hau' k
          by_cases hkj : k = j
          . subst hkj; simp only [u'', Vec.add, x', ite_true, x, Vec.sub] at hlt |-; omega
          . simp only [u'', Vec.add, x', hkj, ite_false, x, Vec.sub]; omega
        have hne : Not (u'' = u') := by
          intro hEq
          have hj := congrArg (fun f => f j) hEq
          have hja := hau' j
          simp only [u'', Vec.add, x', ite_true, x, Vec.sub] at hj hlt
          omega
        have hau'' : Vec.le r.a u'' := by
          intro k; simp only [u'', Vec.add]; omega
        have hsub'' : Vec.sub u'' r.a = x' := by
          funext k; simp only [Vec.sub, u'', Vec.add]; omega
        have hsol'' : Vec.le u (r.apply u'') := by
          intro i
          simp only [AffineRule.apply, Vec.add, hsub'']
          have hyi : y i <= matVecMul r.mat x' i := by
            by_cases hpos : 0 < r.mat i j
            . have hterm : r.mat i j * x' j <= matVecMul r.mat x' i :=
                term_le_natSumFin (fun k => r.mat i k * x' k) j
              have hxj : x' j = Vec.norm y := by simp [x']
              have hcy : y i <= Vec.norm y := Vec.coord_le_norm y i
              have hmul : Vec.norm y <= r.mat i j * Vec.norm y := by
                have h1 := Nat.mul_le_mul_right (Vec.norm y) hpos
                simp only [Nat.one_mul] at h1
                exact h1
              rw [hxj] at hterm
              omega
            . have hz : r.mat i j = 0 := by omega
              have hEqMat : matVecMul r.mat x' i = matVecMul r.mat x i := by
                apply natSumFin_congr
                intro k
                by_cases hkj : k = j
                . subst hkj; simp [hz]
                . simp [x', hkj]
              rw [hEqMat]
              exact hxSol i
          simp only [y] at hyi
          omega
        have hpre'' : preExists (AffineNet.Step N) (fun w => Vec.le u w) u'' :=
          Exists.intro (r.apply u'')
            (And.intro hsol'' (Exists.intro r (And.intro hr (And.intro hau'' rfl))))
        exact hne (hmin.2 u'' hpre'' hle)
    rw [Vec.norm_le_iff]
    intro i
    have hia := hau' i
    have hxi : u' i - r.a i <= Vec.norm x := Vec.coord_le_norm x i
    have hai : r.a i <= Vec.norm r.a := Vec.coord_le_norm r.a i
    have haN : Vec.norm r.a <= AffineNet.norm N := AffineNet.rule_a_norm_le hr
    omega

/-- Set-level corollary of Claim 4.8: for any upward-closed `U` whose minimal elements all have
norm at most `M`, every minimal element of `Pre_exists(U)` has norm at most `M + ||N||`. -/
theorem claim4_8_pre_min_norm_upward {d : Nat} (N : AffineNet d) {U : Vec d -> Prop} {M : Nat}
    (hUup : IsUpwardClosed U)
    (hM : forall u, IsMinimal U u -> Vec.norm u <= M)
    {u' : Vec d} (hmin : IsMinimal (preExists (AffineNet.Step N) U) u') :
    Vec.norm u' <= M + AffineNet.norm N := by
  match hmin.1 with
  | Exists.intro w (And.intro hw hstep) =>
    match exists_minimal_le U w hw with
    | Exists.intro u (And.intro huMin huw) =>
      have hminU : IsMinimal (preExists (AffineNet.Step N) (fun z => Vec.le u z)) u' := by
        refine And.intro (Exists.intro w (And.intro huw hstep)) ?_
        intro v hv hle
        match hv with
        | Exists.intro z (And.intro huz hsv) =>
          exact hmin.2 v (Exists.intro z (And.intro (hUup u z huz huMin.1) hsv)) hle
      exact Nat.le_trans (claim4_8_pre_min_norm N u u' hminU) (Nat.add_le_add_right (hM u huMin) _)

/-- Enumerate all vectors in the finite box `[0, M]^d`. -/
def boxVec : (d : Nat) -> Nat -> List (Vec d)
  | 0, _ => [fun i => Fin.elim0 i]
  | d + 1, M =>
    (List.range (M + 1)).flatMap fun c =>
      (boxVec d M).map fun rest =>
        fun i => if h : i.val < d then rest (Fin.mk i.val h) else c

/-- `boxVec d M` contains exactly the vectors `v : Vec d` with `||v|| <= M`. -/
theorem mem_boxVec_iff : forall (d M : Nat) (v : Vec d),
    Membership.mem (boxVec d M) v <-> Vec.norm v <= M := by
  intro d
  induction d with
  | zero =>
    intro M v
    simp only [boxVec, List.mem_singleton]
    constructor
    . intro _; exact (Vec.norm_le_iff v M).mpr (fun i => Fin.elim0 i)
    . intro _; funext i; exact Fin.elim0 i
  | succ d ih =>
    intro M v
    simp only [boxVec]
    constructor
    . intro hv
      match List.mem_flatMap.mp hv with
      | Exists.intro c (And.intro hc hmap) =>
        match List.mem_map.mp hmap with
        | Exists.intro rest (And.intro hrest hEq) =>
          rw [<- hEq]
          have hcM : c <= M := Nat.le_of_lt_succ (List.mem_range.mp hc)
          have hrestM : Vec.norm rest <= M := (ih M rest).mp hrest
          rw [Vec.norm_le_iff]
          intro i
          by_cases hlt : i.val < d
          . simp only [hlt, dite_true]
            exact (Vec.norm_le_iff rest M).mp hrestM (Fin.mk i.val hlt)
          . simp only [hlt, dite_false]
            exact hcM
    . intro hvM
      let c : Nat := v (Fin.mk d (Nat.lt_succ_self d))
      let rest : Vec d := fun j => v (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt))
      have hc : Membership.mem (List.range (M + 1)) c :=
        List.mem_range.mpr (Nat.lt_succ_of_le ((Vec.norm_le_iff v M).mp hvM (Fin.mk d (Nat.lt_succ_self d))))
      have hrest : Membership.mem (boxVec d M) rest :=
        (ih M rest).mpr ((Vec.norm_le_iff rest M).mpr (fun j =>
          (Vec.norm_le_iff v M).mp hvM (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt))))
      refine List.mem_flatMap.mpr (Exists.intro c (And.intro hc ?_))
      refine List.mem_map.mpr (Exists.intro rest (And.intro hrest ?_))
      funext i
      by_cases hlt : i.val < d
      . simp only [hlt, dite_true, rest]
      . simp only [hlt, dite_false, c]
        have hiLt := i.isLt
        have hiEq : i = Fin.mk d (Nat.lt_succ_self d) := Fin.ext (by simp; omega)
        rw [hiEq]

/-- Norm bound `||t|| + k * ||N||` for minimal elements of `U_k` in an affine net. -/
def anBackBound {d : Nat} (N : AffineNet d) (t : Vec d) (k : Nat) : Nat :=
  Vec.norm t + k * AffineNet.norm N

/-- Every minimal element of `bcUp (AffineNet.wsts N) t k` has norm at most `||t|| + k * ||N||`. -/
theorem anBackUp_min_norm_le {d : Nat} (N : AffineNet d) (t : Vec d) :
    forall (k : Nat) (v : Vec d),
      IsMinimal (bcUp (AffineNet.wsts N) t k) v -> Vec.norm v <= anBackBound N t k := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hEq : t = v := hv.2 t (Vec.le_refl t) hv.1
    rw [<- hEq]
    simp [anBackBound]
  | succ k ih =>
    intro v hv
    cases hv.1 with
    | inl hk =>
      have hmink : IsMinimal (bcUp (AffineNet.wsts N) t k) v :=
        And.intro hk (fun u hu hlt => hv.2 u (Or.inl hu) hlt)
      have h := ih v hmink
      simp only [anBackBound, Nat.succ_mul] at h |-
      omega
    | inr hpre =>
      have hminPre : IsMinimal (preExists (AffineNet.Step N) (bcUp (AffineNet.wsts N) t k)) v :=
        And.intro hpre (fun u hu hlt => hv.2 u (Or.inr hu) hlt)
      have h := claim4_8_pre_min_norm_upward N
        (fun _ _ hle hu => bcUp_upward (AffineNet.wsts N) t k hle hu) ih hminPre
      simp only [anBackBound, Nat.succ_mul] at h |-
      omega

/-- Computable finite generating list for `bcUp (AffineNet.wsts N) t k`. -/
def anBackUpList {d : Nat} (N : AffineNet d) (t : Vec d) : Nat -> List (Vec d)
  | 0 => [t]
  | k + 1 =>
    let prev := anBackUpList N t k
    (boxVec d (anBackBound N t (k + 1))).filter fun u =>
      prev.any (fun w => decide (Vec.le w u)) ||
      N.any (fun r => decide (Vec.le r.a u) && prev.any (fun w => decide (Vec.le w (r.apply u))))

/-- Every vector in `anBackUpList N t k` lies in `bcUp (AffineNet.wsts N) t k` and has norm
at most `anBackBound N t k`, and `up(anBackUpList N t k) = bcUp (AffineNet.wsts N) t k`. -/
theorem anBackUpList_spec {d : Nat} (N : AffineNet d) (t : Vec d) :
    forall k : Nat,
      (forall v, Membership.mem (anBackUpList N t k) v ->
        bcUp (AffineNet.wsts N) t k v /\ Vec.norm v <= anBackBound N t k) /\
      (forall u, bcUp (AffineNet.wsts N) t k u <->
        exists v, Membership.mem (anBackUpList N t k) v /\ Vec.le v u) := by
  intro k
  induction k with
  | zero =>
    constructor
    . intro v hv
      simp only [anBackUpList, List.mem_singleton] at hv
      rw [hv]
      exact And.intro (Vec.le_refl t) (by simp [anBackBound])
    . intro u
      constructor
      . intro hle; exact Exists.intro t (And.intro List.mem_cons_self hle)
      . intro hex
        match hex with
        | Exists.intro v (And.intro hv hvu) =>
          simp only [anBackUpList, List.mem_singleton] at hv
          rw [hv] at hvu; exact hvu
  | succ k ih =>
    have hpred : forall u : Vec d,
        ((anBackUpList N t k).any (fun w => decide (Vec.le w u)) ||
          N.any (fun r => decide (Vec.le r.a u) &&
            (anBackUpList N t k).any (fun w => decide (Vec.le w (r.apply u))))) = true <->
        bcUp (AffineNet.wsts N) t (k + 1) u := by
      intro u
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
      constructor
      . intro h
        cases h with
        | inl hex =>
          match hex with
          | Exists.intro w (And.intro hw hle) =>
            exact Or.inl ((ih.2 u).mpr (Exists.intro w (And.intro hw (of_decide_eq_true hle))))
        | inr hex =>
          match hex with
          | Exists.intro r (And.intro hr hcond) =>
            have hp := Bool.and_eq_true _ _ |>.mp hcond
            have hau : Vec.le r.a u := of_decide_eq_true hp.1
            match List.any_eq_true.mp hp.2 with
            | Exists.intro w (And.intro hw hle) =>
              have happ : bcUp (AffineNet.wsts N) t k (r.apply u) :=
                (ih.2 (r.apply u)).mpr (Exists.intro w (And.intro hw (of_decide_eq_true hle)))
              exact Or.inr (Exists.intro (r.apply u)
                (And.intro happ (Exists.intro r (And.intro hr (And.intro hau rfl)))))
      . intro h
        cases h with
        | inl hk =>
          match (ih.2 u).mp hk with
          | Exists.intro w (And.intro hw hle) =>
            exact Or.inl (Exists.intro w (And.intro hw (decide_eq_true hle)))
        | inr hpre =>
          match hpre with
          | Exists.intro y (And.intro hy (Exists.intro r (And.intro hr (And.intro hau hyEq)))) =>
            subst hyEq
            match (ih.2 (r.apply u)).mp hy with
            | Exists.intro w (And.intro hw hle) =>
              refine Or.inr (Exists.intro r (And.intro hr ?_))
              exact Bool.and_eq_true _ _ |>.mpr
                (And.intro (decide_eq_true hau)
                  (List.any_eq_true.mpr (Exists.intro w (And.intro hw (decide_eq_true hle)))))
    constructor
    . intro v hv
      simp only [anBackUpList] at hv
      have hpair := List.mem_filter.mp hv
      exact And.intro ((hpred v).mp hpair.2) ((mem_boxVec_iff d _ v).mp hpair.1)
    . intro u
      constructor
      . intro hu
        match exists_minimal_le (bcUp (AffineNet.wsts N) t (k + 1)) u hu with
        | Exists.intro v (And.intro hvMin hvu) =>
          have hvNorm : Vec.norm v <= anBackBound N t (k + 1) := anBackUp_min_norm_le N t (k + 1) v hvMin
          have hvMem : Membership.mem (anBackUpList N t (k + 1)) v := by
            simp only [anBackUpList]
            exact List.mem_filter.mpr
              (And.intro ((mem_boxVec_iff d _ v).mpr hvNorm) ((hpred v).mpr hvMin.1))
          exact Exists.intro v (And.intro hvMem hvu)
      . intro hex
        match hex with
        | Exists.intro v (And.intro hv hvu) =>
          simp only [anBackUpList] at hv
          have hvUp : bcUp (AffineNet.wsts N) t (k + 1) v := (hpred v).mp (List.mem_filter.mp hv).2
          exact bcUp_upward (AffineNet.wsts N) t (k + 1) hvu hvUp

/-- Decidability of strict vector order `Vec.lt`. -/
instance Vec.decidableLt {d : Nat} (u v : Vec d) : Decidable (Vec.lt u v) :=
  inferInstanceAs (Decidable (Vec.le u v /\ Not (u = v)))

/-- Computable duplicate-free minimal basis `B_k = min_<= U_k` for affine net backward coverability. -/
def anBackMinBasis {d : Nat} (N : AffineNet d) (t : Vec d) (k : Nat) : List (Vec d) :=
  let L := anBackUpList N t k
  dedupList (L.filter fun v => L.all fun w => decide (Not (Vec.lt w v)))

/-- `anBackMinBasis N t k` is duplicate-free and contains exactly the minimal elements of `U_k`. -/
theorem anBackMinBasis_spec {d : Nat} (N : AffineNet d) (t : Vec d) (k : Nat) :
    (anBackMinBasis N t k).Nodup /\
    (forall v, Membership.mem (anBackMinBasis N t k) v <-> IsMinimal (bcUp (AffineNet.wsts N) t k) v) := by
  refine And.intro (nodup_dedupList _) (fun v => ?_)
  unfold anBackMinBasis
  rw [mem_dedupList, List.mem_filter, List.all_eq_true]
  constructor
  . intro h
    have hvUp := ((anBackUpList_spec N t k).1 v h.1).1
    refine And.intro hvUp (fun w hw hle => Classical.byContradiction fun hne => ?_)
    match (anBackUpList_spec N t k).2 w |>.mp hw with
    | Exists.intro w0 (And.intro hw0 hw0w) =>
      have hlt0 : Vec.lt w0 v := by
        refine And.intro (Vec.le_trans hw0w hle) (fun hEq => ?_)
        rw [hEq] at hw0w
        exact hne (Vec.le_antisymm hle hw0w)
      exact (of_decide_eq_true (h.2 w0 hw0)) hlt0
  . intro hmin
    have hvMem : Membership.mem (anBackUpList N t k) v := by
      match (anBackUpList_spec N t k).2 v |>.mp hmin.1 with
      | Exists.intro w (And.intro hw hwv) =>
        have hEq : w = v := hmin.2 w ((anBackUpList_spec N t k).1 w hw).1 hwv
        rw [<- hEq]; exact hw
    refine And.intro hvMem (fun w hw => decide_eq_true (fun hlt => ?_))
    exact hlt.2 (hmin.2 w ((anBackUpList_spec N t k).1 w hw).1 hlt.1)

/-- Constructive canonical ideal decomposition `D_k = N^d \ U_k` for affine net backward
coverability (built without Dickson's lemma via `anBackUpList`). -/
def anBackDown {d : Nat} (N : AffineNet d) (t : Vec d) (k : Nat) : List (Ideal d) :=
  DCSet.complBasis (anBackUpList N t k)

/-- `anBackDown N t k` is canonical and denotes `bcDown (AffineNet.wsts N) t k`. -/
theorem anBackDown_spec {d : Nat} (N : AffineNet d) (t : Vec d) (k : Nat) :
    IsCanonicalDecomp (anBackDown N t k) /\
    (forall u, DCSet.denote (anBackDown N t k) u <-> bcDown (AffineNet.wsts N) t k u) := by
  refine And.intro (complBasis_isCanonical _) (fun u => ?_)
  unfold anBackDown
  rw [complBasis_denote_iff, bcDown_iff_not_bcUp, (anBackUpList_spec N t k).2 u]
  constructor
  . intro h hex
    match hex with
    | Exists.intro v (And.intro hv hvu) => exact h v hv hvu
  . intro h v hv hvu
    exact h (Exists.intro v (And.intro hv hvu))

/-- Construct a `DescendingChain d` from the first `ell` strict steps of `anBackDown N t`. -/
def anBackChain {d : Nat} (N : AffineNet d) (t : Vec d) (ell : Nat)
    (hstrict : forall k, k < ell ->
      exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v)) :
    DescendingChain d :=
  { len := ell
    sets := fun k => anBackDown N t k.val
    canonical := fun k => (anBackDown_spec N t k.val).1
    desc := fun k _ v hv => by
      have h1 := ((anBackDown_spec N t (k + 1)).2 v).mp hv
      exact ((anBackDown_spec N t k).2 v).mpr h1.1
    strict := fun k hk => by
      match hstrict k hk with
      | Exists.intro v (And.intro h1 h2) =>
        exact Exists.intro v
          (And.intro (((anBackDown_spec N t k).2 v).mpr h1)
            (fun h => h2 (((anBackDown_spec N t (k + 1)).2 v).mp h))) }

/-- Proposition 4.7 (general canonical chain form): any canonical descending chain `C` whose layers
denote `bcDown (AffineNet.wsts N) t` satisfies `||D_0|| <= ||t||` (and `||D_0|| + 1 <= ||t||` when
`0 < ||t||`) and is `(fun x => x + ||N||, ||t||)`-controlled. Proved via all four parts of
Lazic and Schmitz (2021, Lemma 3.8) and Claim 4.8. -/
theorem proposition4_7_affine_control {d : Nat} (N : AffineNet d) (t : Vec d)
    (C : DescendingChain d)
    (hden : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) :
    DCSet.norm (C.layer 0 (Nat.zero_le C.len)) <= Vec.norm t /\
    (0 < Vec.norm t -> DCSet.norm (C.layer 0 (Nat.zero_le C.len)) + 1 <= Vec.norm t) /\
    IsControlled (fun x => x + AffineNet.norm N) (Vec.norm t) C := by
  have h0Eq : DCSet.norm (C.layer 0 (Nat.zero_le C.len)) = DCSet.norm (DCSet.complFilter t) :=
    canonical_norm_eq (C.layer_canonical 0 (Nat.zero_le C.len)) (complFilter_isCanonical t)
      (fun v => Iff.trans (hden 0 (Nat.zero_le C.len) v) (complFilter_denote_iff t v).symm)
  have h0le : DCSet.norm (C.layer 0 (Nat.zero_le C.len)) <= Vec.norm t := by
    rw [h0Eq]; exact lem3_8_part1_norm_le t
  have h0lt : 0 < Vec.norm t -> DCSet.norm (C.layer 0 (Nat.zero_le C.len)) + 1 <= Vec.norm t := by
    intro hpos; rw [h0Eq]; exact lem3_8_part1_norm_lt hpos
  have hstep : forall (k : Nat) (hk : k < C.len),
      DCSet.norm (C.layer (k + 1) hk) <=
        DCSet.norm (C.layer k (Nat.le_of_lt hk)) + AffineNet.norm N := by
    intro k hk
    let Dk := C.layer k (Nat.le_of_lt hk)
    let M := DCSet.norm Dk + 1 + AffineNet.norm N
    let Uk : Vec d -> Prop := fun w => Not (DCSet.denote Dk w)
    have hUkUp : IsUpwardClosed Uk :=
      fun u v hle hu hden' => hu (dcset_denote_downward Dk u v hle hden')
    have hUkMin : forall u, IsMinimal Uk u -> Vec.norm u <= DCSet.norm Dk + 1 :=
      fun _ hu => lem3_8_part3_min_compl_norm hu
    let B : List (Vec d) :=
      (boxVec d M).filter fun u' =>
        N.any (fun r => decide (Vec.le r.a u') && !(Dk.any (fun I => decide (Ideal.mem (r.apply u') I))))
    have hdenBool : forall w : Vec d,
        Dk.any (fun I => decide (Ideal.mem w I)) = true <-> DCSet.denote Dk w := by
      intro w
      rw [List.any_eq_true]
      constructor
      . intro hex
        match hex with
        | Exists.intro I (And.intro hI hm) => exact Exists.intro I (And.intro hI (of_decide_eq_true hm))
      . intro hex
        match hex with
        | Exists.intro I (And.intro hI hm) => exact Exists.intro I (And.intro hI (decide_eq_true hm))
    have hBpred : forall u' : Vec d,
        N.any (fun r => decide (Vec.le r.a u') && !(Dk.any (fun I => decide (Ideal.mem (r.apply u') I)))) = true <->
        preExists (AffineNet.Step N) Uk u' := by
      intro u'
      rw [List.any_eq_true]
      constructor
      . intro hex
        match hex with
        | Exists.intro r (And.intro hr hcond) =>
          have hp := Bool.and_eq_true _ _ |>.mp hcond
          have hnot : Not (DCSet.denote Dk (r.apply u')) := by
            intro hd
            have ht : Dk.any (fun I => decide (Ideal.mem (r.apply u') I)) = true := (hdenBool _).mpr hd
            rw [ht] at hp
            simp at hp
          exact Exists.intro (r.apply u')
            (And.intro hnot (Exists.intro r (And.intro hr (And.intro (of_decide_eq_true hp.1) rfl))))
      . intro hpre
        match hpre with
        | Exists.intro y (And.intro hy (Exists.intro r (And.intro hr (And.intro hau' hyEq)))) =>
          subst hyEq
          refine Exists.intro r (And.intro hr (Bool.and_eq_true _ _ |>.mpr (And.intro (decide_eq_true hau') ?_)))
          cases hdb : Dk.any (fun I => decide (Ideal.mem (r.apply u') I)) with
          | false => rfl
          | true => exact False.elim (hy ((hdenBool _).mp hdb))
    have hBden : forall v : Vec d,
        DCSet.denote (DCSet.complBasis B) v <-> preForall (AffineNet.Step N) (DCSet.denote Dk) v := by
      intro v
      rw [complBasis_denote_iff]
      constructor
      . intro h y hvy
        exact Classical.byContradiction fun hny => by
          have hpre : preExists (AffineNet.Step N) Uk v := Exists.intro y (And.intro hny hvy)
          match exists_minimal_le (preExists (AffineNet.Step N) Uk) v hpre with
          | Exists.intro u' (And.intro hu'Min hu'v) =>
            have hu'Norm : Vec.norm u' <= M := claim4_8_pre_min_norm_upward N hUkUp hUkMin hu'Min
            have hu'Mem : Membership.mem B u' :=
              List.mem_filter.mpr (And.intro ((mem_boxVec_iff d M u').mpr hu'Norm) ((hBpred u').mpr hu'Min.1))
            exact h u' hu'Mem hu'v
      . intro hpre u' hu' hle
        have hu'Pre : preExists (AffineNet.Step N) Uk u' := (hBpred u').mp (List.mem_filter.mp hu').2
        match hu'Pre with
        | Exists.intro y (And.intro hy hstep') =>
          match AffineNet.compatible N hle hstep' with
          | Exists.intro y' (And.intro hyy' hvstep) =>
            exact hy (dcset_denote_downward Dk y y' hyy' (hpre y' hvstep))
    have hInterEq : forall v : Vec d,
        DCSet.denote (C.layer (k + 1) hk) v <-> DCSet.denote (DCSet.inter Dk (DCSet.complBasis B)) v := by
      intro v
      rw [hden (k + 1) hk v, dcset_inter_denote_iff, hBden]
      simp only [bcDown]
      constructor
      . intro hp
        refine And.intro ((hden k (Nat.le_of_lt hk) v).mpr hp.1) (fun y hvy => ?_)
        exact (hden k (Nat.le_of_lt hk) y).mpr (hp.2 y hvy)
      . intro hp
        refine And.intro ((hden k (Nat.le_of_lt hk) v).mp hp.1) (fun y hvy => ?_)
        exact (hden k (Nat.le_of_lt hk) y).mp (hp.2 y hvy)
    have hnormEq := canonical_norm_eq (C.layer_canonical (k + 1) hk)
      (dcset_inter_isCanonical Dk (DCSet.complBasis B)) hInterEq
    have hBnorm : DCSet.norm (DCSet.complBasis B) <= DCSet.norm Dk + AffineNet.norm N := by
      have hsub := lem3_8_part4_complBasis_norm_sub (B := B) (M := M) (fun u hu =>
        (mem_boxVec_iff d M u).mp (List.mem_filter.mp hu).1)
      simp only [M] at hsub
      omega
    have hinter := lem3_8_part2_inter_norm Dk (DCSet.complBasis B)
    rw [hnormEq]
    exact Nat.le_trans hinter (Nat.max_le.mpr (And.intro (Nat.le_add_right _ _) hBnorm))
  refine And.intro h0le (And.intro h0lt ?_)
  intro k
  induction k with
  | zero =>
    intro _
    exact h0le
  | succ k ih =>
    intro hk
    have h1 := hstep k hk
    have h2 := ih (Nat.le_of_lt hk)
    simp only [iterNat]
    omega

/-- Extended addition on `NatOmega`, with `omega + x = x + omega = omega`. -/
def NatOmega.add : NatOmega -> NatOmega -> NatOmega
  | .fin a, .fin b => .fin (a + b)
  | _, _ => .omega

/-- Extended subtraction of a natural number on `NatOmega`, with `omega - b = omega`. -/
def NatOmega.subNat : NatOmega -> Nat -> NatOmega
  | .fin a, b => .fin (a - b)
  | .omega, _ => .omega

/-- Extended scalar multiplication by `c : Nat` on `NatOmega`, with `0 * omega = 0` and
`c * omega = omega` for `c > 0`. -/
def NatOmega.scaleNat : Nat -> NatOmega -> NatOmega
  | 0, _ => .fin 0
  | c + 1, .fin n => .fin ((c + 1) * n)
  | _ + 1, .omega => .omega

/-- `0 * x = 0` in `NatOmega`, including at `x = omega`. -/
theorem NatOmega.scaleNat_zero (x : NatOmega) : NatOmega.scaleNat 0 x = .fin 0 := rfl

/-- For positive `c > 0`, `c * omega = omega`. -/
theorem NatOmega.scaleNat_pos_omega {c : Nat} (hc : 0 < c) :
    NatOmega.scaleNat c .omega = .omega := by
  cases c with
  | zero => omega
  | succ _ => rfl

/-- For finite `n : Nat`, `c * fin n = fin (c * n)`. -/
theorem NatOmega.scaleNat_fin (c n : Nat) :
    NatOmega.scaleNat c (.fin n) = .fin (c * n) := by
  cases c with
  | zero => simp [NatOmega.scaleNat]
  | succ c' => rfl

/-- Monotonicity of `NatOmega.add`. -/
theorem NatOmega.add_mono {x1 x2 y1 y2 : NatOmega}
    (hx : NatOmega.le x1 x2) (hy : NatOmega.le y1 y2) :
    NatOmega.le (NatOmega.add x1 y1) (NatOmega.add x2 y2) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
    simp [NatOmega.le, NatOmega.add] at hx hy |- <;> omega

/-- Monotonicity of `NatOmega.subNat` in its first argument. -/
theorem NatOmega.subNat_mono {x1 x2 : NatOmega} (b : Nat) (hx : NatOmega.le x1 x2) :
    NatOmega.le (NatOmega.subNat x1 b) (NatOmega.subNat x2 b) := by
  cases x1 <;> cases x2 <;> simp [NatOmega.le, NatOmega.subNat] at hx |- <;> omega

/-- Monotonicity of `NatOmega.scaleNat` in its `NatOmega` argument. -/
theorem NatOmega.scaleNat_mono (c : Nat) {x1 x2 : NatOmega} (hx : NatOmega.le x1 x2) :
    NatOmega.le (NatOmega.scaleNat c x1) (NatOmega.scaleNat c x2) := by
  cases c with
  | zero => simp [NatOmega.scaleNat, NatOmega.le]
  | succ c' =>
    cases x1 <;> cases x2 <;> simp [NatOmega.le, NatOmega.scaleNat] at hx |-
    exact Nat.mul_le_mul_left (c' + 1) hx

/-- Finite sum over `NatOmega`. -/
def natOmegaListSum : List NatOmega -> NatOmega
  | [] => .fin 0
  | x :: xs => NatOmega.add x (natOmegaListSum xs)

/-- Finite sum `sum_{j : Fin d} f j` in `NatOmega`. -/
def natOmegaSumFin {d : Nat} (f : Fin d -> NatOmega) : NatOmega :=
  natOmegaListSum ((List.finRange d).map f)

private theorem natOmegaListSum_isOmega_iff (l : List NatOmega) :
    (natOmegaListSum l).isOmega = true <-> exists x, Membership.mem l x /\ x.isOmega = true := by
  induction l with
  | nil =>
    constructor
    . intro h; simp [natOmegaListSum, NatOmega.isOmega] at h
    . intro hex; match hex with | Exists.intro _ (And.intro hm _) => cases hm
  | cons a as ih =>
    simp only [natOmegaListSum]
    cases a with
    | omega =>
      constructor
      . intro _; exact Exists.intro .omega (And.intro List.mem_cons_self rfl)
      . intro _; simp [NatOmega.add, NatOmega.isOmega]
    | fin n =>
      cases hrest : natOmegaListSum as with
      | omega =>
        have h1 : exists x, Membership.mem as x /\ x.isOmega = true := ih.mp (by rw [hrest]; rfl)
        constructor
        . intro _
          match h1 with
          | Exists.intro x (And.intro hx hxo) =>
            exact Exists.intro x (And.intro (List.mem_cons_of_mem _ hx) hxo)
        . intro _; simp [NatOmega.add, NatOmega.isOmega]
      | fin m =>
        constructor
        . intro h; simp [NatOmega.add, NatOmega.isOmega] at h
        . intro hex
          match hex with
          | Exists.intro x (And.intro hx hxo) =>
            cases List.mem_cons.mp hx with
            | inl hEq => rw [hEq] at hxo; simp [NatOmega.isOmega] at hxo
            | inr hmem =>
              have hbad : (natOmegaListSum as).isOmega = true := ih.mpr (Exists.intro x (And.intro hmem hxo))
              rw [hrest] at hbad; simp [NatOmega.isOmega] at hbad

private theorem natOmegaListSum_fin_eq {alpha : Type} (l : List alpha) (f : alpha -> NatOmega)
    (g : alpha -> Nat) (h : forall x, Membership.mem l x -> f x = .fin (g x)) :
    natOmegaListSum (l.map f) = .fin (listSum (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, natOmegaListSum, listSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rfl

private theorem natOmegaListSum_mono {alpha : Type} (l : List alpha) (f g : alpha -> NatOmega)
    (h : forall x, Membership.mem l x -> NatOmega.le (f x) (g x)) :
    NatOmega.le (natOmegaListSum (l.map f)) (natOmegaListSum (l.map g)) := by
  induction l with
  | nil => exact NatOmega.le_refl _
  | cons a as ih =>
    simp only [List.map_cons, natOmegaListSum]
    exact NatOmega.add_mono (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- `natOmegaSumFin f` is `omega` iff some summand `f j` is `omega`. -/
theorem natOmegaSumFin_isOmega_iff {d : Nat} (f : Fin d -> NatOmega) :
    (natOmegaSumFin f).isOmega = true <-> exists j : Fin d, (f j).isOmega = true := by
  unfold natOmegaSumFin
  rw [natOmegaListSum_isOmega_iff]
  constructor
  . intro hex
    match hex with
    | Exists.intro x (And.intro hx hxo) =>
      match List.mem_map.mp hx with
      | Exists.intro j (And.intro _ hEq) =>
        rw [<- hEq] at hxo
        exact Exists.intro j hxo
  . intro hex
    match hex with
    | Exists.intro j hj =>
      exact Exists.intro (f j) (And.intro (List.mem_map_of_mem (mem_finRange j)) hj)

/-- Apply an affine rule `(a, A, b)` to an order ideal `I`: `A * (I - a) + b`. -/
def Ideal.applyRule {d : Nat} (r : AffineRule d) (I : Ideal d) : Ideal d :=
  fun i => NatOmega.add
    (natOmegaSumFin (fun j => NatOmega.scaleNat (r.mat i j) (NatOmega.subNat (I j) (r.a j))))
    (.fin (r.b i))

/-- Canonical ideal decomposition of `down(Post_exists(I))` for an affine net `N`. -/
def Ideal.postIdeals {d : Nat} (N : AffineNet d) (I : Ideal d) : List (Ideal d) :=
  canonicalize ((N.filter (fun r => decide (Ideal.mem r.a I))).map (fun r => Ideal.applyRule r I))

/-- Exact characterization of `down(Post_exists(I))` for affine nets:
`down(Post_exists(I)) = down({ A * (I - a) + b | (a, A, b) in N, a in I })`. -/
theorem downPost_ideal_eq_applyRules {d : Nat} (N : AffineNet d) (I : Ideal d) (y : Vec d) :
    DCSet.denote (Ideal.postIdeals N I) y <->
    downClose Vec.le (postExists (AffineNet.Step N) (fun x => Ideal.mem x I)) y := by
  unfold Ideal.postIdeals
  rw [canonicalize_denote_iff]
  constructor
  . intro hden
    match hden with
    | Exists.intro J (And.intro hJ hyJ) =>
      match List.mem_map.mp hJ with
      | Exists.intro r (And.intro hrFilt hEq) =>
        rw [<- hEq] at hyJ
        have hrPair := List.mem_filter.mp hrFilt
        have hr : Membership.mem N r := hrPair.1
        have haI : Ideal.mem r.a I := of_decide_eq_true hrPair.2
        let M : Nat := Vec.norm y
        let x : Vec d := fun j => match I j with | .fin c => c | .omega => r.a j + M
        have hxI : Ideal.mem x I := by
          intro j
          cases hIj : I j with
          | fin c => simp [x, hIj, NatOmega.le]
          | omega => simp [NatOmega.le]
        have hax : Vec.le r.a x := by
          intro j
          have haj := haI j
          cases hIj : I j with
          | fin c =>
            rw [hIj] at haj
            simp only [NatOmega.le] at haj
            simp [x, hIj, haj]
          | omega =>
            simp only [x, hIj]
            omega
        have hyApp : Vec.le y (r.apply x) := by
          intro i
          by_cases hOm : (natOmegaSumFin
              (fun j => NatOmega.scaleNat (r.mat i j) (NatOmega.subNat (I j) (r.a j)))).isOmega = true
          . match (natOmegaSumFin_isOmega_iff _).mp hOm with
            | Exists.intro j hj =>
              dsimp only at hj
              have hpos : 0 < r.mat i j := by
                cases hrij : r.mat i j with
                | zero => rw [hrij] at hj; simp [NatOmega.scaleNat, NatOmega.isOmega] at hj
                | succ _ => exact Nat.zero_lt_succ _
              have hIjOm : I j = .omega := by
                cases hIj : I j with
                | omega => rfl
                | fin c =>
                  rw [hIj] at hj
                  simp [NatOmega.subNat, NatOmega.scaleNat_fin, NatOmega.isOmega] at hj
              have hxj : x j = r.a j + M := by simp [x, hIjOm]
              have hdiff : x j - r.a j = M := by omega
              have hterm : r.mat i j * (x j - r.a j) <= matVecMul r.mat (Vec.sub x r.a) i :=
                term_le_natSumFin (fun k => r.mat i k * (x k - r.a k)) j
              have hmul : M <= r.mat i j * M := by
                have h1 := Nat.mul_le_mul_right M hpos
                simp only [Nat.one_mul] at h1
                exact h1
              have hyiM : y i <= M := Vec.coord_le_norm y i
              rw [hdiff] at hterm
              simp only [AffineRule.apply, Vec.add]
              omega
          . have hfinAll : forall j : Fin d,
                NatOmega.scaleNat (r.mat i j) (NatOmega.subNat (I j) (r.a j)) =
                .fin (r.mat i j * (x j - r.a j)) := by
              intro j
              by_cases hrij : r.mat i j = 0
              . simp [hrij, NatOmega.scaleNat]
              . cases hIj : I j with
                | fin c =>
                  simp [x, hIj, NatOmega.subNat, NatOmega.scaleNat_fin]
                | omega =>
                  have hpos : 0 < r.mat i j := by omega
                  have hbad : (natOmegaSumFin
                      (fun k => NatOmega.scaleNat (r.mat i k) (NatOmega.subNat (I k) (r.a k)))).isOmega = true :=
                    (natOmegaSumFin_isOmega_iff _).mpr
                      (Exists.intro j (by
                        rw [hIj]
                        simp [NatOmega.subNat, NatOmega.scaleNat_pos_omega hpos, NatOmega.isOmega]))
                  exact False.elim (hOm hbad)
            have hsumEq : natOmegaSumFin
                (fun j => NatOmega.scaleNat (r.mat i j) (NatOmega.subNat (I j) (r.a j))) =
                .fin (matVecMul r.mat (Vec.sub x r.a) i) :=
              natOmegaListSum_fin_eq (List.finRange d) _ _ (fun j _ => hfinAll j)
            have hyi := hyJ i
            simp only [Ideal.applyRule, hsumEq, NatOmega.add, NatOmega.le] at hyi
            exact hyi
        exact Exists.intro (r.apply x)
          (And.intro
            (Exists.intro x (And.intro hxI (Exists.intro r (And.intro hr (And.intro hax rfl)))))
            hyApp)
  . intro hdown
    match hdown with
    | Exists.intro z (And.intro (Exists.intro x (And.intro hxI
        (Exists.intro r (And.intro hr (And.intro hax hz))))) hyz) =>
      subst hz
      have haI : Ideal.mem r.a I := ideal_mem_downward hax hxI
      refine Exists.intro (Ideal.applyRule r I) (And.intro ?_ ?_)
      . exact List.mem_map_of_mem (List.mem_filter.mpr (And.intro hr (decide_eq_true haI)))
      . refine ideal_mem_downward hyz ?_
        intro i
        have hsumEq : natOmegaSumFin (fun j => .fin (r.mat i j * (x j - r.a j))) =
            .fin (matVecMul r.mat (Vec.sub x r.a) i) :=
          natOmegaListSum_fin_eq (List.finRange d) _ _ (fun _ _ => rfl)
        have hmono : NatOmega.le (.fin (matVecMul r.mat (Vec.sub x r.a) i))
            (natOmegaSumFin (fun j => NatOmega.scaleNat (r.mat i j) (NatOmega.subNat (I j) (r.a j)))) := by
          rw [<- hsumEq]
          apply natOmegaListSum_mono
          intro j _
          have hsub : NatOmega.le (.fin (x j - r.a j)) (NatOmega.subNat (I j) (r.a j)) :=
            NatOmega.subNat_mono (r.a j) (hxI j)
          have hsc := NatOmega.scaleNat_mono (r.mat i j) hsub
          rwa [NatOmega.scaleNat_fin] at hsc
        have hadd := NatOmega.add_mono hmono (NatOmega.le_refl (.fin (r.b i)))
        exact hadd

/-- Key zero-block consequence of `Ideal.applyRule`: if coordinate `i` of `Ideal.applyRule r I`
is finite and coordinate `j` of `I` is infinite, then `r.mat i j = 0`. -/
theorem applyRule_fin_implies_row_zero {d : Nat} (r : AffineRule d) (I : Ideal d) (i j : Fin d)
    (hfin : (Ideal.applyRule r I).isFin i = true) (hom : I.isOmega j = true) :
    r.mat i j = 0 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < r.mat i j := by omega
    have hIj : I j = .omega := by
      cases h : I j with
      | omega => rfl
      | fin _ => simp [Ideal.isOmega, NatOmega.isOmega, h] at hom
    have hOmSum : (natOmegaSumFin
        (fun k => NatOmega.scaleNat (r.mat i k) (NatOmega.subNat (I k) (r.a k)))).isOmega = true :=
      (natOmegaSumFin_isOmega_iff _).mpr
        (Exists.intro j (by rw [hIj]; simp [NatOmega.subNat, NatOmega.scaleNat_pos_omega hpos, NatOmega.isOmega]))
    have hSumEq : natOmegaSumFin
        (fun k => NatOmega.scaleNat (r.mat i k) (NatOmega.subNat (I k) (r.a k))) = .omega := by
      cases h : natOmegaSumFin (fun k => NatOmega.scaleNat (r.mat i k) (NatOmega.subNat (I k) (r.a k))) with
      | omega => rfl
      | fin _ => rw [h] at hOmSum; simp [NatOmega.isOmega] at hOmSum
    simp [Ideal.isFin, Ideal.applyRule, hSumEq, NatOmega.add, NatOmega.isFin] at hfin

/-- Strictly increasing affine nets (post self-modifying nets): every rule matrix satisfies
`A >= I_d` component-wise, i.e., `1 <= A i i` for all `i`. -/
def IsStrictlyIncreasing {d : Nat} (N : AffineNet d) : Prop :=
  forall r, Membership.mem N r -> forall i : Fin d, 1 <= r.mat i i

/-- Every rule of a strictly increasing affine net preserves infinite coordinates. -/
theorem applyRule_strictlyIncreasing_omega_subset {d : Nat} {r : AffineRule d}
    (hinc : forall i : Fin d, 1 <= r.mat i i) (I : Ideal d) (i : Fin d)
    (hom : I.isOmega i = true) : (Ideal.applyRule r I).isOmega i = true := by
  have hnotFin : Not ((Ideal.applyRule r I).isFin i = true) := by
    intro hfin
    have hz := applyRule_fin_implies_row_zero r I i i hfin hom
    have hge := hinc i
    omega
  have hrel := Ideal.isFin_eq_not_isOmega (Ideal.applyRule r I) i
  cases ho : (Ideal.applyRule r I).isOmega i with
  | true => rfl
  | false =>
    rw [ho] at hrel
    exact False.elim (hnotFin hrel)

/-- Claim 4.16: every canonical descending chain denoting the backward coverability sequence of
a strictly increasing affine net is `omega`-monotone (and hence strongly monotone). -/
theorem claim4_16_sian_omega_monotone {d : Nat} (N : AffineNet d) (t : Vec d)
    (hinc : IsStrictlyIncreasing N)
    (C : DescendingChain d)
    (hden : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) :
    IsOmegaMonotone C := by
  have hrec : forall (k : Nat) (hk : k < C.len) (v : Vec d),
      DCSet.denote (C.layer (k + 1) hk) v <->
      DCSet.denote (C.layer k (Nat.le_of_lt hk)) v /\
      preForall (AffineNet.Step N) (DCSet.denote (C.layer k (Nat.le_of_lt hk))) v := by
    intro k hk v
    rw [hden (k + 1) hk v]
    simp only [bcDown]
    constructor
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mpr hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mpr (hp.2 y hvy))
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mp hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mp (hp.2 y hvy))
  intro k hk I_next hprop
  match fact4_9_proper_ideal_post (AffineNet.Step N) C hrec hk hprop
      (downPost_ideal_eq_applyRules N I_next) with
  | Exists.intro I (And.intro hIP (Exists.intro I_k (And.intro hIk hle))) =>
    have hIraw := ((mem_canonicalize_iff _ I).mp hIP).1
    match List.mem_map.mp hIraw with
    | Exists.intro r (And.intro hrFilt hEq) =>
      have hr : Membership.mem N r := (List.mem_filter.mp hrFilt).1
      rw [<- hEq] at hle
      refine Exists.intro I_k (And.intro hIk (fun c hc => ?_))
      exact ideal_le_omega_subset hle c (applyRule_strictlyIncreasing_omega_subset (hinc r hr) I_next c hc)

/-- A `d`-dimensional vector addition system (VAS) as a finite list of integer vectors `Z^d`. -/
abbrev VAS (d : Nat) : Type := List (Fin d -> Int)

/-- Infinity norm `||a|| = max_i |a(i)|` of an integer vector `a : Fin d -> Int`. -/
def VAS.vecNorm {d : Nat} (a : Fin d -> Int) : Nat :=
  listMax ((List.finRange d).map (fun i => (a i).natAbs))

/-- Norm `||A|| = max_{a in A} ||a||` of a VAS `A`. -/
def VAS.norm {d : Nat} (A : VAS d) : Nat :=
  listMax (A.map VAS.vecNorm)

/-- One-step transition relation `u ->_A v` of a VAS `A`. -/
def VAS.Step {d : Nat} (A : VAS d) (u v : Vec d) : Prop :=
  exists a : Fin d -> Int, Membership.mem A a /\
    forall i : Fin d, Int.ofNat (u i) + a i = Int.ofNat (v i)

/-- Convert a VAS vector `a : Fin d -> Int` into an affine rule `(a_-, I_d, a_+)`. -/
def VAS.ruleOfVec {d : Nat} (a : Fin d -> Int) : AffineRule d :=
  { a := fun i => if a i < 0 then (a i).natAbs else 0
    mat := Mat.id d
    b := fun i => if 0 <= a i then (a i).natAbs else 0 }

/-- Embed a VAS `A` into an affine net with identity matrices. -/
def VAS.toAffineNet {d : Nat} (A : VAS d) : AffineNet d :=
  A.map VAS.ruleOfVec

/-- The VAS embedding preserves transitions exactly. -/
theorem vas_toAffineNet_step_iff {d : Nat} (A : VAS d) (u v : Vec d) :
    VAS.Step A u v <-> AffineNet.Step (VAS.toAffineNet A) u v := by
  constructor
  . intro hstep
    match hstep with
    | Exists.intro a (And.intro ha hEq) =>
      refine Exists.intro (VAS.ruleOfVec a)
        (And.intro (List.mem_map_of_mem ha) (And.intro ?_ ?_))
      . intro i
        have hi := hEq i
        simp only [VAS.ruleOfVec]
        cases hai : a i with
        | ofNat m =>
          have hnot : Not (Int.ofNat m < 0) := by simp only [Int.ofNat_eq_natCast]; omega
          simp only [hnot, ite_false]; exact Nat.zero_le _
        | negSucc m =>
          have hneg : Int.negSucc m < 0 := by simp only [Int.negSucc_eq]; omega
          rw [hai] at hi
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hi
          simp only [hneg, ite_true, Int.natAbs]
          omega
      . funext i
        have hi := hEq i
        simp only [AffineRule.apply, Vec.add, Vec.sub, VAS.ruleOfVec, matVecMul_id]
        cases hai : a i with
        | ofNat m =>
          have hnot : Not (Int.ofNat m < 0) := by simp only [Int.ofNat_eq_natCast]; omega
          have hpos : 0 <= Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
          rw [hai] at hi
          simp only [Int.ofNat_eq_natCast] at hi
          simp only [hnot, hpos, ite_true, ite_false, Int.natAbs]
          omega
        | negSucc m =>
          have hneg : Int.negSucc m < 0 := by simp only [Int.negSucc_eq]; omega
          have hnpos : Not (0 <= Int.negSucc m) := by simp only [Int.negSucc_eq]; omega
          rw [hai] at hi
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hi
          simp only [hneg, hnpos, ite_true, ite_false, Int.natAbs]
          omega
  . intro hstep
    match hstep with
    | Exists.intro r (And.intro hr (And.intro hru hv)) =>
      match List.mem_map.mp hr with
      | Exists.intro a (And.intro ha hEq) =>
        rw [<- hEq] at hru hv
        refine Exists.intro a (And.intro ha (fun i => ?_))
        have hri := hru i
        have hvi := congrArg (fun f => f i) hv
        simp only [AffineRule.apply, Vec.add, Vec.sub, VAS.ruleOfVec, matVecMul_id] at hri hvi
        cases hai : a i with
        | ofNat m =>
          have hnot : Not (Int.ofNat m < 0) := by simp only [Int.ofNat_eq_natCast]; omega
          have hpos : 0 <= Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
          simp only [hai, hnot, hpos, ite_true, ite_false, Int.natAbs] at hri hvi
          simp only [Int.ofNat_eq_natCast]
          omega
        | negSucc m =>
          have hneg : Int.negSucc m < 0 := by simp only [Int.negSucc_eq]; omega
          have hnpos : Not (0 <= Int.negSucc m) := by simp only [Int.negSucc_eq]; omega
          simp only [hai, hneg, hnpos, ite_true, ite_false, Int.natAbs] at hri hvi
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
          omega

/-- WSTS instance induced by a VAS `A`. -/
def VAS.wsts {d : Nat} (A : VAS d) : WSTS (Vec d) :=
  { le := Vec.le
    step := VAS.Step A
    le_refl := Vec.le_refl
    le_trans := fun _ _ _ => Vec.le_trans
    compat := fun u u' v hle hs => by
      match AffineNet.compatible (VAS.toAffineNet A) hle ((vas_toAffineNet_step_iff A u v).mp hs) with
      | Exists.intro v' (And.intro hvv' hs') =>
        exact Exists.intro v' (And.intro hvv' ((vas_toAffineNet_step_iff A u' v').mpr hs')) }

/-- `bcUp` agrees identically between `VAS.wsts A` and `AffineNet.wsts (VAS.toAffineNet A)`. -/
theorem vas_bcUp_iff {d : Nat} (A : VAS d) (t : Vec d) :
    forall (k : Nat) (v : Vec d),
      bcUp (VAS.wsts A) t k v <-> bcUp (AffineNet.wsts (VAS.toAffineNet A)) t k v := by
  intro k
  induction k with
  | zero => intro v; exact Iff.rfl
  | succ k ih =>
    intro v
    simp only [bcUp, preExists, VAS.wsts, AffineNet.wsts]
    constructor
    . intro h
      cases h with
      | inl hk => exact Or.inl ((ih v).mp hk)
      | inr hex =>
        match hex with
        | Exists.intro y (And.intro hy hvy) =>
          exact Or.inr (Exists.intro y (And.intro ((ih y).mp hy) ((vas_toAffineNet_step_iff A v y).mp hvy)))
    . intro h
      cases h with
      | inl hk => exact Or.inl ((ih v).mpr hk)
      | inr hex =>
        match hex with
        | Exists.intro y (And.intro hy hvy) =>
          exact Or.inr (Exists.intro y (And.intro ((ih y).mpr hy) ((vas_toAffineNet_step_iff A v y).mpr hvy)))

/-- `bcDown` agrees identically between `VAS.wsts A` and `AffineNet.wsts (VAS.toAffineNet A)`. -/
theorem vas_bcDown_iff {d : Nat} (A : VAS d) (t : Vec d) (k : Nat) (v : Vec d) :
    bcDown (VAS.wsts A) t k v <-> bcDown (AffineNet.wsts (VAS.toAffineNet A)) t k v := by
  rw [bcDown_iff_not_bcUp, bcDown_iff_not_bcUp, vas_bcUp_iff]

/-- The affine-net norm of an embedded VAS is bounded by its VAS norm. -/
theorem vas_toAffineNet_norm_le {d : Nat} (A : VAS d) :
    AffineNet.norm (VAS.toAffineNet A) <= VAS.norm A := by
  unfold AffineNet.norm VAS.toAffineNet
  rw [listMax_le_iff]
  intro x hx
  match List.mem_map.mp hx with
  | Exists.intro r (And.intro hr hxEq) =>
    match List.mem_map.mp hr with
    | Exists.intro a (And.intro ha hrEq) =>
      rw [<- hxEq, <- hrEq]
      have haN : VAS.vecNorm a <= VAS.norm A := le_listMax (List.mem_map_of_mem ha)
      refine Nat.le_trans ?_ haN
      rw [Vec.norm_le_iff]
      intro i
      have hai : (a i).natAbs <= VAS.vecNorm a := le_listMax (List.mem_map_of_mem (mem_finRange i))
      simp only [VAS.ruleOfVec]
      by_cases hneg : a i < 0
      . simp only [hneg, ite_true]; exact hai
      . simp only [hneg, ite_false]; exact Nat.zero_le _

/-- Every embedded VAS is strictly increasing. -/
theorem vas_toAffineNet_strictlyIncreasing {d : Nat} (A : VAS d) :
    IsStrictlyIncreasing (VAS.toAffineNet A) := by
  intro r hr i
  match List.mem_map.mp hr with
  | Exists.intro a (And.intro _ hEq) =>
    rw [<- hEq]
    simp [VAS.ruleOfVec, Mat.id]

/-- Fact 4.1 (Lazic and Schmitz 2021, Claims 3.9 and 4.3): any canonical descending chain denoting
the dual backward coverability sequence of a VAS `A` and target `t` is
`(fun x => x + ||A||, ||t||)`-controlled and `omega`-monotone. -/
theorem fact4_1_vas_controlled_and_omega_monotone {d : Nat} (A : VAS d) (t : Vec d)
    (C : DescendingChain d)
    (hden : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (VAS.wsts A) t k v) :
    IsControlled (fun x => x + VAS.norm A) (Vec.norm t) C /\ IsOmegaMonotone C := by
  have hdenAN : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts (VAS.toAffineNet A)) t k v :=
    fun k hk v => Iff.trans (hden k hk v) (vas_bcDown_iff A t k v)
  have hctrlAN := (proposition4_7_affine_control (VAS.toAffineNet A) t C hdenAN).2.2
  have hctrl : IsControlled (fun x => x + VAS.norm A) (Vec.norm t) C :=
    isControlled_mono (isControl_add (VAS.norm A))
      (fun x => Nat.add_le_add_left (vas_toAffineNet_norm_le A) x) (Nat.le_refl _) hctrlAN
  have hom := claim4_16_sian_omega_monotone (VAS.toAffineNet A) t (vas_toAffineNet_strictlyIncreasing A) C hdenAN
  exact And.intro hctrl hom

/-! ## Section 4: Two Standalone Proofs of Proposition 4.10 -/

/-! ### Section 4A: Pure-`Int` Leibniz Determinant Pigeonhole -/

/-- Insert `x` at every position in `l`, flipping sign by `-1` per swap. -/
def insertWithSign {alpha : Type} (x : alpha) : List alpha -> List (Prod Int (List alpha))
  | [] => [(1, [x])]
  | y :: ys =>
    (1, x :: y :: ys) ::
      (insertWithSign x ys).map (fun p => (-p.1, y :: p.2))

/-- All signed permutations `(sign, perm)` of a list `l`. -/
def signedPermLists {alpha : Type} : List alpha -> List (Prod Int (List alpha))
  | [] => [(1, [])]
  | x :: xs =>
    (signedPermLists xs).flatMap (fun p =>
      (insertWithSign x p.2).map (fun q => (p.1 * q.1, q.2)))

private theorem insertWithSign_spec {alpha : Type} (x : alpha) :
    forall (l : List alpha) (p : Prod Int (List alpha)),
      Membership.mem (insertWithSign x l) p ->
      p.2.length = l.length + 1 /\
      (forall z, Membership.mem p.2 z <-> z = x \/ Membership.mem l z) /\
      (l.Nodup -> Not (Membership.mem l x) -> p.2.Nodup) := by
  intro l
  induction l with
  | nil =>
    intro p hp
    simp only [insertWithSign, List.mem_singleton] at hp
    subst hp
    refine And.intro rfl (And.intro (fun z => ?_) (fun _ _ => by simp))
    simp
  | cons y ys ih =>
    intro p hp
    simp only [insertWithSign] at hp
    cases List.mem_cons.mp hp with
    | inl hEq =>
      subst hEq
      refine And.intro rfl (And.intro (fun z => by simp only [List.mem_cons]) (fun hnd hnot => ?_))
      exact List.nodup_cons.mpr (And.intro hnot hnd)
    | inr hmap =>
      match List.mem_map.mp hmap with
      | Exists.intro q (And.intro hq hEq) =>
        subst hEq
        have hqs := ih q hq
        refine And.intro (by simp [hqs.1]) (And.intro (fun z => ?_) (fun hnd hnot => ?_))
        . simp only [List.mem_cons, hqs.2.1 z]
          constructor
          . intro h
            cases h with
            | inl hy => exact Or.inr (Or.inl hy)
            | inr hr =>
              cases hr with
              | inl hx => exact Or.inl hx
              | inr hys => exact Or.inr (Or.inr hys)
          . intro h
            cases h with
            | inl hx => exact Or.inr (Or.inl hx)
            | inr hr =>
              cases hr with
              | inl hy => exact Or.inl hy
              | inr hys => exact Or.inr (Or.inr hys)
        . have hcons := List.nodup_cons.mp hnd
          have hnotys : Not (Membership.mem ys x) := fun hm => hnot (List.mem_cons_of_mem y hm)
          have hneq : Not (y = x) := fun hEq => hnot (by rw [<- hEq]; exact List.mem_cons_self)
          have hnoty : Not (Membership.mem q.2 y) := by
            intro hmy
            cases (hqs.2.1 y).mp hmy with
            | inl hyx => exact hneq hyx
            | inr hys => exact hcons.1 hys
          exact List.nodup_cons.mpr (And.intro hnoty (hqs.2.2 hcons.2 hnotys))

/-- Every entry `(sgn, pi)` of `signedPermLists l` has the same length as `l`, the same elements,
and is duplicate-free whenever `l` is duplicate-free. -/
theorem signedPermLists_spec {alpha : Type} :
    forall (l : List alpha) (p : Prod Int (List alpha)),
      Membership.mem (signedPermLists l) p ->
      p.2.length = l.length /\
      (forall z, Membership.mem p.2 z <-> Membership.mem l z) /\
      (l.Nodup -> p.2.Nodup) := by
  intro l
  induction l with
  | nil =>
    intro p hp
    simp only [signedPermLists, List.mem_singleton] at hp
    subst hp
    exact And.intro rfl (And.intro (fun _ => Iff.rfl) (fun h => h))
  | cons x xs ih =>
    intro p hp
    simp only [signedPermLists] at hp
    match List.mem_flatMap.mp hp with
    | Exists.intro q (And.intro hq hmap) =>
      match List.mem_map.mp hmap with
      | Exists.intro r (And.intro hr hEq) =>
        subst hEq
        have hqs := ih q hq
        have hrs := insertWithSign_spec x q.2 r hr
        refine And.intro (by simp [hrs.1, hqs.1]) (And.intro (fun z => ?_) (fun hnd => ?_))
        . rw [hrs.2.1 z, hqs.2.1 z, List.mem_cons]
        . have hcons := List.nodup_cons.mp hnd
          have hnotq : Not (Membership.mem q.2 x) := fun hm => hcons.1 ((hqs.2.1 x).mp hm)
          exact hrs.2.2 (hqs.2.2 hcons.2) hnotq

/-- Product of a list of integers. -/
def intListProd : List Int -> Int
  | [] => 1
  | x :: xs => x * intListProd xs

/-- Sum of a list of integers. -/
def intListSum : List Int -> Int
  | [] => 0
  | x :: xs => x + intListSum xs

private theorem intListProd_eq_zero_of_mem {l : List Int} (h0 : Membership.mem l 0) :
    intListProd l = 0 := by
  induction l with
  | nil => cases h0
  | cons a as ih =>
    simp only [intListProd]
    cases List.mem_cons.mp h0 with
    | inl hEq => rw [<- hEq]; simp
    | inr hmem => rw [ih hmem]; simp

private theorem intListSum_eq_zero {l : List Int} (hz : forall x, Membership.mem l x -> x = 0) :
    intListSum l = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [intListSum]
    rw [hz a List.mem_cons_self, ih (fun x hx => hz x (List.mem_cons_of_mem a hx))]
    rfl

/-- Convert a `Nat` matrix to an `Int` matrix. -/
def matToInt {d : Nat} (A : Mat d) : Fin d -> Fin d -> Int :=
  fun i j => Int.ofNat (A i j)

/-- Product `prod_{i < d} A(i, pi[i])` for a permutation list `pi` of length `d`. -/
def leibnizTerm {d : Nat} (A : Fin d -> Fin d -> Int) (pi : List (Fin d)) : Int :=
  intListProd ((List.finRange d).zipWith (fun i j => A i j) pi)

/-- Exact pure-integer Leibniz determinant `det(A) = sum_{pi in S_d} sgn(pi) * prod_i A(i, pi(i))`. -/
def leibnizDet {d : Nat} (A : Fin d -> Fin d -> Int) : Int :=
  intListSum ((signedPermLists (List.finRange d)).map (fun p => p.1 * leibnizTerm A p.2))

/-- Invertibility of an affine net via nonzero integer Leibniz determinant on every rule matrix. -/
def IsInvertibleDet {d : Nat} (N : AffineNet d) : Prop :=
  forall r, Membership.mem N r -> Not (leibnizDet (matToInt r.mat) = 0)

private theorem nodup_getElem_inj {alpha : Type} {l : List alpha} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hEq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hcons.1 (by rw [hEq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hcons.1 (by rw [<- hEq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at hEq
        have hrec := ih hcons.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq
        omega

private theorem filter_length_add_not {alpha : Type} (l : List alpha) (p : alpha -> Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hpa : p a with
    | true => simp [hpa]; omega
    | false => simp [hpa]; omega

private theorem zipWith_finRange_eq_map {d : Nat} {alpha beta : Type} (f : Fin d -> alpha -> beta)
    (l : List alpha) (hlen : l.length = d) :
    (List.finRange d).zipWith f l =
    (List.finRange d).map (fun i => f i (l[i.val]'(by omega))) := by
  apply List.ext_getElem
  . simp [hlen]
  . intro k hk1 hk2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- Zero-block determinant vanishing (pigeonhole): if an integer `d x d` matrix `A` has an
`R x C` all-zero block with `|R| + |C| > d`, then `leibnizDet A = 0`. -/
theorem leibnizDet_eq_zero_of_zero_block {d : Nat} (A : Fin d -> Fin d -> Int)
    (R C : Fin d -> Bool)
    (hsize : d < ((List.finRange d).filter R).length + ((List.finRange d).filter C).length)
    (hzero : forall i j : Fin d, R i = true -> C j = true -> A i j = 0) :
    leibnizDet A = 0 := by
  unfold leibnizDet
  apply intListSum_eq_zero
  intro term hterm
  match List.mem_map.mp hterm with
  | Exists.intro p (And.intro hp hEq) =>
    rw [<- hEq]
    have hps := signedPermLists_spec (List.finRange d) p hp
    have hlen : p.2.length = d := by rw [hps.1, List.length_finRange]
    have hnd : p.2.Nodup := hps.2.2 (nodup_finRange d)
    let f : Fin d -> Fin d := fun i => p.2[i.val]'(by omega)
    have hfinj : forall i1 i2 : Fin d, f i1 = f i2 -> i1 = i2 := by
      intro i1 i2 hEqf
      exact Fin.ext (nodup_getElem_inj hnd (by omega) (by omega) hEqf)
    let LR : List (Fin d) := ((List.finRange d).filter R).map f
    let LnotC : List (Fin d) := (List.finRange d).filter (fun j => !(C j))
    have hLRnd : LR.Nodup :=
      nodup_map_inj ((nodup_finRange d).filter R) (fun _ _ _ _ hEqf => hfinj _ _ hEqf)
    have hCsum : ((List.finRange d).filter C).length + LnotC.length = d := by
      have h := filter_length_add_not (List.finRange d) C
      rwa [List.length_finRange] at h
    have hgt : LnotC.length < LR.length := by
      simp only [LR, List.length_map]
      omega
    have hexNot : exists j : Fin d, Membership.mem LR j /\ Not (Membership.mem LnotC j) :=
      Classical.byContradiction fun hno => by
        have hsub : forall j, Membership.mem LR j -> Membership.mem LnotC j :=
          fun j hj => Classical.byContradiction fun hnj => hno (Exists.intro j (And.intro hj hnj))
        have hle := nodup_subset_length_le hLRnd hsub
        omega
    match hexNot with
    | Exists.intro j (And.intro hjLR hjNot) =>
      match List.mem_map.mp hjLR with
      | Exists.intro i (And.intro hiR hfi) =>
        have hRi : R i = true := (List.mem_filter.mp hiR).2
        have hCj : C j = true := by
          cases hcj : C j with
          | true => rfl
          | false =>
            exact False.elim (hjNot (List.mem_filter.mpr (And.intro (mem_finRange j) (by simp [hcj]))))
        have hA0 : A i (f i) = 0 := by rw [hfi]; exact hzero i j hRi hCj
        have hterm0 : leibnizTerm A p.2 = 0 := by
          unfold leibnizTerm
          rw [zipWith_finRange_eq_map (fun r c => A r c) p.2 hlen]
          apply intListProd_eq_zero_of_mem
          rw [<- hA0]
          exact List.mem_map_of_mem (mem_finRange i)
        rw [hterm0]
        simp

/-- Dimension preservation for a single rule with nonzero Leibniz determinant:
`dim(I) <= dim(Ideal.applyRule r I)`. -/
theorem applyRule_dim_le_of_leibnizDet_ne_zero {d : Nat} (r : AffineRule d)
    (hdet : Not (leibnizDet (matToInt r.mat) = 0)) (I : Ideal d) :
    I.dim <= (Ideal.applyRule r I).dim := by
  let I' := Ideal.applyRule r I
  have hsum : I'.dim + I'.fdim = d := ideal_dim_add_fdim I'
  have hle : I'.fdim + I.dim <= d := by
    exact Classical.byContradiction fun hgt => by
      have hR : ((List.finRange d).filter I'.isFin).length = I'.fdim := by
        unfold Ideal.fdim
        rw [List.countP_eq_length_filter]
      have hC : ((List.finRange d).filter I.isOmega).length = I.dim := by
        unfold Ideal.dim
        rw [List.countP_eq_length_filter]
      apply hdet
      apply leibnizDet_eq_zero_of_zero_block (matToInt r.mat) I'.isFin I.isOmega
      . rw [hR, hC]; omega
      . intro i j hfin hom
        unfold matToInt
        rw [applyRule_fin_implies_row_zero r I i j hfin hom]
        rfl
  change I.dim <= I'.dim
  omega

/-- Proposition 4.10 (Proof A via pure-`Int` Leibniz determinant pigeonhole): every canonical
descending chain denoting the dual backward coverability sequence of an `IsInvertibleDet` affine
net is strongly monotone. -/
theorem proposition4_10_via_leibniz_det {d : Nat} (N : AffineNet d) (t : Vec d)
    (hinv : IsInvertibleDet N) (C : DescendingChain d)
    (hden : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) :
    IsStronglyMonotone C := by
  have hrec : forall (k : Nat) (hk : k < C.len) (v : Vec d),
      DCSet.denote (C.layer (k + 1) hk) v <->
      DCSet.denote (C.layer k (Nat.le_of_lt hk)) v /\
      preForall (AffineNet.Step N) (DCSet.denote (C.layer k (Nat.le_of_lt hk))) v := by
    intro k hk v
    rw [hden (k + 1) hk v]
    simp only [bcDown]
    constructor
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mpr hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mpr (hp.2 y hvy))
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mp hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mp (hp.2 y hvy))
  intro k hk I_next hprop
  match fact4_9_proper_ideal_post (AffineNet.Step N) C hrec hk hprop
      (downPost_ideal_eq_applyRules N I_next) with
  | Exists.intro I (And.intro hIP (Exists.intro I_k (And.intro hIk hle))) =>
    have hIraw := ((mem_canonicalize_iff _ I).mp hIP).1
    match List.mem_map.mp hIraw with
    | Exists.intro r (And.intro hrFilt hEq) =>
      have hr : Membership.mem N r := (List.mem_filter.mp hrFilt).1
      rw [<- hEq] at hle
      exact Exists.intro I_k
        (And.intro hIk
          (Nat.le_trans (applyRule_dim_le_of_leibnizDet_ne_zero r (hinv r hr) I_next) (ideal_le_dim_le hle)))

/-! ### Section 4B: Exact `Rat` Gaussian Elimination Left-Kernel (`GL_d(Q)`) -/

/-- Sum of a list of rational numbers. -/
def ratListSum : List Rat -> Rat
  | [] => 0
  | x :: xs => x + ratListSum xs

/-- Finite sum `sum_{i : Fin k} f i` over `Rat`. -/
def ratSumFin {k : Nat} (f : Fin k -> Rat) : Rat :=
  ratListSum ((List.finRange k).map f)

private theorem ratListSum_zero {alpha : Type} (l : List alpha) (f : alpha -> Rat)
    (h : forall x, Membership.mem l x -> f x = 0) : ratListSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, ratListSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Rat.zero_add]

private theorem ratListSum_congr {alpha : Type} (l : List alpha) (f g : alpha -> Rat)
    (h : forall x, Membership.mem l x -> f x = g x) :
    ratListSum (l.map f) = ratListSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, ratListSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem ratListSum_add {alpha : Type} (l : List alpha) (f g : alpha -> Rat) :
    ratListSum (l.map (fun x => f x + g x)) = ratListSum (l.map f) + ratListSum (l.map g) := by
  induction l with
  | nil => exact (Rat.add_zero 0).symm
  | cons a as ih =>
    simp only [List.map_cons, ratListSum, ih]
    rw [Rat.add_assoc (f a) (g a), <- Rat.add_assoc (g a), Rat.add_comm (g a) (ratListSum (as.map f)),
        Rat.add_assoc (ratListSum (as.map f)), <- Rat.add_assoc (f a)]

private theorem ratListSum_neg {alpha : Type} (l : List alpha) (f : alpha -> Rat) :
    ratListSum (l.map (fun x => -f x)) = -ratListSum (l.map f) := by
  induction l with
  | nil => simp [ratListSum]
  | cons a as ih =>
    simp only [List.map_cons, ratListSum, ih, Rat.neg_add]

private theorem ratListSum_mul_left {alpha : Type} (l : List alpha) (c : Rat) (f : alpha -> Rat) :
    ratListSum (l.map (fun x => c * f x)) = c * ratListSum (l.map f) := by
  induction l with
  | nil => simp [ratListSum, Rat.mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, ratListSum, ih, Rat.mul_add]

private theorem ratListSum_mul_right {alpha : Type} (l : List alpha) (f : alpha -> Rat) (c : Rat) :
    ratListSum (l.map (fun x => f x * c)) = ratListSum (l.map f) * c := by
  induction l with
  | nil => simp [ratListSum, Rat.zero_mul]
  | cons a as ih =>
    simp only [List.map_cons, ratListSum, ih, Rat.add_mul]

private theorem ratListSum_swap {alpha beta : Type} (la : List alpha) (lb : List beta)
    (F : alpha -> beta -> Rat) :
    ratListSum (la.map (fun a => ratListSum (lb.map (fun b => F a b)))) =
    ratListSum (lb.map (fun b => ratListSum (la.map (fun a => F a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, ratListSum]
    exact (ratListSum_zero lb _ (fun _ _ => rfl)).symm
  | cons a as ih =>
    simp only [List.map_cons, ratListSum, ih, <- ratListSum_add]

private theorem ratListSum_extract_nodup {alpha : Type} [DecidableEq alpha]
    (l : List alpha) (hnd : l.Nodup) (x : alpha) (hx : Membership.mem l x) (f : alpha -> Rat) :
    ratListSum (l.map f) = f x + ratListSum ((l.filter (fun y => decide (Not (y = x)))).map f) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hx with
    | inl hEq =>
      subst hEq
      have hfilt : as.filter (fun y => decide (Not (y = x))) = as := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact decide_eq_true (fun h => hcons.1 (by rw [<- h]; exact hy))
      have hdec : decide (Not (x = x)) = false :=
        decide_eq_false (fun h => h rfl)
      rw [List.filter_cons, hdec]
      simp only [hfilt, List.map_cons, ratListSum]
      rfl
    | inr hmem =>
      have hne : Not (a = x) := fun h => hcons.1 (by rw [h]; exact hmem)
      have hdec : decide (Not (a = x)) = true := decide_eq_true hne
      simp only [List.filter_cons, hdec, ite_true, List.map_cons, ratListSum]
      rw [ih hcons.2 hmem, <- Rat.add_assoc, Rat.add_comm (f a) (f x), Rat.add_assoc]

private theorem ratListSum_eq_of_nodup_same_mem {alpha : Type} [DecidableEq alpha]
    (l1 : List alpha) :
    forall (l2 : List alpha) (f : alpha -> Rat),
      l1.Nodup -> l2.Nodup ->
      (forall x, Membership.mem l1 x <-> Membership.mem l2 x) ->
      ratListSum (l1.map f) = ratListSum (l2.map f) := by
  induction l1 with
  | nil =>
    intro l2 f _ _ hmem
    cases l2 with
    | nil => rfl
    | cons b _ =>
      have h := (hmem b).mpr List.mem_cons_self
      cases h
  | cons a as ih =>
    intro l2 f hnd1 hnd2 hmem
    have hcons := List.nodup_cons.mp hnd1
    have ha2 : Membership.mem l2 a := (hmem a).mp List.mem_cons_self
    rw [ratListSum_extract_nodup l2 hnd2 a ha2 f]
    simp only [List.map_cons, ratListSum]
    congr 1
    apply ih (l2.filter (fun y => decide (Not (y = a)))) f hcons.2 (hnd2.filter _)
    intro x
    rw [List.mem_filter]
    constructor
    . intro hx
      have hne : Not (x = a) := fun h => hcons.1 (by rw [<- h]; exact hx)
      exact And.intro ((hmem x).mp (List.mem_cons_of_mem a hx)) (decide_eq_true hne)
    . intro hp
      have hne : Not (x = a) := of_decide_eq_true hp.2
      cases List.mem_cons.mp ((hmem x).mpr hp.1) with
      | inl hEq => exact False.elim (hne hEq)
      | inr hxs => exact hxs

private theorem ratSumFin_single {k : Nat} (j : Fin k) (c : Rat) :
    ratSumFin (fun i : Fin k => if i = j then c else 0) = c := by
  unfold ratSumFin
  rw [ratListSum_extract_nodup (List.finRange k) (nodup_finRange k) j (mem_finRange j)]
  simp only [ite_true]
  have hz : ratListSum
      (((List.finRange k).filter (fun y => decide (Not (y = j)))).map (fun i => if i = j then c else 0)) = 0 := by
    apply ratListSum_zero
    intro y hy
    have hne : Not (y = j) := of_decide_eq_true (List.mem_filter.mp hy).2
    simp only [hne, ite_false]
  rw [hz, Rat.add_zero]

/-- Rational `d x d` identity matrix. -/
def ratId (d : Nat) : Fin d -> Fin d -> Rat :=
  fun i j => if i = j then 1 else 0

/-- Embed a `Nat` matrix into `Rat`. -/
def matToRat {d : Nat} (A : Mat d) : Fin d -> Fin d -> Rat :=
  fun i j => Rat.ofInt (Int.ofNat (A i j))

/-- Matrix multiplication over `Rat`. -/
def matMulRat {d : Nat} (A B : Fin d -> Fin d -> Rat) : Fin d -> Fin d -> Rat :=
  fun i k => ratSumFin (fun j => A i j * B j k)

/-- Matrix invertibility over `Rat` (`A in GL_d(Q)`): two-sided rational inverse `B`. -/
def IsInvertibleMatRat {d : Nat} (A : Mat d) : Prop :=
  exists B : Fin d -> Fin d -> Rat,
    matMulRat (matToRat A) B = ratId d /\ matMulRat B (matToRat A) = ratId d

/-- Invertibility of an affine net over `Rat`: every rule matrix belongs to `GL_d(Q)`. -/
def IsInvertibleRat {d : Nat} (N : AffineNet d) : Prop :=
  forall r, Membership.mem N r -> IsInvertibleMatRat r.mat

/-- A right-invertible matrix `A * B = I_d` over `Rat` has linearly independent rows
(`v^T A = 0 -> v = 0`). -/
theorem matMulRat_right_inv_rows_indep {d : Nat} (A B : Fin d -> Fin d -> Rat)
    (hAB : matMulRat A B = ratId d) (v : Fin d -> Rat)
    (hzero : forall j : Fin d, ratSumFin (fun i => v i * A i j) = 0) :
    forall k : Fin d, v k = 0 := by
  intro k
  have h1 : ratSumFin (fun j => ratSumFin (fun i => v i * A i j) * B j k) = 0 := by
    change ratListSum ((List.finRange d).map (fun j => ratSumFin (fun i => v i * A i j) * B j k)) = 0
    apply ratListSum_zero
    intro j _
    rw [hzero j, Rat.zero_mul]
  have h2 : ratSumFin (fun j => ratSumFin (fun i => v i * A i j) * B j k) = v k := by
    calc
      ratSumFin (fun j => ratSumFin (fun i => v i * A i j) * B j k)
          = ratSumFin (fun j => ratSumFin (fun i => v i * (A i j * B j k))) := by
              unfold ratSumFin
              apply ratListSum_congr
              intro j _
              rw [<- ratListSum_mul_right]
              apply ratListSum_congr
              intro i _
              exact Rat.mul_assoc (v i) (A i j) (B j k)
      _ = ratSumFin (fun i => ratSumFin (fun j => v i * (A i j * B j k))) :=
            ratListSum_swap (List.finRange d) (List.finRange d) (fun j i => v i * (A i j * B j k))
      _ = ratSumFin (fun i => v i * matMulRat A B i k) := by
            unfold ratSumFin matMulRat
            apply ratListSum_congr
            intro i _
            exact ratListSum_mul_left (List.finRange d) (v i) (fun j => A i j * B j k)
      _ = ratSumFin (fun i => if i = k then v k else 0) := by
            rw [hAB]
            unfold ratSumFin ratId
            apply ratListSum_congr
            intro i _
            by_cases hik : i = k
            . subst hik; simp [Rat.mul_one]
            . simp [hik, Rat.mul_zero]
      _ = v k := ratSumFin_single k (v k)
  rw [<- h2]
  exact h1

/-- Order-preserving injection `Fin m -> Fin (m + 1)` skipping index `p`. -/
def skipFin {m : Nat} (p : Fin (m + 1)) (q : Fin m) : Fin (m + 1) :=
  if h : q.val < p.val then Fin.mk q.val (Nat.lt_trans h p.isLt)
  else Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)

private theorem skipFin_ne {m : Nat} (p : Fin (m + 1)) (q : Fin m) : Not (skipFin p q = p) := by
  intro hEq
  have hv := congrArg Fin.val hEq
  unfold skipFin at hv
  by_cases h : q.val < p.val
  . simp only [h, dite_true] at hv; omega
  . simp only [h, dite_false] at hv; omega

private theorem skipFin_inj {m : Nat} (p : Fin (m + 1)) {q1 q2 : Fin m}
    (h : skipFin p q1 = skipFin p q2) : q1 = q2 := by
  have hv := congrArg Fin.val h
  unfold skipFin at hv
  by_cases h1 : q1.val < p.val
  . by_cases h2 : q2.val < p.val
    . simp only [h1, h2, dite_true] at hv; exact Fin.ext hv
    . simp only [h1, h2, dite_true, dite_false] at hv; omega
  . by_cases h2 : q2.val < p.val
    . simp only [h1, h2, dite_true, dite_false] at hv; omega
    . simp only [h1, h2, dite_false] at hv; exact Fin.ext (by omega)

private theorem skipFin_surj {m : Nat} (p i : Fin (m + 1)) (hne : Not (i = p)) :
    exists q : Fin m, skipFin p q = i := by
  have hvne : Not (i.val = p.val) := fun h => hne (Fin.ext h)
  by_cases hlt : i.val < p.val
  . refine Exists.intro (Fin.mk i.val (by omega)) ?_
    apply Fin.ext
    simp only [skipFin, hlt, dite_true]
  . refine Exists.intro (Fin.mk (i.val - 1) (by omega)) ?_
    apply Fin.ext
    have hnot : Not (i.val - 1 < p.val) := by omega
    simp only [skipFin, hnot, dite_false]
    omega

private theorem ratSumFin_split_at {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) -> Rat) :
    ratSumFin f = f p + ratSumFin (fun q : Fin m => f (skipFin p q)) := by
  unfold ratSumFin
  rw [ratListSum_extract_nodup (List.finRange (m + 1)) (nodup_finRange (m + 1)) p (mem_finRange p)]
  congr 1
  have hcomp : (List.finRange m).map (fun q => f (skipFin p q)) =
      ((List.finRange m).map (skipFin p)).map f := by
    rw [List.map_map]; rfl
  rw [hcomp]
  apply ratListSum_eq_of_nodup_same_mem
  . exact (nodup_finRange (m + 1)).filter _
  . exact nodup_map_inj (nodup_finRange m) (fun _ _ _ _ h => skipFin_inj p h)
  . intro i
    rw [List.mem_filter, List.mem_map]
    constructor
    . intro hp
      have hne : Not (i = p) := of_decide_eq_true hp.2
      match skipFin_surj p i hne with
      | Exists.intro q hq => exact Exists.intro q (And.intro (mem_finRange q) hq)
    . intro hex
      match hex with
      | Exists.intro q (And.intro _ hq) =>
        rw [<- hq]
        exact And.intro (mem_finRange _) (decide_eq_true (skipFin_ne p q))

/-- Exact `Rat` Gaussian elimination left-kernel existence (division-free cross-multiplication):
every `r x c` matrix `M` over `Rat` with strictly more rows than columns (`c < r`) admits a
nonzero left kernel vector `v != 0` with `v^T M = 0`. -/
theorem rat_gaussian_left_kernel :
    forall (c r : Nat), c < r -> forall (M : Fin r -> Fin c -> Rat),
      exists v : Fin r -> Rat,
        (exists i : Fin r, Not (v i = 0)) /\
        (forall j : Fin c, ratSumFin (fun i => v i * M i j) = 0) := by
  intro c
  induction c with
  | zero =>
    intro r hr M
    refine Exists.intro (fun _ => 1)
      (And.intro (Exists.intro (Fin.mk 0 hr) (show Not ((1 : Rat) = 0) by decide)) (fun j => Fin.elim0 j))
  | succ c ih =>
    intro r hr M
    let j0 : Fin (c + 1) := Fin.mk 0 (Nat.zero_lt_succ c)
    by_cases hall0 : forall i : Fin r, M i j0 = 0
    . let M' : Fin r -> Fin c -> Rat := fun i j => M i j.succ
      match ih r (by omega) M' with
      | Exists.intro v (And.intro hnz hker) =>
        refine Exists.intro v (And.intro hnz (fun j => ?_))
        cases j using Fin.cases with
        | zero =>
          unfold ratSumFin
          apply ratListSum_zero
          intro i _
          have h0 : M i (0 : Fin (c + 1)) = 0 := hall0 i
          rw [h0, Rat.mul_zero]
        | succ j' => exact hker j'
    . have hexPiv : exists p : Fin r, Not (M p j0 = 0) :=
        Classical.byContradiction fun hno =>
          hall0 (fun i => Classical.byContradiction fun hne => hno (Exists.intro i hne))
      match hexPiv with
      | Exists.intro p hp =>
        cases r with
        | zero => omega
        | succ r' =>
          let a : Rat := M p j0
          let M' : Fin r' -> Fin c -> Rat :=
            fun q j => a * M (skipFin p q) j.succ - M (skipFin p q) j0 * M p j.succ
          match ih r' (by omega) M' with
          | Exists.intro w (And.intro (Exists.intro q0 hq0) hker) =>
            let vp : Rat := -ratSumFin (fun q : Fin r' => w q * M (skipFin p q) j0)
            let v : Fin (r' + 1) -> Rat := fun i =>
              if hlt : i.val < p.val then a * w (Fin.mk i.val (by omega))
              else if heq : i.val = p.val then vp
              else a * w (Fin.mk (i.val - 1) (by omega))
            have hv_p : v p = vp := by
              have h1 : Not (p.val < p.val) := by omega
              simp only [v, h1, dite_false, dite_true]
            have hv_skip : forall q : Fin r', v (skipFin p q) = a * w q := by
              intro q
              unfold skipFin
              by_cases hlt : q.val < p.val
              . simp only [hlt, dite_true, v]
              . have h1 : Not (q.val + 1 < p.val) := by omega
                have h2 : Not (q.val + 1 = p.val) := by omega
                simp only [hlt, dite_false, v, h1, h2]
                have hqEq : Fin.mk (q.val + 1 - 1) (by omega) = q := Fin.ext (by simp)
                rw [hqEq]
            refine Exists.intro v (And.intro ?_ ?_)
            . refine Exists.intro (skipFin p q0) ?_
              rw [hv_skip q0]
              intro hmul0
              cases Rat.mul_eq_zero.mp hmul0 with
              | inl ha0 => exact hp ha0
              | inr hw0 => exact hq0 hw0
            . intro j
              rw [ratSumFin_split_at p (fun i => v i * M i j)]
              rw [hv_p]
              have hskipSum : ratSumFin (fun q : Fin r' => v (skipFin p q) * M (skipFin p q) j) =
                  ratSumFin (fun q : Fin r' => (a * w q) * M (skipFin p q) j) := by
                unfold ratSumFin
                apply ratListSum_congr
                intro q _
                rw [hv_skip q]
              rw [hskipSum]
              cases j using Fin.cases with
              | zero =>
                have hEq0 : (0 : Fin (c + 1)) = j0 := rfl
                rw [hEq0]
                have hrhs : ratSumFin (fun q : Fin r' => (a * w q) * M (skipFin p q) j0) =
                    a * ratSumFin (fun q : Fin r' => w q * M (skipFin p q) j0) := by
                  unfold ratSumFin
                  rw [<- ratListSum_mul_left]
                  apply ratListSum_congr
                  intro q _
                  exact Rat.mul_assoc a (w q) (M (skipFin p q) j0)
                rw [hrhs]
                simp only [vp, a]
                rw [Rat.neg_mul, Rat.mul_comm (ratSumFin _) (M p j0), Rat.add_comm, Rat.add_neg_cancel]
              | succ j' =>
                have hterm1 : vp * M p j'.succ =
                    ratSumFin (fun q : Fin r' => -(w q * (M (skipFin p q) j0 * M p j'.succ))) := by
                  simp only [vp]
                  rw [Rat.neg_mul]
                  unfold ratSumFin
                  rw [<- ratListSum_mul_right, <- ratListSum_neg]
                  apply ratListSum_congr
                  intro q _
                  rw [Rat.mul_assoc]
                have hterm2 : ratSumFin (fun q : Fin r' => (a * w q) * M (skipFin p q) j'.succ) =
                    ratSumFin (fun q : Fin r' => w q * (a * M (skipFin p q) j'.succ)) := by
                  unfold ratSumFin
                  apply ratListSum_congr
                  intro q _
                  rw [Rat.mul_comm a (w q), Rat.mul_assoc]
                rw [hterm1, hterm2]
                unfold ratSumFin
                rw [<- ratListSum_add]
                have hcomb : ratListSum ((List.finRange r').map (fun q =>
                    -(w q * (M (skipFin p q) j0 * M p j'.succ)) +
                    w q * (a * M (skipFin p q) j'.succ))) =
                    ratSumFin (fun q : Fin r' => w q * M' q j') := by
                  unfold ratSumFin
                  apply ratListSum_congr
                  intro q _
                  simp only [M']
                  rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
                rw [hcomb]
                exact hker j'

private theorem ratSumFin_filter_support {d : Nat} (p : Fin d -> Bool)
    (w : Fin ((List.finRange d).filter p).length -> Rat) (g : Fin d -> Rat) :
    let rows := (List.finRange d).filter p
    let v : Fin d -> Rat := fun i =>
      match (List.finRange rows.length).find? (fun k => decide (rows[k.val] = i)) with
      | some k => w k
      | none => 0
    (forall k : Fin rows.length, v (rows[k.val]) = w k) /\
    ratSumFin (fun i : Fin d => v i * g i) =
      ratSumFin (fun k : Fin rows.length => w k * g (rows[k.val])) := by
  intro rows v
  have hrowsNd : rows.Nodup := (nodup_finRange d).filter p
  have hvAt : forall k : Fin rows.length, v (rows[k.val]) = w k := by
    intro k
    have hmem : Membership.mem (List.finRange rows.length) k := mem_finRange k
    have hsat : decide (rows[k.val] = rows[k.val]) = true := decide_eq_true rfl
    cases hfind : (List.finRange rows.length).find? (fun k' => decide (rows[k'.val] = rows[k.val])) with
    | none =>
      have hbad := List.find?_eq_none.mp hfind k hmem
      rw [hsat] at hbad
      exact False.elim (hbad rfl)
    | some k' =>
      have hEq := of_decide_eq_true
        (List.find?_some (p := fun k' : Fin rows.length => decide (rows[k'.val] = rows[k.val])) hfind)
      have hkEq : k' = k := Fin.ext (nodup_getElem_inj hrowsNd k'.isLt k.isLt hEq)
      simp only [v, hfind, hkEq]
  have hvZero : forall i : Fin d, Not (Membership.mem rows i) -> v i = 0 := by
    intro i hnot
    cases hfind : (List.finRange rows.length).find? (fun k' => decide (rows[k'.val] = i)) with
    | none => simp only [v, hfind]
    | some k' =>
      have hEq := of_decide_eq_true
        (List.find?_some (p := fun k' : Fin rows.length => decide (rows[k'.val] = i)) hfind)
      exact False.elim (hnot (by rw [<- hEq]; exact List.getElem_mem k'.isLt))
  refine And.intro hvAt ?_
  unfold ratSumFin
  let L1 := (List.finRange d).filter p
  let L2 := (List.finRange d).filter (fun i => !(p i))
  have hsplit : ratListSum ((List.finRange d).map (fun i => v i * g i)) =
      ratListSum ((L1 ++ L2).map (fun i => v i * g i)) := by
    apply ratListSum_eq_of_nodup_same_mem
    . exact nodup_finRange d
    . apply List.nodup_append.mpr
      refine And.intro ((nodup_finRange d).filter _)
        (And.intro ((nodup_finRange d).filter _) (fun a ha b hb hEq => ?_))
      subst hEq
      have h1 := (List.mem_filter.mp ha).2
      have h2 := (List.mem_filter.mp hb).2
      rw [h1] at h2; simp at h2
    . intro i
      rw [List.mem_append, List.mem_filter, List.mem_filter]
      constructor
      . intro hi
        cases hpi : p i with
        | true => exact Or.inl (And.intro hi rfl)
        | false => exact Or.inr (And.intro hi rfl)
      . intro _; exact mem_finRange i
  have happ : forall (a b : List (Fin d)) (h : Fin d -> Rat),
      ratListSum ((a ++ b).map h) = ratListSum (a.map h) + ratListSum (b.map h) := by
    intro a b h
    induction a with
    | nil => simp [ratListSum, Rat.zero_add]
    | cons x xs ih =>
      simp only [List.cons_append, List.map_cons, ratListSum, ih, Rat.add_assoc]
  rw [hsplit, happ]
  have hL2zero : ratListSum (L2.map (fun i => v i * g i)) = 0 := by
    apply ratListSum_zero
    intro i hi
    have hnot : Not (Membership.mem rows i) := by
      intro hm
      have h1 := (List.mem_filter.mp hm).2
      have h2 := (List.mem_filter.mp hi).2
      rw [h1] at h2; simp at h2
    rw [hvZero i hnot, Rat.zero_mul]
  rw [hL2zero, Rat.add_zero]
  have hL1Eq : L1 = (List.finRange rows.length).map (fun k => rows[k.val]) := by
    apply List.ext_getElem
    . simp [L1, rows]
    . intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  rw [hL1Eq, List.map_map]
  apply ratListSum_congr
  intro k _
  simp only [Function.comp, hvAt k]

/-- Dimension preservation for a single rule whose matrix is invertible over `Rat`:
`dim(I) <= dim(Ideal.applyRule r I)`. -/
theorem applyRule_dim_le_of_invertibleRat {d : Nat} (r : AffineRule d)
    (hinv : IsInvertibleMatRat r.mat) (I : Ideal d) :
    I.dim <= (Ideal.applyRule r I).dim := by
  let I' := Ideal.applyRule r I
  have h1 : I.dim + I.fdim = d := ideal_dim_add_fdim I
  have h2 : I'.dim + I'.fdim = d := ideal_dim_add_fdim I'
  suffices hle : I'.fdim <= I.fdim by
    change I.dim <= I'.dim
    omega
  exact Classical.byContradiction fun hgt => by
    let rows := (List.finRange d).filter I'.isFin
    let cols := (List.finRange d).filter I.isFin
    have hrLen : rows.length = I'.fdim := by
      unfold rows Ideal.fdim; rw [List.countP_eq_length_filter]
    have hcLen : cols.length = I.fdim := by
      unfold cols Ideal.fdim; rw [List.countP_eq_length_filter]
    have hcr : cols.length < rows.length := by omega
    let M : Fin rows.length -> Fin cols.length -> Rat :=
      fun p q => matToRat r.mat (rows[p.val]) (cols[q.val])
    match rat_gaussian_left_kernel cols.length rows.length hcr M with
    | Exists.intro w (And.intro (Exists.intro p0 hp0) hker) =>
      let v : Fin d -> Rat := fun i =>
        match (List.finRange rows.length).find? (fun k => decide (rows[k.val] = i)) with
        | some k => w k
        | none => 0
      have hv0 : forall j : Fin d, ratSumFin (fun i => v i * matToRat r.mat i j) = 0 := by
        intro j
        have hsup := (ratSumFin_filter_support I'.isFin w (fun i => matToRat r.mat i j)).2
        rw [hsup]
        by_cases hjOm : I.isOmega j = true
        . unfold ratSumFin
          apply ratListSum_zero
          intro p _
          have hfinP : I'.isFin (rows[p.val]) = true :=
            (List.mem_filter.mp (List.getElem_mem p.isLt)).2
          have hz : r.mat ((List.finRange d).filter I'.isFin)[p.val] j = 0 :=
            applyRule_fin_implies_row_zero r I (rows[p.val]) j hfinP hjOm
          simp only [matToRat]
          rw [hz, show Rat.ofInt (Int.ofNat 0) = 0 from rfl, Rat.mul_zero]
        . have hjFin : I.isFin j = true := by
            have hrel := Ideal.isFin_eq_not_isOmega I j
            cases ho : I.isOmega j with
            | true => exact False.elim (hjOm ho)
            | false => rw [ho] at hrel; exact hrel
          have hjMem : Membership.mem cols j :=
            List.mem_filter.mpr (And.intro (mem_finRange j) hjFin)
          match List.mem_iff_getElem.mp hjMem with
          | Exists.intro idx (Exists.intro hidx hEq) =>
            have hkerq := hker (Fin.mk idx hidx)
            simp only [M] at hkerq
            rwa [hEq] at hkerq
      match hinv with
      | Exists.intro B (And.intro hAB _) =>
        have hvAll0 := matMulRat_right_inv_rows_indep (matToRat r.mat) B hAB v hv0
        have hvAt := (ratSumFin_filter_support I'.isFin w (fun _ => 0)).1 p0
        have hbad : v (rows[p0.val]) = 0 := hvAll0 (rows[p0.val])
        change _ = 0 at hbad
        have hEq0 : w p0 = 0 := by
          rw [<- hvAt]
          exact hbad
        exact hp0 hEq0

/-- Proposition 4.10 (Proof B via exact `Rat` Gaussian elimination left-kernel): every canonical
descending chain denoting the dual backward coverability sequence of an `IsInvertibleRat` affine
net is strongly monotone. -/
theorem proposition4_10_via_gl_rat {d : Nat} (N : AffineNet d) (t : Vec d)
    (hinv : IsInvertibleRat N) (C : DescendingChain d)
    (hden : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) :
    IsStronglyMonotone C := by
  have hrec : forall (k : Nat) (hk : k < C.len) (v : Vec d),
      DCSet.denote (C.layer (k + 1) hk) v <->
      DCSet.denote (C.layer k (Nat.le_of_lt hk)) v /\
      preForall (AffineNet.Step N) (DCSet.denote (C.layer k (Nat.le_of_lt hk))) v := by
    intro k hk v
    rw [hden (k + 1) hk v]
    simp only [bcDown]
    constructor
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mpr hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mpr (hp.2 y hvy))
    . intro hp
      exact And.intro ((hden k (Nat.le_of_lt hk) v).mp hp.1)
        (fun y hvy => (hden k (Nat.le_of_lt hk) y).mp (hp.2 y hvy))
  intro k hk I_next hprop
  match fact4_9_proper_ideal_post (AffineNet.Step N) C hrec hk hprop
      (downPost_ideal_eq_applyRules N I_next) with
  | Exists.intro I (And.intro hIP (Exists.intro I_k (And.intro hIk hle))) =>
    have hIraw := ((mem_canonicalize_iff _ I).mp hIP).1
    match List.mem_map.mp hIraw with
    | Exists.intro r (And.intro hrFilt hEq) =>
      have hr : Membership.mem N r := (List.mem_filter.mp hrFilt).1
      rw [<- hEq] at hle
      exact Exists.intro I_k
        (And.intro hIk
          (Nat.le_trans (applyRule_dim_le_of_invertibleRat r (hinv r hr) I_next) (ideal_le_dim_le hle)))

/-! ## Section 5: Theorems 4.2 & 4.11 and Corollaries 4.5 & 4.12 -/

private theorem exists_least_nat_clean (P : Nat -> Prop) (b : Nat) (hb : P b) :
    exists m : Nat, m <= b /\ P m /\ (forall j, j < m -> Not (P j)) := by
  suffices h : forall k : Nat, (exists n, n <= k /\ P n) ->
      exists m : Nat, m <= k /\ P m /\ (forall j, j < m -> Not (P j)) by
    exact h b (Exists.intro b (And.intro (Nat.le_refl b) hb))
  intro k
  induction k with
  | zero =>
    intro hex
    match hex with
    | Exists.intro n (And.intro hn hpn) =>
      have hn0 : n = 0 := by omega
      subst hn0
      exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hpn (fun _ hj => by omega)))
  | succ k ih =>
    intro hex
    by_cases hle : exists n, n <= k /\ P n
    . match ih hle with
      | Exists.intro m (And.intro hmk (And.intro hpm hleast)) =>
        exact Exists.intro m (And.intro (Nat.le_succ_of_le hmk) (And.intro hpm hleast))
    . match hex with
      | Exists.intro n (And.intro hn hpn) =>
        have hneq : n = k + 1 := Classical.byContradiction fun hne =>
          hle (Exists.intro n (And.intro (by omega) hpn))
        subst hneq
        exact Exists.intro (k + 1)
          (And.intro (Nat.le_refl _)
            (And.intro hpn (fun j hj hpj => hle (Exists.intro j (And.intro (Nat.le_of_lt_succ hj) hpj)))))

/-- Unified stabilization theorem for any affine net whose backward coverability chains are
strongly monotone: the backward coverability algorithm stabilizes at a least step
`ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem theorem4_11_from_strong_mono {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hmono : forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsStronglyMonotone C) :
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall k, k < ell ->
        exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v)) /\
      (forall v : Vec d, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v) /\
      (forall s : Vec d, Covers (AffineNet.wsts N) s t <-> bcUp (AffineNet.wsts N) t ell s) := by
  let B := thinL (fun x => x + n) n d d + 1
  have hBpow : B <= n ^ (3 ^ d * (clog2 d + 1)) := by
    have h := (claim4_3_linear_bounds hd hn d).2
    omega
  have hexStab : exists ell : Nat, ell <= B /\
      (forall v : Vec d, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v) := by
    exact Classical.byContradiction fun hno => by
      have hstrict : forall k, k < B + 1 ->
          exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v) := by
        intro k hk
        have hnotStab : Not (forall v, bcUp (AffineNet.wsts N) t (k + 1) v -> bcUp (AffineNet.wsts N) t k v) :=
          fun hs => hno (Exists.intro k (And.intro (Nat.le_of_lt_succ hk) hs))
        exact Classical.byContradiction fun hnov => by
          apply hnotStab
          intro v hv1
          exact Classical.byContradiction fun hnotv =>
            hnov (Exists.intro v
              (And.intro ((bcDown_iff_not_bcUp (AffineNet.wsts N) t k v).mpr hnotv)
                (fun hd1 => (bcDown_iff_not_bcUp (AffineNet.wsts N) t (k + 1) v).mp hd1 hv1)))
      let C := anBackChain N t (B + 1) hstrict
      have hdenC : forall (k : Nat) (hk : k <= C.len) (v : Vec d),
          DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v :=
        fun k _ v => (anBackDown_spec N t k).2 v
      have hctrl0 := (proposition4_7_affine_control N t C hdenC).2.2
      have hctrl := isControlled_mono (isControl_add n)
        (fun x => Nat.add_le_add_left hN x) ht hctrl0
      have hbound := (theorem4_2_linear_chain_bound hd hn hctrl (hmono C hdenC)).1
      change B + 1 <= B at hbound
      omega
  match hexStab with
  | Exists.intro b (And.intro hbB hbstab) =>
    match exists_least_nat_clean
        (fun ell => forall v, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v)
        b hbstab with
    | Exists.intro ell (And.intro hellb (And.intro hstab hleast)) =>
      have hstrict : forall k, k < ell ->
          exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v) := by
        intro k hk
        have hnot := hleast k hk
        exact Classical.byContradiction fun hnov => by
          apply hnot
          intro v hv1
          exact Classical.byContradiction fun hnotv =>
            hnov (Exists.intro v
              (And.intro ((bcDown_iff_not_bcUp (AffineNet.wsts N) t k v).mpr hnotv)
                (fun hd1 => (bcDown_iff_not_bcUp (AffineNet.wsts N) t (k + 1) v).mp hd1 hv1)))
      exact Exists.intro ell
        (And.intro (Nat.le_trans hellb hbB)
          (And.intro hBpow
            (And.intro hstrict
              (And.intro hstab (bcUp_stabilize_iff (AffineNet.wsts N) t hstab).2.2))))

/-- Theorem 4.11 (via `GL_d(Q)` invertibility): backward coverability on a `d`-dimensional
invertible affine net (`2 <= d`, `2 <= n`, `||N|| <= n`, `||t|| <= n`) stabilizes at step
`ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem theorem4_11_invertible_rat {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleRat N) :
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall k, k < ell ->
        exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v)) /\
      (forall v : Vec d, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v) /\
      (forall s : Vec d, Covers (AffineNet.wsts N) s t <-> bcUp (AffineNet.wsts N) t ell s) :=
  theorem4_11_from_strong_mono hd hn N t hN ht (fun C hden => proposition4_10_via_gl_rat N t hinv C hden)

/-- Theorem 4.11 (via nonzero Leibniz determinant): backward coverability on a `d`-dimensional
`IsInvertibleDet` affine net stabilizes at step `ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem theorem4_11_invertible_det {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleDet N) :
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall k, k < ell ->
        exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v)) /\
      (forall v : Vec d, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v) /\
      (forall s : Vec d, Covers (AffineNet.wsts N) s t <-> bcUp (AffineNet.wsts N) t ell s) :=
  theorem4_11_from_strong_mono hd hn N t hN ht (fun C hden => proposition4_10_via_leibniz_det N t hinv C hden)

/-- Theorem 4.11 specialized to strictly increasing affine nets (Remark 4.15 / Claim 4.16). -/
theorem theorem4_11_strictly_increasing {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinc : IsStrictlyIncreasing N) :
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall k, k < ell ->
        exists v : Vec d, bcDown (AffineNet.wsts N) t k v /\ Not (bcDown (AffineNet.wsts N) t (k + 1) v)) /\
      (forall v : Vec d, bcUp (AffineNet.wsts N) t (ell + 1) v -> bcUp (AffineNet.wsts N) t ell v) /\
      (forall s : Vec d, Covers (AffineNet.wsts N) s t <-> bcUp (AffineNet.wsts N) t ell s) :=
  theorem4_11_from_strong_mono hd hn N t hN ht
    (fun C hden => omegaMonotone_implies_stronglyMonotone (claim4_16_sian_omega_monotone N t hinc C hden))

/-- Theorem 4.2 (VAS specialization): backward coverability on a `d`-dimensional VAS (`2 <= d`,
`2 <= n`, `||A|| <= n`, `||t|| <= n`) stabilizes at step
`ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem theorem4_2_vas_termination {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (A : VAS d) (t : Vec d) (hA : VAS.norm A <= n) (ht : Vec.norm t <= n) :
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall v : Vec d, bcUp (VAS.wsts A) t (ell + 1) v -> bcUp (VAS.wsts A) t ell v) /\
      (forall s : Vec d, Covers (VAS.wsts A) s t <-> bcUp (VAS.wsts A) t ell s) := by
  have hN : AffineNet.norm (VAS.toAffineNet A) <= n := Nat.le_trans (vas_toAffineNet_norm_le A) hA
  match theorem4_11_strictly_increasing hd hn (VAS.toAffineNet A) t hN ht (vas_toAffineNet_strictlyIncreasing A) with
  | Exists.intro ell (And.intro h1 (And.intro h2 (And.intro _ (And.intro hstab _)))) =>
    have hstabV : forall v : Vec d, bcUp (VAS.wsts A) t (ell + 1) v -> bcUp (VAS.wsts A) t ell v :=
      fun v hv => (vas_bcUp_iff A t ell v).mpr (hstab v ((vas_bcUp_iff A t (ell + 1) v).mp hv))
    exact Exists.intro ell
      (And.intro h1 (And.intro h2 (And.intro hstabV (bcUp_stabilize_iff (VAS.wsts A) t hstabV).2.2)))

/-- Primal enumeration step of Corollary 4.12: enumerate `allNearlyThin (fun x => x + n) n d`,
keep candidates in `up(B_k) union Pre_exists(up(B_k))`, and retain minimal elements. -/
def anPrimalEnumStep {d : Nat} (N : AffineNet d) (n : Nat) (Bk : List (Vec d)) : List (Vec d) :=
  let cands := (allNearlyThin (fun x => x + n) n d).filter fun v' =>
    Bk.any (fun v => decide (Vec.le v v')) ||
    N.any (fun r => decide (Vec.le r.a v') && Bk.any (fun v => decide (Vec.le v (r.apply v'))))
  dedupList (cands.filter fun v' => cands.all fun w => decide (Not (Vec.lt w v')))

/-- Dual enumeration step of Corollary 4.12: enumerate `allThinIdeals (fun x => x + n) n d`,
keep thin ideals `I` satisfying `I subseteq D_k` and `Post_exists(I) subseteq D_k`, and
canonicalize (remove non-maximal ideals). -/
def anDualEnumStep {d : Nat} (N : AffineNet d) (n : Nat) (Dk : List (Ideal d)) : List (Ideal d) :=
  let subDk : Ideal d -> Bool := fun I => Dk.any (fun J => decide (Ideal.le I J))
  let cands := (allThinIdeals (fun x => x + n) n d).filter fun I =>
    subDk I && (Ideal.postIdeals N I).all subDk
  canonicalize cands

/-- Unified Corollary 4.12 (basis/ideal cardinality, coordinate norms, and exact primal/dual
enumeration-step correctness) for any affine net with strongly monotone backward chains. -/
theorem corollary4_12_from_strong_mono {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hmono : forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsStronglyMonotone C) :
    forall k : Nat,
      (forall I, Membership.mem (anBackDown N t k) I -> IsThin (fun x => x + n) n I) /\
      (anBackDown N t k).length <= 1 + thinL (fun x => x + n) n d d /\
      (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall v, Membership.mem (anBackMinBasis N t k) v ->
        IsNearlyThin (fun x => x + n) n v /\
        Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
        Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1))) /\
      (anBackMinBasis N t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d /\
      (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
        IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v) /\
      (forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
        Membership.mem (anBackDown N t (k + 1)) I) := by
  have hcor45 := corollary4_5_filter_and_ideal_bounds hd hn hdn
  match theorem4_11_from_strong_mono hd hn N t hN ht hmono with
  | Exists.intro ell (And.intro _ (And.intro _ (And.intro hstrict (And.intro hstab _)))) =>
    let C := anBackChain N t ell hstrict
    have hdenC : forall (j : Nat) (hj : j <= C.len) (v : Vec d),
        DCSet.denote (C.layer j hj) v <-> bcDown (AffineNet.wsts N) t j v :=
      fun j _ v => (anBackDown_spec N t j).2 v
    have hctrlC := isControlled_mono (isControl_add n)
      (fun x => Nat.add_le_add_left hN x) ht (proposition4_7_affine_control N t C hdenC).2.2
    have hmonoC := hmono C hdenC
    have hallThin : forall k : Nat, forall I, Membership.mem (anBackDown N t k) I ->
        IsThin (fun x => x + n) n I := by
      intro k I hI
      let m := Nat.min k ell
      have hm : m <= C.len := Nat.min_le_right k ell
      have heqDen : forall v : Vec d, DCSet.denote (anBackDown N t k) v <-> DCSet.denote (C.layer m hm) v := by
        intro v
        rw [(anBackDown_spec N t k).2 v, hdenC m hm v, bcDown_iff_not_bcUp, bcDown_iff_not_bcUp,
            (bcUp_stabilize_iff (AffineNet.wsts N) t hstab).2.1 k v]
      have hIm : Membership.mem (C.layer m hm) I :=
        (canonical_ext (anBackDown_spec N t k).1 (C.layer_canonical m hm) heqDen I).mp hI
      exact corollary3_7_all_ideals_thin (isControl_add n) n hctrlC hmonoC hm hIm
    have hallNT : forall k : Nat, forall v, IsMinimal (bcUp (AffineNet.wsts N) t k) v ->
        IsNearlyThin (fun x => x + n) n v := by
      intro k v hv
      have hminCompl : IsMinimal (fun u => Not (DCSet.denote (anBackDown N t k) u)) v := by
        have heq : forall u, Not (DCSet.denote (anBackDown N t k) u) <-> bcUp (AffineNet.wsts N) t k u := by
          intro u
          rw [(anBackDown_spec N t k).2 u, bcDown_iff_not_bcUp]
          exact Iff.intro (fun h => Classical.byContradiction h) (fun h hn => hn h)
        exact And.intro ((heq v).mpr hv.1) (fun u hu hlt => hv.2 u ((heq u).mp hu) hlt)
      exact proposition3_8_nearly_thin_filter (isControl_add n) n (hallThin k) hminCompl
    intro k
    have hThinK := hallThin k
    have hDkLen1 : (anBackDown N t k).length <= 1 + thinL (fun x => x + n) n d d :=
      nodup_thin_ideals_length_le (fun x => x + n) n (anBackDown N t k) (anBackDown_spec N t k).1.1 hThinK
    have hDkLen2 : (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) :=
      Nat.le_trans hDkLen1 hcor45.2.2.1
    have hMinSpec := anBackMinBasis_spec N t k
    have hMinProps : forall v, Membership.mem (anBackMinBasis N t k) v ->
        IsNearlyThin (fun x => x + n) n v /\
        Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
        Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1)) := by
      intro v hv
      have hnt := hallNT k v ((hMinSpec.2 v).mp hv)
      have hnorm1 := isNearlyThin_norm_le (isControl_add n) n hnt
      exact And.intro hnt (And.intro hnorm1 (Nat.le_trans hnorm1 hcor45.2.2.2.2))
    have hBkLen1 : (anBackMinBasis N t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d :=
      nodup_nearlyThin_length_le (fun x => x + n) n (anBackMinBasis N t k) hMinSpec.1 (fun v hv => (hMinProps v hv).1)
    have hBkLen2 : (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) :=
      Nat.le_trans hBkLen1 hcor45.1
    have hBkUp : forall u : Vec d,
        (anBackMinBasis N t k).any (fun w => decide (Vec.le w u)) = true <-> bcUp (AffineNet.wsts N) t k u := by
      intro u
      rw [List.any_eq_true]
      constructor
      . intro hex
        match hex with
        | Exists.intro w (And.intro hw hle) =>
          exact bcUp_upward (AffineNet.wsts N) t k (of_decide_eq_true hle : Vec.le w u) ((hMinSpec.2 w).mp hw).1
      . intro hu
        match exists_minimal_le (bcUp (AffineNet.wsts N) t k) u hu with
        | Exists.intro w (And.intro hw hle) =>
          exact Exists.intro w (And.intro ((hMinSpec.2 w).mpr hw) (decide_eq_true hle))
    have hPrimalCand : forall v' : Vec d,
        ((anBackMinBasis N t k).any (fun v => decide (Vec.le v v')) ||
          N.any (fun r => decide (Vec.le r.a v') &&
            (anBackMinBasis N t k).any (fun v => decide (Vec.le v (r.apply v'))))) = true <->
        bcUp (AffineNet.wsts N) t (k + 1) v' := by
      intro v'
      rw [Bool.or_eq_true, hBkUp v', List.any_eq_true]
      constructor
      . intro h
        cases h with
        | inl hk => exact Or.inl hk
        | inr hex =>
          match hex with
          | Exists.intro r (And.intro hr hc) =>
            have hp := Bool.and_eq_true _ _ |>.mp hc
            exact Or.inr (Exists.intro (r.apply v')
              (And.intro ((hBkUp (r.apply v')).mp hp.2)
                (Exists.intro r (And.intro hr (And.intro (of_decide_eq_true hp.1) rfl)))))
      . intro h
        cases h with
        | inl hk => exact Or.inl hk
        | inr hpre =>
          match hpre with
          | Exists.intro y (And.intro hy (Exists.intro r (And.intro hr (And.intro hav hyEq)))) =>
            subst hyEq
            exact Or.inr (Exists.intro r
              (And.intro hr (Bool.and_eq_true _ _ |>.mpr (And.intro (decide_eq_true hav) ((hBkUp _).mpr hy)))))
    have hPrimalCorrect : forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
        IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v := by
      intro v
      unfold anPrimalEnumStep
      rw [mem_dedupList, List.mem_filter, List.mem_filter, List.all_eq_true]
      constructor
      . intro h
        have hvUp : bcUp (AffineNet.wsts N) t (k + 1) v := (hPrimalCand v).mp h.1.2
        refine And.intro hvUp (fun w hw hle => Classical.byContradiction fun hne => ?_)
        match exists_minimal_le (bcUp (AffineNet.wsts N) t (k + 1)) w hw with
        | Exists.intro w0 (And.intro hw0Min hw0w) =>
          have hw0NT : IsNearlyThin (fun x => x + n) n w0 := hallNT (k + 1) w0 hw0Min
          have hw0Cand : Membership.mem
              ((allNearlyThin (fun x => x + n) n d).filter fun v' =>
                (anBackMinBasis N t k).any (fun x => decide (Vec.le x v')) ||
                N.any (fun r => decide (Vec.le r.a v') &&
                  (anBackMinBasis N t k).any (fun x => decide (Vec.le x (r.apply v'))))) w0 :=
            List.mem_filter.mpr
              (And.intro (mem_allNearlyThin_of_isNearlyThin _ _ hw0NT) ((hPrimalCand w0).mpr hw0Min.1))
          have hlt0 : Vec.lt w0 v := by
            refine And.intro (Vec.le_trans hw0w hle) (fun hEq => ?_)
            rw [hEq] at hw0w
            exact hne (Vec.le_antisymm hle hw0w)
          exact (of_decide_eq_true (h.2 w0 hw0Cand)) hlt0
      . intro hmin
        have hvNT : IsNearlyThin (fun x => x + n) n v := hallNT (k + 1) v hmin
        refine And.intro
          (And.intro (mem_allNearlyThin_of_isNearlyThin _ _ hvNT) ((hPrimalCand v).mpr hmin.1))
          (fun w hw => decide_eq_true (fun hlt => ?_))
        have hwUp : bcUp (AffineNet.wsts N) t (k + 1) w := (hPrimalCand w).mp (List.mem_filter.mp hw).2
        exact hlt.2 (hmin.2 w hwUp hlt.1)
    have hDualCorrect : forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
        Membership.mem (anBackDown N t (k + 1)) I := by
      apply canonical_ext (canonicalize_isCanonical _) (anBackDown_spec N t (k + 1)).1
      intro v
      rw [canonicalize_denote_iff, (anBackDown_spec N t (k + 1)).2 v]
      let subDk : Ideal d -> Bool := fun I => (anBackDown N t k).any (fun J => decide (Ideal.le I J))
      have hsubDk_iff : forall I : Ideal d, subDk I = true <->
          (forall u : Vec d, Ideal.mem u I -> bcDown (AffineNet.wsts N) t k u) := by
        intro I
        simp only [subDk, List.any_eq_true]
        constructor
        . intro hex u hu
          match hex with
          | Exists.intro J (And.intro hJ hle) =>
            exact ((anBackDown_spec N t k).2 u).mp
              (Exists.intro J (And.intro hJ ((ideal_subset_iff_le I J).mpr (of_decide_eq_true hle) u hu)))
        . intro hsub
          have hsubD : forall u, DCSet.denote [I] u -> DCSet.denote (anBackDown N t k) u := by
            intro u hu
            match hu with
            | Exists.intro K (And.intro hK huK) =>
              simp only [List.mem_singleton] at hK
              rw [hK] at huK
              exact ((anBackDown_spec N t k).2 u).mpr (hsub u huK)
          match (dcset_denote_subset_iff [I] (anBackDown N t k)).mp hsubD I List.mem_cons_self with
          | Exists.intro J (And.intro hJ hle) =>
            exact Exists.intro J (And.intro hJ (decide_eq_true hle))
      have hpostSub_iff : forall I : Ideal d, (Ideal.postIdeals N I).all subDk = true <->
          (forall u : Vec d, Ideal.mem u I -> preForall (AffineNet.Step N) (bcDown (AffineNet.wsts N) t k) u) := by
        intro I
        rw [List.all_eq_true]
        constructor
        . intro hall
          have hdown : forall y, downClose Vec.le (postExists (AffineNet.Step N) (fun x => Ideal.mem x I)) y ->
              bcDown (AffineNet.wsts N) t k y := by
            intro y hy
            match (downPost_ideal_eq_applyRules N I y).mpr hy with
            | Exists.intro K (And.intro hK hyK) => exact (hsubDk_iff K).mp (hall K hK) y hyK
          exact (downClose_postExists_subset_iff Vec.le_refl (AffineNet.Step N)
            (fun x => Ideal.mem x I) (bcDown (AffineNet.wsts N) t k)
            (fun _ _ hle hb => bcDown_downward (AffineNet.wsts N) t k hle hb)).mp hdown
        . intro hpre K hK
          refine (hsubDk_iff K).mpr (fun y hyK => ?_)
          have hdown := (downClose_postExists_subset_iff Vec.le_refl (AffineNet.Step N)
            (fun x => Ideal.mem x I) (bcDown (AffineNet.wsts N) t k)
            (fun _ _ hle hb => bcDown_downward (AffineNet.wsts N) t k hle hb)).mpr hpre
          exact hdown y ((downPost_ideal_eq_applyRules N I y).mp (Exists.intro K (And.intro hK hyK)))
      constructor
      . intro hden
        match hden with
        | Exists.intro I (And.intro hI hvI) =>
          have hfilt := List.mem_filter.mp hI
          have hp := Bool.and_eq_true _ _ |>.mp hfilt.2
          exact And.intro ((hsubDk_iff I).mp hp.1 v hvI) ((hpostSub_iff I).mp hp.2 v hvI)
      . intro hbc
        match ((anBackDown_spec N t (k + 1)).2 v).mpr hbc with
        | Exists.intro I (And.intro hI hvI) =>
          have hIthin := hallThin (k + 1) I hI
          have hsub : forall u, Ideal.mem u I -> bcDown (AffineNet.wsts N) t (k + 1) u :=
            fun u hu => ((anBackDown_spec N t (k + 1)).2 u).mp (Exists.intro I (And.intro hI hu))
          have h1 : subDk I = true := (hsubDk_iff I).mpr (fun u hu => (hsub u hu).1)
          have h2 : (Ideal.postIdeals N I).all subDk = true :=
            (hpostSub_iff I).mpr (fun u hu => (hsub u hu).2)
          refine Exists.intro I (And.intro ?_ hvI)
          exact List.mem_filter.mpr
            (And.intro (mem_allThinIdeals_of_isThin _ _ hIthin) (Bool.and_eq_true _ _ |>.mpr (And.intro h1 h2)))
    exact And.intro hThinK
      (And.intro hDkLen1
        (And.intro hDkLen2
          (And.intro hMinProps
            (And.intro hBkLen1
              (And.intro hBkLen2 (And.intro hPrimalCorrect hDualCorrect))))))

/-- Corollary 4.12 (via `GL_d(Q)` invertibility): primal/dual basis size and coordinate norm
bounds (`<= n ^ (3 ^ d * (clog2 d + 1))`), plus exact correctness of the nearly-thin and thin
enumeration steps, for every step `k` on an invertible affine net (`2 <= d`, `2 <= n`, `d <= n`). -/
theorem corollary4_12_invertible_rat {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleRat N) (k : Nat) :
    (forall I, Membership.mem (anBackDown N t k) I -> IsThin (fun x => x + n) n I) /\
    (anBackDown N t k).length <= 1 + thinL (fun x => x + n) n d d /\
    (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anBackMinBasis N t k) v ->
      IsNearlyThin (fun x => x + n) n v /\
      Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
      Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1))) /\
    (anBackMinBasis N t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d /\
    (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
      IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v) /\
    (forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
      Membership.mem (anBackDown N t (k + 1)) I) :=
  corollary4_12_from_strong_mono hd hn hdn N t hN ht
    (fun C hden => proposition4_10_via_gl_rat N t hinv C hden) k

/-- Corollary 4.12 (via nonzero Leibniz determinant). -/
theorem corollary4_12_invertible_det {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleDet N) (k : Nat) :
    (forall I, Membership.mem (anBackDown N t k) I -> IsThin (fun x => x + n) n I) /\
    (anBackDown N t k).length <= 1 + thinL (fun x => x + n) n d d /\
    (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anBackMinBasis N t k) v ->
      IsNearlyThin (fun x => x + n) n v /\
      Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
      Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1))) /\
    (anBackMinBasis N t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d /\
    (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
      IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v) /\
    (forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
      Membership.mem (anBackDown N t (k + 1)) I) :=
  corollary4_12_from_strong_mono hd hn hdn N t hN ht
    (fun C hden => proposition4_10_via_leibniz_det N t hinv C hden) k

/-- Corollary 4.12 specialized to strictly increasing affine nets (Remark 4.15 / Claim 4.16). -/
theorem corollary4_12_strictly_increasing {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n)
    (N : AffineNet d) (t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinc : IsStrictlyIncreasing N) (k : Nat) :
    (forall I, Membership.mem (anBackDown N t k) I -> IsThin (fun x => x + n) n I) /\
    (anBackDown N t k).length <= 1 + thinL (fun x => x + n) n d d /\
    (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anBackMinBasis N t k) v ->
      IsNearlyThin (fun x => x + n) n v /\
      Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
      Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1))) /\
    (anBackMinBasis N t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d /\
    (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
      IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v) /\
    (forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
      Membership.mem (anBackDown N t (k + 1)) I) :=
  corollary4_12_from_strong_mono hd hn hdn N t hN ht
    (fun C hden => omegaMonotone_implies_stronglyMonotone (claim4_16_sian_omega_monotone N t hinc C hden)) k

/-- Corollary 4.5 (VAS specialization): for every step `k` of backward coverability on a
`d`-dimensional VAS (`2 <= d`, `2 <= n`, `d <= n`, `||A|| <= n`, `||t|| <= n`), both the primal
minimal basis `B_k` and the dual canonical ideal decomposition `D_k` have cardinality and
coordinate norm at most `n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem corollary4_5_vas_basis_and_ideal_bounds {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n)
    (A : VAS d) (t : Vec d) (hA : VAS.norm A <= n) (ht : Vec.norm t <= n) (k : Nat) :
    (forall I, Membership.mem (anBackDown (VAS.toAffineNet A) t k) I -> IsThin (fun x => x + n) n I) /\
    (anBackDown (VAS.toAffineNet A) t k).length <= 1 + thinL (fun x => x + n) n d d /\
    (anBackDown (VAS.toAffineNet A) t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (forall v, Membership.mem (anBackMinBasis (VAS.toAffineNet A) t k) v ->
      IsNearlyThin (fun x => x + n) n v /\
      Vec.norm v <= thinN (fun x => x + n) n d d + 1 /\
      Vec.norm v <= n ^ (3 ^ d * (clog2 d + 1))) /\
    (anBackMinBasis (VAS.toAffineNet A) t k).length <= natFact d * nearlyThinValProd (fun x => x + n) n d d /\
    (anBackMinBasis (VAS.toAffineNet A) t k).length <= n ^ (3 ^ d * (clog2 d + 1)) := by
  have h := corollary4_12_strictly_increasing hd hn hdn (VAS.toAffineNet A) t
    (Nat.le_trans (vas_toAffineNet_norm_le A) hA) ht (vas_toAffineNet_strictlyIncreasing A) k
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 h.2.2.2.2.2.1))))

end PNP.SchmitzS24InvertibleAffineNetsCore
