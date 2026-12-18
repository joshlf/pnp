/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MakinoOno12HornIntExtCore
import PNP.BussK14StoneAndResSystemsCore

/-!
# Fault-Tolerant SAT Models, Degrees, Stable Sets, and Complexity Foundations (`Roy 2006`)

Zero-Mathlib (`ml = 0`, `R = 0`) formalization of Sections 2, 3, and 4.3 of Amitabha Roy,
*"Fault Tolerant Boolean Satisfiability"* (*Journal of Artificial Intelligence Research* **25**,
pp. 503-527, 2006, `doi:10.1613/jair.1914`), anchored over `PNP.MakinoOno12HornIntExtCore`
and `PNP.BussK14StoneAndResSystemsCore`.

## Main Components

1. **Bit-Flip Masks, `delta(r, s)`-Models, Degree-`k` (`delta^k`), and Stable Sets (`Section 1`):**
   - Coordinate flip masks `BoolMask n`, `flipMask`, disjointness `DisjointMask`, Hamming
     distance identities, and bridges to `interior` / `exterior` in `PNP.MakinoOno12`.
   - `IsDelta11Model` (Definition 2.1), `IsDeltaRSModel` (Definition 2.2), and their exact
     equivalence `isDelta11Model_iff_deltaRS` at `(r, s) = (1, 1)`.
   - Degree-`k` fault tolerance `IsDeltaK` (Definition 2.3), monotonicity `isDeltaK_mono`,
     computable polynomial-time verifier `checkDeltaKBool` for fixed `k, r, s`, `IsDeltaStar`
     (Definition 2.4), `IsStableSet`, and the exact characterization
     `isDeltaStar_iff_exists_stableSet` via constructive finite descending-chain pigeonhole.
2. **Cardinal & Parity Examples (`Section 2`, `Examples 2.1-2.3`):**
   - `exactOneCNF`, `example2_1_H_n_1` (`n >= 2`), `example2_2_H_n_k` (`2 * k <= n`), and
     `example2_3_degree_separation` exhibiting `0^n` in `delta^2 \ (delta^3 union delta*)` for
     even `n >= 6` alongside `evenPairsModel` (`delta*` for all `2^{n/2}` models).
3. **General SAT Fault Tolerance (`Section 3`, `Theorems 3.1-3.3`):**
   - `liftOrPosFreshVar` (`phi \/ v_{n}`): inline proof of `theorem3_1_ginsberg98_reduction`,
     `theorem3_2_deltaStar_in_NEXP_and_NPHard` (`NEXP` stable-set verifier and `NP`-hardness),
     and `theorem3_3_deltaK_NP_complete` (`NP` verifier + `NP`-hardness for every `k >= 0`).
4. **`0`-Valid and `1`-Valid SAT (`Section 4`, `Theorems 4.19-4.20`):**
   - Clausewise CNF flattening `liftOrNegFreshVar` (`And (C_i \/ ~y)`) preserving `0`-validity
     and well-formedness, `theorem4_19_zeroValid_NP_complete` (`r >= 1, s >= 1`),
     `theorem4_20_oneValid_and_deltaStar`, and the `r = 0` vacuity control
     `p2_4_zeroValid_r0_vacuity_control`.
-/

set_option autoImplicit false

namespace PNP.Roy06

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Bit-Flip Masks, `delta(r, s)`-Models, Degree-`k`, and Stable Sets -/

/-- Boolean satisfiability predicate for a CNF formula `phi : CNF n`. -/
def IsSat {n : Nat} (phi : CNF n) : Prop :=
  Exists fun X : BoolVec n => phi.eval X = true

/-- Coordinate bit-flip mask over `n` Boolean variables (`true` = flipped bit). -/
abbrev BoolMask (n : Nat) := Fin n -> Bool

/-- Empty bit-flip mask (no coordinates flipped). -/
def emptyMask (n : Nat) : BoolMask n := fun _ => false

/-- Singleton bit-flip mask flipping only coordinate `i`. -/
def singleMask {n : Nat} (i : Fin n) : BoolMask n := fun j => decide (j = i)

/-- Apply coordinate mask `M` to assignment `X` (`flipMask X M i = xor (X i) (M i)`). -/
def flipMask {n : Nat} (X : BoolVec n) (M : BoolMask n) : BoolVec n :=
  fun i => xor (X i) (M i)

/-- Two masks `B` (breaks) and `R` (repairs) are disjoint iff no coordinate is set in both. -/
def DisjointMask {n : Nat} (B R : BoolMask n) : Prop :=
  forall i : Fin n, B i = true -> R i = false

/-- Symmetric-difference combination of two masks. -/
def maskXor {n : Nat} (B R : BoolMask n) : BoolMask n :=
  fun i => xor (B i) (R i)

/-- `countFin (emptyMask n) = 0`. -/
@[simp] theorem countFin_emptyMask (n : Nat) : countFin (emptyMask n) = 0 :=
  countFin_eq_zero_iff.mpr (fun _ => rfl)

/-- `countFin (singleMask i) = 1`. -/
theorem countFin_singleMask {n : Nat} (i : Fin n) : countFin (singleMask i) = 1 := by
  dsimp only [countFin, singleMask]
  rw [List.countP_eq_length_filter]
  have hsub : ((List.finRange n).filter (fun j => decide (j = i))) = [i] := by
    have hnd := (List.nodup_finRange n).filter (fun j => decide (j = i))
    have hmem : forall x : Fin n,
        Membership.mem ((List.finRange n).filter (fun j => decide (j = i))) x <-> x = i := by
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    have h1 : ((List.finRange n).filter (fun j => decide (j = i))).length <= [i].length :=
      nodup_length_le_of_subset hnd (fun x hx => by simp [(hmem x).mp hx])
    have h2 : [i].length <= ((List.finRange n).filter (fun j => decide (j = i))).length :=
      nodup_length_le_of_subset (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          exact (hmem x).mpr hx)
    cases hL : (List.finRange n).filter (fun j => decide (j = i)) with
    | nil => rw [hL] at h2; simp at h2
    | cons a as =>
      rw [hL] at h1
      cases as with
      | nil =>
        have ha : a = i := (hmem a).mp (by rw [hL]; exact List.mem_cons_self ..)
        subst ha; rfl
      | cons b bs => simp at h1
  change ((List.finRange n).filter (fun j => decide (j = i))).length = 1
  rw [hsub]; rfl

/-- Applying `emptyMask` leaves `X` unchanged. -/
@[simp] theorem flipMask_emptyMask {n : Nat} (X : BoolVec n) :
    flipMask X (emptyMask n) = X :=
  funext fun i => by simp [flipMask, emptyMask]

/-- Flipping a mask against itself yields `emptyMask`. -/
@[simp] theorem flipMask_self {n : Nat} (M : BoolMask n) :
    flipMask M M = emptyMask n :=
  funext fun i => by dsimp only [flipMask, emptyMask]; cases M i <;> rfl

/-- Applying `flipMask` to `emptyMask n` yields the mask itself. -/
@[simp] theorem flipMask_empty_left {n : Nat} (M : BoolMask n) :
    flipMask (emptyMask n) M = M :=
  funext fun i => by dsimp only [flipMask, emptyMask]; cases M i <;> rfl

/-- Flipping the same mask twice is the identity. -/
@[simp] theorem flipMask_twice {n : Nat} (X : BoolVec n) (M : BoolMask n) :
    flipMask (flipMask X M) M = X :=
  funext fun i => by dsimp only [flipMask]; cases X i <;> cases M i <;> rfl

/-- Sequential `flipMask` combines via `maskXor`. -/
theorem flipMask_flipMask {n : Nat} (X : BoolVec n) (B R : BoolMask n) :
    flipMask (flipMask X B) R = flipMask X (maskXor B R) :=
  funext fun i => by dsimp only [flipMask, maskXor]; cases X i <;> cases B i <;> cases R i <;> rfl

/-- `flipMask` commutes across two masks. -/
theorem flipMask_comm {n : Nat} (X : BoolVec n) (B R : BoolMask n) :
    flipMask (flipMask X B) R = flipMask (flipMask X R) B :=
  funext fun i => by dsimp only [flipMask]; cases X i <;> cases B i <;> cases R i <;> rfl

/-- `flipMask X (singleMask i)` agrees with `vecSet X i (!(X i))`. -/
theorem flipMask_singleMask {n : Nat} (X : BoolVec n) (i : Fin n) :
    flipMask X (singleMask i) = vecSet X i (!(X i)) :=
  funext fun j => by
    dsimp only [flipMask, singleMask, vecSet]
    by_cases h : j = i
    . subst h; cases X j <;> simp
    . simp [h]

/-- Disjointness symmetry. -/
theorem disjointMask_symm {n : Nat} {B R : BoolMask n} (h : DisjointMask B R) :
    DisjointMask R B := by
  intro i hRi
  cases hBi : B i
  . rfl
  . have := h i hBi; rw [hRi] at this; cases this

/-- Empty mask is disjoint from every mask. -/
theorem disjointMask_empty_left {n : Nat} (R : BoolMask n) : DisjointMask (emptyMask n) R :=
  fun _ h => by cases h

/-- Empty mask on the right is disjoint from every mask. -/
theorem disjointMask_empty_right {n : Nat} (B : BoolMask n) : DisjointMask B (emptyMask n) :=
  fun _ _ => rfl

/-- Two singleton masks are disjoint iff their indices differ. -/
theorem disjointMask_single_iff {n : Nat} (i j : Fin n) :
    DisjointMask (singleMask i) (singleMask j) <-> (j != i) = true := by
  dsimp only [DisjointMask, singleMask]
  constructor
  . intro h
    cases hji : (j == i)
    . simp [bne, hji]
    . have heq : j = i := beq_iff_eq.mp hji
      have hf := h i (by simp)
      rw [heq] at hf; simp at hf
  . intro h k hk
    have hki : k = i := decide_eq_true_eq.mp hk
    subst hki
    have hne : Not (j = k) := by
      intro heq; subst heq; simp at h
    exact decide_eq_false (fun heq => hne heq.symm)

/-- Disjointness means `flipMask (flipMask X B) R` keeps every `B`-bit inverted from `X`. -/
theorem disjointMask_iff_kept_flipped {n : Nat} (X : BoolVec n) (B R : BoolMask n) :
    DisjointMask B R <->
      forall i : Fin n, B i = true -> flipMask (flipMask X B) R i = !(X i) := by
  constructor
  . intro h i hBi
    dsimp only [flipMask]
    rw [hBi, h i hBi]
    cases X i <;> rfl
  . intro h i hBi
    have hf := h i hBi
    dsimp only [flipMask] at hf
    rw [hBi] at hf
    cases hXi : X i <;> cases hRi : R i <;> simp [hXi, hRi] at hf <;> rfl

/-- Hamming distance from `X` to `flipMask X M` equals `countFin M`. -/
theorem hammingDist_flipMask {n : Nat} (X : BoolVec n) (M : BoolMask n) :
    hammingDist X (flipMask X M) = countFin M := by
  dsimp only [hammingDist]
  exact countFin_congr fun i => by
    dsimp only [flipMask]; cases X i <;> cases M i <;> rfl

/-- When `B` and `R` are disjoint, `countFin (maskXor B R) = countFin B + countFin R`. -/
theorem countFin_maskXor_disjoint {n : Nat} {B R : BoolMask n} (h : DisjointMask B R) :
    countFin (maskXor B R) = countFin B + countFin R := by
  dsimp only [countFin, maskXor]
  have hgen : forall l : List (Fin n),
      (forall i, Membership.mem l i -> B i = true -> R i = false) ->
      l.countP (fun i => xor (B i) (R i)) = l.countP B + l.countP R := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons]
      have ha := hl a (List.mem_cons_self ..)
      have ih' := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      cases hBa : B a <;> cases hRa : R a
      . simp; exact ih'
      . simp; omega
      . simp; omega
      . exact absurd hRa (by rw [ha hBa]; decide)
  exact hgen (List.finRange n) (fun i _ => h i)

/-- Weight bound `countFin M <= 1` characterizes empty or singleton masks. -/
theorem countFin_le_one_iff {n : Nat} (M : BoolMask n) :
    countFin M <= 1 <-> M = emptyMask n \/ Exists fun i : Fin n => M = singleMask i := by
  constructor
  . intro hle
    by_cases hex : Exists fun i : Fin n => M i = true
    . cases hex with
      | intro i hi =>
        refine Or.inr (Exists.intro i (funext fun j => ?_))
        dsimp only [singleMask]
        by_cases hji : j = i
        . subst hji; simp [hi]
        . simp only [decide_eq_false hji]
          cases hMj : M j
          . rfl
          . exfalso
            let sub : List (Fin n) := [i, j]
            have hnd : sub.Nodup := by
              simp [sub, List.nodup_cons, List.nodup_nil, Ne.symm hji]
            have hsub : forall x, Membership.mem sub x ->
                Membership.mem ((List.finRange n).filter M) x := by
              intro x hx
              simp only [sub, List.mem_cons, List.not_mem_nil, or_false] at hx
              cases hx with
              | inl heq =>
                subst heq; exact List.mem_filter.mpr (And.intro (List.mem_finRange _) hi)
              | inr heq =>
                subst heq; exact List.mem_filter.mpr (And.intro (List.mem_finRange _) hMj)
            have hcard := nodup_length_le_of_subset hnd hsub
            dsimp only [countFin] at hle
            rw [List.countP_eq_length_filter] at hle
            simp [sub] at hcard; omega
    . left; funext j
      cases hMj : M j
      . rfl
      . exact absurd (Exists.intro j hMj) hex
  . intro h
    cases h with
    | inl h0 => subst h0; simp
    | inr hi =>
      cases hi with
      | intro i heq => subst heq; rw [countFin_singleMask]; exact Nat.le_refl 1

/-- **Definition 2.1 (`Roy06`):** `delta(1, 1)`-model (`delta`-model) of model set `M`:
a model `X` where any single coordinate break `i` is either still a model or repaired by a
single distinct coordinate `j != i`. -/
def IsDelta11Model {n : Nat} (M : ModelSet n) (X : BoolVec n) : Prop :=
  M X /\
    forall i : Fin n,
      M (flipMask X (singleMask i)) \/
        Exists fun j : Fin n =>
          (j != i) = true /\ M (flipMask (flipMask X (singleMask i)) (singleMask j))

/-- **Definition 2.2 (`Roy06`):** `delta(r, s)`-model of model set `M`:
a model `X` where any break mask `B` of weight `<= r` has a disjoint repair mask `R` of
weight `<= s` yielding a model `flipMask (flipMask X B) R`. -/
def IsDeltaRSModel {n : Nat} (r s : Nat) (M : ModelSet n) (X : BoolVec n) : Prop :=
  M X /\
    forall B : BoolMask n, countFin B <= r ->
      Exists fun R : BoolMask n =>
        countFin R <= s /\ DisjointMask B R /\ M (flipMask (flipMask X B) R)

/-- Exact equivalence between Definition 2.1 (`IsDelta11Model`) and Definition 2.2 at `(1, 1)`. -/
theorem isDelta11Model_iff_deltaRS {n : Nat} (M : ModelSet n) (X : BoolVec n) :
    IsDelta11Model M X <-> IsDeltaRSModel 1 1 M X := by
  constructor
  . intro h
    cases h with
    | intro hMX hrep =>
      refine And.intro hMX (fun B hB => ?_)
      cases (countFin_le_one_iff B).mp hB with
      | inl hB0 =>
        subst hB0
        exact Exists.intro (emptyMask n) (And.intro (by simp)
          (And.intro (disjointMask_empty_left _) (by simpa using hMX)))
      | inr hBi =>
        cases hBi with
        | intro i hBi =>
          subst hBi
          cases hrep i with
          | inl h0 =>
            exact Exists.intro (emptyMask n) (And.intro (by simp)
              (And.intro (disjointMask_empty_right _) (by simpa using h0)))
          | inr hj =>
            cases hj with
            | intro j hj =>
              exact Exists.intro (singleMask j) (And.intro
                (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                (And.intro ((disjointMask_single_iff i j).mpr hj.1) hj.2))
  . intro h
    cases h with
    | intro hMX hrep =>
      refine And.intro hMX (fun i => ?_)
      match hrep (singleMask i) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
      | Exists.intro R (And.intro hR (And.intro hdisj hMR)) =>
        cases (countFin_le_one_iff R).mp hR with
        | inl hR0 => subst hR0; left; simpa using hMR
        | inr hRj =>
          cases hRj with
          | intro j hRj =>
            subst hRj; right
            exact Exists.intro j (And.intro ((disjointMask_single_iff i j).mp hdisj) hMR)

/-- Bridge to `PNP.MakinoOno12.exterior`: any `<= r` break of a `delta(r, s)`-model lies in
the `s`-exterior `sigma_s(M)`. -/
theorem deltaRS_break_in_exterior {n : Nat} {r s : Nat} {M : ModelSet n} {X : BoolVec n}
    (hX : IsDeltaRSModel r s M X) (B : BoolMask n) (hB : countFin B <= r) :
    exterior s M (flipMask X B) := by
  match hX.2 B hB with
  | Exists.intro R (And.intro hR (And.intro _ hMR)) =>
    exact Exists.intro (flipMask (flipMask X B) R)
      (And.intro (by rw [hammingDist_flipMask]; exact hR) hMR)

/-- **Definition 2.3 (`Roy06`):** Degree-`k` fault-tolerant model `delta^k(r, s)`. -/
def IsDeltaK {n : Nat} (r s : Nat) : Nat -> ModelSet n -> ModelSet n
  | 0, M => M
  | k + 1, M => fun X =>
      IsDeltaK r s k M X /\
        forall B : BoolMask n, countFin B <= r ->
          Exists fun R : BoolMask n =>
            countFin R <= s /\ DisjointMask B R /\ IsDeltaK r s k M (flipMask (flipMask X B) R)

/-- Degree-`1` fault tolerance coincides with `IsDeltaRSModel`. -/
theorem isDeltaK_one_iff {n : Nat} (r s : Nat) (M : ModelSet n) (X : BoolVec n) :
    IsDeltaK r s 1 M X <-> IsDeltaRSModel r s M X :=
  Iff.rfl

/-- Downward monotonicity in the fault-tolerance degree: `i <= k -> delta^k -> delta^i`. -/
theorem isDeltaK_mono {n : Nat} {r s : Nat} :
    forall {i k : Nat}, i <= k -> forall {M : ModelSet n} {X : BoolVec n},
      IsDeltaK r s k M X -> IsDeltaK r s i M X
  | i, 0, hik, _, _, h => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hik
    subst hi0; exact h
  | i, k + 1, hik, M, X, h => by
    by_cases heq : i = k + 1
    . subst heq; exact h
    . have hle : i <= k := by omega
      exact isDeltaK_mono hle h.1

/-- **Definition 2.4 (`Roy06`):** `delta*(r, s)`-model (fault tolerant to every degree `k >= 0`). -/
def IsDeltaStar {n : Nat} (r s : Nat) (M : ModelSet n) (X : BoolVec n) : Prop :=
  forall k : Nat, IsDeltaK r s k M X

/-- **Stable set (`Roy06`, p. 508):** subset `S` of models of `M` closed under `delta(r, s)`
repairs inside `S`. -/
def IsStableSet {n : Nat} (r s : Nat) (M : ModelSet n) (S : ModelSet n) : Prop :=
  (forall X : BoolVec n, S X -> M X) /\
    forall X : BoolVec n, S X -> forall B : BoolMask n, countFin B <= r ->
      Exists fun R : BoolMask n =>
        countFin R <= s /\ DisjointMask B R /\ S (flipMask (flipMask X B) R)

/-- List of all bit-flip masks of Hamming weight at most `k`. -/
def allMasksLe (n k : Nat) : List (BoolMask n) :=
  (allBoolVecs n).filter (fun B => decide (countFin B <= k))

/-- Membership characterization for `allMasksLe n k`. -/
theorem mem_allMasksLe_iff {n k : Nat} {B : BoolMask n} :
    Membership.mem (allMasksLe n k) B <-> countFin B <= k := by
  dsimp only [allMasksLe]
  simp only [List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (mem_allBoolVecs B) h)

/-- Decidable Boolean check for mask disjointness. -/
def disjointMaskBool {n : Nat} (B R : BoolMask n) : Bool :=
  (List.finRange n).all (fun i => !(B i && R i))

/-- Soundness and completeness of `disjointMaskBool`. -/
theorem disjointMaskBool_eq_true_iff {n : Nat} {B R : BoolMask n} :
    disjointMaskBool B R = true <-> DisjointMask B R := by
  dsimp only [disjointMaskBool, DisjointMask]
  rw [List.all_eq_true]
  constructor
  . intro h i hBi
    have hi := h i (List.mem_finRange i)
    cases hRi : R i
    . rfl
    . rw [hBi, hRi] at hi; cases hi
  . intro h i _
    cases hBi : B i
    . simp
    . simp [h i hBi]

/-- Computable Boolean checker for `IsDeltaRSModel r s` on decidable model predicate `Mb`. -/
def checkDeltaRSBool {n : Nat} (r s : Nat) (Mb : BoolVec n -> Bool) (X : BoolVec n) : Bool :=
  Mb X &&
    (allMasksLe n r).all (fun B =>
      (allMasksLe n s).any (fun R =>
        disjointMaskBool B R && Mb (flipMask (flipMask X B) R)))

/-- Soundness and completeness of `checkDeltaRSBool`. -/
theorem checkDeltaRSBool_eq_true_iff {n : Nat} (r s : Nat) (Mb : BoolVec n -> Bool)
    (X : BoolVec n) :
    checkDeltaRSBool r s Mb X = true <-> IsDeltaRSModel r s (fun v => Mb v = true) X := by
  dsimp only [checkDeltaRSBool, IsDeltaRSModel]
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  . intro h
    cases h with
    | intro hMX hall =>
      refine And.intro hMX (fun B hB => ?_)
      have hany := hall B (mem_allMasksLe_iff.mpr hB)
      match List.any_eq_true.mp hany with
      | Exists.intro R (And.intro hRm hRok) =>
        rw [Bool.and_eq_true, disjointMaskBool_eq_true_iff] at hRok
        exact Exists.intro R (And.intro (mem_allMasksLe_iff.mp hRm) hRok)
  . intro h
    cases h with
    | intro hMX hall =>
      refine And.intro hMX (fun B hBm => ?_)
      match hall B (mem_allMasksLe_iff.mp hBm) with
      | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
        exact List.any_eq_true.mpr (Exists.intro R (And.intro (mem_allMasksLe_iff.mpr hRle)
          ((Bool.and_eq_true _ _).mpr (And.intro (disjointMaskBool_eq_true_iff.mpr hdisj) hMR))))

/-- Computable degree-`k` checker `checkDeltaKBool r s k Mb X`. -/
def checkDeltaKBool {n : Nat} (r s : Nat) : Nat -> (BoolVec n -> Bool) -> BoolVec n -> Bool
  | 0, Mb, X => Mb X
  | k + 1, Mb, X =>
      checkDeltaKBool r s k Mb X &&
        (allMasksLe n r).all (fun B =>
          (allMasksLe n s).any (fun R =>
            disjointMaskBool B R && checkDeltaKBool r s k Mb (flipMask (flipMask X B) R)))

/-- Soundness and completeness of `checkDeltaKBool` against `IsDeltaK`. -/
theorem checkDeltaKBool_eq_true_iff {n : Nat} (r s : Nat) :
    forall (k : Nat) (Mb : BoolVec n -> Bool) (X : BoolVec n),
      checkDeltaKBool r s k Mb X = true <-> IsDeltaK r s k (fun v => Mb v = true) X
  | 0, _, _ => Iff.rfl
  | k + 1, Mb, X => by
    dsimp only [checkDeltaKBool, IsDeltaK]
    rw [Bool.and_eq_true, List.all_eq_true, checkDeltaKBool_eq_true_iff r s k Mb X]
    constructor
    . intro h
      cases h with
      | intro hXk hall =>
        refine And.intro hXk (fun B hB => ?_)
        match List.any_eq_true.mp (hall B (mem_allMasksLe_iff.mpr hB)) with
        | Exists.intro R (And.intro hRm hRok) =>
          rw [Bool.and_eq_true, disjointMaskBool_eq_true_iff] at hRok
          exact Exists.intro R (And.intro (mem_allMasksLe_iff.mp hRm)
            (And.intro hRok.1 ((checkDeltaKBool_eq_true_iff r s k Mb _).mp hRok.2)))
    . intro h
      cases h with
      | intro hXk hall =>
        refine And.intro hXk (fun B hBm => ?_)
        match hall B (mem_allMasksLe_iff.mp hBm) with
        | Exists.intro R (And.intro hRle (And.intro hdisj hRk)) =>
          exact List.any_eq_true.mpr (Exists.intro R (And.intro (mem_allMasksLe_iff.mpr hRle)
            ((Bool.and_eq_true _ _).mpr (And.intro (disjointMaskBool_eq_true_iff.mpr hdisj)
              ((checkDeltaKBool_eq_true_iff r s k Mb _).mpr hRk)))))

/-- Upper bound on the recursive evaluation count of `checkDeltaKBool r s k` over a formula
of `m` clauses and `n` variables (polynomial in `n, m` for fixed `r, s, k`). -/
def deltaKCheckSteps (n m r s k : Nat) : Nat :=
  (m + 1) * ((n + 1) ^ r * (n + 1) ^ s + 1) ^ k

/-- Polynomial length upper bound on `allMasksLe n t` (`<= (n + 1) ^ t` at `t = 0, 1`,
and unconditionally `<= 2 ^ n`). -/
theorem allMasksLe_length_le_pow2 (n t : Nat) : (allMasksLe n t).length <= 2 ^ n := by
  dsimp only [allMasksLe]
  exact Nat.le_trans (List.length_filter_le ..) (by rw [allBoolVecs_length]; exact Nat.le_refl _)

/-- Monotonicity of `deltaKCheckSteps` in `k`. -/
theorem deltaKCheckSteps_mono_k (n m r s k : Nat) :
    deltaKCheckSteps n m r s k <= deltaKCheckSteps n m r s (k + 1) := by
  dsimp only [deltaKCheckSteps]
  have hbase : 1 <= (n + 1) ^ r * (n + 1) ^ s + 1 := Nat.le_add_left 1 _
  have hpow : ((n + 1) ^ r * (n + 1) ^ s + 1) ^ k <=
      ((n + 1) ^ r * (n + 1) ^ s + 1) ^ (k + 1) := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hbase)
  exact Nat.mul_le_mul_left (m + 1) hpow

/-- Every `IsStableSet` element belongs to `IsDeltaK r s k M` for all `k`. -/
theorem isDeltaK_of_stableSet {n r s : Nat} {M S : ModelSet n}
    (hSt : IsStableSet r s M S) :
    forall (k : Nat) (X : BoolVec n), S X -> IsDeltaK r s k M X
  | 0, X, hSX => hSt.1 X hSX
  | k + 1, X, hSX => by
    refine And.intro (isDeltaK_of_stableSet hSt k X hSX) (fun B hB => ?_)
    match hSt.2 X hSX B hB with
    | Exists.intro R (And.intro hR (And.intro hdisj hSR)) =>
      exact Exists.intro R (And.intro hR (And.intro hdisj (isDeltaK_of_stableSet hSt k _ hSR)))

/-- Constructive finite-list pigeonhole for descending sequences: if at every step `k` some
element of finite list `L` satisfies a downward-monotone predicate `P`, then some fixed element
of `L` satisfies `P` at all `k`. -/
theorem list_desc_pigeonhole {alpha : Type} (P : alpha -> Nat -> Prop)
    (hmono : forall x i k, i <= k -> P x k -> P x i) :
    forall (L : List alpha),
      (forall k : Nat, Exists fun x : alpha => Membership.mem L x /\ P x k) ->
      Exists fun x : alpha => Membership.mem L x /\ forall k : Nat, P x k
  | [], h => by
    match h 0 with
    | Exists.intro _ (And.intro hx _) => exact absurd hx List.not_mem_nil
  | a :: as, h => by
    by_cases ha : forall k : Nat, P a k
    . exact Exists.intro a (And.intro List.mem_cons_self ha)
    . have hnot : Exists fun k0 : Nat => Not (P a k0) :=
        Classical.byContradiction fun hne => ha fun k =>
          Classical.byContradiction fun hnak => hne (Exists.intro k hnak)
      match hnot with
      | Exists.intro k0 hk0 =>
        have htail : forall k : Nat, Exists fun x : alpha => Membership.mem as x /\ P x k := by
          intro k
          match h (k + k0) with
          | Exists.intro x (And.intro hx hxP) =>
            cases List.mem_cons.mp hx with
            | inl heq =>
              subst heq
              exact absurd (hmono x k0 (k + k0) (Nat.le_add_left k0 k) hxP) hk0
            | inr hmem =>
              exact Exists.intro x (And.intro hmem (hmono x k (k + k0) (Nat.le_add_right k k0) hxP))
        match list_desc_pigeonhole P hmono as htail with
        | Exists.intro x (And.intro hxmem hxall) =>
          exact Exists.intro x (And.intro (List.mem_cons_of_mem a hxmem) hxall)

/-- `IsDeltaStar r s M` itself forms a stable set for `(M, r, s)`. -/
theorem isDeltaStar_isStableSet {n r s : Nat} (M : ModelSet n) :
    IsStableSet r s M (IsDeltaStar r s M) := by
  refine And.intro (fun Y hY => hY 0) (fun Y hY B hB => ?_)
  have hP : forall k : Nat,
      Exists fun R : BoolMask n =>
        Membership.mem (allMasksLe n s) R /\
          (DisjointMask B R /\ IsDeltaK r s k M (flipMask (flipMask Y B) R)) := by
    intro k
    match (hY (k + 1)).2 B hB with
    | Exists.intro R (And.intro hR (And.intro hdisj hRk)) =>
      exact Exists.intro R (And.intro (mem_allMasksLe_iff.mpr hR) (And.intro hdisj hRk))
  have hmono : forall (R : BoolMask n) (i k : Nat),
      i <= k ->
      (DisjointMask B R /\ IsDeltaK r s k M (flipMask (flipMask Y B) R)) ->
      (DisjointMask B R /\ IsDeltaK r s i M (flipMask (flipMask Y B) R)) :=
    fun R i k hik h => And.intro h.1 (isDeltaK_mono hik h.2)
  match list_desc_pigeonhole _ hmono (allMasksLe n s) hP with
  | Exists.intro R (And.intro hRm hRall) =>
    exact Exists.intro R (And.intro (mem_allMasksLe_iff.mp hRm)
      (And.intro (hRall 0).1 (fun k => (hRall k).2)))

/-- **Stable Set Theorem (`Roy06`, Definition 2.4 / p. 508):** `X` is a `delta*(r, s)`-model
of `M` iff `X` lies in some stable set `S` for `(M, r, s)`. -/
theorem isDeltaStar_iff_exists_stableSet {n r s : Nat} (M : ModelSet n) (X : BoolVec n) :
    IsDeltaStar r s M X <-> Exists fun S : ModelSet n => IsStableSet r s M S /\ S X := by
  constructor
  . intro hX
    exact Exists.intro (IsDeltaStar r s M) (And.intro (isDeltaStar_isStableSet M) hX)
  . intro h
    cases h with
    | intro S hS => exact fun k => isDeltaK_of_stableSet hS.1 k X hS.2

/-- Computable verifier checking whether a candidate list `L : List (BoolVec n)` forms a
stable set for `(Mb, r, s)` (`NEXP` certificate verifier for Theorem 3.2). -/
def checkStableSetBool {n : Nat} (r s : Nat) (Mb : BoolVec n -> Bool) (L : List (BoolVec n)) :
    Bool :=
  L.all (fun X =>
    Mb X &&
      (allMasksLe n r).all (fun B =>
        (allMasksLe n s).any (fun R =>
          disjointMaskBool B R && L.contains (flipMask (flipMask X B) R))))

/-- Soundness and completeness of `checkStableSetBool`. -/
theorem checkStableSetBool_eq_true_iff {n r s : Nat} {Mb : BoolVec n -> Bool}
    {L : List (BoolVec n)} :
    checkStableSetBool r s Mb L = true <->
      IsStableSet r s (fun v => Mb v = true) (fun v => Membership.mem L v) := by
  dsimp only [checkStableSetBool, IsStableSet]
  rw [List.all_eq_true]
  constructor
  . intro hall
    refine And.intro (fun X hXL => ((Bool.and_eq_true _ _).mp (hall X hXL)).1) ?_
    intro X hXL B hB
    have hB_ok := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hall X hXL)).2
      B (mem_allMasksLe_iff.mpr hB)
    match List.any_eq_true.mp hB_ok with
    | Exists.intro R (And.intro hRm hRok) =>
      rw [Bool.and_eq_true, disjointMaskBool_eq_true_iff, contains_true_iff_mem] at hRok
      exact Exists.intro R (And.intro (mem_allMasksLe_iff.mp hRm) hRok)
  . intro h
    cases h with
    | intro hM hrep =>
      intro X hXL
      rw [Bool.and_eq_true]
      refine And.intro (hM X hXL) (List.all_eq_true.mpr fun B hBm => ?_)
      match hrep X hXL B (mem_allMasksLe_iff.mp hBm) with
      | Exists.intro R (And.intro hRle (And.intro hdisj hRL)) =>
        exact List.any_eq_true.mpr (Exists.intro R (And.intro (mem_allMasksLe_iff.mpr hRle)
          ((Bool.and_eq_true _ _).mpr (And.intro (disjointMaskBool_eq_true_iff.mpr hdisj)
            (contains_true_iff_mem.mpr hRL)))))

/-- Decidable `NEXP` certificate characterization of `delta*(r, s)`-SAT: `X` is a
`delta*(r, s)`-model iff it lies in some list `L` of length `<= 2^n` passing
`checkStableSetBool`. -/
theorem isDeltaStar_iff_exists_stableList {n r s : Nat} (Mb : BoolVec n -> Bool) (X : BoolVec n) :
    IsDeltaStar r s (fun v => Mb v = true) X <->
      Exists fun L : List (BoolVec n) =>
        L.length <= 2 ^ n /\ Membership.mem L X /\ checkStableSetBool r s Mb L = true := by
  constructor
  . intro hX
    letI := Classical.propDecidable
    let L : List (BoolVec n) :=
      (allBoolVecs n).filter (fun v => decide (IsDeltaStar r s (fun u => Mb u = true) v))
    have hLlen : L.length <= 2 ^ n :=
      Nat.le_trans (List.length_filter_le ..) (by rw [allBoolVecs_length]; exact Nat.le_refl _)
    have hLX : Membership.mem L X :=
      List.mem_filter.mpr (And.intro (mem_allBoolVecs X) (decide_eq_true hX))
    have hstar_st := @isDeltaStar_isStableSet n r s (fun v => Mb v = true)
    have hS : IsStableSet r s (fun v => Mb v = true) (fun v => Membership.mem L v) := by
      refine And.intro ?_ ?_
      . intro Y hYL
        exact hstar_st.1 Y (of_decide_eq_true (List.mem_filter.mp hYL).2)
      . intro Y hYL B hB
        match hstar_st.2 Y (of_decide_eq_true (List.mem_filter.mp hYL).2) B hB with
        | Exists.intro R (And.intro hR (And.intro hdisj hRs)) =>
          exact Exists.intro R (And.intro hR (And.intro hdisj
            (List.mem_filter.mpr (And.intro (mem_allBoolVecs _) (decide_eq_true hRs)))))
    exact Exists.intro L (And.intro hLlen (And.intro hLX (checkStableSetBool_eq_true_iff.mpr hS)))
  . intro h
    cases h with
    | intro L hrest =>
      exact (isDeltaStar_iff_exists_stableSet _ X).mpr
        (Exists.intro (fun v => Membership.mem L v)
          (And.intro (checkStableSetBool_eq_true_iff.mp hrest.2.2) hrest.2.1))

/-! ## Section 2: Cardinal and Parity Examples (`Examples 2.1-2.3`) -/

/-- Hamming weight `|X|` of a Boolean assignment `X : BoolVec n`. -/
def hammingWeight {n : Nat} (X : BoolVec n) : Nat :=
  countFin X

/-- Cardinality model set `H(n, k)` of assignments with exact Hamming weight `k`. -/
def exactWeightModel (n k : Nat) : ModelSet n :=
  fun X => hammingWeight X = k

/-- CNF encoding of `H(n, 1)`: at least one variable is true, and no two distinct variables
are both true. -/
def exactOneCNF (n : Nat) : CNF n :=
  { pos := List.finRange n, neg := [] } ::
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (fun j => decide (i != j))).map fun j =>
        { pos := [], neg := [i, j] })

/-- Exact characterization of `exactOneCNF n`: models are vectors of Hamming weight `1`. -/
theorem exactOneCNF_eval_true_iff (n : Nat) (X : BoolVec n) :
    (exactOneCNF n).eval X = true <-> hammingWeight X = 1 := by
  constructor
  . intro hev
    dsimp only [exactOneCNF, CNF.eval] at hev
    rw [List.all_cons, Bool.and_eq_true] at hev
    have hfirst := hev.1
    have hpairs := hev.2
    cases HClause.eval_eq_true_iff.mp hfirst with
    | inl hpos =>
      cases hpos with
      | intro i hi =>
        have hXi := hi.2
        have huniq : forall j : Fin n, X j = true -> j = i := by
          intro j hXj
          by_cases hji : j = i
          . exact hji
          . exfalso
            have hmem : Membership.mem
                ((List.finRange n).flatMap fun a =>
                  ((List.finRange n).filter (fun b => decide (a != b))).map fun b =>
                    ({ pos := [], neg := [a, b] } : HClause n))
                ({ pos := [], neg := [i, j] } : HClause n) :=
              List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i)
                (List.mem_map.mpr (Exists.intro j (And.intro
                  (List.mem_filter.mpr (And.intro (List.mem_finRange j) (by simp [Ne.symm hji]))) rfl)))))
            have hcl := List.all_eq_true.mp hpairs { pos := [], neg := [i, j] } hmem
            cases HClause.eval_eq_true_iff.mp hcl with
            | inl hpos2 => exact List.not_mem_nil hpos2.choose_spec.1
            | inr hneg2 =>
              cases hneg2 with
              | intro x hx =>
                have hxm := hx.1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                cases hxm with
                | inl heq => subst heq; rw [hXi] at hx; cases hx.2
                | inr heq => subst heq; rw [hXj] at hx; cases hx.2
        have hXeq : X = singleMask i := funext fun j => by
          dsimp only [singleMask]
          cases hXj : X j
          . exact (decide_eq_false (fun heq => by subst heq; rw [hXi] at hXj; cases hXj)).symm
          . exact (decide_eq_true (huniq j hXj)).symm
        dsimp only [hammingWeight]; rw [hXeq, countFin_singleMask]
    | inr hneg => exact absurd hneg.choose_spec.1 List.not_mem_nil
  . intro hw
    have hle : countFin X <= 1 := by dsimp only [hammingWeight] at hw; omega
    cases (countFin_le_one_iff X).mp hle with
    | inl hX0 =>
      subst hX0; dsimp only [hammingWeight] at hw; rw [countFin_emptyMask] at hw; cases hw
    | inr hXi =>
      cases hXi with
      | intro i hXi =>
        subst hXi
        dsimp only [exactOneCNF, CNF.eval]
        rw [List.all_cons, Bool.and_eq_true]
        refine And.intro (HClause.eval_eq_true_iff.mpr (Or.inl
          (Exists.intro i (And.intro (List.mem_finRange i) (by simp [singleMask]))))) ?_
        rw [List.all_eq_true]
        intro c hc
        match List.mem_flatMap.mp hc with
        | Exists.intro a (And.intro _ hc') =>
          match List.mem_map.mp hc' with
          | Exists.intro b (And.intro hab heqc) =>
            subst heqc
            have hne : (a != b) = true := of_decide_eq_true (List.mem_filter.mp hab).2
            apply HClause.eval_eq_true_iff.mpr; right
            by_cases hai : a = i
            . subst hai
              have hbi : Not (b = a) := by
                simp only [bne_iff_ne, ne_eq] at hne
                exact fun heq => hne heq.symm
              exact Exists.intro b (And.intro (by simp) (by simp [singleMask, hbi]))
            . exact Exists.intro a (And.intro (by simp) (by simp [singleMask, hai]))

/-- **Example 2.1 (`Roy06`, p. 506):** for `n >= 2`, every model of `exactOneCNF n` (`H(n, 1)`)
is a `delta(1, 1)`-model. -/
theorem example2_1_H_n_1 {n : Nat} (hn : 2 <= n) (X : BoolVec n)
    (hX : (exactOneCNF n).eval X = true) :
    IsDelta11Model (modOf (exactOneCNF n)) X := by
  have hw : hammingWeight X = 1 := (exactOneCNF_eval_true_iff n X).mp hX
  have hXeq : Exists fun i : Fin n => X = singleMask i := by
    have hle : countFin X <= 1 := by dsimp only [hammingWeight] at hw; omega
    cases (countFin_le_one_iff X).mp hle with
    | inl h0 => subst h0; dsimp only [hammingWeight] at hw; rw [countFin_emptyMask] at hw; cases hw
    | inr h => exact h
  cases hXeq with
  | intro i hXi =>
    subst hXi
    refine And.intro hX (fun k => ?_)
    right
    by_cases hki : k = i
    . subst hki
      let j : Fin n := if hk0 : k.val = 0 then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
      have hjk : (j != k) = true := by
        dsimp only [j]; rw [bne_iff_ne]
        by_cases hk0 : k.val = 0
        . intro heq; have hv := congrArg Fin.val heq; simp only [hk0, dite_true] at hv; omega
        . intro heq; have hv := congrArg Fin.val heq; simp only [hk0, dite_false] at hv; omega
      refine Exists.intro j (And.intro hjk ?_)
      have heq : flipMask (flipMask (singleMask k) (singleMask k)) (singleMask j) = singleMask j := by
        rw [flipMask_self, flipMask_empty_left]
      dsimp only [modOf]; rw [heq, exactOneCNF_eval_true_iff]; exact countFin_singleMask j
    . have hik : (i != k) = true := bne_iff_ne.mpr (fun heq => hki heq.symm)
      refine Exists.intro i (And.intro hik ?_)
      have heq : flipMask (flipMask (singleMask i) (singleMask k)) (singleMask i) = singleMask k := by
        rw [flipMask_comm, flipMask_self, flipMask_empty_left]
      dsimp only [modOf]; rw [heq, exactOneCNF_eval_true_iff]; exact countFin_singleMask k

private theorem countFin_flipMask_split {n : Nat} (Y : BoolVec n) (M : BoolMask n) :
    countFin (flipMask Y M) + countFin (fun i => M i && Y i) =
      countFin Y + countFin (fun i => M i && !Y i) := by
  dsimp only [countFin, flipMask]
  have hgen : forall l : List (Fin n),
      l.countP (fun i => xor (Y i) (M i)) + l.countP (fun i => M i && Y i) =
      l.countP Y + l.countP (fun i => M i && !Y i) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons]
      cases Y a <;> cases M a <;> simp <;> omega
  exact hgen (List.finRange n)

private theorem countFin_split_mask {n : Nat} (P M : Fin n -> Bool) :
    countFin (fun i => M i && P i) + countFin (fun i => !M i && P i) = countFin P := by
  dsimp only [countFin]
  have hgen : forall l : List (Fin n),
      l.countP (fun i => M i && P i) + l.countP (fun i => !M i && P i) = l.countP P := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons]
      cases M a <;> cases P a <;> simp <;> omega
  exact hgen (List.finRange n)

/-- **Example 2.2 (`Roy06`, p. 507):** when `2 * k <= n`, every model of `exactWeightModel n k`
(`H(n, k)`) is a `delta(k, k)`-model. -/
theorem example2_2_H_n_k {n k : Nat} (hn : 2 * k <= n) (X : BoolVec n)
    (hX : exactWeightModel n k X) :
    IsDeltaRSModel k k (exactWeightModel n k) X := by
  refine And.intro hX (fun B hB => ?_)
  let a := countFin (fun i => B i && X i)
  let b := countFin (fun i => B i && !X i)
  have hab : a + b = countFin B := by
    dsimp only [a, b, countFin]
    have hgen : forall l : List (Fin n),
        l.countP (fun i => B i && X i) + l.countP (fun i => B i && !X i) = l.countP B := by
      intro l; induction l with
      | nil => simp
      | cons u us ih => simp only [List.countP_cons]; cases B u <;> cases X u <;> simp <;> omega
    exact hgen (List.finRange n)
  let pOff : Fin n -> Bool := fun i => !B i && !X i
  let pOn : Fin n -> Bool := fun i => !B i && X i
  have ha_rem : countFin pOn + a = k := by
    have hsp := countFin_split_mask X B
    dsimp only [exactWeightModel, hammingWeight] at hX
    dsimp only [pOn, a]; omega
  have hb_rem : countFin pOff + b = n - k := by
    have hsp := countFin_split_mask (fun i => !X i) B
    have hcm := countFin_add_compl X
    dsimp only [exactWeightModel, hammingWeight] at hX
    dsimp only [pOff, b]; omega
  have ha_le : a <= countFin pOff := by omega
  have hb_le : b <= countFin pOn := by omega
  let L1 : List (Fin n) := ((List.finRange n).filter pOff).take a
  let L2 : List (Fin n) := ((List.finRange n).filter pOn).take b
  have hL1_len : L1.length = a := by
    dsimp only [L1]; rw [List.length_take]
    have hfl : ((List.finRange n).filter pOff).length = countFin pOff := by
      dsimp only [countFin]; rw [List.countP_eq_length_filter]
    rw [hfl]; exact Nat.min_eq_left ha_le
  have hL2_len : L2.length = b := by
    dsimp only [L2]; rw [List.length_take]
    have hfl : ((List.finRange n).filter pOn).length = countFin pOn := by
      dsimp only [countFin]; rw [List.countP_eq_length_filter]
    rw [hfl]; exact Nat.min_eq_left hb_le
  have hL1_mem : forall i : Fin n, Membership.mem L1 i -> B i = false /\ X i = false := by
    intro i hi
    have hm := (List.mem_filter.mp (List.mem_of_mem_take hi)).2
    dsimp only [pOff] at hm
    cases hBi : B i <;> cases hXi : X i <;> simp [hBi, hXi] at hm <;> exact And.intro rfl rfl
  have hL2_mem : forall i : Fin n, Membership.mem L2 i -> B i = false /\ X i = true := by
    intro i hi
    have hm := (List.mem_filter.mp (List.mem_of_mem_take hi)).2
    dsimp only [pOn] at hm
    cases hBi : B i <;> cases hXi : X i <;> simp [hBi, hXi] at hm <;> exact And.intro rfl rfl
  have hnd1 : L1.Nodup := ((List.nodup_finRange n).filter pOff).sublist (List.take_sublist _ _)
  have hnd2 : L2.Nodup := ((List.nodup_finRange n).filter pOn).sublist (List.take_sublist _ _)
  have hdisj12 : forall i : Fin n, Membership.mem L1 i -> Not (Membership.mem L2 i) := by
    intro i h1 h2; have hxf := (hL1_mem i h1).2; have hxt := (hL2_mem i h2).2
    rw [hxf] at hxt; cases hxt
  have hnd : (L1 ++ L2).Nodup := List.nodup_append.mpr (And.intro hnd1 (And.intro hnd2 (fun i h1 j h2 heq =>
    hdisj12 i h1 (by rw [heq]; exact h2))))
  let R : BoolMask n := fun i => (L1 ++ L2).contains i
  refine Exists.intro R (And.intro ?_ (And.intro ?_ ?_))
  . rw [countFin_contains_nodup hnd, List.length_append, hL1_len, hL2_len, hab]; exact hB
  . intro i hBi
    cases hRi : R i
    . rfl
    . have hm := contains_true_iff_mem.mp hRi
      rcases List.mem_append.mp hm with h1 | h2
      . rw [(hL1_mem i h1).1] at hBi; cases hBi
      . rw [(hL2_mem i h2).1] at hBi; cases hBi
  . let Y := flipMask X B
    have hY_wt : countFin Y + a = k + b := by
      have hs := countFin_flipMask_split X B
      dsimp only [exactWeightModel, hammingWeight] at hX
      dsimp only [Y, a, b]; omega
    have hRY_on : countFin (fun i => R i && Y i) = b := by
      have hcongr : (fun i => R i && Y i) = (fun i => L2.contains i) := funext fun i => by
        dsimp only [R, Y, flipMask]
        by_cases h2 : Membership.mem L2 i
        . have h2c : L2.contains i = true := contains_true_iff_mem.mpr h2
          have h12c : (L1 ++ L2).contains i = true :=
            contains_true_iff_mem.mpr (List.mem_append_right _ h2)
          have hp := hL2_mem i h2
          rw [h2c, h12c, hp.1, hp.2]; rfl
        . have h2c : L2.contains i = false := by
            cases hc : L2.contains i; rfl; exact absurd (contains_true_iff_mem.mp hc) h2
          rw [h2c]
          cases hc12 : (L1 ++ L2).contains i
          . rfl
          . rcases List.mem_append.mp (contains_true_iff_mem.mp hc12) with h1 | h2'
            . have hp := hL1_mem i h1; rw [hp.1, hp.2]; rfl
            . exact absurd h2' h2
      rw [hcongr, countFin_contains_nodup hnd2, hL2_len]
    have hRY_off : countFin (fun i => R i && !Y i) = a := by
      have hcongr : (fun i => R i && !Y i) = (fun i => L1.contains i) := funext fun i => by
        dsimp only [R, Y, flipMask]
        by_cases h1 : Membership.mem L1 i
        . have h1c : L1.contains i = true := contains_true_iff_mem.mpr h1
          have h12c : (L1 ++ L2).contains i = true :=
            contains_true_iff_mem.mpr (List.mem_append_left _ h1)
          have hp := hL1_mem i h1
          rw [h1c, h12c, hp.1, hp.2]; rfl
        . have h1c : L1.contains i = false := by
            cases hc : L1.contains i; rfl; exact absurd (contains_true_iff_mem.mp hc) h1
          rw [h1c]
          cases hc12 : (L1 ++ L2).contains i
          . rfl
          . rcases List.mem_append.mp (contains_true_iff_mem.mp hc12) with h1' | h2
            . exact absurd h1' h1
            . have hp := hL2_mem i h2; rw [hp.1, hp.2]; rfl
      rw [hcongr, countFin_contains_nodup hnd1, hL1_len]
    have hs2 := countFin_flipMask_split Y R
    dsimp only [exactWeightModel, hammingWeight]
    rw [hRY_on, hRY_off] at hs2
    dsimp only [Y] at hs2 hY_wt; omega

/-- Left variable `2*k` of pair `k : Fin m` in `2*m`-variable parity models. -/
def pairLeft {m : Nat} (k : Fin m) : Fin (2 * m) :=
  Fin.mk (2 * k.val) (by omega)

/-- Right variable `2*k + 1` of pair `k : Fin m` in `2*m`-variable parity models. -/
def pairRight {m : Nat} (k : Fin m) : Fin (2 * m) :=
  Fin.mk (2 * k.val + 1) (by omega)

/-- Twin partner of coordinate `i : Fin (2 * m)` within its pair `{2*k, 2*k+1}`. -/
def pairTwin {m : Nat} (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val % 2 = 0 then Fin.mk (i.val + 1) (by have := i.isLt; omega)
  else Fin.mk (i.val - 1) (by have := i.isLt; omega)

/-- `pairTwin i != i` for every coordinate `i : Fin (2 * m)`. -/
theorem pairTwin_ne {m : Nat} (i : Fin (2 * m)) : (pairTwin i != i) = true := by
  rw [bne_iff_ne]; intro heq
  have hv := congrArg Fin.val heq; dsimp only [pairTwin] at hv
  by_cases h : i.val % 2 = 0
  . simp only [h, dite_true] at hv; omega
  . simp only [h, dite_false] at hv; omega

/-- Every `i : Fin (2 * m)` is an involutive twin partner of `pairTwin i`. -/
theorem pairTwin_invol {m : Nat} (i : Fin (2 * m)) : pairTwin (pairTwin i) = i := by
  apply Fin.ext; dsimp only [pairTwin]
  by_cases h : i.val % 2 = 0
  . have h1 : Not ((i.val + 1) % 2 = 0) := by omega
    simp only [h, dite_true, h1, dite_false]; omega
  . have h1 : (i.val - 1) % 2 = 0 := by omega
    simp only [h, dite_false, h1, dite_true]; have hi := i.isLt; omega

private theorem pairTwin_pairLeft {m : Nat} (k : Fin m) :
    pairTwin (pairLeft k) = pairRight k := by
  dsimp only [pairTwin, pairLeft, pairRight]
  split
  . rfl
  . rename_i h; exfalso; omega

private theorem pairTwin_pairRight {m : Nat} (k : Fin m) :
    pairTwin (pairRight k) = pairLeft k := by
  dsimp only [pairTwin, pairLeft, pairRight]
  split
  . rename_i h; exfalso; omega
  . apply Fin.ext; simp

/-- Paired-equality model set `(v_0 = v_1) /\ ... /\ (v_{2m-2} = v_{2m-1})`. -/
def evenPairsModel (m : Nat) : ModelSet (2 * m) :=
  fun X => forall k : Fin m, X (pairLeft k) = X (pairRight k)

private theorem evenPairs_twin_eq {m : Nat} {X : BoolVec (2 * m)} (hX : evenPairsModel m X)
    (i : Fin (2 * m)) : X (pairTwin i) = X i := by
  let k : Fin m := Fin.mk (i.val / 2) (by omega)
  have hk := hX k
  dsimp only [pairTwin, pairLeft, pairRight]
  by_cases he : i.val % 2 = 0
  . have h1 : pairLeft k = i := Fin.ext (by dsimp only [pairLeft, k]; omega)
    have h2 : pairRight k = Fin.mk (i.val + 1) (by have := i.isLt; omega) :=
      Fin.ext (by dsimp only [pairRight, k]; omega)
    simp only [he, dite_true]; rw [h2.symm, hk.symm, h1]
  . have h1 : pairLeft k = Fin.mk (i.val - 1) (by have := i.isLt; omega) :=
      Fin.ext (by dsimp only [pairLeft, k]; omega)
    have h2 : pairRight k = i := Fin.ext (by dsimp only [pairRight, k]; omega)
    simp only [he, dite_false]; rw [h1.symm, hk, h2]

private theorem evenPairs_flip_pair {m : Nat} {X : BoolVec (2 * m)} (hX : evenPairsModel m X)
    (i : Fin (2 * m)) :
    evenPairsModel m (flipMask (flipMask X (singleMask i)) (singleMask (pairTwin i))) := by
  intro k
  have hk := hX k
  dsimp only [flipMask, singleMask]
  by_cases hiL : i = pairLeft k
  . subst hiL; rw [pairTwin_pairLeft]
    have hne : Not (pairLeft k = pairRight k) := by
      intro h; have hv := congrArg Fin.val h; dsimp only [pairLeft, pairRight] at hv; omega
    simp [hne, Ne.symm hne, hk]
  . by_cases hiR : i = pairRight k
    . subst hiR; rw [pairTwin_pairRight]
      have hne : Not (pairLeft k = pairRight k) := by
        intro h; have hv := congrArg Fin.val h; dsimp only [pairLeft, pairRight] at hv; omega
      simp [hne, Ne.symm hne, hk]
    . have htL : Not (pairTwin i = pairLeft k) := by
        intro h; apply hiR
        have hi2 := congrArg pairTwin h; rw [pairTwin_invol, pairTwin_pairLeft] at hi2; exact hi2
      have htR : Not (pairTwin i = pairRight k) := by
        intro h; apply hiL
        have hi2 := congrArg pairTwin h; rw [pairTwin_invol, pairTwin_pairRight] at hi2; exact hi2
      simp [Ne.symm hiL, Ne.symm hiR, Ne.symm htL, Ne.symm htR, hk]

/-- **Example 2.3 (Second Part, `Roy06` p. 508):** every model of `evenPairsModel m` is a
`delta*(1, 1)`-model (`IsDeltaStar 1 1`). -/
theorem example2_3_evenPairs_deltaStar (m : Nat) (X : BoolVec (2 * m))
    (hX : evenPairsModel m X) :
    IsDeltaStar 1 1 (evenPairsModel m) X := by
  refine (isDeltaStar_iff_exists_stableSet (evenPairsModel m) X).mpr ?_
  refine Exists.intro (evenPairsModel m) (And.intro (And.intro (fun _ h => h) ?_) hX)
  intro Y hY B hB
  cases (countFin_le_one_iff B).mp hB with
  | inl hB0 =>
    subst hB0
    exact Exists.intro (emptyMask (2 * m)) (And.intro (by simp)
      (And.intro (disjointMask_empty_left _) (by simpa using hY)))
  | inr hBi =>
    cases hBi with
    | intro i hBi =>
      subst hBi
      refine Exists.intro (singleMask (pairTwin i)) (And.intro ?_ (And.intro ?_ ?_))
      . rw [countFin_singleMask]; exact Nat.le_refl 1
      . exact (disjointMask_single_iff i (pairTwin i)).mpr (pairTwin_ne i)
      . exact evenPairs_flip_pair hY i

/-- `Example 2.3` model set: paired equality with total weight in `{0, 2, 4}`. -/
def ex23Model (m : Nat) : ModelSet (2 * m) :=
  fun X => evenPairsModel m X /\ (countFin X = 0 \/ countFin X = 2 \/ countFin X = 4)

private theorem ex23_pair_flip_weight {m : Nat} {X : BoolVec (2 * m)} (hX : evenPairsModel m X)
    (i : Fin (2 * m)) :
    evenPairsModel m (flipMask (flipMask X (singleMask i)) (singleMask (pairTwin i))) /\
      (X i = false ->
        countFin (flipMask (flipMask X (singleMask i)) (singleMask (pairTwin i))) = countFin X + 2) /\
      (X i = true ->
        countFin (flipMask (flipMask X (singleMask i)) (singleMask (pairTwin i))) + 2 = countFin X) := by
  have hY_ev := evenPairs_flip_pair hX i
  have hwt_twin : X (pairTwin i) = X i := evenPairs_twin_eq hX i
  let Y1 := flipMask X (singleMask i)
  have hcount_single : forall (Z : BoolVec (2 * m)) (j : Fin (2 * m)),
      (Z j = false ->
        countFin (fun x => singleMask j x && Z x) = 0 /\
        countFin (fun x => singleMask j x && !Z x) = 1) /\
      (Z j = true ->
        countFin (fun x => singleMask j x && Z x) = 1 /\
        countFin (fun x => singleMask j x && !Z x) = 0) := by
    intro Z j
    constructor
    . intro hZf
      have c1 : (fun x => singleMask j x && Z x) = emptyMask (2 * m) := funext fun x => by
        dsimp only [singleMask, emptyMask]
        by_cases hxj : x = j
        . subst hxj; simp [hZf]
        . simp [hxj]
      have c2 : (fun x => singleMask j x && !Z x) = singleMask j := funext fun x => by
        dsimp only [singleMask]
        by_cases hxj : x = j
        . subst hxj; simp [hZf]
        . simp [hxj]
      rw [c1, c2, countFin_emptyMask, countFin_singleMask]; exact And.intro rfl rfl
    . intro hZt
      have c1 : (fun x => singleMask j x && Z x) = singleMask j := funext fun x => by
        dsimp only [singleMask]
        by_cases hxj : x = j
        . subst hxj; simp [hZt]
        . simp [hxj]
      have c2 : (fun x => singleMask j x && !Z x) = emptyMask (2 * m) := funext fun x => by
        dsimp only [singleMask, emptyMask]
        by_cases hxj : x = j
        . subst hxj; simp [hZt]
        . simp [hxj]
      rw [c1, c2, countFin_emptyMask, countFin_singleMask]; exact And.intro rfl rfl
  have hs1 := countFin_flipMask_split X (singleMask i)
  have hs2 := countFin_flipMask_split Y1 (singleMask (pairTwin i))
  have hne : Not (pairTwin i = i) := bne_iff_ne.mp (pairTwin_ne i)
  have hY1_t : Y1 (pairTwin i) = X i := by
    dsimp only [Y1, flipMask, singleMask]; simp [hne, hwt_twin]
  refine And.intro hY_ev (And.intro ?_ ?_)
  . intro hXf
    have s1 := (hcount_single X i).1 hXf
    have s2 := (hcount_single Y1 (pairTwin i)).1 (hY1_t.trans hXf)
    rw [s1.1, s1.2] at hs1; rw [s2.1, s2.2] at hs2
    dsimp only [Y1] at hs2; omega
  . intro hXt
    have s1 := (hcount_single X i).2 hXt
    have s2 := (hcount_single Y1 (pairTwin i)).2 (hY1_t.trans hXt)
    rw [s1.1, s1.2] at hs1; rw [s2.1, s2.2] at hs2
    dsimp only [Y1] at hs2; omega

private theorem ex23_unique_twin_repair {m : Nat} {X : BoolVec (2 * m)}
    (hX : evenPairsModel m X) (i : Fin (2 * m)) {R : BoolMask (2 * m)}
    (hR : countFin R <= 1) (hdisj : DisjointMask (singleMask i) R)
    (hY : evenPairsModel m (flipMask (flipMask X (singleMask i)) R)) :
    R = singleMask (pairTwin i) := by
  let Y := flipMask (flipMask X (singleMask i)) R
  have hL : Y i = !(X i) := (disjointMask_iff_kept_flipped X (singleMask i) R).mp hdisj i (by simp [singleMask])
  have htwin : Y (pairTwin i) = !(X (pairTwin i)) := by
    have hXt : X (pairTwin i) = X i := evenPairs_twin_eq hX i
    have hYt : Y (pairTwin i) = Y i := evenPairs_twin_eq hY i
    rw [hYt, hXt]; exact hL
  cases (countFin_le_one_iff R).mp hR with
  | inl hR0 =>
    subst hR0
    have hne : Not (pairTwin i = i) := bne_iff_ne.mp (pairTwin_ne i)
    dsimp only [Y, flipMask, emptyMask, singleMask] at htwin
    simp [hne] at htwin
  | inr hRj =>
    cases hRj with
    | intro j hRj =>
      subst hRj
      by_cases hjt : j = pairTwin i
      . subst hjt; rfl
      . exfalso
        have hne : Not (pairTwin i = i) := bne_iff_ne.mp (pairTwin_ne i)
        dsimp only [Y, flipMask, singleMask] at htwin
        simp [hne, Ne.symm hjt] at htwin

/-- **Example 2.3 (`Roy06`, p. 507-508):** for even `n = 2 * m >= 6` (`m >= 3`),
`0^n` is a `delta^2(1, 1)`-model of `ex23Model m`, yet is neither a `delta^3(1, 1)`-model
nor a `delta*(1, 1)`-model. -/
theorem example2_3_degree_separation {m : Nat} (hm : 3 <= m) :
    IsDeltaK 1 1 2 (ex23Model m) (allZeros (2 * m)) /\
      Not (IsDeltaK 1 1 3 (ex23Model m) (allZeros (2 * m))) /\
      Not (IsDeltaStar 1 1 (ex23Model m) (allZeros (2 * m))) := by
  have hle2_d1 : forall X : BoolVec (2 * m), evenPairsModel m X ->
      (countFin X = 0 \/ countFin X = 2) ->
      IsDeltaK 1 1 1 (ex23Model m) X := by
    intro X hX hwt
    refine And.intro (And.intro hX (by cases hwt with | inl h => simp [h] | inr h => simp [h]))
      (fun B hB => ?_)
    cases (countFin_le_one_iff B).mp hB with
    | inl hB0 =>
      subst hB0
      exact Exists.intro (emptyMask (2 * m)) (And.intro (by simp)
        (And.intro (disjointMask_empty_left _) (by
          rw [flipMask_emptyMask, flipMask_emptyMask]
          exact And.intro hX (by cases hwt with | inl h => simp [h] | inr h => simp [h]))))
    | inr hBi =>
      cases hBi with
      | intro i hBi =>
        subst hBi
        have hpf := ex23_pair_flip_weight hX i
        refine Exists.intro (singleMask (pairTwin i)) (And.intro
          (by rw [countFin_singleMask]; exact Nat.le_refl 1)
          (And.intro ((disjointMask_single_iff i (pairTwin i)).mpr (pairTwin_ne i))
            (And.intro hpf.1 ?_)))
        cases hXi : X i
        . have h2 := hpf.2.1 hXi; cases hwt with | inl h => omega | inr h => omega
        . have h2 := hpf.2.2 hXi; cases hwt with | inl h => omega | inr h => omega
  have h0_ev : evenPairsModel m (allZeros (2 * m)) := fun _ => rfl
  have h0_wt : countFin (allZeros (2 * m)) = 0 := countFin_emptyMask (2 * m)
  have hd2 : IsDeltaK 1 1 2 (ex23Model m) (allZeros (2 * m)) := by
    refine And.intro (hle2_d1 (allZeros (2 * m)) h0_ev (Or.inl h0_wt)) (fun B hB => ?_)
    cases (countFin_le_one_iff B).mp hB with
    | inl hB0 =>
      subst hB0
      exact Exists.intro (emptyMask (2 * m)) (And.intro (by simp)
        (And.intro (disjointMask_empty_left _)
          (by simpa using hle2_d1 (allZeros (2 * m)) h0_ev (Or.inl h0_wt))))
    | inr hBi =>
      cases hBi with
      | intro i hBi =>
        subst hBi
        have hpf := ex23_pair_flip_weight h0_ev i
        have hYwt : countFin (flipMask (flipMask (allZeros (2 * m)) (singleMask i))
            (singleMask (pairTwin i))) = 2 := by
          rw [hpf.2.1 rfl, h0_wt]
        exact Exists.intro (singleMask (pairTwin i)) (And.intro
          (by rw [countFin_singleMask]; exact Nat.le_refl 1)
          (And.intro ((disjointMask_single_iff i (pairTwin i)).mpr (pairTwin_ne i))
            (hle2_d1 _ hpf.1 (Or.inr hYwt))))
  have hnot_d3 : Not (IsDeltaK 1 1 3 (ex23Model m) (allZeros (2 * m))) := by
    intro hd3
    let i0 : Fin (2 * m) := pairLeft (Fin.mk 0 (by omega))
    let i1 : Fin (2 * m) := pairLeft (Fin.mk 1 (by omega))
    let i2 : Fin (2 * m) := pairLeft (Fin.mk 2 (by omega))
    match hd3.2 (singleMask i0) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
    | Exists.intro R1 (And.intro hR1 (And.intro hdisj1 hX1_k2)) =>
      have hR1_eq : R1 = singleMask (pairTwin i0) :=
        ex23_unique_twin_repair h0_ev i0 hR1 hdisj1 hX1_k2.1.1.1
      rw [hR1_eq] at hX1_k2
      let X1 := flipMask (flipMask (allZeros (2 * m)) (singleMask i0)) (singleMask (pairTwin i0))
      have hX1_ev : evenPairsModel m X1 := hX1_k2.1.1.1
      have hX1_wt : countFin X1 = 2 := by
        have := (ex23_pair_flip_weight h0_ev i0).2.1 rfl; dsimp only [X1]; rw [this, h0_wt]
      have hX1_i1 : X1 i1 = false := by
        dsimp only [X1, flipMask, singleMask, allZeros, pairTwin, pairLeft, i0, i1]
        have h01 : Not ((Fin.mk 2 (by omega) : Fin (2 * m)) = Fin.mk 0 (by omega)) := by
          simp [Fin.ext_iff]
        have h11 : Not ((Fin.mk 2 (by omega) : Fin (2 * m)) = Fin.mk 1 (by omega)) := by
          simp [Fin.ext_iff]
        simp [h01, h11]
      match hX1_k2.2 (singleMask i1) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
      | Exists.intro R2 (And.intro hR2 (And.intro hdisj2 hX2_k1)) =>
        have hR2_eq : R2 = singleMask (pairTwin i1) :=
          ex23_unique_twin_repair hX1_ev i1 hR2 hdisj2 hX2_k1.1.1
        rw [hR2_eq] at hX2_k1
        let X2 := flipMask (flipMask X1 (singleMask i1)) (singleMask (pairTwin i1))
        have hX2_ev : evenPairsModel m X2 := hX2_k1.1.1
        have hX2_wt : countFin X2 = 4 := by
          have := (ex23_pair_flip_weight hX1_ev i1).2.1 hX1_i1; dsimp only [X2]; rw [this, hX1_wt]
        have hX2_i2 : X2 i2 = false := by
          dsimp only [X2, X1, flipMask, singleMask, allZeros, pairTwin, pairLeft, i0, i1, i2]
          have hn0 : Not ((Fin.mk 4 (by omega) : Fin (2 * m)) = Fin.mk 0 (by omega)) := by
            simp [Fin.ext_iff]
          have hn1 : Not ((Fin.mk 4 (by omega) : Fin (2 * m)) = Fin.mk 1 (by omega)) := by
            simp [Fin.ext_iff]
          have hn2 : Not ((Fin.mk 4 (by omega) : Fin (2 * m)) = Fin.mk 2 (by omega)) := by
            simp [Fin.ext_iff]
          have hn3 : Not ((Fin.mk 4 (by omega) : Fin (2 * m)) = Fin.mk 3 (by omega)) := by
            simp [Fin.ext_iff]
          simp [hn0, hn1, hn2, hn3]
        match hX2_k1.2 (singleMask i2) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
        | Exists.intro R3 (And.intro hR3 (And.intro hdisj3 hX3_m)) =>
          have hR3_eq : R3 = singleMask (pairTwin i2) :=
            ex23_unique_twin_repair hX2_ev i2 hR3 hdisj3 hX3_m.1
          rw [hR3_eq] at hX3_m
          have hX3_wt :
              countFin (flipMask (flipMask X2 (singleMask i2)) (singleMask (pairTwin i2))) = 6 := by
            have := (ex23_pair_flip_weight hX2_ev i2).2.1 hX2_i2; rw [this, hX2_wt]
          dsimp only [ex23Model] at hX3_m
          have hX3_w := hX3_m.2
          change countFin (flipMask (flipMask X2 (singleMask i2)) (singleMask (pairTwin i2))) = 0 \/
            countFin (flipMask (flipMask X2 (singleMask i2)) (singleMask (pairTwin i2))) = 2 \/
            countFin (flipMask (flipMask X2 (singleMask i2)) (singleMask (pairTwin i2))) = 4 at hX3_w
          rw [hX3_wt] at hX3_w
          rcases hX3_w with h | h | h <;> cases h
  exact And.intro hd2 (And.intro hnot_d3 (fun hstar => hnot_d3 (hstar 3)))

/-! ## Section 3: General SAT Fault-Tolerance Complexity (`Theorems 3.1-3.3`) -/

/-- Clausewise disjunction `phi \/ v_n` adding fresh variable `Fin.last n` positively to every
clause of `phi : CNF n` (Ginsberg-Parkes-Roy 1998 reduction). -/
def liftOrPosFreshVar {n : Nat} (phi : CNF n) : CNF (n + 1) :=
  phi.map fun c =>
    { pos := Fin.last n :: c.pos.map Fin.castSucc, neg := c.neg.map Fin.castSucc }

private theorem castSucc_inj {n : Nat} : Function.Injective (Fin.castSucc : Fin n -> Fin (n + 1)) :=
  fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

private theorem castSucc_ne_last {n : Nat} (i : Fin n) : Not (i.castSucc = Fin.last n) := by
  intro h; have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega

private theorem castSucc_map_nodup {n : Nat} :
    forall {l : List (Fin n)}, l.Nodup -> (l.map (Fin.castSucc : Fin n -> Fin (n + 1))).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hl => by
    have hcons := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr (And.intro ?_ (castSucc_map_nodup hcons.2))
    intro hm
    match List.mem_map.mp hm with
    | Exists.intro b (And.intro hb heq) =>
      rw [(castSucc_inj heq).symm] at hcons
      exact hcons.1 hb

/-- `liftOrPosFreshVar` preserves clause count (`phi.length`). -/
@[simp] theorem liftOrPosFreshVar_length {n : Nat} (phi : CNF n) :
    (liftOrPosFreshVar phi).length = phi.length :=
  List.length_map ..

/-- `liftOrPosFreshVar` preserves well-formedness (`CNF.WF`). -/
theorem liftOrPosFreshVar_WF {n : Nat} {phi : CNF n} (hwf : phi.WF) :
    (liftOrPosFreshVar phi).WF := by
  intro c' hc'
  match List.mem_map.mp hc' with
  | Exists.intro c (And.intro hc heqc) =>
    subst heqc
    have hcw := hwf c hc
    refine And.intro (List.nodup_cons.mpr (And.intro ?_ (castSucc_map_nodup hcw.1)))
      (And.intro (castSucc_map_nodup hcw.2.1) ?_)
    . intro hm
      match List.mem_map.mp hm with
      | Exists.intro j (And.intro _ heq) => exact castSucc_ne_last j heq
    . intro z hzp hzn
      match List.mem_map.mp hzn with
      | Exists.intro j (And.intro hjn heqn) =>
        cases List.mem_cons.mp hzp with
        | inl heql => exact castSucc_ne_last j (heqn.trans heql)
        | inr hzm =>
          match List.mem_map.mp hzm with
          | Exists.intro i (And.intro hip heqp) =>
            have hij : i = j := castSucc_inj (heqp.trans heqn.symm)
            subst hij
            exact hcw.2.2 i hip hjn

/-- Setting `v_n = true` satisfies `liftOrPosFreshVar phi` under any prefix values. -/
theorem liftOrPosFreshVar_eval_true {n : Nat} (phi : CNF n) {X : BoolVec (n + 1)}
    (hlast : X (Fin.last n) = true) :
    (liftOrPosFreshVar phi).eval X = true := by
  dsimp only [liftOrPosFreshVar, CNF.eval]
  rw [List.all_eq_true]
  intro c' hc'
  match List.mem_map.mp hc' with
  | Exists.intro c (And.intro _ heqc) =>
    subst heqc
    exact HClause.eval_eq_true_iff.mpr (Or.inl (Exists.intro (Fin.last n)
      (And.intro List.mem_cons_self hlast)))

/-- Setting `v_n = false` evaluates `liftOrPosFreshVar phi` identically to `phi` on the prefix. -/
theorem liftOrPosFreshVar_eval_false {n : Nat} (phi : CNF n) {X : BoolVec (n + 1)}
    (hlast : X (Fin.last n) = false) :
    (liftOrPosFreshVar phi).eval X = phi.eval (fun i => X i.castSucc) := by
  dsimp only [liftOrPosFreshVar, CNF.eval]
  induction phi with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, ih]
    congr 1
    let cp : HClause (n + 1) :=
      { pos := Fin.last n :: c.pos.map Fin.castSucc, neg := c.neg.map Fin.castSucc }
    cases hc1 : cp.eval X <;> cases hc2 : c.eval (fun i => X i.castSucc)
    . rfl
    . exfalso
      have hbt : cp.eval X = true := by
        apply HClause.eval_eq_true_iff.mpr
        cases HClause.eval_eq_true_iff.mp hc2 with
        | inl hp =>
          cases hp with
          | intro i hi =>
            exact Or.inl (Exists.intro i.castSucc
              (And.intro (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro i (And.intro hi.1 rfl)))) hi.2))
        | inr hn =>
          cases hn with
          | intro i hi =>
            exact Or.inr (Exists.intro i.castSucc
              (And.intro (List.mem_map.mpr (Exists.intro i (And.intro hi.1 rfl))) hi.2))
      rw [hc1] at hbt; cases hbt
    . exfalso
      have hct : c.eval (fun i => X i.castSucc) = true := by
        apply HClause.eval_eq_true_iff.mpr
        cases HClause.eval_eq_true_iff.mp hc1 with
        | inl hp =>
          cases hp with
          | intro z hz =>
            cases List.mem_cons.mp hz.1 with
            | inl heq => rw [heq, hlast] at hz; cases hz.2
            | inr hz' =>
              match List.mem_map.mp hz' with
              | Exists.intro i (And.intro hi heqi) =>
                exact Or.inl (Exists.intro i (And.intro hi (by rw [heqi]; exact hz.2)))
        | inr hn =>
          cases hn with
          | intro z hz =>
            match List.mem_map.mp hz.1 with
            | Exists.intro i (And.intro hi heqi) =>
              exact Or.inr (Exists.intro i (And.intro hi (by rw [heqi]; exact hz.2)))
      rw [hc2] at hct; cases hct
    . rfl

/-- Extend assignment `X : BoolVec n` by setting the fresh variable `Fin.last n` to `b`. -/
def extendBoolVec {n : Nat} (X : BoolVec n) (b : Bool) : BoolVec (n + 1) :=
  fun z => if h : z.val < n then X (Fin.mk z.val h) else b

/-- Prefix projection of `extendBoolVec X b` recovers `X`. -/
theorem extendBoolVec_castSucc {n : Nat} (X : BoolVec n) (b : Bool) (i : Fin n) :
    extendBoolVec X b i.castSucc = X i := by
  dsimp only [extendBoolVec, Fin.castSucc]
  have hlt : i.val < n := i.isLt
  simp [hlt]

/-- Last coordinate of `extendBoolVec X b` equals `b`. -/
@[simp] theorem extendBoolVec_last {n : Nat} (X : BoolVec n) (b : Bool) :
    extendBoolVec X b (Fin.last n) = b := by
  dsimp only [extendBoolVec, Fin.last]
  have hlt : Not (n < n) := Nat.lt_irrefl n
  simp [hlt]

private theorem extendBoolVec_eq_of_lt {n : Nat} (X : BoolVec n) (b1 b2 : Bool)
    {z : Fin (n + 1)} (hz : z.val < n) :
    extendBoolVec X b1 z = extendBoolVec X b2 z := by
  dsimp only [extendBoolVec]; simp [hz]

private theorem freshVar_deltaRS_iff {n r s : Nat} (hr : 1 <= r) (hs : 1 <= s)
    (psi : CNF (n + 1)) (phi : CNF n) (passVal : Bool)
    (hpass : forall {Z : BoolVec (n + 1)}, Z (Fin.last n) = passVal -> psi.eval Z = true)
    (hcheck : forall {Z : BoolVec (n + 1)}, Z (Fin.last n) = !passVal ->
      psi.eval Z = phi.eval (fun i => Z i.castSucc)) :
    IsSat phi <-> Exists fun Y : BoolVec (n + 1) => IsDeltaRSModel r s (modOf psi) Y := by
  constructor
  . intro hsat
    cases hsat with
    | intro X hX =>
      refine Exists.intro (extendBoolVec X (!passVal)) (And.intro ?_ (fun B _ => ?_))
      . dsimp only [modOf]
        rw [hcheck (extendBoolVec_last X (!passVal))]
        have heq : (fun i : Fin n => extendBoolVec X (!passVal) i.castSucc) = X :=
          funext (extendBoolVec_castSucc X (!passVal))
        rw [heq]; exact hX
      . by_cases hlast : B (Fin.last n) = true
        . refine Exists.intro (emptyMask (n + 1)) (And.intro (by simp)
            (And.intro (disjointMask_empty_right _) ?_))
          dsimp only [modOf]
          apply hpass
          dsimp only [flipMask, emptyMask]
          rw [extendBoolVec_last, hlast]
          cases passVal <;> rfl
        . have hbf : B (Fin.last n) = false := by
            cases hb : B (Fin.last n); rfl; exact absurd hb hlast
          refine Exists.intro (singleMask (Fin.last n)) (And.intro ?_ (And.intro ?_ ?_))
          . rw [countFin_singleMask]; exact hs
          . intro i hBi
            dsimp only [singleMask]
            by_cases heq : i = Fin.last n
            . subst heq; rw [hbf] at hBi; cases hBi
            . exact decide_eq_false heq
          . dsimp only [modOf]
            apply hpass
            dsimp only [flipMask, singleMask]
            rw [extendBoolVec_last, hbf]
            cases passVal <;> simp
  . intro hsat
    cases hsat with
    | intro Y hY =>
      by_cases hlast : Y (Fin.last n) = !passVal
      . have hev := hY.1
        dsimp only [modOf] at hev
        rw [hcheck hlast] at hev
        exact Exists.intro (fun i => Y i.castSucc) hev
      . have hYp : Y (Fin.last n) = passVal := by
          cases hb : Y (Fin.last n) <;> cases hp : passVal <;> simp_all
        have hB : countFin (singleMask (Fin.last n)) <= r := by
          rw [countFin_singleMask]; exact hr
        match hY.2 (singleMask (Fin.last n)) hB with
        | Exists.intro R (And.intro _ (And.intro hdisj hMR)) =>
          have hkeep : flipMask (flipMask Y (singleMask (Fin.last n))) R (Fin.last n) = !passVal := by
            have hk := (disjointMask_iff_kept_flipped Y (singleMask (Fin.last n)) R).mp hdisj
              (Fin.last n) (by simp [singleMask])
            rw [hk, hYp]
          dsimp only [modOf] at hMR
          rw [hcheck hkeep] at hMR
          exact Exists.intro _ hMR

private theorem freshVar_exists_deltaStar {n : Nat}
    (psi : CNF (n + 1)) (phi : CNF n) (passVal : Bool)
    (hpass : forall {Z : BoolVec (n + 1)}, Z (Fin.last n) = passVal -> psi.eval Z = true)
    (hcheck : forall {Z : BoolVec (n + 1)}, Z (Fin.last n) = !passVal ->
      psi.eval Z = phi.eval (fun i => Z i.castSucc))
    (X : BoolVec n) (hX : phi.eval X = true) :
    Exists fun Y : BoolVec (n + 1) => IsDeltaStar 1 1 (modOf psi) Y := by
  let Y := extendBoolVec X (!passVal)
  let Yalt := extendBoolVec X passVal
  let Yi : Fin n -> BoolVec (n + 1) := fun i => flipMask Yalt (singleMask i.castSucc)
  let S : ModelSet (n + 1) := fun Z =>
    Z = Y \/ (n = 0 /\ Z = Yalt) \/ Exists fun i : Fin n => Z = Yi i
  have hSY : S Y := Or.inl rfl
  have hSt : IsStableSet 1 1 (modOf psi) S := by
    refine And.intro ?_ ?_
    . intro Z hZS
      cases hZS with
      | inl heq =>
        subst heq
        dsimp only [modOf]
        rw [hcheck (extendBoolVec_last X (!passVal))]
        have heq' : (fun i : Fin n => Y i.castSucc) = X :=
          funext (extendBoolVec_castSucc X (!passVal))
        rw [heq']; exact hX
      | inr h2 =>
        cases h2 with
        | inl h0 =>
          have heq := h0.2
          subst heq
          exact hpass (extendBoolVec_last X passVal)
        | inr h3 =>
          cases h3 with
          | intro i heq =>
            subst heq
            apply hpass
            dsimp only [Yi, flipMask, singleMask]
            rw [decide_eq_false (Ne.symm (castSucc_ne_last i)), Bool.xor_false]
            exact extendBoolVec_last X passVal
    . intro Z hZS B hB
      cases (countFin_le_one_iff B).mp hB with
      | inl hB0 =>
        subst hB0
        exact Exists.intro (emptyMask (n + 1)) (And.intro (by simp)
          (And.intro (disjointMask_empty_left _) (by simpa using hZS)))
      | inr hB1 =>
        cases hB1 with
        | intro b hBb =>
          subst hBb
          cases hZS with
          | inl hZY =>
            subst hZY
            by_cases hbl : b = Fin.last n
            . subst hbl
              by_cases hn0 : n = 0
              . refine Exists.intro (emptyMask (n + 1)) (And.intro (by simp)
                  (And.intro (disjointMask_empty_right _) ?_))
                have heq : flipMask (flipMask Y (singleMask (Fin.last n)))
                    (emptyMask (n + 1)) = Yalt := by
                  funext z; dsimp only [flipMask, emptyMask, singleMask, Y, Yalt]
                  have hz : z = Fin.last n := Fin.ext (by have := z.isLt; omega)
                  rw [hz, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl, Bool.xor_false]
                  cases passVal <;> rfl
                rw [heq]; exact Or.inr (Or.inl (And.intro hn0 rfl))
              . have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
                let i0 : Fin n := Fin.mk 0 hnpos
                refine Exists.intro (singleMask i0.castSucc) (And.intro
                  (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                  (And.intro ((disjointMask_single_iff (Fin.last n) i0.castSucc).mpr
                    (bne_iff_ne.mpr (castSucc_ne_last i0))) ?_))
                have heq : flipMask (flipMask Y (singleMask (Fin.last n)))
                    (singleMask i0.castSucc) = Yi i0 := by
                  funext z; dsimp only [Yi, flipMask, singleMask, Y, Yalt]
                  by_cases hzn : z = Fin.last n
                  . rw [hzn, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl,
                      decide_eq_false (Ne.symm (castSucc_ne_last i0)), Bool.xor_false]
                    cases passVal <;> rfl
                  . have hlt : z.val < n := by
                      have := z.isLt; have hne : Not (z.val = n) := fun h => hzn (Fin.ext h); omega
                    rw [extendBoolVec_eq_of_lt X (!passVal) passVal hlt,
                      decide_eq_false hzn, Bool.xor_false]
                rw [heq]; exact Or.inr (Or.inr (Exists.intro i0 rfl))
            . have hblt : b.val < n := by
                have := b.isLt; have hne : Not (b.val = n) := fun h => hbl (Fin.ext h); omega
              let ib : Fin n := Fin.mk b.val hblt
              have hbc : b = ib.castSucc := Fin.ext rfl
              rw [hbc]
              refine Exists.intro (singleMask (Fin.last n)) (And.intro
                (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                (And.intro ((disjointMask_single_iff ib.castSucc (Fin.last n)).mpr
                  (bne_iff_ne.mpr (fun h => castSucc_ne_last ib h.symm))) ?_))
              have heq : flipMask (flipMask Y (singleMask ib.castSucc)) (singleMask (Fin.last n)) =
                  Yi ib := by
                funext z; dsimp only [Yi, flipMask, singleMask, Y, Yalt]
                by_cases hzn : z = Fin.last n
                . rw [hzn, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl,
                    decide_eq_false (Ne.symm (castSucc_ne_last ib)), Bool.xor_false]
                  cases passVal <;> rfl
                . have hlt : z.val < n := by
                    have := z.isLt; have hne : Not (z.val = n) := fun h => hzn (Fin.ext h); omega
                  rw [extendBoolVec_eq_of_lt X (!passVal) passVal hlt,
                    decide_eq_false hzn, Bool.xor_false]
              rw [heq]; exact Or.inr (Or.inr (Exists.intro ib rfl))
          | inr h2 =>
            cases h2 with
            | inl h0 =>
              have hZY := h0.2
              subst hZY
              have hb0 : b = Fin.last n := Fin.ext (by have := b.isLt; omega)
              rw [hb0]
              refine Exists.intro (emptyMask (n + 1)) (And.intro (by simp)
                (And.intro (disjointMask_empty_right _) ?_))
              have heq : flipMask (flipMask Yalt (singleMask (Fin.last n)))
                  (emptyMask (n + 1)) = Y := by
                funext z; dsimp only [flipMask, emptyMask, singleMask, Y, Yalt]
                have hz : z = Fin.last n := Fin.ext (by have := z.isLt; omega)
                rw [hz, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl, Bool.xor_false]
                cases passVal <;> rfl
              rw [heq]; exact Or.inl rfl
            | inr h3 =>
              cases h3 with
              | intro i hZY =>
                subst hZY
                by_cases hbl : b = Fin.last n
                . subst hbl
                  refine Exists.intro (singleMask i.castSucc) (And.intro
                    (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                    (And.intro ((disjointMask_single_iff (Fin.last n) i.castSucc).mpr
                      (bne_iff_ne.mpr (castSucc_ne_last i))) ?_))
                  have heq : flipMask (flipMask (Yi i) (singleMask (Fin.last n)))
                      (singleMask i.castSucc) = Y := by
                    funext z; dsimp only [Yi, flipMask, singleMask, Y, Yalt]
                    by_cases hzn : z = Fin.last n
                    . rw [hzn, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl,
                        decide_eq_false (Ne.symm (castSucc_ne_last i)), Bool.xor_false]
                      cases passVal <;> rfl
                    . have hlt : z.val < n := by
                        have := z.isLt; have hne : Not (z.val = n) := fun h => hzn (Fin.ext h); omega
                      rw [extendBoolVec_eq_of_lt X passVal (!passVal) hlt,
                        decide_eq_false hzn, Bool.xor_false]
                      cases extendBoolVec X (!passVal) z <;> cases decide (z = i.castSucc) <;> rfl
                  rw [heq]; exact Or.inl rfl
                . by_cases hbi : b = i.castSucc
                  . subst hbi
                    refine Exists.intro (singleMask (Fin.last n)) (And.intro
                      (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                      (And.intro ((disjointMask_single_iff i.castSucc (Fin.last n)).mpr
                        (bne_iff_ne.mpr (fun h => castSucc_ne_last i h.symm))) ?_))
                    have heq : flipMask (flipMask (Yi i) (singleMask i.castSucc))
                        (singleMask (Fin.last n)) = Y := by
                      funext z; dsimp only [Yi, flipMask, singleMask, Y, Yalt]
                      by_cases hzn : z = Fin.last n
                      . rw [hzn, extendBoolVec_last, extendBoolVec_last, decide_eq_true rfl,
                          decide_eq_false (Ne.symm (castSucc_ne_last i)), Bool.xor_false]
                        cases passVal <;> rfl
                      . have hlt : z.val < n := by
                          have := z.isLt; have hne : Not (z.val = n) := fun h => hzn (Fin.ext h); omega
                        rw [extendBoolVec_eq_of_lt X passVal (!passVal) hlt,
                          decide_eq_false hzn, Bool.xor_false]
                        cases extendBoolVec X (!passVal) z <;> cases decide (z = i.castSucc) <;> rfl
                    rw [heq]; exact Or.inl rfl
                  . have hblt : b.val < n := by
                      have := b.isLt; have hne : Not (b.val = n) := fun h => hbl (Fin.ext h); omega
                    let jb : Fin n := Fin.mk b.val hblt
                    have hbc : b = jb.castSucc := Fin.ext rfl
                    rw [hbc]
                    refine Exists.intro (singleMask i.castSucc) (And.intro
                      (by rw [countFin_singleMask]; exact Nat.le_refl 1)
                      (And.intro ((disjointMask_single_iff jb.castSucc i.castSucc).mpr
                        (bne_iff_ne.mpr (fun h => hbi h.symm))) ?_))
                    have heq : flipMask (flipMask (Yi i) (singleMask jb.castSucc))
                        (singleMask i.castSucc) = Yi jb := by
                      funext z; dsimp only [Yi, flipMask, singleMask]
                      cases Yalt z <;> cases decide (z = i.castSucc) <;>
                        cases decide (z = jb.castSucc) <;> rfl
                    rw [heq]; exact Or.inr (Or.inr (Exists.intro jb rfl))
  exact Exists.intro Y ((isDeltaStar_iff_exists_stableSet _ Y).mpr (Exists.intro S (And.intro hSt hSY)))

/-- **Theorem 3.1 (`Ginsberg-Parkes-Roy 1998`, inline proof):** for all `r >= 1` and `s >= 1`,
`phi` is satisfiable iff `liftOrPosFreshVar phi` has a `delta(r, s)`-model. -/
theorem theorem3_1_ginsberg98_reduction {n r s : Nat} (hr : 1 <= r) (hs : 1 <= s)
    (phi : CNF n) :
    IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
      IsDeltaRSModel r s (modOf (liftOrPosFreshVar phi)) X :=
  freshVar_deltaRS_iff hr hs (liftOrPosFreshVar phi) phi true
    (fun h => liftOrPosFreshVar_eval_true phi h)
    (fun h => liftOrPosFreshVar_eval_false phi h)

/-- **Theorem 3.2 (`Roy06`, p. 509):** `delta*-SAT` belongs to `NEXP` (witnessed by a
stable-set list of size `<= 2^n` checked by `checkStableSetBool`) and is `NP`-hard via
the polynomial-time Karp reduction `liftOrPosFreshVar`. -/
theorem theorem3_2_deltaStar_in_NEXP_and_NPHard {n : Nat} (phi : CNF n) :
    (forall X : BoolVec n, IsDeltaStar 1 1 (modOf phi) X <->
      Exists fun L : List (BoolVec n) =>
        L.length <= 2 ^ n /\ Membership.mem L X /\
          checkStableSetBool 1 1 phi.eval L = true) /\
    (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
      IsDeltaStar 1 1 (modOf (liftOrPosFreshVar phi)) X) := by
  refine And.intro (fun X => isDeltaStar_iff_exists_stableList phi.eval X) (Iff.intro ?_ ?_)
  . intro hsat
    cases hsat with
    | intro X hX =>
      exact freshVar_exists_deltaStar (liftOrPosFreshVar phi) phi true
        (fun h => liftOrPosFreshVar_eval_true phi h)
        (fun h => liftOrPosFreshVar_eval_false phi h) X hX
  . intro hsat
    cases hsat with
    | intro X hX =>
      exact (theorem3_1_ginsberg98_reduction (Nat.le_refl 1) (Nat.le_refl 1) phi).mpr
        (Exists.intro X ((isDeltaK_one_iff 1 1 _ X).mp (hX 1)))

/-- **Theorem 3.3 (`Roy06`, p. 509):** for every fixed `k >= 0`, `delta^k(1, 1)-SAT` is
`NP`-complete: `checkDeltaKBool` verifies `delta^k` in polynomial time
(`deltaKCheckSteps n phi.length 1 1 k`), and for `k >= 1`, `SAT` Karp-reduces via
`liftOrPosFreshVar` (with `k = 0` reducing directly to `SAT`). -/
theorem theorem3_3_deltaK_NP_complete {n : Nat} (phi : CNF n) :
    (forall (r s k : Nat) (X : BoolVec n),
      checkDeltaKBool r s k phi.eval X = true <-> IsDeltaK r s k (modOf phi) X) /\
    (forall k : Nat, 1 <= k ->
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
        IsDeltaK 1 1 k (modOf (liftOrPosFreshVar phi)) X)) := by
  refine And.intro (fun r s k X => checkDeltaKBool_eq_true_iff r s k phi.eval X) (fun k hk => ?_)
  constructor
  . intro hsat
    cases (theorem3_2_deltaStar_in_NEXP_and_NPHard phi).2.mp hsat with
    | intro X hX => exact Exists.intro X (hX k)
  . intro hsat
    cases hsat with
    | intro X hXk =>
      exact (theorem3_1_ginsberg98_reduction (Nat.le_refl 1) (Nat.le_refl 1) phi).mpr
        (Exists.intro X ((isDeltaK_one_iff 1 1 _ X).mp (isDeltaK_mono hk hXk)))

/-! ## Section 4: `0`-Valid and `1`-Valid SAT (`Theorems 4.19-4.20`, `[Roy06-P2-4]`) -/

/-- A CNF formula is `0`-valid iff the all-zeros assignment satisfies every clause. -/
def IsZeroValid {n : Nat} (phi : CNF n) : Prop :=
  phi.eval (allZeros n) = true

/-- A CNF formula is `1`-valid iff the all-ones assignment satisfies every clause. -/
def IsOneValid {n : Nat} (phi : CNF n) : Prop :=
  phi.eval (allOnes n) = true

/-- Decidable `0`-validity check. -/
def isZeroValidB {n : Nat} (phi : CNF n) : Bool :=
  phi.eval (allZeros n)

/-- Decidable `1`-validity check. -/
def isOneValidB {n : Nat} (phi : CNF n) : Bool :=
  phi.eval (allOnes n)

/-- Clausewise flattening `T' = And_i (C_i \/ ~y)` appending `~y` (`Fin.last n`) to every
clause of `phi`, staying in `CNF (n + 1)` and preserving `0`-validity (`[Roy06-P2-4]`). -/
def liftOrNegFreshVar {n : Nat} (phi : CNF n) : CNF (n + 1) :=
  phi.map fun c =>
    { pos := c.pos.map Fin.castSucc, neg := Fin.last n :: c.neg.map Fin.castSucc }

/-- `liftOrNegFreshVar` preserves clause count. -/
@[simp] theorem liftOrNegFreshVar_length {n : Nat} (phi : CNF n) :
    (liftOrNegFreshVar phi).length = phi.length :=
  List.length_map ..

/-- `liftOrNegFreshVar` preserves well-formedness (`CNF.WF`). -/
theorem liftOrNegFreshVar_WF {n : Nat} {phi : CNF n} (hwf : phi.WF) :
    (liftOrNegFreshVar phi).WF := by
  intro c' hc'
  match List.mem_map.mp hc' with
  | Exists.intro c (And.intro hc heqc) =>
    subst heqc
    have hcw := hwf c hc
    refine And.intro (castSucc_map_nodup hcw.1)
      (And.intro (List.nodup_cons.mpr (And.intro ?_ (castSucc_map_nodup hcw.2.1))) ?_)
    . intro hm
      match List.mem_map.mp hm with
      | Exists.intro j (And.intro _ heq) => exact castSucc_ne_last j heq
    . intro z hzp hzn
      match List.mem_map.mp hzp with
      | Exists.intro i (And.intro hip heqp) =>
        cases List.mem_cons.mp hzn with
        | inl heql => exact castSucc_ne_last i (heqp.trans heql)
        | inr hzm =>
          match List.mem_map.mp hzm with
          | Exists.intro j (And.intro hjn heqn) =>
            have hij : i = j := castSucc_inj (heqp.trans heqn.symm)
            subst hij
            exact hcw.2.2 i hip hjn

/-- Setting `y = false` satisfies every clause of `liftOrNegFreshVar phi`. -/
theorem liftOrNegFreshVar_eval_false {n : Nat} (phi : CNF n) {X : BoolVec (n + 1)}
    (hlast : X (Fin.last n) = false) :
    (liftOrNegFreshVar phi).eval X = true := by
  dsimp only [liftOrNegFreshVar, CNF.eval]
  rw [List.all_eq_true]
  intro c' hc'
  match List.mem_map.mp hc' with
  | Exists.intro c (And.intro _ heqc) =>
    subst heqc
    exact HClause.eval_eq_true_iff.mpr (Or.inr (Exists.intro (Fin.last n)
      (And.intro List.mem_cons_self hlast)))

/-- Setting `y = true` evaluates `liftOrNegFreshVar phi` identically to `phi` on the prefix. -/
theorem liftOrNegFreshVar_eval_true {n : Nat} (phi : CNF n) {X : BoolVec (n + 1)}
    (hlast : X (Fin.last n) = true) :
    (liftOrNegFreshVar phi).eval X = phi.eval (fun i => X i.castSucc) := by
  dsimp only [liftOrNegFreshVar, CNF.eval]
  induction phi with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, ih]
    congr 1
    let cn : HClause (n + 1) :=
      { pos := c.pos.map Fin.castSucc, neg := Fin.last n :: c.neg.map Fin.castSucc }
    cases hc1 : cn.eval X <;> cases hc2 : c.eval (fun i => X i.castSucc)
    . rfl
    . exfalso
      have hbt : cn.eval X = true := by
        apply HClause.eval_eq_true_iff.mpr
        cases HClause.eval_eq_true_iff.mp hc2 with
        | inl hp =>
          cases hp with
          | intro i hi =>
            exact Or.inl (Exists.intro i.castSucc
              (And.intro (List.mem_map.mpr (Exists.intro i (And.intro hi.1 rfl))) hi.2))
        | inr hn =>
          cases hn with
          | intro i hi =>
            exact Or.inr (Exists.intro i.castSucc
              (And.intro (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro i (And.intro hi.1 rfl)))) hi.2))
      rw [hc1] at hbt; cases hbt
    . exfalso
      have hct : c.eval (fun i => X i.castSucc) = true := by
        apply HClause.eval_eq_true_iff.mpr
        cases HClause.eval_eq_true_iff.mp hc1 with
        | inl hp =>
          cases hp with
          | intro z hz =>
            match List.mem_map.mp hz.1 with
            | Exists.intro i (And.intro hi heqi) =>
              exact Or.inl (Exists.intro i (And.intro hi (by rw [heqi]; exact hz.2)))
        | inr hn =>
          cases hn with
          | intro z hz =>
            cases List.mem_cons.mp hz.1 with
            | inl heq => rw [heq, hlast] at hz; cases hz.2
            | inr hz' =>
              match List.mem_map.mp hz' with
              | Exists.intro i (And.intro hi heqi) =>
                exact Or.inr (Exists.intro i (And.intro hi (by rw [heqi]; exact hz.2)))
      rw [hc2] at hct; cases hct
    . rfl

/-- `liftOrNegFreshVar phi` is always `0`-valid (`IsZeroValid`). -/
theorem liftOrNegFreshVar_isZeroValid {n : Nat} (phi : CNF n) :
    IsZeroValid (liftOrNegFreshVar phi) :=
  liftOrNegFreshVar_eval_false phi rfl

/-- `liftOrPosFreshVar phi` is always `1`-valid (`IsOneValid`). -/
theorem liftOrPosFreshVar_isOneValid {n : Nat} (phi : CNF n) :
    IsOneValid (liftOrPosFreshVar phi) :=
  liftOrPosFreshVar_eval_true phi rfl

/-- **Theorem 4.19 (`Roy06`, p. 525, `[Roy06-P2-4]` repaired):** for `r >= 1` and `s >= 1`,
`liftOrNegFreshVar phi` is `0`-valid (`CNF.WF` when `phi.WF`), and `phi` is satisfiable iff
`liftOrNegFreshVar phi` has a `delta(r, s)`-model; `NP` membership is witnessed by
`isZeroValidB phi && checkDeltaRSBool r s phi.eval X`. -/
theorem theorem4_19_zeroValid_NP_complete {n r s : Nat} (hr : 1 <= r) (hs : 1 <= s)
    (phi : CNF n) :
    IsZeroValid (liftOrNegFreshVar phi) /\
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
        IsDeltaRSModel r s (modOf (liftOrNegFreshVar phi)) X) /\
      (forall X : BoolVec n,
        (isZeroValidB phi && checkDeltaRSBool r s phi.eval X) = true <->
          IsZeroValid phi /\ IsDeltaRSModel r s (modOf phi) X) := by
  refine And.intro (liftOrNegFreshVar_isZeroValid phi) (And.intro ?_ ?_)
  . exact freshVar_deltaRS_iff hr hs (liftOrNegFreshVar phi) phi false
      (fun h => liftOrNegFreshVar_eval_false phi h)
      (fun h => liftOrNegFreshVar_eval_true phi h)
  . intro X
    dsimp only [isZeroValidB, IsZeroValid]
    rw [Bool.and_eq_true, checkDeltaRSBool_eq_true_iff]
    exact Iff.rfl

/-- **Theorem 4.20 (`Roy06`, p. 525):** `delta(r, s)-1-valid-SAT` (`r, s >= 1`) is
`NP`-complete, and both `delta*(1, 1)-0-valid-SAT` and `delta*(1, 1)-1-valid-SAT` belong to
`NEXP` and are `NP`-hard. -/
theorem theorem4_20_oneValid_and_deltaStar {n r s : Nat} (hr : 1 <= r) (hs : 1 <= s)
    (phi : CNF n) :
    (IsOneValid (liftOrPosFreshVar phi) /\
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
        IsDeltaRSModel r s (modOf (liftOrPosFreshVar phi)) X)) /\
    (IsZeroValid (liftOrNegFreshVar phi) /\
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
        IsDeltaStar 1 1 (modOf (liftOrNegFreshVar phi)) X)) /\
    (IsOneValid (liftOrPosFreshVar phi) /\
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) =>
        IsDeltaStar 1 1 (modOf (liftOrPosFreshVar phi)) X)) := by
  refine And.intro (And.intro (liftOrPosFreshVar_isOneValid phi)
    (theorem3_1_ginsberg98_reduction hr hs phi)) (And.intro (And.intro
      (liftOrNegFreshVar_isZeroValid phi) (Iff.intro ?_ ?_))
      (And.intro (liftOrPosFreshVar_isOneValid phi)
        (theorem3_2_deltaStar_in_NEXP_and_NPHard phi).2))
  . intro hsat
    cases hsat with
    | intro X hX =>
      exact freshVar_exists_deltaStar (liftOrNegFreshVar phi) phi false
        (fun h => liftOrNegFreshVar_eval_false phi h)
        (fun h => liftOrNegFreshVar_eval_true phi h) X hX
  . intro hsat
    cases hsat with
    | intro X hX =>
      exact (theorem4_19_zeroValid_NP_complete (Nat.le_refl 1) (Nat.le_refl 1) phi).2.1.mpr
        (Exists.intro X ((isDeltaK_one_iff 1 1 _ X).mp (hX 1)))

/-- Canonical `1`-variable unsatisfiable CNF `(x_0) /\ (~x_0)` used in `[Roy06-P2-4]`. -/
def unsat1VarCNF : CNF 1 :=
  [{ pos := [Fin.mk 0 Nat.zero_lt_one], neg := [] },
   { pos := [], neg := [Fin.mk 0 Nat.zero_lt_one] }]

/-- **`[Roy06-P2-4]` Control:** on UNSAT `unsat1VarCNF`, `liftOrNegFreshVar unsat1VarCNF` is
`0`-valid and well-formed, vacuously possesses a `delta(0, 1)`-model (`0^2`), yet fails
`delta(r, s)`-satisfiability for every `r >= 1, s >= 1`. -/
theorem p2_4_zeroValid_r0_vacuity_control :
    (liftOrNegFreshVar unsat1VarCNF).WF /\
    IsZeroValid (liftOrNegFreshVar unsat1VarCNF) /\
    Not (IsSat unsat1VarCNF) /\
    IsDeltaRSModel 0 1 (modOf (liftOrNegFreshVar unsat1VarCNF)) (allZeros 2) /\
    forall r s : Nat, 1 <= r -> 1 <= s ->
      Not (Exists fun X : BoolVec 2 =>
        IsDeltaRSModel r s (modOf (liftOrNegFreshVar unsat1VarCNF)) X) := by
  have hwf : unsat1VarCNF.WF := by
    intro c hc
    simp only [unsat1VarCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    cases hc with
    | inl heq =>
      subst heq
      exact And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
        (And.intro List.nodup_nil (fun _ _ h => List.not_mem_nil h))
    | inr heq =>
      subst heq
      exact And.intro List.nodup_nil (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
        (fun _ h _ => List.not_mem_nil h))
  have hunsat : Not (IsSat unsat1VarCNF) := by
    intro hsat
    cases hsat with
    | intro X hX =>
      dsimp only [unsat1VarCNF, CNF.eval] at hX
      cases X (Fin.mk 0 Nat.zero_lt_one) <;> simp [HClause.eval] at hX
  refine And.intro (liftOrNegFreshVar_WF hwf) (And.intro (liftOrNegFreshVar_isZeroValid unsat1VarCNF)
    (And.intro hunsat (And.intro ?_ (fun r s hr hs h => hunsat
      ((theorem4_19_zeroValid_NP_complete hr hs unsat1VarCNF).2.1.mpr h)))))
  refine And.intro (liftOrNegFreshVar_isZeroValid unsat1VarCNF) (fun B hB => ?_)
  have hB0 : B = emptyMask 2 := by
    funext i; exact countFin_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hB) i
  subst hB0
  exact Exists.intro (emptyMask 2) (And.intro (Nat.zero_le 1) (And.intro (disjointMask_empty_left _)
    (by rw [flipMask_emptyMask, flipMask_emptyMask]; exact liftOrNegFreshVar_isZeroValid unsat1VarCNF)))

end PNP.Roy06
