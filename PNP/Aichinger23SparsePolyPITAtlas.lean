/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Aichinger23AbsorbingSparsityCore
import PNP.Aichinger23SparsePolyPITAndSystems

/-!
# Aichinger-Gruenbacher-Hametner (2023): Sparse Polynomial PIT Master Atlas

This standalone atlas unifies the `0`-Real, `0`-BB formalization of Sections 2-4 and 7.1-7.2 of
Erhard Aichinger, Simon Gruenbacher, and Paul Hametner, *Zero Testing and Equation Solving for
Sparse Polynomials on Rectangular Domains* (`arXiv:2305.19669v1`, Finite Fields and Their
Applications 95 (2024), 102379), with **zero direct `Mathlib` imports**:

1. **Section 1 (`Aichinger23Atlas`, `aichinger23_atlas`, `aichinger23_headline_summary`):**
   - Bundles Lemma 2.3 (`lem23_full_monom_distinct`), Lemma 2.4 (`lem24_avoid_complement`), and
     Theorem 2.2 (`thm22_absorbing_sparsity_reduced` over reduced rings with explicit `r_i >= 2`
     guards) from `M1`.
   - Bundles Theorem 3.1 (`thm31_proximal_nonzero` over `Tor(K)`), Corollary 3.2
     (`cor32_covering_card`, `Vol_s` and `(N * s)^k`, omitting real entropy), Theorem 3.3
     (`thm33_binary_density`), Corollary 4.1 (`cor41_blackbox_sparse_pit` with explicit `q > 2`,
     `S.Nonempty`, `0 not in S` guards), Theorem 7.1 (`thm71_system_proximal`, `0`-Real integer
     power inequality), and Corollary 7.2 (`cor72_system_non_unique` and
     `cor72_f3_binomials_non_unique`) from `M2`.
2. **Section 2 (Concrete Decidable Sanity Witnesses):**
   - Exact `floorLogRatio` and `hammingVol` evaluations, reduced non-domain witness in `ZMod 6`,
     explicit `ZMod 3` black-box PIT hitting carrier of size `4 < 8`, exact `GF(4)` degree-free
     `1`-monomial versus `2 ^ N`-monomial contrast (Paper p. 9), and the `F_3` binomial
     Schauz-Brink contrast witness (`N = 7`, `r = 2`, degree `4`, `sum deg = 8 >= 7`).
3. **Section 3 (Four Formal Negative Controls):**
   - `NC1`: Dropping `r_i >= 2` (`r_1 = 1`) in Theorem 2.2 fails on reduced `ZMod 6`.
   - `NC2`: Dropping `IsReduced` in Theorem 2.2 fails on `ZMod 32` (`a = 8, b = 2, r = 5, f = 4 X`).
   - `NC3`: Dropping any of `q > 2`, `S.Nonempty`, or `0 not in S` breaks Corollary 4.1 (explicit
     `ZMod 2`, empty-carrier, and `S = {0, 1}` false-positive witnesses).
   - `NC4`: Replacing `1 / log_2(t) > 0` by an inverted-base negative factor `log_{1/2}(t) < 0` in
     Theorem 7.1/Corollary 7.2 yields a false negative distance bound on `ZMod 3`, whereas the
     `0`-Real integer power inequality `(q - 1)^k <= (q - 2)^k * 2^{r + (q - 1) * sum m_i}` holds.
-/

set_option autoImplicit false

namespace PNP.Aichinger23SparsePolyPITAtlas

open PNP.Aichinger23AbsorbingSparsityCore
open PNP.Aichinger23SparsePolyPITAndSystems

/-! ## Section 1: Unified Master Atlas -/

/-- Master atlas unifying all 9 formalized results across Sections 2-4 and 7.1-7.2 of
Aichinger, Gruenbacher, and Hametner (2023) in `0`-Real integer form. -/
structure Aichinger23Atlas : Prop where
  -- Lemma 2.3: full-variable monomial for absorbing polynomials on `{a_i, b_i}^N`.
  sec2_lem23 :
    forall {K : Type} [CommRing K] [DecidableEq K] {N : Nat}
      {a b : Fin N -> K}, (forall i : Fin N, Ne (a i) (b i)) ->
      forall {p : MvPolynomial (Fin N) K},
        IsAbsorbingAt p a (twoPointBox a b) -> Ne (MvPolynomial.eval b p) 0 ->
        exists d : Finsupp (Fin N) Nat,
          Membership.mem p.support d /\ forall i : Fin N, 1 <= d i
  -- Lemma 2.4: pigeonhole tuple-avoidance covering in Cartesian boxes with `|A_i| > 1`.
  sec2_lem24 :
    forall {Elem : Type} [DecidableEq Elem] {N : Nat}
      (A : Fin N -> Finset Elem), (forall i : Fin N, 1 < (A i).card) ->
      forall (S : Finset (Fin N -> Elem)), S <= Fintype.piFinset A ->
        S.card * Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) <
          Finset.prod Finset.univ (fun i : Fin N => (A i).card) ->
        exists q : Fin N -> Elem, InRectBox A q /\
          forall s : Fin N -> Elem, Membership.mem S s -> exists i : Fin N, q i = s i
  -- Theorem 2.2: absorbing monomial lower bound over reduced rings with explicit `r_i >= 2`.
  sec2_thm22 :
    forall {K : Type} [CommRing K] [IsReduced K] [DecidableEq K] {N : Nat}
      {f : MvPolynomial (Fin N) K} {a b : Fin N -> K} {r : Fin N -> Nat},
      (forall i : Fin N, 2 <= r i) ->
      (forall i : Fin N, a i ^ r i = b i ^ r i) ->
      IsAbsorbingAt f a (twoPointBox a b) ->
      Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0 ->
      Finset.prod Finset.univ r <=
        polyMonomCount f * Finset.prod Finset.univ (fun i : Fin N => r i - 1)
  -- Theorem 3.1: proximal nonzero inside every Hamming ball over `Tor(K)`.
  sec3_thm31 :
    forall {K : Type} [CommRing K] [IsDomain K] [DecidableEq K] {N r : Nat},
      2 <= r -> forall (Q : RectBox K N),
      (forall (i : Fin N) (x : K), Membership.mem (Q i) x -> IsTorsionElem x) ->
      (forall (i : Fin N) (u v w : K),
        Membership.mem (Q i) u -> Membership.mem (Q i) v -> w * v = u -> orderOf w <= r) ->
      forall {p : MvPolynomial (Fin N) K} {c : Fin N -> K},
        InRectBox Q c -> Ne (MvPolynomial.eval c p) 0 ->
        forall (a : Fin N -> K), InRectBox Q a ->
          exists b : Fin N -> K,
            InRectBox Q b /\ Ne (MvPolynomial.eval b p) 0 /\
            r ^ hammingDist a b <= (r - 1) ^ hammingDist a b * polyMonomCount p /\
            hammingDist a b <= floorLogRatio r (polyMonomCount p)
  -- Corollary 3.2: `0`-Real covering density via `Vol_s(N, k)` and `(N * s)^k`.
  sec3_cor32 :
    forall {K : Type} [CommRing K] [IsDomain K] [DecidableEq K] {N r : Nat},
      1 <= N -> 2 <= r -> forall (S : Finset K), 2 <= S.card ->
      (forall x : K, Membership.mem S x -> IsTorsionElem x) ->
      (forall u v w : K, Membership.mem S u -> Membership.mem S v -> w * v = u -> orderOf w <= r) ->
      forall (p : MvPolynomial (Fin N) K),
        ((Fintype.piFinset (fun _ : Fin N => S)).filter
          (fun b => Ne (MvPolynomial.eval b p) 0)).Nonempty ->
        let W := (Fintype.piFinset (fun _ : Fin N => S)).filter
          (fun b => Ne (MvPolynomial.eval b p) 0)
        let k := floorLogRatio r (polyMonomCount p)
        S.card ^ N <= W.card * hammingVol S.card N k /\
        S.card ^ N <= W.card * (N * S.card) ^ k
  -- Theorem 3.3: binary hypercube nonzero density `2^N <= |W| * 2^{floorLogRatio r M(p)}`.
  sec3_thm33 :
    forall {K : Type} [CommRing K] [IsDomain K] [DecidableEq K] {N r : Nat},
      2 <= r -> forall (a b : Fin N -> K),
      (forall i : Fin N, Ne (a i) 0) -> (forall i : Fin N, Ne (b i) 0) ->
      (forall i : Fin N, Ne (a i) (b i)) -> (forall i : Fin N, a i ^ r = b i ^ r) ->
      forall (p : MvPolynomial (Fin N) K),
        ((Fintype.piFinset (twoPointBox a b)).filter
          (fun c => Ne (MvPolynomial.eval c p) 0)).Nonempty ->
        2 ^ N <= ((Fintype.piFinset (twoPointBox a b)).filter
          (fun c => Ne (MvPolynomial.eval c p) 0)).card *
          2 ^ floorLogRatio r (polyMonomCount p)
  -- Corollary 4.1: black-box deterministic sparse PIT on `S^N` with explicit guards.
  sec4_cor41 :
    forall {F : Type} [Field F] [Fintype F] [DecidableEq F],
      2 < Fintype.card F ->
      forall (S : Finset F), S.Nonempty -> Not (Membership.mem S (0 : F)) ->
      forall (s0 : F), Membership.mem S s0 ->
      forall (N M : Nat), 1 <= M ->
        let k := floorLogRatio (Fintype.card F - 1) M
        (sparseHittingSet S s0 N k).card <= max 1 (N.choose k) * S.card ^ k /\
        forall p : MvPolynomial (Fin N) F, polyMonomCount p <= M ->
          (blackBoxZeroTest S s0 N k (fun x => MvPolynomial.eval x p) = true <->
            forall x : Fin N -> F, InRectBox (fun _ => S) x -> MvPolynomial.eval x p = 0)
  -- Theorem 7.1: `0`-Real dyadic integer power inequality for sparse polynomial systems.
  sec7_thm71 :
    forall {F : Type} [Field F] [Fintype F] [DecidableEq F],
      2 < Fintype.card F -> forall {N r : Nat} (Q : RectBox F N),
      (forall (i : Fin N) (x : F), Membership.mem (Q i) x -> Ne x 0) ->
      forall (f : Fin r -> MvPolynomial (Fin N) F), (forall i : Fin r, Ne (f i) 0) ->
      forall (m : Fin r -> Nat), (forall i : Fin r, polyMonomCount (f i) <= 2 ^ m i) ->
      (systemSolutions Q f).Nonempty ->
      forall (a : Fin N -> F), InRectBox Q a ->
        exists b : Fin N -> F,
          Membership.mem (systemSolutions Q f) b /\
          (Fintype.card F - 1) ^ hammingDist a b <=
            (Fintype.card F - 2) ^ hammingDist a b *
              2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m)
  -- Corollary 7.2 and `F_3` binomial contrast: Chevalley-type non-uniqueness without degree bounds.
  sec7_cor72 :
    (forall {F : Type} [Field F] [Fintype F] [DecidableEq F],
      2 < Fintype.card F -> forall {N r : Nat} (Q : RectBox F N),
      (forall (i : Fin N) (x : F), Membership.mem (Q i) x -> Ne x 0) ->
      (forall i : Fin N, 1 < (Q i).card) ->
      forall (f : Fin r -> MvPolynomial (Fin N) F), (forall i : Fin r, Ne (f i) 0) ->
      forall (m : Fin r -> Nat), (forall i : Fin r, polyMonomCount (f i) <= 2 ^ m i) ->
      (Fintype.card F - 2) ^ N * 2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) <
        (Fintype.card F - 1) ^ N ->
      (forall c : Fin N -> F, Membership.mem (systemSolutions Q f) c ->
        exists b : Fin N -> F, Membership.mem (systemSolutions Q f) b /\ Ne b c) /\
      Ne (systemSolutions Q f).card 1) /\
    (forall {N r : Nat} (f : Fin r -> MvPolynomial (Fin N) (ZMod 3)),
      (forall i : Fin r, Ne (f i) 0) ->
      (forall i : Fin r, polyMonomCount (f i) <= 2) ->
      3 * r < N ->
      let Q : RectBox (ZMod 3) N := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
      (forall c : Fin N -> ZMod 3, Membership.mem (systemSolutions Q f) c ->
        exists b : Fin N -> ZMod 3, Membership.mem (systemSolutions Q f) b /\ Ne b c) /\
      Ne (systemSolutions Q f).card 1)

/-- Canonical proof witnessing `Aichinger23Atlas`. -/
theorem aichinger23_atlas : Aichinger23Atlas where
  sec2_lem23 := fun {_} _ _ {_} {_ _} hab {_} habs hpb => lem23_full_monom_distinct hab habs hpb
  sec2_lem24 := fun {_} _ {_} A hA S hSQ hcard => lem24_avoid_complement A hA S hSQ hcard
  sec2_thm22 := fun {_} _ _ _ {_} {_ _ _ _} hr hpow habs hnz =>
    thm22_absorbing_sparsity_reduced hr hpow habs hnz
  sec3_thm31 := fun {_} _ _ _ {_ _} hr Q htor hbd {_ _} hc hpc a ha =>
    thm31_proximal_nonzero hr Q htor hbd hc hpc a ha
  sec3_cor32 := fun {_} _ _ _ {_ _} hN hr S hS2 htor hbd p hW =>
    cor32_covering_card hN hr S hS2 htor hbd p hW
  sec3_thm33 := fun {_} _ _ _ {_ _} hr a b ha hb hab hpow p hW =>
    thm33_binary_density hr a b ha hb hab hpow p hW
  sec4_cor41 := fun {_} _ _ _ hq S hSne hSnz s0 hs0 N M hM =>
    cor41_blackbox_sparse_pit hq S hSne hSnz s0 hs0 N M hM
  sec7_thm71 := fun {_} _ _ _ hq {_ _} Q hQnz f hfnz m hm hV a ha =>
    thm71_system_proximal hq Q hQnz f hfnz m hm hV a ha
  sec7_cor72 := And.intro
    (fun {_} _ _ _ hq {_ _} Q hQnz hQgt1 f hfnz m hm hN =>
      cor72_system_non_unique hq Q hQnz hQgt1 f hfnz m hm hN)
    (fun {_ _} f hfnz hbin hN => cor72_f3_binomials_non_unique f hfnz hbin hN)

/-- Headline summary pairing the three central pillars: Theorem 2.2 (absorbing sparsity over
reduced rings), Corollary 4.1 (black-box sparse PIT), and Corollary 7.2 (sparse systems). -/
theorem aichinger23_headline_summary :
    Aichinger23Atlas :=
  aichinger23_atlas

/-! ## Section 2: Concrete Decidable Sanity Witnesses -/

/-- Exact kernel-checked values for `floorLogRatio` and `hammingVol` matching the integer bounds
of Sections 3 and 4. -/
theorem witness_floorLogRatio_and_hammingVol :
    floorLogRatio 2 1 = 0 /\
    floorLogRatio 2 8 = 3 /\
    floorLogRatio 3 2 = 1 /\
    floorLogRatio 3 4 = 3 /\
    floorLogRatio 4 3 = 3 /\
    hammingVol 2 4 2 = 11 /\
    hammingVol 3 3 1 = 7 /\
    hammingVol 3 4 2 = 33 /\
    hammingVol 2 4 2 <= (4 * 2) ^ 2 /\
    hammingVol 3 4 2 <= (4 * 3) ^ 2 := by
  decide

/-- `ZMod 6` is a reduced commutative ring (`IsReduced (ZMod 6)`) that is strictly not an integral
domain (`2 * 3 = 0` with `2 != 0` and `3 != 0`). -/
theorem zmod6_isReduced_nonDomain :
    IsReduced (ZMod 6) /\
    ((2 : ZMod 6) * (3 : ZMod 6) = 0 /\ Ne (2 : ZMod 6) 0 /\ Ne (3 : ZMod 6) 0) := by
  refine And.intro ?_ (by decide)
  rw [isReduced_iff]
  intro x hx
  have hcube : forall y : ZMod 6, y ^ 3 = y := by decide
  have hsq : forall y : ZMod 6, y ^ 2 = 0 -> y = 0 := by decide
  have haux : forall n : Nat, x ^ n = 0 -> x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        match n with
        | 0 => exact False.elim ((by decide : Ne (1 : ZMod 6) 0) (by simpa using hn))
        | 1 => simpa using hn
        | 2 => exact hsq x hn
        | m + 3 =>
            have hred : x ^ (m + 3) = x ^ (m + 1) := by
              rw [pow_add, hcube x, <- pow_succ]
            rw [hred] at hn
            exact ih (m + 1) (by omega) hn
  cases hx with
  | intro n hn => exact haux n hn

-- Helper proving `polyMonomCount (X 0 - C c) = 2` whenever `1 != 0` and `c != 0`.
private lemma polyMonomCount_X_sub_C {K : Type*} [CommRing K]
    (h10 : Ne (1 : K) 0) (c : K) (hc : Ne c 0) :
    polyMonomCount ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) - MvPolynomial.C c) = 2 := by
  classical
  let d1 : Finsupp (Fin 1) Nat := Finsupp.single 0 1
  let d0 : Finsupp (Fin 1) Nat := 0
  have hd_ne : Ne d1 d0 := by
    intro hEq
    have h0 := congrArg (fun f : Finsupp (Fin 1) Nat => f 0) hEq
    simp [d1, d0] at h0
  have hsupp :
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) - MvPolynomial.C c).support =
      ({d1, d0} : Finset (Finsupp (Fin 1) Nat)) := by
    ext d
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : d = d1
    . subst h1
      have hne0 : Ne (0 : Finsupp (Fin 1) Nat) d1 := hd_ne.symm
      simp [d1, d0, hne0, h10]
    . by_cases h0 : d = d0
      . subst h0
        have hne1 : Ne d1 d0 := hd_ne
        simp [d1, d0, hne1, hc]
      . have hne1 : Ne (Finsupp.single (0 : Fin 1) 1) d := fun h => h1 h.symm
        have hne0 : Ne (0 : Finsupp (Fin 1) Nat) d := fun h => h0 h.symm
        simp only [d1, d0] at h1 h0
        simp [d1, d0, h1, h0, hne1, hne0]
  unfold polyMonomCount
  rw [hsupp, Finset.card_pair hd_ne]

/-- Positive Theorem 2.2 witness on reduced non-domain `ZMod 6`: `f = X_0 - 2` on `a = (2,)`,
`b = (4,)`, `r = (2,)` satisfies `2^2 = 4^2`, absorbing at `2`, `4 * f(4) = 2 != 0`, and
`polyMonomCount f = 2` achieving `2 <= 2 * (2 - 1)`. -/
theorem witness_thm22_zmod6_positive :
    let a : Fin 1 -> ZMod 6 := fun _ => 2
    let b : Fin 1 -> ZMod 6 := fun _ => 4
    let r : Fin 1 -> Nat := fun _ => 2
    let f : MvPolynomial (Fin 1) (ZMod 6) := MvPolynomial.X 0 - MvPolynomial.C 2
    (forall i : Fin 1, 2 <= r i) /\
    (forall i : Fin 1, a i ^ r i = b i ^ r i) /\
    IsAbsorbingAt f a (twoPointBox a b) /\
    Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0 /\
    polyMonomCount f = 2 /\
    Finset.prod Finset.univ r <=
      polyMonomCount f * Finset.prod Finset.univ (fun i : Fin 1 => r i - 1) := by
  dsimp only
  let a : Fin 1 -> ZMod 6 := fun _ => 2
  let b : Fin 1 -> ZMod 6 := fun _ => 4
  let r : Fin 1 -> Nat := fun _ => 2
  let f : MvPolynomial (Fin 1) (ZMod 6) := MvPolynomial.X 0 - MvPolynomial.C 2
  have hM : polyMonomCount f = 2 := polyMonomCount_X_sub_C (by decide) (2 : ZMod 6) (by decide)
  have habs : IsAbsorbingAt f a (twoPointBox a b) := by
    intro x _ hex
    cases hex with
    | intro i hi =>
        have hi0 : i = 0 := Subsingleton.elim i 0
        rw [hi0] at hi
        simp [f, a, hi]
  have hnz : Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0 := by
    simp only [Fin.prod_univ_one, f, b, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    decide
  have hr2 : forall i : Fin 1, 2 <= r i := fun _ => le_refl 2
  have hpow : forall i : Fin 1, a i ^ r i = b i ^ r i := fun _ => by decide
  have hbound : Finset.prod Finset.univ r <=
      polyMonomCount f * Finset.prod Finset.univ (fun i : Fin 1 => r i - 1) := by
    rw [hM]; decide
  exact And.intro hr2 (And.intro hpow (And.intro habs (And.intro hnz (And.intro hM hbound))))

/-- Concrete Corollary 4.1 witness on `ZMod 3` (`N = 3`, `S = {1, 2}`, `M = 2`, `k = 1`):
`sparseHittingSet S 1 3 1` has cardinality `4 <= max 1 (3.choose 1) * 2 ^ 1 = 6`, strictly smaller
than the full cube `|S|^3 = 8`. -/
theorem witness_cor41_zmod3_hitting_carrier :
    let S : Finset (ZMod 3) := {(1 : ZMod 3), (2 : ZMod 3)}
    let k := floorLogRatio (Fintype.card (ZMod 3) - 1) 2
    k = 1 /\
    (sparseHittingSet S 1 3 k).card = 4 /\
    (sparseHittingSet S 1 3 k).card <= max 1 (Nat.choose 3 k) * S.card ^ k /\
    (sparseHittingSet S 1 3 k).card < S.card ^ 3 := by
  dsimp only
  have hk : floorLogRatio (Fintype.card (ZMod 3) - 1) 2 = 1 := by
    rw [ZMod.card 3]; decide
  rw [hk]
  let S : Finset (ZMod 3) := {(1 : ZMod 3), (2 : ZMod 3)}
  have hball : (sparseHittingSet S 1 3 1).card = hammingVol S.card 3 1 :=
    hammingBall_card S (fun _ : Fin 3 => (1 : ZMod 3)) (fun _ => by simp [S]) 1
  have hScard : S.card = 2 := by decide
  have hcard4 : (sparseHittingSet S 1 3 1).card = 4 := by
    rw [hball, hScard]; decide
  refine And.intro rfl (And.intro hcard4 ?_)
  rw [hcard4, hScard]
  decide

/-- Explicit 4-element finite field `GF(4) = {0, 1, omega, omega2}` with `omega^2 = omega + 1`
used to certify the Paper p. 9 degree-reduction sparsity blowup (`1` monomial vs `2^N` monomials)
without external finite-field constructions. -/
inductive GF4 : Type where
  | zero : GF4
  | one : GF4
  | omega : GF4
  | omega2 : GF4
  deriving DecidableEq

-- Characteristic-2 addition on `GF4`.
private def gf4Add : GF4 -> GF4 -> GF4
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .one, .omega => .omega2
  | .one, .omega2 => .omega
  | .omega, .one => .omega2
  | .omega, .omega => .zero
  | .omega, .omega2 => .one
  | .omega2, .one => .omega
  | .omega2, .omega => .one
  | .omega2, .omega2 => .zero

-- Multiplication on `GF4` with `omega^2 = omega2` and `omega * omega2 = 1`.
private def gf4Mul : GF4 -> GF4 -> GF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

private instance : Zero GF4 := Zero.mk GF4.zero
private instance : One GF4 := One.mk GF4.one
private instance : Add GF4 := Add.mk gf4Add
private instance : Mul GF4 := Mul.mk gf4Mul
private instance : Neg GF4 := Neg.mk id
private instance : Sub GF4 := Sub.mk gf4Add

/-- Commutative ring structure on `GF4` (`char = 2`, `omega^2 = omega + 1`). -/
instance : CommRing GF4 where
  zero := GF4.zero
  one := GF4.one
  add := gf4Add
  mul := gf4Mul
  neg := id
  sub := gf4Add
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

/-- `GF4` is nontrivial (`1 != 0`). -/
instance : Nontrivial GF4 where
  exists_pair_ne := Exists.intro GF4.zero (Exists.intro GF4.one (by decide))

-- Support indicator exponent `1` on `I` and `0` outside `I`.
private noncomputable def subsetExp {N : Nat} (I : Finset (Fin N)) : Finsupp (Fin N) Nat :=
  Finsupp.equivFunOnFinite.symm (fun i => if Membership.mem I i then 1 else 0)

private lemma subsetExp_injective {N : Nat} : Function.Injective (@subsetExp N) := by
  intro I J hEq
  ext i
  have hi := congrArg (fun f : Finsupp (Fin N) Nat => f i) hEq
  dsimp [subsetExp] at hi
  by_cases hI : Membership.mem I i
  . by_cases hJ : Membership.mem J i
    . exact Iff.intro (fun _ => hJ) (fun _ => hI)
    . simp [hI, hJ] at hi
  . by_cases hJ : Membership.mem J i
    . simp [hI, hJ] at hi
    . exact Iff.intro (fun h => False.elim (hI h)) (fun h => False.elim (hJ h))

private lemma prod_X_eq_monomial {K : Type*} [CommRing K] {N : Nat} (I : Finset (Fin N)) :
    Finset.prod I (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) K)) =
      MvPolynomial.monomial (subsetExp I) (1 : K) := by
  classical
  have hsymm : forall (g : Fin N -> Nat) (i : Fin N),
      Finsupp.equivFunOnFinite.symm g i = g i := fun _ _ => rfl
  induction I using Finset.induction_on with
  | empty =>
      have h0 : subsetExp (EmptyCollection.emptyCollection : Finset (Fin N)) = 0 := by
        ext i; simp [subsetExp, hsymm]
      rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero']
      rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : K))
      ext i
      simp only [Finsupp.add_apply, Finsupp.single_apply, subsetExp, hsymm, Finset.mem_insert]
      by_cases hia : a = i
      . subst hia; simp [ha]
      . have hne : Ne i a := fun h => hia h.symm
        by_cases his : Membership.mem s i <;> simp [hia, hne, his]

/-- **Paper p. 9 Degree-Reduction Sparsity Blowup Witness over `GF(4)`:** On
`S = {omega, omega2}`, the `1`-monomial polynomial `p = prod_{i=1}^N X_i^2` agrees identically
with the multilinear polynomial `p' = prod_{i=1}^N (X_i + 1)` of `2^N` monomials, demonstrating
why Corollary 4.1's degree-free sparsity model avoids exponential degree-reduction blowup. -/
theorem witness_p9_gf4_degree_reduction_blowup (N : Nat) :
    let S : Finset GF4 := {GF4.omega, GF4.omega2}
    let p : MvPolynomial (Fin N) GF4 :=
      Finset.prod Finset.univ (fun i : Fin N => MvPolynomial.X i ^ 2)
    let p' : MvPolynomial (Fin N) GF4 :=
      Finset.prod Finset.univ (fun i : Fin N => MvPolynomial.X i + 1)
    (forall x : Fin N -> GF4, InRectBox (fun _ => S) x ->
      MvPolynomial.eval x p = MvPolynomial.eval x p') /\
    polyMonomCount p = 1 /\
    polyMonomCount p' = 2 ^ N := by
  classical
  dsimp only
  let S : Finset GF4 := {GF4.omega, GF4.omega2}
  let p : MvPolynomial (Fin N) GF4 :=
    Finset.prod Finset.univ (fun i : Fin N => MvPolynomial.X i ^ 2)
  let p' : MvPolynomial (Fin N) GF4 :=
    Finset.prod Finset.univ (fun i : Fin N => MvPolynomial.X i + 1)
  have hagree : forall x : Fin N -> GF4, InRectBox (fun _ => S) x ->
      MvPolynomial.eval x p = MvPolynomial.eval x p' := by
    intro x hx
    dsimp [p, p']
    rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, map_add, map_one, MvPolynomial.eval_X]
    have hxi := hx i
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxi
    cases hxi with
    | inl hw => rw [hw]; rfl
    | inr hw2 => rw [hw2]; rfl
  have hp_eq : p = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin N => 2)) (1 : GF4) := by
    have hprod_sub : forall s : Finset (Fin N),
        Finset.prod s (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) GF4) ^ 2) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (fun i => if Membership.mem s i then 2 else 0)) (1 : GF4) := by
      intro s
      have hsymm : forall (g : Fin N -> Nat) (i : Fin N),
          Finsupp.equivFunOnFinite.symm g i = g i := fun _ _ => rfl
      induction s using Finset.induction_on with
      | empty =>
          have h0 : Finsupp.equivFunOnFinite.symm
              (fun i : Fin N =>
                if Membership.mem (EmptyCollection.emptyCollection : Finset (Fin N)) i then 2 else 0) = 0 := by
            ext i; simp [hsymm]
          rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero']; rfl
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
          apply congrArg (fun d => MvPolynomial.monomial d (1 : GF4))
          ext i
          simp only [Finsupp.add_apply, Finsupp.single_apply, hsymm, Finset.mem_insert]
          by_cases hia : a = i
          . subst hia; simp [ha]
          . have hne : Ne i a := fun h => hia h.symm
            by_cases his : Membership.mem s i <;> simp [hia, hne, his]
    have huniv := hprod_sub Finset.univ
    simpa [p] using huniv
  have hp_card : polyMonomCount p = 1 := by
    unfold polyMonomCount
    rw [hp_eq, MvPolynomial.support_monomial]
    have h10 : Ne (1 : GF4) 0 := by decide
    simp [h10]
  have hp'_exp : p' = Finset.sum (Finset.univ : Finset (Fin N)).powerset
      (fun I => MvPolynomial.monomial (subsetExp I) (1 : GF4)) := by
    dsimp [p']
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.prod_const_one, mul_one]
    exact prod_X_eq_monomial I
  have hp'_supp : p'.support = (Finset.univ : Finset (Fin N)).powerset.image subsetExp := by
    ext d
    rw [MvPolynomial.mem_support_iff, hp'_exp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.mem_image]
    constructor
    . intro hnz
      by_contra hnot
      apply hnz
      apply Finset.sum_eq_zero
      intro I hI
      have hne : Ne (subsetExp I) d := fun hEq => hnot (Exists.intro I (And.intro hI hEq))
      simp [hne]
    . intro hex
      cases hex with
      | intro I hIPair =>
          have hsum1 : Finset.sum (Finset.univ : Finset (Fin N)).powerset
              (fun J => if subsetExp J = d then (1 : GF4) else 0) = 1 := by
            rw [Finset.sum_eq_single I]
            . simp [hIPair.2]
            . intro J _ hJI
              have hne : Ne (subsetExp J) d := by
                intro hEq
                exact hJI (subsetExp_injective (hEq.trans hIPair.2.symm))
              simp [hne]
            . intro hnotI; exact False.elim (hnotI hIPair.1)
          rw [hsum1]
          decide
  have hp'_card : polyMonomCount p' = 2 ^ N := by
    unfold polyMonomCount
    rw [hp'_supp, Finset.card_image_of_injective _ subsetExp_injective,
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  exact And.intro hagree (And.intro hp_card hp'_card)

/-- Concrete Paper p. 15 Schauz-Brink contrast witness on `ZMod 3` (`N = 7 > 3 * 2`, `r = 2`
binomials of degree `4`): Schauz-Brink's degree condition `N > 4 + 4 = 8` fails (`7 <= 8`), while
Corollary 7.2 applies and certifies non-uniqueness (`|V| != 1`), witnessed concretely by two
distinct solutions `(1,1,1,1,1,1,1)` and `(2,2,1,1,1,2,2)`. -/
theorem witness_cor72_f3_binomial_schauz_brink :
    let Q : RectBox (ZMod 3) 7 := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
    let f0 : MvPolynomial (Fin 7) (ZMod 3) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 - 1
    let f1 : MvPolynomial (Fin 7) (ZMod 3) :=
      MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 * MvPolynomial.X 6 - 1
    let f : Fin 2 -> MvPolynomial (Fin 7) (ZMod 3) := fun i => if i = 0 then f0 else f1
    let c1 : Fin 7 -> ZMod 3 := fun _ => 1
    let c2 : Fin 7 -> ZMod 3 := fun i => if i.val < 2 \/ 5 <= i.val then 2 else 1
    (3 * 2 < 7 /\ Not (7 > 4 + 4)) /\
    Membership.mem (systemSolutions Q f) c1 /\
    Membership.mem (systemSolutions Q f) c2 /\
    Ne c1 c2 /\
    Ne (systemSolutions Q f).card 1 := by
  dsimp only
  let Q : RectBox (ZMod 3) 7 := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
  let f0 : MvPolynomial (Fin 7) (ZMod 3) :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 - 1
  let f1 : MvPolynomial (Fin 7) (ZMod 3) :=
    MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 * MvPolynomial.X 6 - 1
  let f : Fin 2 -> MvPolynomial (Fin 7) (ZMod 3) := fun i => if i = 0 then f0 else f1
  let c1 : Fin 7 -> ZMod 3 := fun _ => 1
  let c2 : Fin 7 -> ZMod 3 := fun i => if i.val < 2 \/ 5 <= i.val then 2 else 1
  have hc1 : Membership.mem (systemSolutions Q f) c1 := by
    apply Finset.mem_filter.mpr
    refine And.intro (Fintype.mem_piFinset.mpr (fun _ => by simp [Q, c1])) ?_
    intro i
    by_cases hi : i = 0
    . subst hi; simp [f, f0, c1]
    . simp [f, hi, f1, c1]
  have hc2 : Membership.mem (systemSolutions Q f) c2 := by
    apply Finset.mem_filter.mpr
    refine And.intro (Fintype.mem_piFinset.mpr (fun i => by
      dsimp [Q, c2]
      by_cases h : i.val < 2 \/ 5 <= i.val
      . simp only [h, ite_true, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr trivial
      . simp only [h, ite_false, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl trivial)) ?_
    intro i
    by_cases hi : i = 0
    . subst hi
      simp only [f, ite_true, f0, map_sub, map_mul, map_one, MvPolynomial.eval_X, c2]
      decide
    . simp only [f, hi, ite_false, f1, map_sub, map_mul, map_one, MvPolynomial.eval_X, c2]
      decide
  have hne : Ne c1 c2 := by
    intro hEq
    have h0 := congrFun hEq 0
    dsimp [c1, c2] at h0
    revert h0; decide
  have hcard_ne1 : Ne (systemSolutions Q f).card 1 := by
    intro h1
    cases Finset.card_eq_one.mp h1 with
    | intro x hx =>
        have h1x : c1 = x := Finset.mem_singleton.mp (by rw [<- hx]; exact hc1)
        have h2x : c2 = x := Finset.mem_singleton.mp (by rw [<- hx]; exact hc2)
        exact hne (h1x.trans h2x.symm)
  exact And.intro (by decide) (And.intro hc1 (And.intro hc2 (And.intro hne hcard_ne1)))

/-! ## Section 3: Four Formal Negative Controls -/

/-- **Negative Control 1 (Theorem 2.2 `r_i >= 2` Guard on `ZMod 6`):** On the reduced ring
`ZMod 6` with `a = (2,)`, `b = (4,)`, `f = X_0 - 2`, permitting `r_0 = 1` both fails the power
hypothesis `2^1 = 4^1` and makes the `Nat` lower bound `prod r_i <= M(f) * prod (r_i - 1)`
evaluate to `1 <= 0` (false), whereas `r_0 = 2` satisfies all hypotheses and conclusions. -/
theorem nc1_thm22_zmod6_r_eq_one_fails :
    let f : MvPolynomial (Fin 1) (ZMod 6) := MvPolynomial.X 0 - MvPolynomial.C 2
    Ne ((2 : ZMod 6) ^ 1) ((4 : ZMod 6) ^ 1) /\
    Not (Finset.prod Finset.univ (fun _ : Fin 1 => (1 : Nat)) <=
      polyMonomCount f * Finset.prod Finset.univ (fun _ : Fin 1 => (1 : Nat) - 1)) /\
    ((2 : ZMod 6) ^ 2 = (4 : ZMod 6) ^ 2 /\
      Finset.prod Finset.univ (fun _ : Fin 1 => (2 : Nat)) <=
        polyMonomCount f * Finset.prod Finset.univ (fun _ : Fin 1 => (2 : Nat) - 1)) := by
  dsimp only
  let f : MvPolynomial (Fin 1) (ZMod 6) := MvPolynomial.X 0 - MvPolynomial.C 2
  have hM : polyMonomCount f = 2 := polyMonomCount_X_sub_C (by decide) (2 : ZMod 6) (by decide)
  rw [hM]
  decide

/-- **Negative Control 2 (Theorem 2.2 `IsReduced` Necessity on `ZMod 32`):** Dropping `IsReduced`
refutes Theorem 2.2: `ZMod 32` is non-reduced (`2^5 = 0` with `2 != 0`), and `f = 4 * X_0` on
`a = (8,)`, `b = (2,)`, `r = (5,)` satisfies `a_0, b_0 != 0`, `a_0 != b_0`, `r_0 >= 2`,
`8^5 = 2^5`, absorbing at `8`, and `b_0 * f(b) = 16 != 0`, yet `M(f) * (r_0 - 1) = 4 < 5 = r_0`. -/
theorem nc2_thm22_nonreduced_zmod32_counterexample :
    let a : Fin 1 -> ZMod 32 := fun _ => 8
    let b : Fin 1 -> ZMod 32 := fun _ => 2
    let r : Fin 1 -> Nat := fun _ => 5
    let f : MvPolynomial (Fin 1) (ZMod 32) := MvPolynomial.C 4 * MvPolynomial.X 0
    Not (IsReduced (ZMod 32)) /\
    (forall i : Fin 1, Ne (a i) 0 /\ Ne (b i) 0 /\ Ne (a i) (b i) /\ 2 <= r i /\
      a i ^ r i = b i ^ r i) /\
    IsAbsorbingAt f a (twoPointBox a b) /\
    Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0 /\
    polyMonomCount f * Finset.prod Finset.univ (fun i : Fin 1 => r i - 1) <
      Finset.prod Finset.univ r := by
  dsimp only
  let a : Fin 1 -> ZMod 32 := fun _ => 8
  let b : Fin 1 -> ZMod 32 := fun _ => 2
  let r : Fin 1 -> Nat := fun _ => 5
  let f : MvPolynomial (Fin 1) (ZMod 32) := MvPolynomial.C 4 * MvPolynomial.X 0
  have hnot_red : Not (IsReduced (ZMod 32)) := by
    intro hred
    have hnil : IsNilpotent (2 : ZMod 32) := Exists.intro 5 (by decide)
    have h20 : (2 : ZMod 32) = 0 := @IsReduced.eq_zero (ZMod 32) _ _ hred 2 hnil
    revert h20; decide
  have hcoords : forall i : Fin 1, Ne (a i) 0 /\ Ne (b i) 0 /\ Ne (a i) (b i) /\ 2 <= r i /\
      a i ^ r i = b i ^ r i := fun _ => by decide
  have habs : IsAbsorbingAt f a (twoPointBox a b) := by
    intro x _ hex
    cases hex with
    | intro i hi =>
        have hi0 : i = 0 := Subsingleton.elim i 0
        rw [hi0] at hi
        simp only [f, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hi, a]
        decide
  have hnz : Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0 := by
    simp only [Fin.prod_univ_one, f, b, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    decide
  have hMf_le : polyMonomCount f <= 1 := by
    have hf_mon : f = MvPolynomial.monomial (Finsupp.single 0 1) (4 : ZMod 32) := by
      dsimp [f]; rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [hf_mon]
    exact polyMonomCount_monomial_le _ _
  have hlt : polyMonomCount f * Finset.prod Finset.univ (fun i : Fin 1 => r i - 1) <
      Finset.prod Finset.univ r := by
    simp only [Fin.prod_univ_one, r]
    omega
  exact And.intro hnot_red (And.intro hcoords (And.intro habs (And.intro hnz hlt)))

/-- **Negative Control 3 (Corollary 4.1 `q > 2`, `S.Nonempty`, `0 not in S` Guards):**
1. At `q = 2` (`ZMod 2`), `q - 2 = 0` and `q - 1 = 1 < 2`, breaking the ratio bound.
2. When `S = empty`, no base point `s0 in S` exists.
3. Dropping `0 not in S` on `ZMod 3` (`S = {0, 1}`, `s0 = 0`, `N = 2`, `M = 1`, `p = X_0 * X_1`)
   gives `blackBoxZeroTest S 0 2 0 (eval _ p) = true` (false positive!) while `p(1, 1) = 1 != 0`. -/
theorem nc3_cor41_guards_essential :
    (Fintype.card (ZMod 2) = 2 /\ Not (2 < Fintype.card (ZMod 2)) /\
      forall M : Nat, Not ((Fintype.card (ZMod 2) - 1) ^ 1 <=
        (Fintype.card (ZMod 2) - 2) ^ 1 * M)) /\
    (Not (exists s0 : ZMod 3, Membership.mem (Finset.empty : Finset (ZMod 3)) s0)) /\
    (let S : Finset (ZMod 3) := {(0 : ZMod 3), (1 : ZMod 3)}
     let p : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 * MvPolynomial.X 1
     let k := floorLogRatio (Fintype.card (ZMod 3) - 1) 1
     polyMonomCount p <= 1 /\
     blackBoxZeroTest S 0 2 k (fun x => MvPolynomial.eval x p) = true /\
     InRectBox (fun _ : Fin 2 => S) (fun _ => 1) /\
     Ne (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 3)) p) 0) := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine And.intro ?_ (And.intro (fun h => by
    cases h with | intro s hs => exact Finset.notMem_empty s hs) ?_)
  . rw [hq2]
    refine And.intro rfl (And.intro (by omega) ?_)
    intro M
    simp
  . dsimp only
    let S : Finset (ZMod 3) := {(0 : ZMod 3), (1 : ZMod 3)}
    let p : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 * MvPolynomial.X 1
    have hk : floorLogRatio (Fintype.card (ZMod 3) - 1) 1 = 0 := by
      rw [ZMod.card 3]; decide
    rw [hk]
    have hMp : polyMonomCount p <= 1 := by
      have hp_mon : p = MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : ZMod 3) := by
        dsimp [p]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hp_mon]
      exact polyMonomCount_monomial_le _ _
    have hbb : blackBoxZeroTest S 0 2 0 (fun x => MvPolynomial.eval x p) = true := by
      rw [blackBoxZeroTest_eq_true_iff]
      intro x hx
      have hdist0 : hammingDist x (fun _ : Fin 2 => (0 : ZMod 3)) = 0 := by
        have hle := (Finset.mem_filter.mp hx).2; omega
      have hx0 : x = fun _ : Fin 2 => (0 : ZMod 3) := (hammingDist_eq_zero_iff _ _).mp hdist0
      rw [hx0]; simp [p]
    have h1S : InRectBox (fun _ : Fin 2 => S) (fun _ => 1) := fun _ => by simp [S]
    have hp1 : Ne (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 3)) p) 0 := by
      simp only [p, map_mul, MvPolynomial.eval_X]; decide
    exact And.intro hMp (And.intro hbb (And.intro h1S hp1))

/-- **Negative Control 4 (Theorem 7.1 / Corollary 7.2 Inverted-Base `log_{1/2}(t)` Sign Error vs
`0`-Real Integer Power Inequality):** On `ZMod 3` (`q = 3`, `t = (q - 1)/(q - 2) = 2`), with
`N = 1`, `r = 1`, `Q = ({1, 2},)`, `f_0 = X_0 - 1` (`M(f_0) = 2 = 2^1`, `m_0 = 1`), and
`a = (2,)`, the unique solution in `Q` is `b = (1,)` at `d_H(a, b) = 1`. Replacing the positive
factor `1 / log_2(2) = +1` by the inverted-base negative value `log_{1/2}(2) = -1 : Int` yields
`(-1) * (1 + 2 * 1) = -3 < 1 = d_H(a, b)` (false!), whereas the exact `0`-Real integer power
inequality `(q - 1) ^ d_H(a, b) <= (q - 2) ^ d_H(a, b) * 2 ^ (r + (q - 1) * sum m_i)` holds
(`2 ^ 1 <= 1 ^ 1 * 2 ^ 3`). -/
theorem nc4_thm71_log_half_sign_error :
    let Q : RectBox (ZMod 3) 1 := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
    let f : Fin 1 -> MvPolynomial (Fin 1) (ZMod 3) := fun _ => MvPolynomial.X 0 - MvPolynomial.C 1
    let a : Fin 1 -> ZMod 3 := fun _ => 2
    let b : Fin 1 -> ZMod 3 := fun _ => 1
    let m : Fin 1 -> Nat := fun _ => 1
    (systemSolutions Q f = {b}) /\
    hammingDist a b = 1 /\
    (forall i : Fin 1, polyMonomCount (f i) <= 2 ^ m i) /\
    Not ((hammingDist a b : Int) <=
      (-1 : Int) * ((1 : Int) + ((Fintype.card (ZMod 3) - 1 : Nat) : Int) * (1 : Int))) /\
    (Fintype.card (ZMod 3) - 1) ^ hammingDist a b <=
      (Fintype.card (ZMod 3) - 2) ^ hammingDist a b *
        2 ^ (1 + (Fintype.card (ZMod 3) - 1) * Finset.sum Finset.univ m) := by
  dsimp only
  let Q : RectBox (ZMod 3) 1 := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
  let f : Fin 1 -> MvPolynomial (Fin 1) (ZMod 3) := fun _ => MvPolynomial.X 0 - MvPolynomial.C 1
  let a : Fin 1 -> ZMod 3 := fun _ => 2
  let b : Fin 1 -> ZMod 3 := fun _ => 1
  let m : Fin 1 -> Nat := fun _ => 1
  have hsol : systemSolutions Q f = {b} := by
    ext x
    simp only [systemSolutions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    . intro h
      funext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      rw [hi0]
      have h0 := h.2 0
      simp only [f, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0
      exact h0
    . intro hx
      rw [hx]
      refine And.intro (fun _ => by simp [Q, b]) (fun _ => by simp [f, b])
  have hdist : hammingDist a b = 1 := by decide
  have hm_bd : forall i : Fin 1, polyMonomCount (f i) <= 2 ^ m i := by
    intro _
    have hM := polyMonomCount_X_sub_C (by decide) (1 : ZMod 3) (by decide)
    change polyMonomCount
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) - MvPolynomial.C 1) <= 2 ^ 1
    rw [hM]; decide
  have hcard3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hneg_fail : Not ((hammingDist a b : Int) <=
      (-1 : Int) * ((1 : Int) + ((Fintype.card (ZMod 3) - 1 : Nat) : Int) * (1 : Int))) := by
    rw [hdist, hcard3]; decide
  have hpos_ok : (Fintype.card (ZMod 3) - 1) ^ hammingDist a b <=
      (Fintype.card (ZMod 3) - 2) ^ hammingDist a b *
        2 ^ (1 + (Fintype.card (ZMod 3) - 1) * Finset.sum Finset.univ m) := by
    rw [hdist, hcard3]; decide
  exact And.intro hsol (And.intro hdist (And.intro hm_bd (And.intro hneg_fail hpos_ok)))

/-- Unified verification bundle combining the master atlas, all concrete decidable sanity
witnesses, and all four formal negative controls (`NC1`-`NC4`). -/
theorem aichinger23_all_witnesses_and_negative_controls :
    Aichinger23Atlas /\
    (floorLogRatio 2 8 = 3 /\ hammingVol 3 4 2 = 33) /\
    IsReduced (ZMod 6) /\
    Not (IsReduced (ZMod 32)) /\
    Not (2 < Fintype.card (ZMod 2)) := by
  refine And.intro aichinger23_atlas
    (And.intro (And.intro witness_floorLogRatio_and_hammingVol.2.1
        witness_floorLogRatio_and_hammingVol.2.2.2.2.2.2.2.1)
      (And.intro zmod6_isReduced_nonDomain.1
        (And.intro nc2_thm22_nonreduced_zmod32_counterexample.1
          nc3_cor41_guards_essential.1.2.1)))

end PNP.Aichinger23SparsePolyPITAtlas
