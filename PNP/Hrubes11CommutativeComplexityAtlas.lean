/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hrubes11CommutatorIdealCore
import PNP.Hrubes11QuadraticCommComplexityTheorem
import PNP.Hrubes11LinearFormAndProofBridgeTheorem

/-!
# Commutative Complexity of Non-Commutative Polynomials: Complete Atlas

This zero-direct-`Mathlib` atlas unifies the complete formalization of Pavel Hrubes, *"How much
commutativity is needed to prove polynomial identities?"* (ECCC Report No. 88, 2011, `TR11-088`,
Sections 1-4), assembling every core theorem, concrete witness, boundary refutation, and proof
complexity bridge across the three upstream modules:

1. **Commutator Ideals and Sharp Degree-2 Theory (`PNP.Hrubes11CommutatorIdealCore`):**
   - Commutator ideal characterization `ncToMvPoly f = 0 <-> f in I([x_i, x_j] : i < j)` and
     generic upper bounds `commComplexity f <= n.choose 2` and `commComplexityFamily fs <= n.choose 2`.
   - Exact pairwise family complexity `Q({[x_i, x_j] : i < j}) = n.choose 2` over every field.
   - Degree-2 upper bound `Q(f) <= n - 1` and exact symplectic lower bound
     `Q(symplecticPoly F n) = n` over every field (including characteristic `2`).
   - Page-1 single-pair and degree-3 examples (`-[z, x*y] - 2*[y, z*x]` and sign-mismatch witness).
2. **Quadratic Lower Bound over Every Field (`PNP.Hrubes11QuadraticCommComplexityTheorem`):**
   - Pure-algebra multilinear pullback bound `2 ^ q <= (m + 3 * q).choose m` and pure-`Nat`
     binomial bound `q < 8 * m`.
   - Lemma 1 (`n * (n - 1) < 48 * Q(f_1, ..., f_n)` for `n >= 2`) with `n = 1` guard necessity.
   - Lemma 2 (`Q(f_1, ..., f_n) <= 3 * Q(z_1 * f_1 + ... + z_n * f_n)`) with concrete reversal
     counterexample to the printed `[h, u * v]` generator and exact prefix-stripping law.
   - Theorem 3 (`n * (n - 1) < 144 * Q(f)` for degree-3 `{0, 1, -1}` polynomials in `2 * n`
     variables and for all `N >= 4`, valid over every field including `ZMod 2`).
3. **Linear-Form Obstacle, `C_n`/`ID_n` Reduction, Circuit Stability, and Proof Complexity Bridges
   (`PNP.Hrubes11LinearFormAndProofBridgeTheorem`):**
   - Proposition 4 (`Q(f) <= d.choose 2 * m` whenever `(Nat.factorial d : F) != 0`, plus the
     characteristic-zero and degree-3 tensor-rank corollaries).
   - Proposition 5 (`S(n) <= 9 * Q(C_n) + 1`, guarded `S(n) <= 10 * Q(C_n)` for `n >= 2`, and the
     exact `n = 1` boundary refutation `polyCn F 1 = 0`, `Q(C_1) = 0`, `S(1) = 1`).
   - Non-commutative circuit multiplication-order stability (`|Q(C1) - Q(C2)| <= C1.size`).
   - Observation 1 (arithmetic Frege and arithmetic circuit Frege proof-line lower bounds),
     `GF(2)` Identity (4), `Q*(f) <= n.choose 2`, `R(f) <= 3 * Q*(f) + n`, `R(f) <= n.choose 2 + n`,
     the `M_2(F_2)` non-membership witness for `(x_0 + x_1)^2 + (x_0 + x_1)`, and Observation 2
     (`GF(2)` circuit Extended Frege line and size lower bounds).
-/

set_option autoImplicit false

namespace PNP.Hrubes11CommutativeComplexityAtlas

open PNP.Nisan91NonCommABPCore
open PNP.Hrubes11CommutatorIdealCore
open PNP.Hrubes11QuadraticCommComplexityTheorem
open PNP.Hrubes11LinearFormAndProofBridgeTheorem
open PNP.HWYNCStructureAndTensorDecompCore

/-- Unified zero-assumption atlas bundling all formalized results, concrete witnesses, and boundary
refutations for Hrubes (2011), *How much commutativity is needed to prove polynomial identities?*. -/
structure Hrubes11Atlas : Type where
  -- Commutator ideal characterization: `ncToMvPoly f = 0` iff `f` lies in the pairwise
  -- variable-commutator ideal `I([x_i, x_j] : i < j)`.
  sec2_commIdeal_char :
    forall (F : Type) [CommRing F] {n : Nat} (f : NCPoly F n),
      ncToMvPoly f = 0 <-> InTwoSidedIdeal (pairCommGen F n) f
  -- Generic quadratic upper bounds `Q(f) <= C(n, 2)` and `Q(f_1, ..., f_m) <= C(n, 2)`.
  sec2_upper_bounds :
    (forall (F : Type) [CommRing F] {n : Nat} {f : NCPoly F n},
      ncToMvPoly f = 0 -> commComplexity f <= n.choose 2) /\
    (forall (F : Type) [CommRing F] {n m : Nat} {fs : Fin m -> NCPoly F n},
      (forall r : Fin m, ncToMvPoly (fs r) = 0) -> commComplexityFamily fs <= n.choose 2)
  -- Exact pairwise commutator family complexity `Q({[x_i, x_j] : i < j}) = C(n, 2)` over every
  -- field `F` (including characteristic `2`).
  sec2_allPairs_exact :
    forall (F : Type) [Field F] (n : Nat),
      commComplexityFamily (pairCommGenIndexed F n) = n.choose 2
  -- Sharp degree-2 bounds: `Q(f) <= n - 1` for every homogeneous degree-2 identity, and exact
  -- symplectic complexity `Q(symplecticPoly F n) = n` over every field.
  sec2_degTwo_and_symplectic :
    (forall (F : Type) [CommRing F] {n : Nat} {f : NCPoly F n},
      IsHomogNCPoly 2 f -> ncToMvPoly f = 0 -> commComplexity f <= n - 1) /\
    (forall (F : Type) [Field F] (n : Nat),
      commComplexity (symplecticPoly F n) = n)
  -- Introductory single-pair exactness (`Q([x_i, x_j]) = 1`), corrected degree-3 2-commutator
  -- decomposition (`-[z, x*y] - 2*[y, z*x]`), and printed positive-sign mismatch witness.
  sec1_intro_examples :
    (forall (F : Type) [Ring F] [Nontrivial F] {n : Nat} {i j : Fin n},
      Ne i j -> commComplexity (ncComm (ncVar F i) (ncVar F j)) = 1) /\
    (forall (F : Type) [CommRing F],
      let x := ncVar F (Fin.mk 0 (by decide))
      let y := ncVar F (Fin.mk 1 (by decide))
      let z := ncVar F (Fin.mk 2 (by decide))
      introDegThreePoly F = -ncComm z (x * y) - ncScale (2 : F) (ncComm y (z * x))) /\
    (forall (F : Type) [CommRing F],
      commComplexity (introDegThreePoly F) <= 2) /\
    (forall (F : Type) [CommRing F], Ne (2 : F) 0 ->
      let x := ncVar F (Fin.mk 0 (by decide))
      let y := ncVar F (Fin.mk 1 (by decide))
      let z := ncVar F (Fin.mk 2 (by decide))
      ncComm z (x * y) - ncScale (2 : F) (ncComm y (z * x)) =
        ncScale (3 : F) (z * x * y) - x * y * z - ncScale (2 : F) (y * z * x) /\
      Ne (ncComm z (x * y) - ncScale (2 : F) (ncComm y (z * x))) (introDegThreePoly F))
  -- Pure-algebra multilinear pullback cardinality bound and pure-`Nat` binomial contradiction.
  sec2_multilin_pullback_and_binomial :
    (forall (m D : Nat), Fintype.card (ExpsLe m D) = (m + D).choose m) /\
    (forall (F : Type) [Field F] {m q : Nat} (mu : Fin q -> MvPolynomial (Fin m) F),
      (forall i : Fin q, (mu i).totalDegree <= 3) ->
      (forall b : Fin q -> Bool, exists y : Fin m -> F,
        forall i : Fin q, MvPolynomial.eval y (mu i) = if b i then (1 : F) else 0) ->
      2 ^ q <= (m + 3 * q).choose m) /\
    (forall {m q : Nat}, 1 <= q -> 2 ^ q <= (m + 3 * q).choose m -> q < 8 * m)
  -- Lemma 1 (`n * (n - 1) < 48 * Q(fs)` for `n >= 2`) and necessity of the `n >= 2` guard.
  sec2_lemma1 :
    (forall (F : Type) [Field F] {n : Nat}, 2 <= n ->
      exists fs : Fin n -> NCPoly F n,
        (forall r : Fin n, IsHomogNCPoly 2 (fs r)) /\
        (forall r : Fin n, ncToMvPoly (fs r) = 0) /\
        (forall r : Fin n, HasZeroOneNegOneCoeffs (fs r)) /\
        n * (n - 1) < 48 * commComplexityFamily fs /\
        n * (n - 1) / 48 + 1 <= commComplexityFamily fs) /\
    (forall (F : Type) [CommRing F] (fs : Fin 1 -> NCPoly F 1),
      (forall r : Fin 1, IsHomogNCPoly 2 (fs r)) ->
      (forall r : Fin 1, ncToMvPoly (fs r) = 0) ->
      (forall r : Fin 1, fs r = 0) /\ commComplexityFamily fs = 0)
  -- Lemma 2 (`Q(fs) <= 3 * Q(zComb fs)`), reversal counterexample for `[h, u * v]`, and exact
  -- prefix-stripping identity.
  sec2_lemma2 :
    (forall (F : Type) [CommRing F] {n m : Nat} (fs : Fin m -> NCPoly F n),
      (forall r : Fin m, ncToMvPoly (fs r) = 0) ->
      commComplexityFamily fs <= 3 * commComplexity (zComb fs)) /\
    (forall (F : Type) [CommRing F] [Nontrivial F],
      let x0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 0 (by decide))
      let x1 : NCPoly F (3 + 1) := ncVar F (Fin.mk 1 (by decide))
      let x2 : NCPoly F (3 + 1) := ncVar F (Fin.mk 2 (by decide))
      let z0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 3 (by decide))
      angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1) = z0 * ncComm x2 (x1 * x0) /\
      InTwoSidedIdeal (fun _ : Fin 1 => ncComm x2 (x1 * x0))
        (angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1)) /\
      Not (InTwoSidedIdeal (fun _ : Fin 1 => ncComm x2 (x0 * x1))
        (angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1)))) /\
    (forall (F : Type) [CommSemiring F] {n m : Nat} (r : Fin m)
      (U V : NCPoly F (n + m)) {C : NCPoly F n},
      ncCoeff [] C = 0 ->
      stripZ r (U * embedX (m := m) C * V) = stripZ r U * C * projXPoly V)
  -- Main Theorem 3: quadratic lower bound `Q(f) = Omega(n^2)` for homogeneous degree-3
  -- `{0, 1, -1}` polynomials over every field `F`, in both `2 * n` and arbitrary `N >= 4` variables.
  sec2_theorem3 :
    (forall (F : Type) [Field F] {n : Nat}, 2 <= n ->
      exists f : NCPoly F (n + n),
        IsHomogNCPoly 3 f /\ ncToMvPoly f = 0 /\ HasZeroOneNegOneCoeffs f /\
        n * (n - 1) < 144 * commComplexity f /\
        n * (n - 1) / 144 + 1 <= commComplexity f /\
        n * (n - 1) / 144 <= commComplexity f) /\
    (forall (F : Type) [Field F] {N : Nat}, 4 <= N ->
      exists f : NCPoly F N,
        IsHomogNCPoly 3 f /\ ncToMvPoly f = 0 /\ HasZeroOneNegOneCoeffs f /\
        (N / 2) * (N / 2 - 1) < 144 * commComplexity f)
  -- Proposition 4: linear-form product decomposition upper bound `Q(f) <= C(d, 2) * m` whenever
  -- `(Nat.factorial d : F) != 0`, plus characteristic-zero and degree-3 tensor-rank corollaries.
  sec3_proposition4 :
    (forall (F : Type) [Field F] {n d m : Nat},
      Ne (Nat.factorial d : F) 0 ->
      forall (g : Fin m -> Fin d -> NCPoly F n),
        (forall (i : Fin m) (j : Fin d), IsHomogNCPoly 1 (g i j)) ->
        forall (f : NCPoly F n),
          f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)) ->
          ncToMvPoly f = 0 ->
          commComplexity f <= d.choose 2 * m) /\
    (forall (F : Type) [Field F] [CharZero F] {n d m : Nat}
      (g : Fin m -> Fin d -> NCPoly F n),
      (forall (i : Fin m) (j : Fin d), IsHomogNCPoly 1 (g i j)) ->
      forall (f : NCPoly F n),
        f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)) ->
        ncToMvPoly f = 0 ->
        commComplexity f <= d.choose 2 * m) /\
    (forall (F : Type) [Field F] {n m : Nat},
      Ne (6 : F) 0 ->
      forall (g : Fin m -> Fin 3 -> NCPoly F n),
        (forall (i : Fin m) (j : Fin 3), IsHomogNCPoly 1 (g i j)) ->
        forall (f : NCPoly F n),
          f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)) ->
          ncToMvPoly f = 0 ->
          commComplexity f <= 3 * m)
  -- Proposition 5: unconditional `S(n) <= 9 * Q(C_n) + 1`, guarded `S(n) <= 10 * Q(C_n)` for
  -- `n >= 2`, and exact `n = 1` boundary refutation (`C_1 = 0`, `Q(C_1) = 0`, `S(1) = 1`).
  sec3_proposition5 :
    (forall (F : Type) [CommRing F] (n : Nat),
      idDegTwoComplexity F n <= 9 * commComplexity (polyCn F n) + 1) /\
    (forall (F : Type) [CommRing F] [Nontrivial F] {n : Nat}, 2 <= n ->
      idDegTwoComplexity F n <= 10 * commComplexity (polyCn F n)) /\
    (forall (F : Type) [CommRing F] [Nontrivial F],
      polyCn F 1 = 0 /\ commComplexity (polyCn F 1) = 0 /\ idDegTwoComplexity F 1 = 1)
  -- Non-commutative circuit multiplication-order stability: swapping operands in `NCCircuit`
  -- shifts `Q` by at most `C1.size`.
  sec3_circuit_stability :
    forall (F : Type) [CommRing F] {n : Nat} {C1 C2 : NCCircuit F n},
      SameCommCircuitStructure C1 C2 ->
      ncToMvPoly C1.evalOut = 0 ->
      ncToMvPoly C2.evalOut = 0 /\
      commComplexity C1.evalOut <= commComplexity C2.evalOut + C1.size /\
      commComplexity C2.evalOut <= commComplexity C1.evalOut + C1.size /\
      Int.natAbs ((commComplexity C1.evalOut : Int) - (commComplexity C2.evalOut : Int)) <=
        C1.size
  -- Observation 1: arithmetic Frege and arithmetic circuit Frege proof-line lower bounds via
  -- `commComplexity`.
  sec4_observation1 :
    (forall (F : Type) [CommRing F] {n : Nat} {phi : NCFormula F n} (pi : ArithFregeProof F n),
      pi.ProvesZero phi ->
      ncToMvPoly phi.eval = 0 /\
      commComplexity phi.eval <= pi.commSteps /\
      pi.commSteps <= pi.lines.length) /\
    (forall (F : Type) [CommRing F] {n : Nat} {C : NCCircuit F n}
      (pi : ArithCircuitFregeProof C),
      pi.ProvesOutZero ->
      ncToMvPoly C.evalOut = 0 /\
      commComplexity C.evalOut <= pi.commSteps /\
      pi.commSteps <= pi.lines.length)
  -- `GF(2)` Identity (4), Boolean tautology ideal characterization, and complexity bounds
  -- `Q*(f) <= C(n, 2)`, `R(f) <= 3 * Q*(f) + n`, and `R(f) <= C(n, 2) + n`.
  sec4_gf2_bounds :
    (forall {n : Nat} (g h : NCPoly (ZMod 2) n),
      boolAx (g + h) = boolAx g + boolAx h + ncComm g h) /\
    (forall {n : Nat} (f : NCPoly (ZMod 2) n),
      IsBoolTautology f <->
        InTwoSidedIdeal (boolCommGen (pairCommLeft (ZMod 2) n) (pairCommRight (ZMod 2) n)) f) /\
    (forall {n : Nat} {f : NCPoly (ZMod 2) n},
      IsBoolTautology f -> boolCommComplexity f <= n.choose 2) /\
    (forall {n : Nat} (f : NCPoly (ZMod 2) n),
      boolIdealComplexity f <= 3 * boolCommComplexity f + n) /\
    (forall {n : Nat} {f : NCPoly (ZMod 2) n},
      IsBoolTautology f -> boolIdealComplexity f <= n.choose 2 + n)
  -- `M_2(F_2)` non-membership witness for `(x_0 + x_1)^2 + (x_0 + x_1)` with exact `Q* = 1` and
  -- `R = 1`.
  sec4_m2_gf2_witness :
    let x0 : NCPoly (ZMod 2) 2 := ncVar (ZMod 2) (0 : Fin 2)
    let x1 : NCPoly (ZMod 2) 2 := ncVar (ZMod 2) (1 : Fin 2)
    let f : NCPoly (ZMod 2) 2 := boolAx (x0 + x1)
    IsBoolTautology f /\
    Not (InTwoSidedIdeal (fun j : Fin 2 => boolAx (ncVar (ZMod 2) j)) f) /\
    boolCommComplexity f = 1 /\
    boolIdealComplexity f = 1
  -- Observation 2: `GF(2)` circuit Extended Frege line-count lower bound (`R <= 3 * lines`) and
  -- DAG-size lower bound (`Q* <= C.size`).
  sec4_observation2 :
    forall {n : Nat} {C : NCCircuit (ZMod 2) n} (pi : GF2ExtFregeProof C),
      pi.ProvesOutZero ->
      IsBoolTautology C.evalOut /\
      boolIdealComplexity C.evalOut <= 3 * pi.commSteps + pi.boolSteps /\
      boolIdealComplexity C.evalOut <= 3 * pi.lines.length /\
      boolCommComplexity C.evalOut <= C.size

/-- Canonical zero-assumption instantiation of `Hrubes11Atlas`. -/
def hrubes11_atlas : Hrubes11Atlas where
  sec2_commIdeal_char := fun _ _ _ f => ncToMvPoly_eq_zero_iff_mem_commIdeal f
  sec2_upper_bounds :=
    And.intro (fun _ _ _ _ hf => commComplexity_le_choose_two hf)
      (fun _ _ _ _ _ hfs => commComplexityFamily_le_choose_two hfs)
  sec2_allPairs_exact := fun F _ n => commComplexity_allPairs_eq_choose_two (F := F) n
  sec2_degTwo_and_symplectic :=
    And.intro (fun _ _ _ _ hf hc => commComplexity_degTwo_le hf hc)
      (fun F _ n => commComplexity_symplectic_eq_n (F := F) n)
  sec1_intro_examples :=
    And.intro (fun _ _ _ _ _ _ hij => commComplexity_single_pair hij)
      (And.intro (fun F _ => introDegThreePoly_exact_decomp F)
        (And.intro (fun F _ => introDegThreePoly_commComplexity_le_two F)
          (fun F _ h2 => introDegThreePoly_printed_sign_mismatch F h2)))
  sec2_multilin_pullback_and_binomial :=
    And.intro card_expsLe
      (And.intro (fun _ _ _ _ mu hdeg hsurj => multilinPullback_card_bound mu hdeg hsurj)
        (fun hq hbin => nat_binomial_contradiction hq hbin))
  sec2_lemma1 :=
    And.intro (fun F _ _ hn => lemma1_quadratic_family_lower_bound (F := F) hn)
      (fun _ _ fs hhom hmv => lemma1_n_eq_one_guard_necessary fs hhom hmv)
  sec2_lemma2 :=
    And.intro (fun _ _ _ _ fs hfs => lemma2_zComb_lower_bound fs hfs)
      (And.intro (fun F _ _ => lemma2_eq3_reversal_counterexample (F := F))
        (fun _ _ _ _ r U V _ hC0 => stripZ_mul_embedX_mul r U V hC0))
  sec2_theorem3 :=
    And.intro (fun F _ _ hn => theorem3_quadratic_commComplexity (F := F) hn)
      (fun F _ _ hN => theorem3_quadratic_commComplexity_all_N (F := F) hN)
  sec3_proposition4 :=
    And.intro (fun _ _ _ _ _ hfact g hlin f hf hcomm =>
        proposition4_linear_form_decomp hfact g hlin f hf hcomm)
      (And.intro (fun _ _ _ _ _ _ g hlin f hf hcomm =>
          proposition4_charZero g hlin f hf hcomm)
        (fun _ _ _ _ h6 g hlin f hf hcomm =>
          proposition4_degThree_tensor_rank_bound h6 g hlin f hf hcomm))
  sec3_proposition5 :=
    And.intro (fun F _ n => proposition5_id_le_nine_mul_cn_add_one F n)
      (And.intro (fun F _ _ _ hn => proposition5_id_le_ten_mul_cn F hn)
        (fun F _ _ => proposition5_n_eq_one_refutation F))
  sec3_circuit_stability :=
    fun _ _ _ _ _ h hcomm => ncCircuit_mulOrder_commComplexity_stability h hcomm
  sec4_observation1 :=
    And.intro (fun _ _ _ _ pi hpr => observation1_arithFrege_commComplexity_le pi hpr)
      (fun _ _ _ _ pi hpr => observation1_arithCircuitFrege_commComplexity_le pi hpr)
  sec4_gf2_bounds :=
    And.intro (fun g h => gf2_identity_four g h)
      (And.intro (fun f => isBoolTautology_iff_mem_pairBoolIdeal f)
        (And.intro (fun htaut => boolCommComplexity_le_choose_two htaut)
          (And.intro (fun f => boolIdealComplexity_le_three_mul_add_n f)
            (fun htaut => boolIdealComplexity_le_choose_two_add_n htaut))))
  sec4_m2_gf2_witness := m2_gf2_non_membership_witness
  sec4_observation2 := fun pi hpr => observation2_gf2_extendedFrege_lower_bound pi hpr

/-- Convenience extraction of the quadratic Theorem 3 lower bound over any field `F` together with
the matching generic `C(2 * n, 2)` upper bound from the atlas. -/
theorem hrubes11_theorem3_with_upper_bound (F : Type) [Field F] {n : Nat} (hn : 2 <= n) :
    exists f : NCPoly F (n + n),
      IsHomogNCPoly 3 f /\ ncToMvPoly f = 0 /\ HasZeroOneNegOneCoeffs f /\
      n * (n - 1) < 144 * commComplexity f /\
      commComplexity f <= (n + n).choose 2 := by
  cases hrubes11_atlas.sec2_theorem3.1 F hn with
  | intro f hf =>
      have hup : commComplexity f <= (n + n).choose 2 :=
        hrubes11_atlas.sec2_upper_bounds.1 F hf.2.1
      exact Exists.intro f
        (And.intro hf.1 (And.intro hf.2.1 (And.intro hf.2.2.1
          (And.intro hf.2.2.2.1 hup))))

end PNP.Hrubes11CommutativeComplexityAtlas
