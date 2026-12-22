/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IkenmeyerL16DetComplexityCore
import PNP.IkenmeyerL16MahajanVinayClowTheorem
import PNP.IkenmeyerL16MultilinearIMMTheorem
import PNP.IkenmeyerL16RankOneDetBaseCore
import PNP.IkenmeyerL16RankOneDetImpossibility

/-!
# Complexity of the Permanent and Determinant Across Computational Models: Complete Atlas

This standalone atlas unifies the complete formalization of Christian Ikenmeyer and
J. M. Landsberg, *"On the complexity of the permanent in various computational models"*
(*J. Pure Appl. Algebra* 221(12):2911-2927, 2017; `arXiv:1610.00159v1`), bundling every
theorem, proposition, lemma, remark, and explicit counterexample witness across the five
upstream modules with zero direct `Mathlib` imports:

1. **Determinantal, ABP, and IMM Complexity Core (`PNP.IkenmeyerL16DetComplexityCore`):**
   - Repaired Proposition 3.1 (`det(A) = (-1)^(L - 1) * P`, `dc(P) <= labpc(P) - 1`,
     `rdc(P) <= labpc(P) - 1` when `P(0) = 0`) together with concrete `L = 1` and `L = 2`
     sign-parity witnesses.
   - Theorem 4.1(1),(3a),(4),(5): exact bridges `labpc(P) = immc(P) + 1` and
     `dlabpc(P) = himmc(P) + 1`, ordering `dc(P) <= rdc(P)`, and repaired 0-indexed
     homogenization `abpc(P) <= labpc(P) <= dlabpc(P) <= (d + 1) * abpc(P)` with concrete
     truncation and constant sink-edge contraction witnesses.
2. **Mahajan-Vinay Clow-Sequence Theorem (`PNP.IkenmeyerL16MahajanVinayClowTheorem`):**
   - Repaired Proposition 3.2 and Lemma 3.3 layer counts `k * (k + 1) / 2 + k * (m - k)` and
     total vertex count `(m^3 - m) / 3 + 2`, proved equal to `detPoly R m` over every
     commutative ring via an inline sign-reversing clow-sequence involution, plus explicit
     refutations of the printed layer-count typo and out-of-range target vertex.
   - Proposition 2.3 (`rdc(det_m) <= (m^3 - m) / 3 + 1`) and Theorem 4.1(2),(3b)
     (`labpc(P) <= ((dc P)^3 - dc P) / 3 + 2` and `rdc(P) <= ((dc P)^3 - dc P) / 3 + 1`).
3. **Remark 4.5 and Column-Wise Multilinear IMMs (`PNP.IkenmeyerL16MultilinearIMMTheorem`):**
   - Repaired Remark 4.5 comparisons among `hmpc`, `traceHimmc`, and `himmc`, plus concrete
     witnesses for the characteristic-2 obstruction (`X_0 * X_1`) and the `n_0 = 1` separation
     `2 * hmpc < himmc` at `d = 2, n = 5`.
   - Grenet column-wise multilinear IMMs of size `2^m - 1` for `permPoly` and `detPoly`
     (giving `rdc(perm_m) <= 2^m - 1`), Theorem 2.6 local `L x R` submatrix lower bounds
     `R.choose L`, and exact Theorem 2.4 bounds `colMultilinearHimmc = 2^m - 1` and
     `colMultilinearDlabpc = 2^m` over every field.
4. **Standard-Form Reduction and Degree 0..3 Expansion (`PNP.IkenmeyerL16RankOneDetBaseCore`):**
   - Standard-form reduction for regular representations, rank-1 outer-product characterization,
     read-once implies rank-1, exact homogeneous degree 0..3 formulas for `det(Lambda + L)`,
     Lemma 6.1(I)-(II), repaired Lemma 6.4 (allowing `k = l`), sharp `3 x 3` rank-1 regular
     witnesses for `det_2` and `perm_2`, and the `3 x 3` counterexample to `k != l` in Lemma 6.4.
5. **Rank-One Regular Determinantal Impossibility (`PNP.IkenmeyerL16RankOneDetImpossibility`):**
   - Lemma 6.3 over every field (including `ZMod 2`) together with explicit counterexamples to
     omitting rank-1 in step (15) and to assuming elimination conjugation preserves column support.
   - Lemma 6.2(1)-(2), Matrix Determinant Lemma `det(1 + u * v^T) = 1 + sum_i u_i * v_i`,
     `ZMod 2` sharpness witness for Lemma 6.2(2), scalar extension `mapDetRep`, and unconditional
     Theorem 2.9 (plus read-once corollary) refuting rank-1 regular determinantal representations
     of `permPoly F m` and `detPoly F m` for every `3 <= m` over every field `F`.
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16PermDetModelsAtlas

open PNP.CaiChenLiCharNe2HessianCore
open PNP.IkenmeyerL16DetComplexityCore
open PNP.IkenmeyerL16MahajanVinayClowTheorem
open PNP.IkenmeyerL16MultilinearIMMTheorem
open PNP.IkenmeyerL16RankOneDetBaseCore
open PNP.IkenmeyerL16RankOneDetImpossibility

/-- Unified atlas bundling every formalized theorem, proposition, lemma, remark, and explicit
counterexample witness for Ikenmeyer and Landsberg (2017), *On the complexity of the permanent
in various computational models*. -/
structure IkenmeyerL16Atlas : Type where
  -- Section 3 (Proposition 3.1): repaired sign-parity reduction from layered ABPs to regular
  -- determinantal representations, plus concrete `L = 1` and `L = 2` sign-parity witnesses.
  sec3_prop31_repaired :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma]
      {P : MvPolynomial sigma R} {n : Nat},
      HasLayeredABP R P n -> 1 <= n - 1 /\ HasDetRep R P (n - 1)) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma]
      {P : MvPolynomial sigma F} {n : Nat},
      HasLayeredABP F P n ->
      MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0 ->
      HasRegularDetRep F P (n - 1)) /\
    (forall (R : Type) [CommRing R],
      Matrix.det (Matrix.of fun (_ _ : Fin 1) => (MvPolynomial.X (Fin.mk 0 Nat.zero_lt_one) :
        MvPolynomial (Fin 1) R)) =
        MvPolynomial.X (Fin.mk 0 Nat.zero_lt_one)) /\
    (forall (R : Type) [CommRing R],
      let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
      let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
      let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R) :=
        Matrix.of fun i j =>
          if i.val = 0 then (if j.val = 0 then 0 else x1)
          else (if j.val = 0 then x0 else 1)
      A.det = -(x0 * x1))
  -- Section 4 (Theorem 4.1(1),(3a),(4)): determinantal bounds from `labpc`, `dc <= rdc`, and
  -- exact ABP/IMM bridges `labpc = immc + 1` and `dlabpc = himmc + 1`.
  sec4_thm41_core_parts :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] (P : MvPolynomial sigma R),
      dc R P <= labpc R P - 1) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma] {P : MvPolynomial sigma F},
      MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0 ->
      rdc F P <= labpc F P - 1) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma] {P : MvPolynomial sigma F},
      MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0 ->
      dc F P <= rdc F P) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] (P : MvPolynomial sigma R),
      labpc R P = immc R P + 1) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d : Nat}, 1 <= d ->
      forall {P : MvPolynomial sigma R}, P.IsHomogeneous d ->
      dlabpc R d P = himmc R d P + 1)
  -- Section 4 (Theorem 4.1(5)): repaired 0-indexed homogenization chain
  -- `abpc <= labpc <= dlabpc <= (d + 1) * abpc`, constructive `2 + (d - 1) * n` witness, and
  -- concrete witnesses for 1-indexed truncation and constant sink-edge contraction.
  sec4_thm41_part5_homogenization :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] (P : MvPolynomial sigma R),
      abpc R P <= labpc R P) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d : Nat}, 1 <= d ->
      forall {P : MvPolynomial sigma R}, P.IsHomogeneous d ->
      labpc R P <= dlabpc R d P) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d : Nat}, 1 <= d ->
      forall {P : MvPolynomial sigma R}, P.IsHomogeneous d ->
      dlabpc R d P <= (d + 1) * abpc R P) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d n : Nat}, 1 <= d ->
      forall {P : MvPolynomial sigma R}, P.IsHomogeneous d -> HasABP R P n ->
      HasDegLayeredABP R d P (2 + (d - 1) * n) /\ 2 + (d - 1) * n <= (d + 1) * n) /\
    (forall (R : Type) [CommRing R] [Nontrivial R],
      let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
      let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
      MvPolynomial.homogeneousComponent 2 x0 = 0 /\ Ne (0 : MvPolynomial (Fin 2) R) (x0 * x1)) /\
    (forall (R : Type) [CommRing R],
      let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 0 (by decide))
      let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X (Fin.mk 1 (by decide))
      let G : ABP R (Fin 2) 4 :=
        { size_ge_two := by decide
          src := Fin.mk 0 (by decide)
          snk := Fin.mk 3 (by decide)
          src_ne_snk := by decide
          edgeWeight := fun u v =>
            if u.val = 0 /\ v.val = 1 then AffineForm.var (Fin.mk 0 (by decide)) 1
            else if u.val = 1 /\ v.val = 2 then AffineForm.var (Fin.mk 1 (by decide)) 1
            else if u.val = 2 /\ v.val = 3 then AffineForm.const 1
            else AffineForm.zero
          acyclic := by
            intro u v huv
            have h1 : Not (u.val = 0 /\ v.val = 1) := by omega
            have h2 : Not (u.val = 1 /\ v.val = 2) := by omega
            have h3 : Not (u.val = 2 /\ v.val = 3) := by omega
            simp only [h1, h2, h3, ite_false] }
      (forall u : Fin 4, G.linAdjMatrix u G.snk = 0) /\
        (G.homogenizeToHomogIMM 2 (by decide)).eval = x0 * x1)
  -- Section 3 (Proposition 3.2 and Lemma 3.3): repaired Mahajan-Vinay layer counts, exact size
  -- `(m^3 - m) / 3 + 2`, inline clow-involution evaluation to `detPoly`, and refutation witnesses.
  sec3_prop32_lemma33_mv_clow :
    (forall {m : Nat}, 1 <= m -> Fintype.card (MVVertex m 0) = 1) /\
    (forall {m k : Nat}, 1 <= k -> k < m ->
      Fintype.card (MVVertex m k) = k * (k + 1) / 2 + k * (m - k)) /\
    (forall {m : Nat}, 1 <= m ->
      Finset.sum Finset.univ (fun k : Fin m => Fintype.card (MVVertex m k.val)) =
        (m ^ 3 - m) / 3 + 1) /\
    (forall (R : Type) [CommRing R] (m : Nat) (hm : 1 <= m),
      (mvHomogIMM R m hm).size = (m ^ 3 - m) / 3 + 1) /\
    (forall (R : Type) [CommRing R] (m : Nat) (hm : 1 <= m),
      (mvHomogIMM R m hm).size + 1 = (m ^ 3 - m) / 3 + 2) /\
    (forall (R : Type) [CommRing R] {m : Nat} (hm : 1 <= m),
      (mvHomogIMM R m hm).eval = detPoly R m) /\
    (forall (R : Type) [CommRing R] {m : Nat} (hm : 1 <= m),
      (mvDegLayeredABP R m hm).toLayeredABP.toABP.eval = detPoly R m) /\
    (Fintype.card (MVVertex 3 2) = 5 /\
      Ne (Fintype.card (MVVertex 3 2)) (2 * (2 + 1) / 2 + 2 * (3 - 1))) /\
    Not (mvLayerPred 3 1 (Fin.mk 2 (by decide), Fin.mk 2 (by decide)))
  -- Sections 2 and 4 (Proposition 2.3 and Theorem 4.1(2),(3b)): Mahajan-Vinay regular
  -- determinantal bound `rdc(det_m) <= (m^3 - m) / 3 + 1` and `labpc`/`rdc` upper bounds via `dc`.
  sec2_prop23_and_thm41_mv_parts :
    (forall (F : Type) [Field F] {m : Nat}, 1 <= m ->
      rdc F (detPoly F m) <= (m ^ 3 - m) / 3 + 1) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] (P : MvPolynomial sigma R),
      labpc R P <= ((dc R P) ^ 3 - dc R P) / 3 + 2) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma] {P : MvPolynomial sigma F},
      MvPolynomial.eval (fun _ : sigma => (0 : F)) P = 0 ->
      rdc F P <= ((dc F P) ^ 3 - dc F P) / 3 + 1)
  -- Section 4 (Remark 4.5): repaired comparisons among `traceHimmc`, `himmc`, and `hmpc`, plus
  -- concrete witnesses for the characteristic-2 obstruction and the `n_0 = 1` separation.
  sec4_remark45_matpow :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d : Nat}
      {P : MvPolynomial sigma R},
      (Exists fun n => HasHomogMatPow R d P n) -> traceHimmc R d P <= d * hmpc R d P) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {d : Nat}
      {P : MvPolynomial sigma R},
      (Exists fun n => HasHomogMatPow R d P n) ->
      himmc R d P <= 1 + (d - 1) * (hmpc R d P * hmpc R d P)) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma] {d : Nat},
      1 <= d -> Ne (d : F) 0 ->
      forall {P : MvPolynomial sigma F}, P.IsHomogeneous d ->
      hmpc F d P <= himmc F d P) /\
    (forall n : Nat,
      Not (HasHomogMatPow (ZMod 2) 2
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) *
          MvPolynomial.X (1 : Fin 2)) n)) /\
    (forall (F : Type) [Field F], Ne (2 : F) 0 ->
      let P : MvPolynomial (Prod (Fin 5) (Fin 5)) F := Matrix.trace ((genericMatrix F 5) ^ 2)
      hmpc F 2 P <= 5 /\ 14 <= himmc F 2 P /\ 2 * hmpc F 2 P < himmc F 2 P)
  -- Section 5 (Grenet constructions): explicit size-`(2^m - 1)` column-wise multilinear IMMs for
  -- `permPoly` and `detPoly` over every commutative ring, plus `rdc(perm_m) <= 2^m - 1`.
  sec5_grenet_upper_bounds :
    (forall (R : Type) [CommRing R] (m : Nat) (hm : 1 <= m),
      (grenetPermIMM R m hm).size = 2 ^ m - 1 /\
      IsColMultilinearIMM (grenetPermIMM R m hm) /\
      (grenetPermIMM R m hm).eval = permPoly R m) /\
    (forall (R : Type) [CommRing R] (m : Nat) (hm : 1 <= m),
      (grenetDetIMM R m hm).size = 2 ^ m - 1 /\
      IsColMultilinearIMM (grenetDetIMM R m hm) /\
      (grenetDetIMM R m hm).eval = detPoly R m) /\
    (forall (F : Type) [Field F] (m : Nat), 1 <= m -> rdc F (permPoly F m) <= 2 ^ m - 1)
  -- Section 5 (Theorem 2.6): local `L x R` submatrix width, size, and transpose-width lower
  -- bounds `>= R.choose L` for homogeneous IMMs computing `permPoly` or `detPoly`.
  sec5_thm26_submatrix_lower_bounds :
    (forall (F : Type) [Field F] {m L R : Nat}
      (M : HomogIMM F (Prod (Fin m) (Fin m)) m), M.eval = permPoly F m ->
      forall {I J : Finset (Fin m)} (hI : I.card = L), J.card = R ->
      HasSubmatrixOnlyInPrefix M I J L ->
      R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
        (by have h := Finset.card_le_univ I; rw [Fintype.card_fin] at h; omega))) /\
      R.choose L <= M.size) /\
    (forall (F : Type) [Field F] {m L R : Nat}
      (M : HomogIMM F (Prod (Fin m) (Fin m)) m), M.eval = detPoly F m ->
      forall {I J : Finset (Fin m)} (hI : I.card = L), J.card = R ->
      HasSubmatrixOnlyInPrefix M I J L ->
      R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
        (by have h := Finset.card_le_univ I; rw [Fintype.card_fin] at h; omega))) /\
      R.choose L <= M.size) /\
    (forall (F : Type) [Field F] {m L R : Nat}
      (M : HomogIMM F (Prod (Fin m) (Fin m)) m), M.eval = permPoly F m ->
      forall {I J : Finset (Fin m)}, I.card = R -> forall (hJ : J.card = L),
      HasSubmatrixOnlyInPrefix M I J L ->
      R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
        (by have h := Finset.card_le_univ J; rw [Fintype.card_fin] at h; omega)))) /\
    (forall (F : Type) [Field F] {m L R : Nat}
      (M : HomogIMM F (Prod (Fin m) (Fin m)) m), M.eval = detPoly F m ->
      forall {I J : Finset (Fin m)}, I.card = R -> forall (hJ : J.card = L),
      HasSubmatrixOnlyInPrefix M I J L ->
      R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
        (by have h := Finset.card_le_univ J; rw [Fintype.card_fin] at h; omega))))
  -- Section 5 (Theorem 2.4): exact column-wise multilinear layer-width lower bounds `m.choose s`
  -- and exact complexities `colMultilinearHimmc = 2^m - 1`, `colMultilinearDlabpc = 2^m`.
  sec5_thm24_colMultilinear_exact :
    (forall (F : Type) [Field F] {m : Nat} (M : HomogIMM F (Prod (Fin m) (Fin m)) m),
      IsColMultilinearIMM M -> M.eval = permPoly F m ->
      (forall s : Fin (m + 1), m.choose s.val <= M.width s) /\ 2 ^ m - 1 <= M.size) /\
    (forall (F : Type) [Field F] {m : Nat} (M : HomogIMM F (Prod (Fin m) (Fin m)) m),
      IsColMultilinearIMM M -> M.eval = detPoly F m ->
      (forall s : Fin (m + 1), m.choose s.val <= M.width s) /\ 2 ^ m - 1 <= M.size) /\
    (forall (F : Type) [Field F] (m : Nat), 1 <= m ->
      colMultilinearHimmc F m (permPoly F m) = 2 ^ m - 1 /\
      colMultilinearHimmc F m (detPoly F m) = 2 ^ m - 1 /\
      colMultilinearDlabpc F m (permPoly F m) = 2 ^ m /\
      colMultilinearDlabpc F m (detPoly F m) = 2 ^ m)
  -- Section 6 (base core): standard-form reduction for regular representations, rank-1 outer
  -- product characterization, and read-once implies rank-1.
  sec6_standard_form_and_rankOne :
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma]
      {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n},
      IsRegularDetRep rep -> IsRankKDetRep rep k ->
      Exists fun rep' : AffineDetRep F f n => IsStandardDetRep rep' /\ IsRankKDetRep rep' k) /\
    (forall (F : Type) [Field F] {n : Nat} (M : Matrix (Fin n) (Fin n) F),
      M.rank <= 1 <-> Exists fun u : Fin n -> F => Exists fun v : Fin n -> F =>
        forall i j : Fin n, M i j = u i * v j) /\
    (forall (F : Type) [Field F] (sigma : Type) [Fintype sigma]
      {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n},
      IsReadOnceDetRep rep -> IsRankKDetRep rep 1)
  -- Section 6 (degree 0..3 expansion): exact homogeneous components of `det(Lambda + L)` over
  -- every commutative ring.
  sec6_deg_zero_to_three_expansion :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {n : Nat}, 1 <= n ->
      forall (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R)),
      (forall i j : Fin n, (L i j).IsHomogeneous 1) ->
      MvPolynomial.homogeneousComponent 0
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) = 0) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {n : Nat} (hn : 1 <= n)
      (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R)),
      (forall i j : Fin n, (L i j).IsHomogeneous 1) ->
      MvPolynomial.homogeneousComponent 1
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
        L (Fin.mk 0 hn) (Fin.mk 0 hn)) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {n : Nat} (hn : 1 <= n)
      (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R)),
      (forall i j : Fin n, (L i j).IsHomogeneous 1) ->
      L (Fin.mk 0 hn) (Fin.mk 0 hn) = 0 ->
      MvPolynomial.homogeneousComponent 2
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
        - Finset.sum (Finset.univ.erase (Fin.mk 0 hn))
            (fun k : Fin n => L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn))) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] {n : Nat} (hn : 1 <= n)
      (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R)),
      (forall i j : Fin n, (L i j).IsHomogeneous 1) ->
      L (Fin.mk 0 hn) (Fin.mk 0 hn) = 0 ->
      Finset.sum (Finset.univ.erase (Fin.mk 0 hn))
        (fun k : Fin n => L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn)) = 0 ->
      MvPolynomial.homogeneousComponent 3
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
        Finset.sum (Finset.univ.erase (Fin.mk 0 hn)) (fun l : Fin n =>
          Finset.sum (Finset.univ.erase (Fin.mk 0 hn)) (fun k : Fin n =>
            L (Fin.mk 0 hn) l * L l k * L k (Fin.mk 0 hn))))
  -- Section 6 (Lemma 6.1(I)-(II), repaired Lemma 6.4, and sharpness witnesses): sharp `m = 2`
  -- rank-1 regular `3 x 3` witnesses for `det_2`/`perm_2` and the `k != l` counterexample.
  sec6_lemma61_and_lemma64 :
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma]
      {f : MvPolynomial sigma R} {m n : Nat}, 2 <= m -> f.IsHomogeneous m ->
      forall {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep),
      repLinPolyMat rep (Fin.mk 0 hstd.1) (Fin.mk 0 hstd.1) = 0 /\
        forall s : sigma, rep.linPart (Fin.mk 0 hstd.1, Fin.mk 0 hstd.1) s = 0) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma]
      {f : MvPolynomial sigma R} {m n : Nat}, 3 <= m -> f.IsHomogeneous m ->
      forall {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep),
      Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1))
        (fun k : Fin n =>
          repLinPolyMat rep (Fin.mk 0 hstd.1) k * repLinPolyMat rep k (Fin.mk 0 hstd.1)) = 0) /\
    (forall (R : Type) [CommRing R] (sigma : Type) [Fintype sigma] [DecidableEq sigma]
      {f : MvPolynomial sigma R} {n : Nat}, f.IsHomogeneous 3 ->
      forall {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
        {v1 v2 v3 : sigma}, Ne v1 v2 -> Ne v1 v3 -> Ne v2 v3 ->
      Ne (f.coeff (mon3 v1 v2 v3)) 0 ->
      Exists fun l : Fin n => Exists fun k : Fin n =>
        Ne l (Fin.mk 0 hstd.1) /\ Ne k (Fin.mk 0 hstd.1) /\
        Exists fun a : sigma => Exists fun b : sigma => Exists fun c : sigma =>
          ((a = v1 /\ b = v2 /\ c = v3) \/ (a = v1 /\ b = v3 /\ c = v2) \/
           (a = v2 /\ b = v1 /\ c = v3) \/ (a = v2 /\ b = v3 /\ c = v1) \/
           (a = v3 /\ b = v1 /\ c = v2) \/ (a = v3 /\ b = v2 /\ c = v1)) /\
          Ne (rep.linPart (Fin.mk 0 hstd.1, l) a) 0 /\
          Ne (rep.linPart (l, k) b) 0 /\
          Ne (rep.linPart (k, Fin.mk 0 hstd.1) c) 0) /\
    (forall (F : Type) [Field F] (isDet : Bool),
      Exists fun rep : AffineDetRep F (permOrDetPoly F 2 isDet) 3 =>
        IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
        IsRankKDetRep rep 1) /\
    (forall (F : Type) [Field F],
      Exists fun rep : AffineDetRep F (detPoly F 2) 3 =>
        IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
        IsRankKDetRep rep 1 /\
        Ne (Finset.sum (Finset.univ.erase (0 : Fin 3))
          (fun k : Fin 3 => repLinPolyMat rep 0 k * repLinPolyMat rep k 0)) 0) /\
    (forall (F : Type) [Field F],
      Exists fun rep : AffineDetRep F (permPoly F 2) 3 =>
        IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
        IsRankKDetRep rep 1) /\
    (forall (F : Type) [Field F],
      Exists fun rep : AffineDetRep F
          (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) 3 =>
        IsStandardDetRep rep /\
        (forall l k : Fin 3, Ne l 0 -> Ne k 0 -> Ne l k ->
          forall s : Fin 3, rep.linPart (l, k) s = 0) /\
        (Ne (rep.linPart (0, 1) 0) 0 /\ Ne (rep.linPart (1, 1) 2) 0 /\
          Ne (rep.linPart (1, 0) 1) 0))
  -- Section 6 (Lemma 6.3): base impossibility for `perm_3` and `det_3` over every field `F`
  -- (including `ZMod 2`), plus explicit step-(15) and elimination-conjugation witnesses.
  sec6_lemma63_impossibility :
    (forall (F : Type) [Field F],
      Exists fun L : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) F) =>
        L 0 0 = 0 /\ L 0 1 = 0 /\
        Finset.sum (Finset.univ.erase (0 : Fin 4)) (fun k : Fin 4 => L 0 k * L k 0) = 0 /\
        Ne (L 2 0) 0 /\ L 1 0 = 0 /\ L 3 0 = MvPolynomial.X 1 /\ Ne (L 0 2) 0) /\
    (forall (F : Type) [Field F],
      Exists fun X1 : Matrix (Fin 5) (Fin 5) F => Exists fun X2 : Matrix (Fin 5) (Fin 5) F =>
        Exists fun c : Fin 5 -> F =>
          X1.rank <= 1 /\ X2.rank <= 1 /\ c 0 = 0 /\ c 2 = 0 /\
          Ne (X1 2 0) 0 /\ Ne (X2 4 2) 0 /\
          (elimColMat 2 c * X1 * elimColMat 2 (fun a => -c a)) 3 0 = 0 /\
          forall i : Fin 5, (elimColMat 2 c * X2 * elimColMat 2 (fun a => -c a)) i 2 = 0) /\
    (forall (F : Type) [Field F] {n : Nat} (isDet : Bool),
      Not (HasRankKRegularDetRep F (permOrDetPoly F 3 isDet) n 1)) /\
    (forall (F : Type) [Field F] {n : Nat},
      Not (HasRankKRegularDetRep F (detPoly F 3) n 1)) /\
    (forall (F : Type) [Field F] {n : Nat},
      Not (HasRankKRegularDetRep F (permPoly F 3) n 1))
  -- Section 6 (Lemma 6.2(1)-(2), Matrix Determinant Lemma, and scalar extension): specialization
  -- preservation, sharp `|F| >= 3` rank-1 descent, `ZMod 2` sharpness witness, and `mapDetRep`.
  sec6_lemma62_and_scalar_extension :
    (forall (F : Type) [Field F] {m n k : Nat} {isDet : Bool}
      {rep : AffineDetRep F (permOrDetPoly F (m + 1) isDet) n},
      IsRankKDetRep rep k -> forall y0 : F, IsRankKDetRep (restrictDetRep rep y0) k) /\
    (forall (F : Type) [Field F] {m0 m n k : Nat} (isDet : Bool), m0 <= m ->
      HasRankKDetRep F (permOrDetPoly F m isDet) n k ->
      HasRankKDetRep F (permOrDetPoly F m0 isDet) n k) /\
    (forall (F : Type) [Field F] {d : Nat} (u v : Fin d -> F),
      (1 + Matrix.of fun i j : Fin d => u i * v j).det =
        1 + Finset.sum Finset.univ (fun i : Fin d => u i * v i)) /\
    (forall (F : Type) [Field F] {m0 m n : Nat} (isDet : Bool), 1 <= m0 -> m0 <= m ->
      (Exists fun y1 : F => Exists fun y2 : F => Ne y1 0 /\ Ne y2 0 /\ Ne y1 y2) ->
      HasRankKRegularDetRep F (permOrDetPoly F m isDet) n 1 ->
      HasRankKRegularDetRep F (permOrDetPoly F m0 isDet) n 1) /\
    (forall (F : Type) [Field F] [Infinite F] {m0 m n k : Nat} (isDet : Bool),
      1 <= m0 -> m0 <= m ->
      HasRankKRegularDetRep F (permOrDetPoly F m isDet) n k ->
      HasRankKRegularDetRep F (permOrDetPoly F m0 isDet) n k) /\
    (Exists fun L : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
      Exists fun X : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
        L.rank = 2 /\ X.rank <= 1 /\
        forall y0 : ZMod 2, Ne y0 0 -> (L + HSMul.hSMul y0 X).rank <= 1) /\
    (forall (F K : Type) [Field F] [Field K] (phi : RingHom F K) {n : Nat}
      (M : Matrix (Fin n) (Fin n) F),
      (M.map phi).rank = M.rank) /\
    (forall (F K : Type) [Field F] [Field K] (phi : RingHom F K)
      {m n k : Nat} {isDet : Bool} {rep : AffineDetRep F (permOrDetPoly F m isDet) n},
      IsRegularDetRep rep -> IsRankKDetRep rep k ->
      IsRegularDetRep (mapDetRep phi rep) /\ IsRankKDetRep (mapDetRep phi rep) k)
  -- Section 2 (Theorem 2.9 and read-once corollary): unconditional impossibility of rank-1 and
  -- read-once regular determinantal representations of `perm_m` and `det_m` for all `3 <= m`
  -- over every field `F` (including `ZMod 2` and arbitrary characteristic).
  sec2_thm29_impossibility :
    (forall (F : Type) [Field F] {m n : Nat} (isDet : Bool), 3 <= m ->
      Not (HasRankKRegularDetRep F (permOrDetPoly F m isDet) n 1)) /\
    (forall (F : Type) [Field F] {m n : Nat}, 3 <= m ->
      Not (HasRankKRegularDetRep F (permPoly F m) n 1)) /\
    (forall (F : Type) [Field F] {m n : Nat}, 3 <= m ->
      Not (HasRankKRegularDetRep F (detPoly F m) n 1)) /\
    (forall (F : Type) [Field F] {m n : Nat}, 3 <= m ->
      Not (HasReadOnceRegularDetRep F (permPoly F m) n)) /\
    (forall (F : Type) [Field F] {m n : Nat}, 3 <= m ->
      Not (HasReadOnceRegularDetRep F (detPoly F m) n))

/-- Canonical instantiation of `IkenmeyerL16Atlas` assembling all formalized theorems,
propositions, lemmas, remarks, and explicit counterexample witnesses. -/
def ikenmeyerL16_atlas : IkenmeyerL16Atlas where
  sec3_prop31_repaired :=
    And.intro (fun _ _ _ _ _ _ h => prop31_hasDetRep_of_hasLayeredABP h)
      (And.intro (fun _ _ _ _ _ _ h hzero => prop31_hasRegularDetRep_of_hasLayeredABP h hzero)
        (And.intro (fun R _ => prop31_sign_parity_L1_witness R)
          (fun R _ => prop31_sign_parity_L2_witness R)))
  sec4_thm41_core_parts :=
    And.intro (fun R _ _ _ P => thm41_part1_dc_le_labpc_sub_one (R := R) P)
      (And.intro (fun F _ _ _ _ hzero => thm41_part1_rdc_le_labpc_sub_one (F := F) hzero)
        (And.intro (fun F _ _ _ _ hzero => thm41_part3_dc_le_rdc (F := F) hzero)
          (And.intro (fun R _ _ _ P => thm41_part4_labpc_eq_immc_add_one (R := R) P)
            (fun R _ _ _ _ hd _ hP => thm41_part4_dlabpc_eq_himmc_add_one (R := R) hd hP))))
  sec4_thm41_part5_homogenization :=
    And.intro (fun R _ _ _ P => thm41_part5_abpc_le_labpc (R := R) P)
      (And.intro (fun R _ _ _ _ hd _ hP => thm41_part5_labpc_le_dlabpc (R := R) hd hP)
        (And.intro (fun R _ _ _ _ hd _ hP => thm41_part5_dlabpc_le_mul_abpc (R := R) hd hP)
          (And.intro (fun R _ _ _ _ _ hd _ hP h => thm41_part5_constructive (R := R) hd hP h)
            (And.intro (fun R _ _ => thm41_part5_oneIndexed_truncation_witness R)
              (fun R _ => thm41_part5_const_sink_edge_witness R)))))
  sec3_prop32_lemma33_mv_clow :=
    And.intro (fun hm => card_mvVertex_zero hm)
      (And.intro (fun hk1 hkm => card_mvVertex_pos hk1 hkm)
        (And.intro (fun hm => sum_card_mvVertex hm)
          (And.intro (fun R _ m hm => mvHomogIMM_size (R := R) m hm)
            (And.intro (fun R _ m hm => mvDegLayeredABP_size (R := R) m hm)
              (And.intro (fun R _ _ hm => mvHomogIMM_eval_eq_detPoly (R := R) hm)
                (And.intro (fun R _ _ hm => mvDegLayeredABP_eval_eq_detPoly (R := R) hm)
                  (And.intro lemma33_layer_count_typo_witness
                    prop32_out_of_range_target_witness)))))))
  sec2_prop23_and_thm41_mv_parts :=
    And.intro (fun F _ _ hm => prop23_rdc_detPoly_le (F := F) hm)
      (And.intro (fun R _ _ _ P => thm41_part2_labpc_le_phi_dc (R := R) P)
        (fun F _ _ _ _ hzero => thm41_part3_rdc_le_phi_dc_sub_one (F := F) hzero))
  sec4_remark45_matpow :=
    And.intro (fun R _ _ _ _ _ h => remark45_traceHimmc_le_mul_hmpc (R := R) h)
      (And.intro (fun R _ _ _ _ _ h => remark45_himmc_le_one_add_mul_sq_hmpc (R := R) h)
        (And.intro (fun F _ _ _ _ hd1 hdF _ hP => remark45_hmpc_le_himmc (F := F) hd1 hdF hP)
          (And.intro remark45_char2_obstruction_witness
            (fun F _ h2 => remark45_n0_one_himmc_gt_two_hmpc_witness (F := F) h2))))
  sec5_grenet_upper_bounds :=
    And.intro (fun R _ m hm =>
      And.intro (grenetPermIMM_size R m hm)
        (And.intro (grenetPermIMM_isColMultilinear R m hm) (grenetPermIMM_eval R m hm)))
      (And.intro (fun R _ m hm =>
        And.intro (grenetDetIMM_size R m hm)
          (And.intro (grenetDetIMM_isColMultilinear R m hm) (grenetDetIMM_eval R m hm)))
        (fun F _ m hm => grenetPerm_rdc_le F m hm))
  sec5_thm26_submatrix_lower_bounds :=
    And.intro (fun _ _ _ _ _ M heval _ _ hI hJ hsub =>
      And.intro (thm26_perm_width_ge_choose M heval hI hJ hsub)
        (thm26_perm_size_ge_choose M heval hI hJ hsub))
      (And.intro (fun _ _ _ _ _ M heval _ _ hI hJ hsub =>
        And.intro (thm26_det_width_ge_choose M heval hI hJ hsub)
          (thm26_det_size_ge_choose M heval hI hJ hsub))
        (And.intro (fun _ _ _ _ _ M heval _ _ hI hJ hsub =>
          thm26_perm_transpose_width_ge_choose M heval hI hJ hsub)
          (fun _ _ _ _ _ M heval _ _ hI hJ hsub =>
            thm26_det_transpose_width_ge_choose M heval hI hJ hsub)))
  sec5_thm24_colMultilinear_exact :=
    And.intro (fun _ _ _ M hcm heval => thm24_perm_colMultilinear_width_ge_choose M hcm heval)
      (And.intro (fun _ _ _ M hcm heval => thm24_det_colMultilinear_width_ge_choose M hcm heval)
        (fun F _ m hm =>
          And.intro (thm24_colMultilinearHimmc_permPoly F m hm)
            (And.intro (thm24_colMultilinearHimmc_detPoly F m hm)
              (And.intro (thm24_colMultilinearDlabpc_permPoly F m hm)
                (thm24_colMultilinearDlabpc_detPoly F m hm)))))
  sec6_standard_form_and_rankOne :=
    And.intro (fun _ _ _ _ _ _ _ _ hreg hrk => exists_standard_of_regular hreg hrk)
      (And.intro (fun _ _ _ M => matrix_rank_le_one_iff_outer M)
        (fun _ _ _ _ _ _ _ hro => isReadOnceDetRep_implies_isRankOne hro))
  sec6_deg_zero_to_three_expansion :=
    And.intro (fun _ _ _ _ _ hn L hL => det_standard_homogPart_zero hn L hL)
      (And.intro (fun _ _ _ _ _ hn L hL => det_standard_homogPart_one hn L hL)
        (And.intro (fun _ _ _ _ _ hn L hL h00 => det_standard_homogPart_two hn L hL h00)
          (fun _ _ _ _ _ hn L hL h00 hquad => det_standard_homogPart_three hn L hL h00 hquad)))
  sec6_lemma61_and_lemma64 :=
    And.intro (fun _ _ _ _ _ _ _ hm hf _ hstd => lemma61_partI hm hf hstd)
      (And.intro (fun _ _ _ _ _ _ _ hm hf _ hstd => lemma61_partII hm hf hstd)
        (And.intro (fun _ _ _ _ _ _ _ hf _ hstd _ _ _ h12 h13 h23 hcoeff =>
          lemma64_repaired hf hstd h12 h13 h23 hcoeff)
          (And.intro (fun F _ isDet => permOrDet2_rankOne_regular_witness F isDet)
            (And.intro (fun F _ => det2_rankOne_regular_witness F)
              (And.intro (fun F _ => perm2_rankOne_regular_witness F)
                (fun F _ => lemma64_distinct_index_counterexample F))))))
  sec6_lemma63_impossibility :=
    And.intro (fun F _ => lemma63_step15_rank_one_required_witness F)
      (And.intro (fun F _ => lemma63_elim_conj_zeroing_witness F)
        (And.intro (fun F _ _ isDet => lemma63_no_rankOne_regular_permOrDet3 (F := F) isDet)
          (And.intro (fun F _ _ => lemma63_no_rankOne_regular_det3 (F := F))
            (fun F _ _ => lemma63_no_rankOne_regular_perm3 (F := F)))))
  sec6_lemma62_and_scalar_extension :=
    And.intro (fun _ _ _ _ _ _ _ hrk y0 => restrictDetRep_isRankK hrk y0)
      (And.intro (fun F _ _ _ _ _ isDet hle h => lemma62_part1 (F := F) isDet hle h)
        (And.intro (fun _ _ _ u v => det_one_add_outer u v)
          (And.intro (fun F _ _ _ _ isDet hm0 hle hcard3 h =>
            lemma62_part2_rankOne (F := F) isDet hm0 hle hcard3 h)
            (And.intro (fun F _ _ _ _ _ _ isDet hm0 hle h =>
              lemma62_part2_general (F := F) isDet hm0 hle h)
              (And.intro lemma62_part2_zmod2_sharpness_witness
                (And.intro (fun _ _ _ _ phi _ M => rank_map_fieldHom phi M)
                  (fun _ _ _ _ phi _ _ _ _ _ hreg hrk => mapDetRep_preserves phi hreg hrk)))))))
  sec2_thm29_impossibility :=
    And.intro (fun F _ _ _ isDet hm => thm29_no_rankOne_regular_permOrDet (F := F) isDet hm)
      (And.intro (fun F _ _ _ hm => thm29_no_rankOne_regular_permPoly (F := F) hm)
        (And.intro (fun F _ _ _ hm => thm29_no_rankOne_regular_detPoly (F := F) hm)
          (And.intro (fun F _ _ _ hm => thm29_no_readOnce_regular_permPoly (F := F) hm)
            (fun F _ _ _ hm => thm29_no_readOnce_regular_detPoly (F := F) hm))))

/-- Convenience summary combining the regular determinantal upper bounds (Proposition 2.3 and
Grenet), exact column-wise multilinear IMM complexities (Theorem 2.4), and rank-1/read-once
regular determinantal impossibility (Theorem 2.9) for every `3 <= m` over every field `F`. -/
theorem ikenmeyerL16_perm_det_summary (F : Type) [Field F] {m : Nat} (hm : 3 <= m) :
    rdc F (detPoly F m) <= (m ^ 3 - m) / 3 + 1 /\
    rdc F (permPoly F m) <= 2 ^ m - 1 /\
    colMultilinearHimmc F m (permPoly F m) = 2 ^ m - 1 /\
    colMultilinearHimmc F m (detPoly F m) = 2 ^ m - 1 /\
    (forall n : Nat, Not (HasRankKRegularDetRep F (permPoly F m) n 1)) /\
    (forall n : Nat, Not (HasRankKRegularDetRep F (detPoly F m) n 1)) /\
    (forall n : Nat, Not (HasReadOnceRegularDetRep F (permPoly F m) n)) /\
    (forall n : Nat, Not (HasReadOnceRegularDetRep F (detPoly F m) n)) := by
  have hm1 : 1 <= m := Nat.le_trans (by decide) hm
  have hcm := ikenmeyerL16_atlas.sec5_thm24_colMultilinear_exact.2.2 F m hm1
  exact And.intro (ikenmeyerL16_atlas.sec2_prop23_and_thm41_mv_parts.1 F hm1)
    (And.intro (ikenmeyerL16_atlas.sec5_grenet_upper_bounds.2.2 F m hm1)
      (And.intro hcm.1
        (And.intro hcm.2.1
          (And.intro (fun _ => ikenmeyerL16_atlas.sec2_thm29_impossibility.2.1 F hm)
            (And.intro (fun _ => ikenmeyerL16_atlas.sec2_thm29_impossibility.2.2.1 F hm)
              (And.intro (fun _ => ikenmeyerL16_atlas.sec2_thm29_impossibility.2.2.2.1 F hm)
                (fun _ => ikenmeyerL16_atlas.sec2_thm29_impossibility.2.2.2.2 F hm)))))))

end PNP.IkenmeyerL16PermDetModelsAtlas
