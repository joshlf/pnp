/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.JansenQS10OABPCore
import PNP.JansenQS10OABPRankAndDecomp
import PNP.JansenQS10HierarchyAndOrderLB
import PNP.JansenQS10OddIntervalLB
import PNP.JansenQS10OddIntervalAndPermDetLB

/-!
# Ordered Algebraic Branching Programs: Complete Read-Hierarchy and Lower-Bound Atlas

This zero-direct-`Mathlib` atlas unifies the self-contained formalization of Maurice Jansen,
Youming Qiao, and Jayalal Sarma M.N., *"Bounding the Width of Ordered Algebraic Branching
Programs"* (*FSTTCS 2010*, LIPIcs Vol. 8, pp. 296-307; full preprint `arXiv:1002.1496v1`,
Sections 2, 3, 6, and Appendix A, cleanly scoped without the Zariski-closure polynomial identity
testing algorithms of Sections 4-5).

Every result across all five upstream modules is proved with zero external black-box assumptions,
zero dependence on real analysis, and validity over arbitrary fields (including characteristic 2):

1. **Core Model and Read-Preserving Obliviousification (`PNP.JansenQS10OABPCore`):**
   - Strictly layered `pi`-ordered and `pi`-oblivious algebraic branching programs (`OrderedABP`),
     per-variable read counts (`readCount`, `maxRead`, `IsReadR`), and polynomial semantics
     (`evalPoly`).
   - **Lemma 2** (`obliviousify`): read-preserving conversion of any `pi`-ordered ABP into a
     `pi`-oblivious ABP via a two-state (`mid_ready`/`mid_fresh`) bypass construction with an
     explicit `n = 0` constant guard, preserving `evalPoly`, `readCount`, and `maxRead` while
     keeping `size <= 3 * n * A.numVerts + 2` and `width <= 2 * A.numVerts`.
2. **Non-Commutative Bridge, Partial-Derivative Matrix, and Decompositions
   (`PNP.JansenQS10OABPRankAndDecomp`):**
   - Non-commutative equivalence bridge (`evalPoly_eq_zero_iff_evalNCPoly_eq_zero`,
     `ncCompiledVerts_le`) connecting `OrderedABP` to `PNP.Nisan91NonCommABPCore.NCABP`.
   - Partial-derivative matrix (`partialDerivMat`), rank subadditivity (`matrix_rank_add_le`),
     and disjoint-variable Kronecker factorization (`partialDerivMat_mul_disjoint_kronecker`).
   - **Lemma 6** (`indepSet_decomp`), **Corollary 1** (`pderiv_decomp`), **Lemma 7**
     (`read_ge_pderivMat_rank`), and the prefix-suffix cut rank upper bounds
     (`cut_decomp_rank_le_after_eval`, `cut_decomp_rank_le`).
3. **Strict Read Hierarchy and Variable-Order Separation
   (`PNP.JansenQS10HierarchyAndOrderLB`):**
   - **Lemma 9** (`lemma9_elemSym_upper_bound`, `lemma9_threshold_sharp`): repaired `(a, b)`
     diagonal dynamic-programming ABP `elemSymGridABP` of exact size `(k + 1) * (n - k + 1)`
     and per-variable read bound `min k (n - k + 1)`, proving the `n >= 2 * k - 1` threshold is
     sharp (`elemSymPoly F (2 * k - 2) k` lies in oblivious read-`(k - 1)`), together with a
     formal refutation (`lemma9_page12_typo_refutation`) of the printed p. 12 recurrence typo.
   - **Lemma 8 and Theorem 6** (`lemma8_elemSym_read_lb`, `lemma8_elemSym_not_in_read_pred`,
     `theorem6_strict_read_hierarchy`): strict read hierarchy `R_{k-1} < R_k` witnessed by
     `elemSymPoly F n k` for `2 <= k` and `2 * k - 1 <= n` over every field `F`.
   - **Theorem 7** (`theorem7_order_separation`, `orderSepCorePoly_size_lb`): exponential
     `1` vs. `2 ^ n` variable-order read and size separation on `orderSepPoly F n`, pairing a
     read-1 oblivious ABP of width `<= 2` and size `5 * n + 2` (`orderSepRead1ABP`) with a
     `2 ^ n` read and size lower bound under `sepBadPerm n`.
4. **Full-Rank Even/Odd Interval Polynomials and Universal Read Lower Bound
   (`PNP.JansenQS10OddIntervalLB`):**
   - Inline recursive even- and odd-length interval polynomials (`intervalPoly`), discrete
     intermediate value theorem (`int_discrete_ivt`), and full-rank determinant proofs
     (`intervalPoly_full_rank_det_ne_zero`).
   - **Theorem 1 / Appendix A Claim 3** (`theorem1_claim3_full_rank`) and **Theorem 5**
     (`theorem5_universal_read_lb_fracField`, `theorem5_universal_read_lb_over_F`): universal
     `2 ^ n` read lower bound across every variable ordering `pi`, both over
     `OddIntervalField F n` and directly over the base field `F`.
5. **Exact `2R-2B` Submatrix Lemma and Permanent/Determinant Lower Bounds
   (`PNP.JansenQS10OddIntervalAndPermDetLB`):**
   - Exact `2R-2B` submatrix existence (`exists_2r2b_2x2`), sharpness at a single red entry
     (`not_exists_2r2b_of_single_red`), and greedy extraction of vertex-disjoint `2R-2B` blocks
     (`greedy_2r2b_disjoint`).
   - **Theorem 4** (`theorem4_perm_and_det_oabp_lb`): unconditional exponential `2 ^ (n / 8)`
     (and `2 ^ max 1 (n / 8)` for `2 <= n`) size and read lower bounds for both `permPoly F n`
     and `detPoly F n` over every field `F`, including characteristic 2.
-/

set_option autoImplicit false

namespace PNP.JansenQS10OABPAtlas

open PNP.Nisan91NonCommABPCore
open PNP.JansenQS10OABPCore
open PNP.JansenQS10HierarchyAndOrderLB
open PNP.JansenQS10OddIntervalAndPermDetLB

/-- Unified zero-assumption atlas bundling all formalized theorems, sharp thresholds, paper-erratum
refutations, and lower-bound constructions for Jansen, Qiao, and Sarma M.N. (FSTTCS 2010, Sections
2, 3, 6, and Appendix A). -/
structure JansenQS10Atlas : Type where
  -- Section 2, Lemma 2: read-preserving `pi`-obliviousification with exact polynomial, read-count,
  -- and max-read preservation, `size <= 3 * n * A.numVerts + 2`, and `width <= 2 * A.numVerts`.
  sec2_lemma2_obliviousify :
    forall (F : Type) [CommSemiring F] {n : Nat}
      (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
      A.IsPiOrdered pi ->
      (obliviousify A pi).IsPiOblivious pi /\
      (obliviousify A pi).evalPoly = A.evalPoly /\
      (forall i : Fin n, (obliviousify A pi).readCount i = A.readCount i) /\
      (obliviousify A pi).maxRead = A.maxRead /\
      (obliviousify A pi).size <= 3 * n * A.numVerts + 2 /\
      (obliviousify A pi).width <= 2 * A.numVerts
  -- Section 2 non-commutative bridge: zero-identity equivalence with `evalNCPoly` and vertex bound
  -- for compiled `NCABP` instances.
  sec2_noncomm_bridge :
    (forall (F : Type) [CommRing F] {n : Nat}
      (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
      A.IsPiOrdered pi -> (A.evalPoly = 0 <-> A.evalNCPoly = 0)) /\
    (forall (F : Type) [CommSemiring F] {n d : Nat} (B : NCABP F n d),
      ncCompiledVerts B <= (n + 1) * B.totalSize + 2)
  -- Section 3, Lemma 3 / Lemma 6 / Corollary 1 / Lemma 7 / cut-rank bounds: rank subadditivity,
  -- independent-collection ABP decomposition, partial-derivative decomposition, middle-variable
  -- read lower bound, and prefix-suffix cut specialization rank bounds.
  sec3_rank_and_decomp :
    (forall (F : Type) [Field F] {m n : Type} [Fintype n] (A B : Matrix m n F),
      (A + B).rank <= A.rank + B.rank) /\
    (forall (F : Type) [Field F] {n : Nat}
      (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
      A.IsPiOblivious pi ->
      forall (ell : Nat), ell <= A.depth ->
      forall (P Q : Fin n -> Prop),
        (forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
          A.level e.src < ell -> forall i : Fin n, e.label = .var i -> P i) ->
        (forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
          ell <= A.level e.src -> forall i : Fin n, e.label = .var i -> Q i) ->
        Ne A.evalPoly 0 ->
        exists (w' : Nat) (f g : Fin w' -> MvPolynomial (Fin n) F),
          1 <= w' /\ w' <= A.width /\
          A.evalPoly = Finset.sum Finset.univ (fun j : Fin w' => f j * g j) /\
          LinearIndependent F f /\ LinearIndependent F g /\
          (forall j : Fin w', DependsOnlyOn P (f j)) /\
          (forall j : Fin w', DependsOnlyOn Q (g j)) /\
          (forall a : Fin w' -> F, exists B : OrderedABP F n,
            B.IsPiOblivious pi /\ B.width <= A.width /\
            (forall i : Fin n, B.readCount i <= A.readCount i) /\
            B.evalPoly =
              Finset.sum Finset.univ (fun j : Fin w' => MvPolynomial.C (a j) * f j)) /\
          (forall a : Fin w' -> F, exists B : OrderedABP F n,
            B.IsPiOblivious pi /\ B.width <= A.width /\
            (forall i : Fin n, B.readCount i <= A.readCount i) /\
            B.evalPoly =
              Finset.sum Finset.univ (fun j : Fin w' => MvPolynomial.C (a j) * g j))) /\
    (forall (F : Type) [Field F] {n : Nat}
      (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
      A.IsPiOblivious pi ->
      forall (r : Nat), A.IsReadR r ->
      forall (y : Fin n), Ne (MvPolynomial.pderiv y A.evalPoly) 0 ->
        exists (r' : Nat) (p q : Fin r' -> MvPolynomial (Fin n) F),
          1 <= r' /\ r' <= A.readCount y /\ r' <= r /\
          MvPolynomial.pderiv y A.evalPoly =
            Finset.sum Finset.univ (fun j : Fin r' => p j * q j) /\
          LinearIndependent F p /\ LinearIndependent F q /\
          (forall j : Fin r', DependsOnlyOn (fun v => (pi v).val < (pi y).val) (p j)) /\
          (forall j : Fin r', DependsOnlyOn (fun v => (pi y).val < (pi v).val) (q j)) /\
          (forall a : Fin r' -> F, exists B : OrderedABP F n,
            B.IsPiOblivious pi /\ B.IsReadR r /\
            B.evalPoly =
              Finset.sum Finset.univ (fun j : Fin r' => MvPolynomial.C (a j) * p j)) /\
          (forall a : Fin r' -> F, exists B : OrderedABP F n,
            B.IsPiOblivious pi /\ B.IsReadR r /\
            B.evalPoly =
              Finset.sum Finset.univ (fun j : Fin r' => MvPolynomial.C (a j) * q j))) /\
    (forall (F : Type) [Field F] {n : Nat}
      (A : OrderedABP F (2 * n + 1)) (pi : Equiv.Perm (Fin (2 * n + 1))),
      A.IsPiOrdered pi ->
      let y := pi.symm (Fin.mk n (by omega))
      (partialDerivMat (middleSplitEquiv n)
        (middleDropHom F n pi (MvPolynomial.pderiv y A.evalPoly))).rank <= A.readCount y) /\
    (forall (F : Type) [Field F] {n n' m1 m2 : Nat}
      (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
      A.IsPiOrdered pi ->
      forall (cut : Nat) (part' : Equiv (Fin n') (Sum (Fin m1) (Fin m2)))
        (assign : Fin n -> MvPolynomial (Fin n') F),
        (forall v : Fin n, (pi v).val < cut ->
          DependsOnlyOn (fun w => (part' w).isLeft = true) (assign v)) ->
        (forall v : Fin n, cut <= (pi v).val ->
          DependsOnlyOn (fun w => (part' w).isRight = true) (assign v)) ->
        let phi := MvPolynomial.aeval (R := F) assign
        let isP : Fin n -> Bool := fun v => decide ((pi v).val < cut)
        (partialDerivMat part' (phi A.evalPoly)).rank <=
          (A.edges.filter (isPEdge isP)).length + 1 /\
        (partialDerivMat part' (phi A.evalPoly)).rank <= A.numVerts)
  -- Section 6, Lemma 9: refutation of the printed p. 12 typo, explicit `(a, b)` diagonal DP grid
  -- ABP for `elemSymPoly F n k`, upper bound `min k (n - k + 1)`, and threshold sharpness at
  -- `n = 2 * k - 2`.
  sec6_lemma9_elemSym_ub_and_typo :
    (forall (F : Type) [CommSemiring F] [Nontrivial F] {n k : Nat} (_hk : 2 <= k) (_hkn : k <= n),
      let j := n - k
      let vj : Fin n := Fin.mk j (by omega)
      Ne (MvPolynomial.X vj * elemSymSuffix F n j (k - 1)) (elemSymSuffix F n j k)) /\
    (forall (F : Type) [CommSemiring F] {n k : Nat} (hkn : k <= n),
      (elemSymGridABP F n k hkn).size = (k + 1) * (n - k + 1) /\
      (elemSymGridABP F n k hkn).IsPiOblivious (Equiv.refl (Fin n)) /\
      (forall i : Fin n, (elemSymGridABP F n k hkn).readCount i <= min k (n - k + 1)) /\
      (elemSymGridABP F n k hkn).evalPoly = elemSymPoly F n k) /\
    (forall (F : Type) [CommSemiring F] (n k : Nat), k <= n ->
      InObliviousReadKClass F n (min k (n - k + 1)) (elemSymPoly F n k) /\
      InObliviousReadKClass F n k (elemSymPoly F n k)) /\
    (forall (F : Type) [CommSemiring F] {k : Nat}, 2 <= k ->
      InObliviousReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k) /\
      InReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k))
  -- Section 6, Lemma 8 and Theorem 6: `k` read lower bound on `elemSymPoly F n k` for
  -- `2 * k - 1 <= n` and strict read hierarchy `R_{k-1} < R_k` over every field `F`.
  sec6_lemma8_and_theorem6_read_hierarchy :
    (forall (F : Type) [Field F] {n k : Nat},
      1 <= k -> 2 * k - 1 <= n ->
      forall (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
        A.IsPiOrdered pi -> A.evalPoly = elemSymPoly F n k -> k <= A.maxRead) /\
    (forall (F : Type) [Field F] {n k : Nat},
      1 <= k -> 2 * k - 1 <= n ->
      Not (InReadKClass F n (k - 1) (elemSymPoly F n k))) /\
    (forall (F : Type) [Field F] {n k : Nat},
      2 <= k -> 2 * k - 1 <= n ->
      (forall p, InReadKClass F n (k - 1) p -> InReadKClass F n k p) /\
      InObliviousReadKClass F n k (elemSymPoly F n k) /\
      InReadKClass F n k (elemSymPoly F n k) /\
      Not (InReadKClass F n (k - 1) (elemSymPoly F n k)) /\
      InObliviousReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k))
  -- Section 6, Theorem 7: `1` vs. `2 ^ n` variable-order read and size separation on
  -- `orderSepPoly F n`, together with the `2 ^ n` core size lower bound on `orderSepCorePoly F n`.
  sec6_theorem7_order_separation :
    (forall (F : Type) [Field F] (n : Nat),
      (exists A : OrderedABP F (2 * n + 1),
        A.IsPiOblivious (Equiv.refl (Fin (2 * n + 1))) /\
        A.IsReadR 1 /\
        A.width <= 2 /\
        A.size = 5 * n + 2 /\
        A.evalPoly = orderSepPoly F n) /\
      (forall A : OrderedABP F (2 * n + 1),
        A.IsPiOrdered (sepBadPerm n) ->
        A.evalPoly = orderSepPoly F n ->
        2 ^ n <= A.readCount (Fin.mk 0 (Nat.succ_pos _)) /\
        2 ^ n <= A.maxRead /\
        2 ^ n <= A.size)) /\
    (forall (F : Type) [Field F] (n : Nat) (A : OrderedABP F (2 * n)),
      A.IsPiOrdered (Equiv.refl (Fin (2 * n))) ->
      A.evalPoly = orderSepCorePoly F n ->
      2 ^ n <= A.size)
  -- Section 6 and Appendix A, Theorem 1 / Claim 3 / Theorem 5: full-rank inline even- and
  -- odd-length interval polynomials and universal `2 ^ n` read lower bound across all variable
  -- orderings over both `OddIntervalField F n` and the base field `F`.
  sec6_appA_theorem1_claim3_and_theorem5 :
    (forall (F : Type) [Field F] (N len : Nat),
      (forall (m i : Nat), len = 2 * m -> i + 2 * m <= N ->
        forall (yIdx zIdx : Fin m -> Fin N),
          IsExactPartition (intervalFinset N i (2 * m)) yIdx zIdx ->
          Ne (blockPDMat yIdx zIdx (intervalPoly F N (2 * m) i)).det 0) /\
      (forall (m i k : Nat) (hkN : k < N),
        len = 2 * m + 1 -> i + (2 * m + 1) <= N -> i <= k -> k < i + (2 * m + 1) ->
        forall (yIdx zIdx : Fin m -> Fin N),
          IsExactPartition ((intervalFinset N i (2 * m + 1)).erase (Fin.mk k hkN)) yIdx zIdx ->
          Ne (blockPDMat yIdx zIdx
            (MvPolynomial.pderiv (Fin.mk k hkN) (intervalPoly F N (2 * m + 1) i))).det 0)) /\
    (forall (F : Type) [Field F] (n : Nat) (pi : Equiv.Perm (Fin (2 * n + 1))),
      let G := OddIntervalField F n
      let y := pi.symm (Fin.mk n (by omega))
      (partialDerivMat (middleSplitEquiv n)
        (middleDropHom G n pi (MvPolynomial.pderiv y (fullRankOddPoly F n)))).rank = 2 ^ n) /\
    (forall (F : Type) [Field F] (n : Nat) (pi : Equiv.Perm (Fin (2 * n + 1)))
      (A : OrderedABP (OddIntervalField F n) (2 * n + 1)),
      A.IsPiOrdered pi ->
      A.evalPoly = fullRankOddPoly F n ->
      2 ^ n <= A.readCount (pi.symm (Fin.mk n (by omega))) /\ 2 ^ n <= A.maxRead) /\
    (forall (F : Type) [Field F] (n : Nat)
      (pi : Equiv.Perm (Fin ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))))
      (A : OrderedABP F ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))),
      A.IsPiOrdered pi ->
      A.evalPoly = fullRankOddFlatPoly F n ->
      let N := 2 * n + 1
      let piX := restrictPermPrefix pi
      let yX := piX.symm (Fin.mk n (by omega))
      2 ^ n <= A.readCount (Fin.castAdd (N * N * N) yX) /\ 2 ^ n <= A.maxRead)
  -- Section 6, Theorem 4: exact `2R-2B` submatrix existence, sharpness at `|Red| <= 1`, greedy
  -- disjoint extraction, and unconditional exponential size and read lower bounds for both
  -- `permPoly F n` and `detPoly F n` over every field `F` (including characteristic 2).
  sec6_theorem4_2r2b_and_perm_det_lb :
    (forall {n : Nat} (col : Fin n -> Fin n -> Bool) (R C : Finset (Fin n)),
      2 <= R.card -> 2 <= C.card ->
      2 <= ((R.product C).filter (fun p => col p.1 p.2 = true)).card ->
      2 <= ((R.product C).filter (fun p => col p.1 p.2 = false)).card ->
      exists r0 r1 c0 c1, Membership.mem R r0 /\ Membership.mem R r1 /\
        Membership.mem C c0 /\ Membership.mem C c1 /\ Is2R2B col r0 r1 c0 c1) /\
    (forall {n : Nat} (col : Fin n -> Fin n -> Bool),
      ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter
        (fun p => col p.1 p.2 = true)).card <= 1 ->
      Not (exists r0 r1 c0 c1, Is2R2B col r0 r1 c0 c1)) /\
    (forall (n : Nat) (pi : Equiv.Perm (Fin (n * n))) (k : Nat),
      (k = n / 8 \/ (2 <= n /\ k = max 1 (n / 8))) ->
      let col : Fin n -> Fin n -> Bool :=
        fun r c => decide ((pi (matVar n r c)).val < (n * n) / 2)
      Nonempty (Block2R2B n col k)) /\
    (forall (F : Type) [Field F] (n : Nat),
      (forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
        A.IsPiOrdered pi -> A.evalPoly = permPoly F n ->
        2 ^ (n / 8) <= A.size /\
        2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
        2 ^ (n / 8) - 1 <= n * n * A.maxRead) /\
      (forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
        A.IsPiOrdered pi -> A.evalPoly = detPoly F n ->
        2 ^ (n / 8) <= A.size /\
        2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
        2 ^ (n / 8) - 1 <= n * n * A.maxRead) /\
      (2 <= n -> forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
        A.IsPiOrdered pi -> (A.evalPoly = permPoly F n \/ A.evalPoly = detPoly F n) ->
        2 ^ max 1 (n / 8) <= A.size /\
        2 ^ max 1 (n / 8) <= ((n * n) / 2) * A.maxRead + 1))

/-- Canonical zero-assumption instantiation of `JansenQS10Atlas` assembling all five upstream
modules. -/
def jansenQS10_atlas : JansenQS10Atlas where
  sec2_lemma2_obliviousify := fun _ _ _ A pi hord =>
    And.intro (obliviousify_isPiOblivious A pi)
      (And.intro (obliviousify_evalPoly A pi hord)
        (And.intro (fun i => obliviousify_readCount A pi i)
          (And.intro (obliviousify_maxRead A pi)
            (And.intro (obliviousify_size_le A pi)
              (obliviousify_width_le A pi)))))
  sec2_noncomm_bridge :=
    And.intro (fun _ _ _ A pi hord => OrderedABP.evalPoly_eq_zero_iff_evalNCPoly_eq_zero A pi hord)
      (fun _ _ _ _ B => ncCompiledVerts_le B)
  sec3_rank_and_decomp :=
    And.intro (fun _ _ _ _ _ A B => matrix_rank_add_le A B)
      (And.intro (fun _ _ _ A pi hobl ell hell P Q hP hQ hnz =>
          indepSet_decomp A pi hobl ell hell P Q hP hQ hnz)
        (And.intro (fun _ _ _ A pi hobl r hr y hnz =>
            pderiv_decomp A pi hobl r hr y hnz)
          (And.intro (fun _ _ _ A pi hord => read_ge_pderivMat_rank A pi hord)
            (fun _ _ _ _ _ _ A pi hord cut part' assign hL hR =>
              cut_decomp_rank_le_after_eval A pi hord cut part' assign hL hR))))
  sec6_lemma9_elemSym_ub_and_typo :=
    And.intro (fun F _ _ _ _ hk hkn => lemma9_page12_typo_refutation F hk hkn)
      (And.intro (fun F _ _ _ hkn =>
          And.intro (elemSymGridABP_size F _ _ hkn)
            (And.intro (elemSymGridABP_isPiOblivious F _ _ hkn)
              (And.intro (fun i => elemSymGridABP_readCount_le F _ _ hkn i)
                (elemSymGridABP_evalPoly F _ _ hkn))))
        (And.intro (fun F _ n k hkn => lemma9_elemSym_upper_bound F n k hkn)
          (fun F _ _ hk => lemma9_threshold_sharp F hk)))
  sec6_lemma8_and_theorem6_read_hierarchy :=
    And.intro (fun _ _ _ _ hk hn A pi hord heval => lemma8_elemSym_read_lb hk hn A pi hord heval)
      (And.intro (fun _ _ _ _ hk hn => lemma8_elemSym_not_in_read_pred hk hn)
        (fun F _ _ _ hk hn => theorem6_strict_read_hierarchy F hk hn))
  sec6_theorem7_order_separation :=
    And.intro (fun F _ n => theorem7_order_separation F n)
      (fun _ _ n A hord heval => orderSepCorePoly_size_lb n A hord heval)
  sec6_appA_theorem1_claim3_and_theorem5 :=
    And.intro (fun F _ N len => intervalPoly_full_rank_det_ne_zero F N len)
      (And.intro (fun F _ n pi => theorem1_claim3_full_rank F n pi)
        (And.intro (fun F _ n pi A hord heval =>
            theorem5_universal_read_lb_fracField F n pi A hord heval)
          (fun F _ n pi A hord heval =>
            theorem5_universal_read_lb_over_F F n pi A hord heval)))
  sec6_theorem4_2r2b_and_perm_det_lb :=
    And.intro (fun col R C hR hC hRed hBlue => exists_2r2b_2x2 col R C hR hC hRed hBlue)
      (And.intro (fun col h1 => not_exists_2r2b_of_single_red col h1)
        (And.intro (fun n pi k hk => greedy_2r2b_disjoint n pi k hk)
          (fun F _ n => theorem4_perm_and_det_oabp_lb F n)))

section ConcreteSanityWitnesses

/-- Concrete `2 x 2` checkerboard coloring used to witness `Is2R2B`. -/
def checkerboard2 : Fin 2 -> Fin 2 -> Bool :=
  fun r c => r.val == c.val

/-- Concrete `2 x 2` coloring with exactly one red cell `(0, 0)`, used to witness sharpness of
`exists_2r2b_2x2` at `|Red| = 1`. -/
def singleRed2 : Fin 2 -> Fin 2 -> Bool :=
  fun r c => r.val == 0 && c.val == 0

/-- Exact computable witness that `checkerboard2` has red count 2 on the full `2 x 2` block. -/
theorem checkerboard2_blockRedCount :
    blockRedCount checkerboard2 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide))
      (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) = 2 := rfl

/-- Decidable positive witness that `checkerboard2` satisfies `Is2R2B`. -/
theorem checkerboard2_is2R2B :
    Is2R2B checkerboard2 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide))
      (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) :=
  And.intro (by decide) (And.intro (by decide) rfl)

/-- Decidable negative control showing that `singleRed2` (`|Red| = 1`) admits no `2R-2B` block,
exercising `not_exists_2r2b_of_single_red` through the atlas. -/
theorem singleRed2_no_2r2b :
    Not (exists r0 r1 c0 c1, Is2R2B singleRed2 r0 r1 c0 c1) :=
  jansenQS10_atlas.sec6_theorem4_2r2b_and_perm_det_lb.2.1 singleRed2 (by decide)

/-- Concrete `k = 2, n = 2` refutation over `Int` of the printed p. 12 Lemma 9 recurrence typo,
exercising `lemma9_page12_typo_refutation` through the atlas. -/
theorem lemma9_typo_witness_k2_n2_int :
    let v0 : Fin 2 := Fin.mk 0 (by decide)
    Ne (MvPolynomial.X v0 * elemSymSuffix Int 2 0 1) (elemSymSuffix Int 2 0 2) :=
  jansenQS10_atlas.sec6_lemma9_elemSym_ub_and_typo.1 Int (n := 2) (k := 2)
    (by decide) (by decide)

/-- Computable size witness for the sharp `k = 2, n = 2` elementary symmetric DP grid
(`elemSymGridABP Int 2 2` has exact size 3). -/
theorem elemSymGridABP_k2_n2_size_int :
    (elemSymGridABP Int 2 2 (by decide)).size = 3 := rfl

/-- Computable size witness for the separating `k = 2, n = 3` elementary symmetric DP grid
(`elemSymGridABP Int 3 2` has exact size 6). -/
theorem elemSymGridABP_k2_n3_size_int :
    (elemSymGridABP Int 3 2 (by decide)).size = 6 := rfl

/-- Concrete `k = 2` threshold-sharpness witness over every field `F`: `elemSymPoly F 2 2` lies in
oblivious read-1 (`InObliviousReadKClass F 2 1`), whereas `elemSymPoly F 3 2` lies in oblivious
read-2, fails read-1 (`Not (InReadKClass F 3 1)`), and forces `2 <= A.maxRead` on every
`pi`-ordered ABP. -/
theorem elemSym_threshold_sharp_k2_witness (F : Type) [Field F] :
    InObliviousReadKClass F 2 1 (elemSymPoly F 2 2) /\
    InObliviousReadKClass F 3 2 (elemSymPoly F 3 2) /\
    Not (InReadKClass F 3 1 (elemSymPoly F 3 2)) /\
    (forall (A : OrderedABP F 3) (pi : Equiv.Perm (Fin 3)),
      A.IsPiOrdered pi -> A.evalPoly = elemSymPoly F 3 2 -> 2 <= A.maxRead) := by
  have hthm :=
    jansenQS10_atlas.sec6_lemma8_and_theorem6_read_hierarchy.2.2 F (n := 3) (k := 2)
      (by decide) (by decide)
  have hlb :=
    jansenQS10_atlas.sec6_lemma8_and_theorem6_read_hierarchy.1 F (n := 3) (k := 2)
      (by decide) (by decide)
  exact And.intro hthm.2.2.2.2 (And.intro hthm.2.1 (And.intro hthm.2.2.2.1 hlb))

/-- Computable size and depth witness for the Theorem 7 read-1 `join_z` gadget at `n = 1`
(`size = 5 * 1 + 2 = 7` and `depth = 3 * 1 + 1 = 4`). -/
theorem orderSepRead1ABP_n1_dims_int :
    (orderSepRead1ABP Int 1).size = 7 /\ (orderSepRead1ABP Int 1).depth = 4 :=
  And.intro rfl rfl

/-- Concrete `n = 1` variable-order separation witness over every field `F`: `orderSepPoly F 1`
admits a read-1 `Equiv.refl`-oblivious ABP of width `<= 2` and size `7`, while every
`sepBadPerm 1`-ordered ABP computing it requires read count and size at least `2`. -/
theorem orderSep_n1_witness (F : Type) [Field F] :
    (exists A : OrderedABP F 3,
      A.IsPiOblivious (Equiv.refl (Fin 3)) /\
      A.IsReadR 1 /\
      A.width <= 2 /\
      A.size = 7 /\
      A.evalPoly = orderSepPoly F 1) /\
    (forall A : OrderedABP F 3,
      A.IsPiOrdered (sepBadPerm 1) ->
      A.evalPoly = orderSepPoly F 1 ->
      2 <= A.readCount (Fin.mk 0 (by decide)) /\ 2 <= A.maxRead /\ 2 <= A.size) :=
  jansenQS10_atlas.sec6_theorem7_order_separation.1 F 1

/-- Concrete `n = 0` obliviousification guard witness over every commutative semiring `F`:
`obliviousify A pi` produces a 2-vertex, depth-1 constant ABP preserving `evalPoly`. -/
theorem obliviousify_n0_guard_witness (F : Type) [CommSemiring F]
    (A : OrderedABP F 0) (pi : Equiv.Perm (Fin 0)) (hord : A.IsPiOrdered pi) :
    (obliviousify A pi).size = 2 /\
    (obliviousify A pi).depth = 1 /\
    (obliviousify A pi).IsPiOblivious pi /\
    (obliviousify A pi).evalPoly = A.evalPoly := by
  have h0 : obliviousify A pi =
      { numVerts := 2
        depth := 1
        src := Fin.mk 0 (by decide)
        sink := Fin.mk 1 (by decide)
        level := fun v => v.val
        edges := [{ src := Fin.mk 0 (by decide)
                    dst := Fin.mk 1 (by decide)
                    label := .const (A.constReach A.src A.sink) }]
        level_src := rfl
        level_sink := rfl
        level_le := fun v => Nat.le_of_lt_succ v.isLt
        src_unique := fun v hv => Fin.ext hv
        sink_unique := fun v hv => Fin.ext hv
        edge_layered := by
          intro e he
          cases he with
          | head => rfl
          | tail _ hnil => cases hnil } :=
    obliviousify_of_not_pos (by decide) A pi
  have hat := jansenQS10_atlas.sec2_lemma2_obliviousify F A pi hord
  exact And.intro (by rw [h0]; rfl) (And.intro (by rw [h0]) (And.intro hat.1 hat.2.1))

/-- Concrete `n = 1` universal read lower-bound witness from Theorem 1, Appendix A Claim 3, and
Theorem 5 over every field `F`: `fullRankOddPoly F 1` achieves exact partial-derivative matrix
rank 2 under every ordering `pi : Equiv.Perm (Fin 3)`, and every `pi`-ordered ABP over `F`
computing `fullRankOddFlatPoly F 1` satisfies `2 <= A.maxRead`. -/
theorem oddInterval_n1_witness (F : Type) [Field F] :
    (forall pi : Equiv.Perm (Fin 3),
      let G := OddIntervalField F 1
      let y := pi.symm (Fin.mk 1 (by decide))
      (partialDerivMat (middleSplitEquiv 1)
        (middleDropHom G 1 pi (MvPolynomial.pderiv y (fullRankOddPoly F 1)))).rank = 2) /\
    (forall (pi : Equiv.Perm (Fin (3 + 3 * 3 * 3)))
      (A : OrderedABP F (3 + 3 * 3 * 3)),
      A.IsPiOrdered pi ->
      A.evalPoly = fullRankOddFlatPoly F 1 ->
      2 <= A.maxRead) :=
  And.intro
    (fun pi => jansenQS10_atlas.sec6_appA_theorem1_claim3_and_theorem5.2.1 F 1 pi)
    (fun pi A hord heval =>
      (jansenQS10_atlas.sec6_appA_theorem1_claim3_and_theorem5.2.2.2 F 1 pi A hord heval).2)

/-- Concrete `n = 2` permanent and determinant witness from Theorem 4 over every field `F`
(including characteristic 2): every `pi`-ordered ABP computing `permPoly F 2` or `detPoly F 2`
requires `2 <= A.size` and `1 <= A.maxRead`. -/
theorem perm_det_n2_witness (F : Type) [Field F]
    (pi : Equiv.Perm (Fin (2 * 2))) (A : OrderedABP F (2 * 2))
    (hord : A.IsPiOrdered pi)
    (heval : A.evalPoly = permPoly F 2 \/ A.evalPoly = detPoly F 2) :
    2 <= A.size /\ 1 <= A.maxRead := by
  have h4 :=
    jansenQS10_atlas.sec6_theorem4_2r2b_and_perm_det_lb.2.2.2 F 2
  have h2 := h4.2.2 (by decide) pi A hord heval
  have hsz : 2 <= A.size := h2.1
  have hmr : 2 <= 2 * A.maxRead + 1 := h2.2
  exact And.intro hsz (by omega)

end ConcreteSanityWitnesses

end PNP.JansenQS10OABPAtlas
