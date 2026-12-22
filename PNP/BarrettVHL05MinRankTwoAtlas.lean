/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BarrettVHL05BilinearRankCore
import PNP.BarrettVHL05StructuralForbCore
import PNP.BarrettVHL05FiniteFieldForbTheorem

/-!
# Unified Atlas: Finite-Field Minimal Rank Two (`BarrettVHL05`)

This atlas module unifies all results of Barrett, van der Holst, and Loewy (2005),
*"Graphs whose minimal rank is two: The finite fields case"*
(*Electronic Journal of Linear Algebra*, Vol. 14, pp. 32--42), across the four pure
Lean 4 Core modules (`0` Mathlib, `0` `Real`):

- `PNP.BarrettVHL05BilinearRankCore` (`M1`): Observation 1, Lemma 2, and Theorems 3--6.
- `PNP.BarrettVHL05StructuralForbCore` (`M2`): Proposition 7, Theorem 9, Corollary 17,
  and Proposition 18 (all inlined without external graph-theory axioms).
- `PNP.BarrettVHL05FiniteFieldForbTheorem` (`M3`): Proposition 8, Theorems 10--11,
  Proposition 13, inline Theorem 14, Theorems 15--16, connected Theorems 19--21,
  and explicit field-separation and connectedness-necessity witnesses.
- `PNP.BarrettVHL05MinRankTwoAtlas` (`M4`): tripartite equivalences, same-characteristic
  monotonicity, order-invariance of the `mr <= 2` class, concrete hierarchy separations
  across `GF(2)`, `GF(3)`, `GF(4)`, and `GF(5)`, and the bundled master atlas theorem.
-/

namespace PNP.BarrettVHL05

open PNP.Hughes06
open PNP.DingK06

/-! ## Section 1: Empty-Graph Base Case, Tripartite Equivalences, and Field Comparison -/

/-- **Empty-Graph Base Case:** Every empty graph (`n = 0`) trivially satisfies
`mr(K, G) <= 2` over any finite field `K`. -/
theorem minRankLe_two_empty_graph {F : Type} (K : FinField F) (G : FinGraph 0) :
    MinRankLe K.toFieldOps G 2 := by
  cases decIsChar2 K.toFieldOps with
  | isTrue hc =>
    exact theorem6_char2_struct_imp_minRankLe_two K hc G
      (Or.inl (hasStructDecomp_empty G.compl _ _))
  | isFalse hc =>
    exact theorem4_odd_struct_imp_minRankLe_two K hc G
      (Or.inl (hasStructDecomp_empty G.compl _ _))

/-- **Theorem 11 (Full 3-Way Equivalence, Odd Characteristic):** For any finite field `K` of
odd order `q` (`m = (q - 1) / 2`) and any graph `G`:
(1) `mr(K, G) <= 2`,
(2) `G^c` has structural form `(2.1)` (`HasStructDecomp G.compl 0 (m + 1)`) or `(2.2)`
    (`HasStructDecomp G.compl 2 m`), and
(3) `G` avoids the 9 odd-characteristic forbidden induced subgraphs
    `P_4, dart, ltimes, P_3 u K_2, 3 K_2, K_{3,3,3}, ((m + 2) K_2 u K_1)^c,
    (K_2 u (2 K_1 u m P_3))^c, (K_1 u (m + 1) P_3)^c`. -/
theorem theorem11_tripartite_equiv {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) {n : Nat} (G : FinGraph n) :
    let m := (K.elems.length - 1) / 2
    (MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl 0 (m + 1) \/ HasStructDecomp G.compl 2 m)) /\
    ((HasStructDecomp G.compl 0 (m + 1) \/ HasStructDecomp G.compl 2 m) <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree ((pathGraph 3).union (completeGraph 2)) G /\
       IsFree (graphRep 3 (completeGraph 2)) G /\
       IsFree (completeTripartite 3 3 3) G /\
       IsFree (forbOddEdge m).compl G /\
       IsFree (forbOddMix m).compl G /\
       IsFree (forbOddBip m).compl G)) := by
  dsimp only
  have hodd := odd_elems_of_not_char2 K hc
  have hge3 := finField_elems_ge_three_of_not_char2 K hc
  have hplus : (K.elems.length + 1) / 2 = (K.elems.length - 1) / 2 + 1 := by omega
  have h12 : MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl 0 ((K.elems.length - 1) / 2 + 1) \/
       HasStructDecomp G.compl 2 ((K.elems.length - 1) / 2)) := by
    rw [<- hplus]; exact theorem3_4_odd_iff K hc G
  exact And.intro h12 (Iff.trans h12.symm (theorem11_odd_iff K hc G))

/-- **Theorem 15 (Full 3-Way Equivalence, Characteristic 2):** For any finite field `K` of
characteristic 2 (`h = K.elems.length / 2`) and any graph `G`:
(1) `mr(K, G) <= 2`,
(2) `G^c` has structural form `(2.3)` (`HasStructDecomp G.compl (2 * h + 1) 0`) or `(2.4)`
    (`HasStructDecomp G.compl 1 h`), and
(3) `G` avoids the 10 characteristic-2 forbidden induced subgraphs
    `P_4, dart, ltimes, P_3 u K_2, 3 K_2, (P_3 u 2 K_3)^c,
    ((h + 1) K_2 u (h + 1) K_1)^c, (P_3 u (h K_2 u K_1))^c,
    (2 K_3 u (2 * h) K_1)^c, (h P_3 u 2 K_1)^c`. -/
theorem theorem15_tripartite_equiv {F : Type} (K : FinField F)
    (hc : isChar2 K.toFieldOps) {n : Nat} (G : FinGraph n) :
    let h := K.elems.length / 2
    (MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl (2 * h + 1) 0 \/ HasStructDecomp G.compl 1 h)) /\
    ((HasStructDecomp G.compl (2 * h + 1) 0 \/ HasStructDecomp G.compl 1 h) <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree ((pathGraph 3).union (completeGraph 2)) G /\
       IsFree (graphRep 3 (completeGraph 2)) G /\
       IsFree forbChar2P3K3.compl G /\
       IsFree (forbChar2EdgeIso h).compl G /\
       IsFree (forbChar2P3EdgeIso h).compl G /\
       IsFree (forbChar2K3Iso h).compl G /\
       IsFree (forbChar2P3Iso h).compl G)) := by
  dsimp only
  have hev := even_elems_of_char2 K hc
  have hge2 := finField_elems_ge_two K
  have hq : K.elems.length + 1 = 2 * (K.elems.length / 2) + 1 := by omega
  have h12 : MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl (2 * (K.elems.length / 2) + 1) 0 \/
       HasStructDecomp G.compl 1 (K.elems.length / 2)) := by
    rw [<- hq]; exact theorem5_6_char2_iff K hc G
  exact And.intro h12 (Iff.trans h12.symm (theorem15_char2_iff K hc G))

/-- **Same-Characteristic Monotonicity (Odd):** Among odd-characteristic finite fields,
`mr(K, G) <= 2` is monotone in field order `|K|`. -/
theorem minRankLe_two_mono_odd {F1 F2 : Type}
    (K1 : FinField F1) (K2 : FinField F2)
    (hc1 : Not (isChar2 K1.toFieldOps)) (hc2 : Not (isChar2 K2.toFieldOps))
    (hle : K1.elems.length <= K2.elems.length) {n : Nat} (G : FinGraph n)
    (hmr : MinRankLe K1.toFieldOps G 2) :
    MinRankLe K2.toFieldOps G 2 := by
  have hsd := (theorem3_4_odd_iff K1 hc1 G).mp hmr
  exact (theorem3_4_odd_iff K2 hc2 G).mpr (Or.elim hsd
    (fun h21 => Or.inl (hasStructDecomp_mono (Nat.le_refl 0) (by omega) h21))
    (fun h22 => Or.inr (hasStructDecomp_mono (Nat.le_refl 2) (by omega) h22)))

/-- **Same-Characteristic Monotonicity (Characteristic 2):** Among characteristic-2 finite
fields, `mr(K, G) <= 2` is monotone in field order `|K|`. -/
theorem minRankLe_two_mono_char2 {F1 F2 : Type}
    (K1 : FinField F1) (K2 : FinField F2)
    (hc1 : isChar2 K1.toFieldOps) (hc2 : isChar2 K2.toFieldOps)
    (hle : K1.elems.length <= K2.elems.length) {n : Nat} (G : FinGraph n)
    (hmr : MinRankLe K1.toFieldOps G 2) :
    MinRankLe K2.toFieldOps G 2 := by
  have hsd := (theorem5_6_char2_iff K1 hc1 G).mp hmr
  exact (theorem5_6_char2_iff K2 hc2 G).mpr (Or.elim hsd
    (fun h23 => Or.inl (hasStructDecomp_mono (by omega) (Nat.le_refl 0) h23))
    (fun h24 => Or.inr (hasStructDecomp_mono (Nat.le_refl 1) (by omega) h24)))

/-- **Order Determination of `mr <= 2`:** Any two finite fields of equal order `|K1| = |K2|`
determine the exact same class of graphs with `mr(K, G) <= 2` (since order parity fixes
characteristic 2 vs odd characteristic). -/
theorem minRankLe_two_iff_of_same_order {F1 F2 : Type}
    (K1 : FinField F1) (K2 : FinField F2)
    (heq : K1.elems.length = K2.elems.length) {n : Nat} (G : FinGraph n) :
    MinRankLe K1.toFieldOps G 2 <-> MinRankLe K2.toFieldOps G 2 := by
  cases decIsChar2 K1.toFieldOps with
  | isTrue hc1 =>
    cases decIsChar2 K2.toFieldOps with
    | isTrue hc2 =>
      exact Iff.intro
        (minRankLe_two_mono_char2 K1 K2 hc1 hc2 (by omega) G)
        (minRankLe_two_mono_char2 K2 K1 hc2 hc1 (by omega) G)
    | isFalse hc2 =>
      have h1 := even_elems_of_char2 K1 hc1
      have h2 := odd_elems_of_not_char2 K2 hc2
      omega
  | isFalse hc1 =>
    cases decIsChar2 K2.toFieldOps with
    | isTrue hc2 =>
      have h1 := odd_elems_of_not_char2 K1 hc1
      have h2 := even_elems_of_char2 K2 hc2
      omega
    | isFalse hc2 =>
      exact Iff.intro
        (minRankLe_two_mono_odd K1 K2 hc1 hc2 (by omega) G)
        (minRankLe_two_mono_odd K2 K1 hc2 hc1 (by omega) G)

/-- **Distinct-Order Field Separation:** Whenever two finite fields `K1` and `K2` have
distinct orders (`|K1| != |K2|`), there exists an explicit finite graph `G` separating
`mr(K1, G) <= 2` from `mr(K2, G) <= 2`. -/
theorem exists_graph_separating_distinct_orders {F1 F2 : Type}
    (K1 : FinField F1) (K2 : FinField F2)
    (hne : Ne K1.elems.length K2.elems.length) :
    exists (n : Nat) (G : FinGraph n),
      Not (MinRankLe K1.toFieldOps G 2 <-> MinRankLe K2.toFieldOps G 2) := by
  by_cases hlt : K1.elems.length < K2.elems.length
  . let (Exists.intro n (Exists.intro G (And.intro hno hyes))) :=
      exists_graph_separating_fields K1 K2 hlt
    exact Exists.intro n (Exists.intro G (fun hiff => hno (hiff.mpr hyes)))
  . have hgt : K2.elems.length < K1.elems.length := by omega
    let (Exists.intro n (Exists.intro G (And.intro hno hyes))) :=
      exists_graph_separating_fields K2 K1 hgt
    exact Exists.intro n (Exists.intro G (fun hiff => hno (hiff.mp hyes)))

/-! ## Section 2: Concrete Hierarchy Witnesses Across `GF(2)`, `GF(3)`, `GF(4)`, and `GF(5)` -/

private theorem char2_gf2_atlas : isChar2 gf2.toFieldOps := rfl

private theorem char2_GF4_atlas : isChar2 GF4.toFieldOps := rfl

private theorem not_char2_gf3_atlas : Not (isChar2 gf3.toFieldOps) := by
  intro h; dsimp only [isChar2, gf3, GFp] at h
  have hv := congrArg Fin.val h; dsimp only at hv; omega

private theorem not_char2_gf5_atlas : Not (isChar2 gf5.toFieldOps) := by
  intro h; dsimp only [isChar2, gf5, GFp] at h
  have hv := congrArg Fin.val h; dsimp only at hv; omega

/-- **Concrete `GF(2)` / `GF(3)` / `GF(4)` / `GF(5)` Separation Suite:**
1. `(P_3 u 2 K_1)^c`: `mr > 2` over `GF(2)`, `mr <= 2` over `GF(3), GF(4), GF(5)`.
2. `(3 K_2 u K_1)^c`: `mr > 2` over `GF(2), GF(3)`, `mr <= 2` over `GF(4), GF(5)`.
3. `K_{3,3,3}`: `mr > 2` over `GF(3), GF(5)`, `mr <= 2` over `GF(2), GF(4)`.
4. `(P_3 u 2 K_3)^c`: `mr > 2` over `GF(2), GF(4)`, `mr <= 2` over `GF(3), GF(5)`.
5. Strict separation of `GF(4)` from `GF(5)` (order `4 < 5`).
6. Connectedness necessity: `3 K_2` is disconnected, avoids all 5 connected-`GF(2)`
   forbidden subgraphs, yet fails `mr(GF(2), 3 K_2) <= 2`. -/
theorem concrete_field_hierarchy_separations :
    (Not (MinRankLe gf2.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2) /\
     MinRankLe gf3.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2 /\
     MinRankLe GF4.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2 /\
     MinRankLe gf5.toFieldOps ((pathGraph 3).union (emptyGraph 2)).compl 2) /\
    (Not (MinRankLe gf2.toFieldOps (forbOddEdge 1).compl 2) /\
     Not (MinRankLe gf3.toFieldOps (forbOddEdge 1).compl 2) /\
     MinRankLe GF4.toFieldOps (forbOddEdge 1).compl 2 /\
     MinRankLe gf5.toFieldOps (forbOddEdge 1).compl 2) /\
    (Not (MinRankLe gf3.toFieldOps (completeTripartite 3 3 3) 2) /\
     Not (MinRankLe gf5.toFieldOps (completeTripartite 3 3 3) 2) /\
     MinRankLe gf2.toFieldOps (completeTripartite 3 3 3) 2 /\
     MinRankLe GF4.toFieldOps (completeTripartite 3 3 3) 2) /\
    (Not (MinRankLe gf2.toFieldOps forbChar2P3K3.compl 2) /\
     Not (MinRankLe GF4.toFieldOps forbChar2P3K3.compl 2) /\
     MinRankLe gf3.toFieldOps forbChar2P3K3.compl 2 /\
     MinRankLe gf5.toFieldOps forbChar2P3K3.compl 2) /\
    (exists (n : Nat) (G : FinGraph n),
      Not (MinRankLe GF4.toFieldOps G 2) /\ MinRankLe gf5.toFieldOps G 2) /\
    (Not (CGraph.IsConnected (graphRep 3 (completeGraph 2)).toCGraph) /\
     Not (MinRankLe gf2.toFieldOps (graphRep 3 (completeGraph 2)) 2)) := by
  have hw1 := witness_p3_2k1_compl_separates
  have hw2 := witness_3k2_k1_compl_separates
  have hw3 := witness_k333_separates_char
  have hw4 := witness_p3_2k3_compl_separates_char
  have hw45 : exists (n : Nat) (G : FinGraph n),
      Not (MinRankLe GF4.toFieldOps G 2) /\ MinRankLe gf5.toFieldOps G 2 :=
    exists_graph_separating_fields GF4 gf5 (by decide)
  have hconn := connectedness_necessity_3k2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro hw45 ?_))))
  . exact And.intro hw1.1 (And.intro (hw1.2 gf3 (by decide))
      (And.intro (hw1.2 GF4 (by decide)) (hw1.2 gf5 (by decide))))
  . exact And.intro hw2.1 (And.intro hw2.2.1
      (And.intro (hw2.2.2 GF4 (by decide)) (hw2.2.2 gf5 (by decide))))
  . exact And.intro (hw3.1 gf3 not_char2_gf3_atlas)
      (And.intro (hw3.1 gf5 not_char2_gf5_atlas)
        (And.intro (hw3.2 gf2 char2_gf2_atlas) (hw3.2 GF4 char2_GF4_atlas)))
  . exact And.intro (hw4.1 gf2 char2_gf2_atlas)
      (And.intro (hw4.1 GF4 char2_GF4_atlas)
        (And.intro (hw4.2 gf3 not_char2_gf3_atlas) (hw4.2 gf5 not_char2_gf5_atlas)))
  . exact And.intro hconn.1 hconn.2.2.2.2.2.2

/-! ## Section 3: Master Bundled Atlas Structure and Verification Entry Point -/

/-- Master atlas record bundling every main theorem of Barrett, van der Holst, and Loewy
(2005) together with finite-field comparison, separation, and connectedness-necessity
witnesses:
- `obs1`: Observation 1 (`mr(K, G) <= 1 <-> IsCliquePlusIsolates G`).
- `lemma2`: Lemma 2 (rank-2 symmetric matrix `U^T B U` congruence factorization).
- `thm3_4`: Theorems 3 & 4 (odd-characteristic structural characterization `(2.1)/(2.2)`).
- `thm5_6`: Theorems 5 & 6 (characteristic-2 structural characterization `(2.3)/(2.4)`).
- `prop7`: Proposition 7 (`(P_4, paw, diamond)`-free union decomposition).
- `prop8`: Proposition 8 (odd-characteristic bounded union decomposition).
- `thm9`: Theorem 9 (`(P_4, paw u K_1, diamond u K_1, W_hat_4, K_{2,2,2})`-free join form).
- `thm10`: Theorem 10 (odd-characteristic 9-graph structural characterization).
- `thm11`: Theorem 11 (odd-characteristic 9-graph `mr(K, G) <= 2` characterization).
- `prop13`: Proposition 13 (characteristic-2 bounded union decomposition).
- `thm14`: Theorem 14 (explicit inline characteristic-2 10-graph structural theorem).
- `thm15`: Theorem 15 (characteristic-2 10-graph `mr(K, G) <= 2` characterization).
- `thm16`: Theorem 16 (`GF(2)` 7-graph `mr(GF(2), G) <= 2` characterization).
- `cor17`: Corollary 17 (connected `P_4`-free `dart`/`ltimes` equivalence with `K_{3,3,3}`).
- `prop18`: Proposition 18 (connected `P_4`-free `dart`/`ltimes` equivalence with `(P_3 u 2 K_3)^c`).
- `thm19`: Theorem 19 (connected odd-characteristic 7-graph characterization).
- `thm20`: Theorem 20 (connected characteristic-2 8-graph characterization).
- `thm21`: Theorem 21 (connected `GF(2)` 5-graph characterization).
- `empty_base`: Empty-graph base case (`n = 0`).
- `same_order`: Equal-order finite fields determine identical `mr <= 2` graph classes.
- `distinct_order_sep`: Distinct-order finite fields always possess a separating graph.
- `char_sep_k333`: `K_{3,3,3}` separates all odd-characteristic from all characteristic-2 fields.
- `char_sep_p3_2k3`: `(P_3 u 2 K_3)^c` separates all characteristic-2 from all odd-characteristic fields.
- `conn_necessity`: Disconnected `3 K_2` confirms `IsConnected` is essential in Theorems 19--21. -/
structure BarrettVHL05Atlas : Prop where
  obs1 : forall {F : Type} (K : FieldOps F) {n : Nat} (G : FinGraph n),
    MinRankLe K G 1 <-> IsCliquePlusIsolates G
  lemma2 : forall {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n),
    IsSymmetric A -> matRank K A = 2 ->
    exists (B : Mat F 2 2) (U : Mat F 2 n),
      IsSymmetric B /\ Ne (det2 K B) K.zero /\ A = gramMat2 K B U
  thm3_4 : forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
    forall {n : Nat} (G : FinGraph n),
      MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl 0 ((K.elems.length + 1) / 2) \/
       HasStructDecomp G.compl 2 ((K.elems.length - 1) / 2))
  thm5_6 : forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
    forall {n : Nat} (G : FinGraph n),
      MinRankLe K.toFieldOps G 2 <->
      (HasStructDecomp G.compl (K.elems.length + 1) 0 \/
       HasStructDecomp G.compl 1 (K.elems.length / 2))
  prop7 : forall {n : Nat} (H : FinGraph n),
    (exists t k : Nat, HasUnionDecomp H t k) <->
    (IsFree (pathGraph 4) H /\ IsFree pawGraph H /\ IsFree diamondGraph H)
  prop8 : forall {n : Nat} (m : Nat) (H : FinGraph n),
    (HasUnionDecomp H 2 m \/ HasUnionDecomp H 0 (m + 1)) <->
    (IsFree (graphRep 3 (completeGraph 3)) H /\
     IsFree (forbOddMix m) H /\
     IsFree (forbOddBip m) H /\
     IsFree (forbOddEdge m) H /\
     IsFree (pathGraph 4) H /\
     IsFree pawGraph H /\
     IsFree diamondGraph H)
  thm9 : forall {n : Nat} (H : FinGraph n),
    (exists t k : Nat, HasStructDecomp H t k) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H)
  thm10 : forall {n : Nat} (m : Nat) (H : FinGraph n),
    (HasStructDecomp H 0 (m + 1) \/ HasStructDecomp H 2 m) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H /\
     IsFree (graphRep 3 (completeGraph 3)) H /\
     IsFree (forbOddEdge m) H /\
     IsFree (forbOddMix m) H /\
     IsFree (forbOddBip m) H)
  thm11 : forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
    forall {n : Nat} (G : FinGraph n),
      let m := (K.elems.length - 1) / 2
      MinRankLe K.toFieldOps G 2 <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree ((pathGraph 3).union (completeGraph 2)) G /\
       IsFree (graphRep 3 (completeGraph 2)) G /\
       IsFree (completeTripartite 3 3 3) G /\
       IsFree (forbOddEdge m).compl G /\
       IsFree (forbOddMix m).compl G /\
       IsFree (forbOddBip m).compl G)
  prop13 : forall {n : Nat} (h : Nat), 1 <= h -> forall (H : FinGraph n),
    (HasUnionDecomp H (2 * h + 1) 0 \/ HasUnionDecomp H 1 h) <->
    (IsFree forbChar2P3K3 H /\
     IsFree (pathGraph 4) H /\
     IsFree pawGraph H /\
     IsFree diamondGraph H /\
     IsFree (forbChar2EdgeIso h) H /\
     IsFree (forbChar2P3EdgeIso h) H /\
     IsFree (forbChar2K3Iso h) H /\
     IsFree (forbChar2P3Iso h) H)
  thm14 : forall {n : Nat} (h : Nat), 1 <= h -> forall (H : FinGraph n),
    (HasStructDecomp H (2 * h + 1) 0 \/ HasStructDecomp H 1 h) <->
    (IsFree (pathGraph 4) H /\
     IsFree (pawGraph.union (completeGraph 1)) H /\
     IsFree (diamondGraph.union (completeGraph 1)) H /\
     IsFree wHat4Graph H /\
     IsFree (completeTripartite 2 2 2) H /\
     IsFree forbChar2P3K3 H /\
     IsFree (forbChar2EdgeIso h) H /\
     IsFree (forbChar2P3EdgeIso h) H /\
     IsFree (forbChar2K3Iso h) H /\
     IsFree (forbChar2P3Iso h) H)
  thm15 : forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
    forall {n : Nat} (G : FinGraph n),
      let h := K.elems.length / 2
      MinRankLe K.toFieldOps G 2 <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree ((pathGraph 3).union (completeGraph 2)) G /\
       IsFree (graphRep 3 (completeGraph 2)) G /\
       IsFree forbChar2P3K3.compl G /\
       IsFree (forbChar2EdgeIso h).compl G /\
       IsFree (forbChar2P3EdgeIso h).compl G /\
       IsFree (forbChar2K3Iso h).compl G /\
       IsFree (forbChar2P3Iso h).compl G)
  thm16 : forall {n : Nat} (G : FinGraph n),
    MinRankLe gf2.toFieldOps G 2 <->
    (IsFree (pathGraph 4) G /\
     IsFree dartGraph G /\
     IsFree ltimesGraph G /\
     IsFree ((pathGraph 3).union (completeGraph 2)) G /\
     IsFree (graphRep 3 (completeGraph 2)) G /\
     IsFree ((pathGraph 3).join (pathGraph 3)) G /\
     IsFree (((pathGraph 3).union (emptyGraph 2)).compl) G)
  cor17 : forall {n : Nat} (G : FinGraph n), CGraph.IsConnected G.toCGraph ->
    ((IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G /\
      IsFree (completeTripartite 3 3 3) G) <->
     (IsFree (pathGraph 4) G /\
      IsFree ((pathGraph 3).union (completeGraph 1)) G /\
      IsFree ((completeGraph 2).union (emptyGraph 2)) G /\
      IsFree (completeTripartite 3 3 3) G))
  prop18 : forall {n : Nat} (G : FinGraph n), CGraph.IsConnected G.toCGraph ->
    ((IsFree (pathGraph 4) G /\ IsFree dartGraph G /\ IsFree ltimesGraph G /\
      IsFree (((pathGraph 3).union (graphRep 2 (completeGraph 3))).compl) G) <->
     (IsFree (pathGraph 4) G /\
      IsFree ((pathGraph 3).union (completeGraph 1)) G /\
      IsFree ((completeGraph 2).union (emptyGraph 2)) G /\
      IsFree (((pathGraph 3).union (graphRep 2 (completeGraph 3))).compl) G))
  thm19 : forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
    forall {n : Nat} (G : FinGraph n), CGraph.IsConnected G.toCGraph ->
      let m := (K.elems.length - 1) / 2
      MinRankLe K.toFieldOps G 2 <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree (completeTripartite 3 3 3) G /\
       IsFree (forbOddEdge m).compl G /\
       IsFree (forbOddMix m).compl G /\
       IsFree (forbOddBip m).compl G)
  thm20 : forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
    forall {n : Nat} (G : FinGraph n), CGraph.IsConnected G.toCGraph ->
      let h := K.elems.length / 2
      MinRankLe K.toFieldOps G 2 <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree forbChar2P3K3.compl G /\
       IsFree (forbChar2EdgeIso h).compl G /\
       IsFree (forbChar2P3EdgeIso h).compl G /\
       IsFree (forbChar2K3Iso h).compl G /\
       IsFree (forbChar2P3Iso h).compl G)
  thm21 : forall {n : Nat} (G : FinGraph n), CGraph.IsConnected G.toCGraph ->
    (MinRankLe gf2.toFieldOps G 2 <->
      (IsFree (pathGraph 4) G /\
       IsFree dartGraph G /\
       IsFree ltimesGraph G /\
       IsFree ((pathGraph 3).join (pathGraph 3)) G /\
       IsFree (((pathGraph 3).union (emptyGraph 2)).compl) G))
  empty_base : forall {F : Type} (K : FinField F) (G : FinGraph 0),
    MinRankLe K.toFieldOps G 2
  same_order : forall {F1 F2 : Type} (K1 : FinField F1) (K2 : FinField F2),
    K1.elems.length = K2.elems.length ->
    forall {n : Nat} (G : FinGraph n),
      MinRankLe K1.toFieldOps G 2 <-> MinRankLe K2.toFieldOps G 2
  distinct_order_sep : forall {F1 F2 : Type} (K1 : FinField F1) (K2 : FinField F2),
    Ne K1.elems.length K2.elems.length ->
    exists (n : Nat) (G : FinGraph n),
      Not (MinRankLe K1.toFieldOps G 2 <-> MinRankLe K2.toFieldOps G 2)
  char_sep_k333 :
    (forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
      Not (MinRankLe K.toFieldOps (completeTripartite 3 3 3) 2)) /\
    (forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
      MinRankLe K.toFieldOps (completeTripartite 3 3 3) 2)
  char_sep_p3_2k3 :
    (forall {F : Type} (K : FinField F), isChar2 K.toFieldOps ->
      Not (MinRankLe K.toFieldOps forbChar2P3K3.compl 2)) /\
    (forall {F : Type} (K : FinField F), Not (isChar2 K.toFieldOps) ->
      MinRankLe K.toFieldOps forbChar2P3K3.compl 2)
  conn_necessity :
    Not (CGraph.IsConnected (graphRep 3 (completeGraph 2)).toCGraph) /\
    IsFree (pathGraph 4) (graphRep 3 (completeGraph 2)) /\
    IsFree dartGraph (graphRep 3 (completeGraph 2)) /\
    IsFree ltimesGraph (graphRep 3 (completeGraph 2)) /\
    IsFree ((pathGraph 3).join (pathGraph 3)) (graphRep 3 (completeGraph 2)) /\
    IsFree (((pathGraph 3).union (emptyGraph 2)).compl) (graphRep 3 (completeGraph 2)) /\
    Not (MinRankLe gf2.toFieldOps (graphRep 3 (completeGraph 2)) 2)

/-- **Master Atlas Entry Point:** Kernel-checked witness of `BarrettVHL05Atlas`, uniting
Observation 1, Lemma 2, Theorems 3--6, Propositions 7--8, Theorems 9--11, Proposition 13,
Theorems 14--16, Corollary 17, Proposition 18, Theorems 19--21, order-determination,
finite-field separation, and connectedness-necessity witnesses in pure Lean 4 Core. -/
theorem barrettVHL05_min_rank_two_atlas : BarrettVHL05Atlas where
  obs1 := fun {_} K {_} G => obs1_minRankLe_one K G
  lemma2 := fun {_} K {_} A hsym hrk => lemma2_rank_two_factor K A hsym hrk
  thm3_4 := fun {_} K hc {_} G => theorem3_4_odd_iff K hc G
  thm5_6 := fun {_} K hc {_} G => theorem5_6_char2_iff K hc G
  prop7 := fun {_} H => prop7_iff H
  prop8 := fun {_} m H => prop8_iff m H
  thm9 := fun {_} H => theorem9_iff H
  thm10 := fun {_} m H => theorem10_odd_struct_iff m H
  thm11 := fun {_} K hc {_} G => theorem11_odd_iff K hc G
  prop13 := fun {_} h hh H => prop13_iff h hh H
  thm14 := fun {_} h hh H => theorem14_char2_struct_iff h hh H
  thm15 := fun {_} K hc {_} G => theorem15_char2_iff K hc G
  thm16 := fun {_} G => theorem16_gf2_iff G
  cor17 := fun {_} G hconn => corollary17_connected_iff G hconn
  prop18 := fun {_} G hconn => proposition18_connected_iff G hconn
  thm19 := fun {_} K hc {_} G hconn => theorem19_odd_connected_iff K hc G hconn
  thm20 := fun {_} K hc {_} G hconn => theorem20_char2_connected_iff K hc G hconn
  thm21 := fun {_} G hconn => theorem21_gf2_connected_iff G hconn
  empty_base := fun {_} K G => minRankLe_two_empty_graph K G
  same_order := fun {_ _} K1 K2 heq {_} G => minRankLe_two_iff_of_same_order K1 K2 heq G
  distinct_order_sep := fun {_ _} K1 K2 hne => exists_graph_separating_distinct_orders K1 K2 hne
  char_sep_k333 := witness_k333_separates_char
  char_sep_p3_2k3 := witness_p3_2k3_compl_separates_char
  conn_necessity := connectedness_necessity_3k2

end PNP.BarrettVHL05
