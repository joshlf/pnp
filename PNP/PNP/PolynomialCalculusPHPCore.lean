/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IdealProofSystemSimulations

/-!
# Polynomial Calculus, Nullstellensatz, and Pigeonhole Encodings Over Arbitrary Fields

This module formalizes dynamic Polynomial Calculus (`PCProof`), Polynomial Calculus with
Resolution (`PCRProof`), and Hilbert Nullstellensatz (`NSProof`) degree and size complexity over
arbitrary commutative rings and fields `[Field F]`, specialized to functional and relational
pigeonhole systems (`fphpAxioms`, `ontoFPHPAxioms`, `phpCNFM`, `fphpCNFAxioms`, and `phpCNF`),
and wires them directly to `PNP.IdealProofSystem` (`IPSProof`, `LinearIPSProof`, `NSProof`,
`linearIPSCNFSystem`, `ipsCNFSystem`, `nsCNFSystem`, and `PSimulates`).

## Main Results

1. **Polynomial Calculus and Nullstellensatz Core**:
   - `PCProof` and `pcCNFSystem`: dynamic monomial-basis Polynomial Calculus over arbitrary `[CommRing R]`
     with soundness (`pcProof_sound`, `pc_cnf_sound`), syntactic `size`, distinct-monomial
     `monomialCount`, and semantic `degree` (`MvPolynomial.totalDegree`).
   - `PCRProof` and `pcr_to_pc_same_degree`: twin-literal Polynomial Calculus with Resolution (`x_v`,
     `x̄_v = 1 - x_v`) compiling without degree blowup into `PCProof`.
   - `NSProof.degree`, `nsProof_sound`, `ns_to_pc`, and `ns_embeds_in_pc_degree`: embedding any
     Nullstellensatz refutation into a Polynomial Calculus refutation with `(ns_to_pc π).degree ≤ π.degree`.
2. **General-Field `IPS` and `LinearIPS` Simulation of `PC` and `NS`**:
   - `pc_to_ips_and_linearIPS`, `pc_to_ips_size_le`, `pc_to_linearIPS_size_le`: compiling any
     `PCProof R axioms` into both `IPSProof R axioms` and `LinearIPSProof R axioms` over any
     commutative ring `R`, generalizing the characteristic-`2` compiler in `IdealProofSystemCore`.
   - `linearIPS_p_simulates_pc`, `ips_p_simulates_pc`, `linearIPS_p_simulates_ns`: full `PSimulates`
     bridges for `CNFProofSystem` over any `[CommRing R] [Nontrivial R]` (in particular every `[Field F]`).
3. **Pigeonhole Algebraic Systems (`PHP_n^m`, `FPHP_n^m`, `OntoFPHP_n^m`, `phpCNF`)**:
   - Exact circuit and `MvPolynomial` specifications for `fphpAxioms R m n`, `ontoFPHPAxioms R m n`,
     `phpCNFM m n`, and `fphpCNFAxioms m n`.
   - `pc_phpCNF_to_fphpCNF_same_degree`: degree- and size-preserving lifting from `phpCNFM` to `fphpCNFAxioms`.
   - `pc_phpCNF_uses_totality`, `pc_phpCNF_degree_ge_n`, `pc_phpCNF_monomialCount_ge_exp`: any
     Polynomial Calculus refutation of `phpCNFM` (`m ≥ 1`) uses a totality clause and therefore has
     degree `≥ n` and monomial size `≥ 2 ^ n`.
   - `linearIPS_phpCNF_to_fphpAxioms`: polynomial-size lifting from `LinearIPSProof` of `phpCNF n` to
     `LinearIPSProof` of `fphpAxioms R (n + 1) n` over every `[CommRing R]`.

## References and Provenance

This formalization draws inspiration from:
- `cslib-frontier` (`Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`,
  `Logics/Propositional/Algebraic/Nullstellensatz/*`, and
  `Logics/Propositional/Algebraic/PolynomialCalculus/*`),
- Søren Riis (`SR123/degree-profiles-linear-bounds`),
- `open-goat/pequalnp-proofs` (`L109`),
- Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák (1996), *"Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs"*, Proc. LMS 73(1), 1–26,
- Razborov (1998), *"Lower bounds for the polynomial calculus"*, Computational Complexity 7, 291–324,
- Impagliazzo, Pudlák, and Sgall (1999), *"Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm"*, Computational Complexity 8, 127–144.
-/

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP
open PNP.IdealProofSystem

namespace PNP.PolynomialCalculusPHP

/-! ## Section 1: `SparsePoly` and `MvPolynomial` Infrastructure -/

/-- Canonical multivariate polynomial in `MvPolynomial (Fin n) R` denoted by a sparse polynomial `p`. -/
noncomputable def sparsePolyToMvPoly {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R n) : MvPolynomial (Fin n) R :=
  SparsePoly.evalHom MvPolynomial.C p MvPolynomial.X

/-- Evaluating `sparsePolyToMvPoly p` in any `R`-algebra `(S, ι)` agrees with `SparsePoly.evalHom ι p x`. -/
theorem eval₂Hom_sparsePolyToMvPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p : SparsePoly R n) (x : Fin n → S) :
    MvPolynomial.eval₂Hom ι x (sparsePolyToMvPoly p) = SparsePoly.evalHom ι p x := by
  induction p with
  | nil =>
      simp [sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons term rest ih =>
      rcases term with ⟨c, m⟩
      have hm : MvPolynomial.eval₂Hom ι x (List.map MvPolynomial.X m).prod = (List.map x m).prod := by
        induction m with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval₂Hom_X', ihv]
      simp only [sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.sum_cons, map_add,
        map_mul, MvPolynomial.eval₂Hom_C, hm] at ih ⊢
      rw [ih]

/-- Two sparse polynomials evaluate identically in every `R`-algebra iff their `sparsePolyToMvPoly` images match. -/
theorem sparsePoly_evalHom_eq_iff {R : Type} [CommRing R] {n : Nat}
    (p q : SparsePoly R n) :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      SparsePoly.evalHom ι p x = SparsePoly.evalHom ι q x) ↔
      sparsePolyToMvPoly p = sparsePolyToMvPoly q := by
  constructor
  · intro h
    exact h MvPolynomial.C MvPolynomial.X
  · intro h S _ ι x
    rw [← eval₂Hom_sparsePolyToMvPoly ι p x, ← eval₂Hom_sparsePolyToMvPoly ι q x, h]

private theorem single_term_support_card_le_one {R : Type} [CommRing R] {n : Nat}
    (c : R) (m : AlgMonomial n) :
    (MvPolynomial.C c * (m.map MvPolynomial.X).prod).support.card ≤ 1 := by
  have hm : ∃ e : Fin n →₀ Nat, (m.map MvPolynomial.X).prod = MvPolynomial.monomial e (1 : R) := by
    induction m with
    | nil =>
        exact ⟨0, by simp [MvPolynomial.monomial_zero']⟩
    | cons v vs ih =>
        obtain ⟨e, he⟩ := ih
        refine ⟨Finsupp.single v 1 + e, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  obtain ⟨e, he⟩ := hm
  rw [he, MvPolynomial.C_mul_monomial, mul_one]
  exact Finset.card_le_one.mpr (fun a ha b hb => by
    have ha' := MvPolynomial.support_monomial_subset ha
    have hb' := MvPolynomial.support_monomial_subset hb
    simp only [Finset.mem_singleton] at ha' hb'
    rw [ha', hb'])

/-- The number of distinct nonzero monomials in `sparsePolyToMvPoly p` never exceeds `p.length`. -/
theorem sparsePoly_support_card_le_length {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R n) :
    (sparsePolyToMvPoly p).support.card ≤ p.length := by
  induction p with
  | nil =>
      simp [sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons term rest ih =>
      rcases term with ⟨c, m⟩
      have hsub :
          (MvPolynomial.C c * (m.map MvPolynomial.X).prod + sparsePolyToMvPoly rest).support ⊆
            (MvPolynomial.C c * (m.map MvPolynomial.X).prod).support ∪
              (sparsePolyToMvPoly rest).support :=
        MvPolynomial.support_add
      have hcard := Finset.card_le_card hsub
      have hle := le_trans hcard (Finset.card_union_le _ _)
      have h1 := single_term_support_card_le_one c m
      simp only [sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.sum_cons,
        List.length_cons] at ih hle ⊢
      omega

/-- List length of any `SparsePoly` is bounded above by its `symbolSize`. -/
theorem sparsePoly_length_le_symbolSize {R : Type} {n : Nat} (p : SparsePoly R n) :
    p.length ≤ SparsePoly.symbolSize p := by
  induction p with
  | nil => simp [SparsePoly.symbolSize]
  | cons term rest ih =>
      simp only [SparsePoly.symbolSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Semantic evaluation of the empty sparse polynomial `[]` is `0`. -/
@[simp] theorem sparsePolyToMvPoly_nil {R : Type} [CommRing R] {n : Nat} :
    sparsePolyToMvPoly ([] : SparsePoly R n) = 0 := by
  simp [sparsePolyToMvPoly, SparsePoly.evalHom]

/-- Appending two sparse polynomials sums their `sparsePolyToMvPoly` semantics. -/
theorem sparsePolyToMvPoly_append {R : Type} [CommRing R] {n : Nat}
    (p q : SparsePoly R n) :
    sparsePolyToMvPoly (p ++ q) = sparsePolyToMvPoly p + sparsePolyToMvPoly q := by
  simp [sparsePolyToMvPoly, SparsePoly.evalHom, List.map_append, List.sum_append]

/-- Multiplying every monomial in a sparse polynomial `p` on the left by variable `v`. -/
def sparsePolyMulVar {R : Type} {n : Nat} (v : Fin n) (p : SparsePoly R n) : SparsePoly R n :=
  p.map fun (c, m) => (c, v :: m)

/-- Semantic correctness of `sparsePolyMulVar`. -/
theorem sparsePolyToMvPoly_mulVar {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (p : SparsePoly R n) :
    sparsePolyToMvPoly (sparsePolyMulVar v p) = MvPolynomial.X v * sparsePolyToMvPoly p := by
  induction p with
  | nil => simp [sparsePolyMulVar, sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons term rest ih =>
      rcases term with ⟨c, m⟩
      simp only [sparsePolyMulVar, List.map_cons, sparsePolyToMvPoly, SparsePoly.evalHom,
        List.sum_cons, List.prod_cons] at ih ⊢
      rw [ih]
      ring

/-- Scaling every coefficient in a sparse polynomial `p` by `a : R`. -/
def sparsePolyScale {R : Type} [Mul R] {n : Nat} (a : R) (p : SparsePoly R n) : SparsePoly R n :=
  p.map fun (c, m) => (a * c, m)

/-- Semantic correctness of `sparsePolyScale`. -/
theorem sparsePolyToMvPoly_scale {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : SparsePoly R n) :
    sparsePolyToMvPoly (sparsePolyScale a p) = MvPolynomial.C a * sparsePolyToMvPoly p := by
  induction p with
  | nil => simp [sparsePolyScale, sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons term rest ih =>
      rcases term with ⟨c, m⟩
      simp only [sparsePolyScale, List.map_cons, sparsePolyToMvPoly, SparsePoly.evalHom,
        List.sum_cons, map_mul] at ih ⊢
      rw [ih]
      ring

/-- Every variable `MvPolynomial.X v` has `totalDegree ≤ 1` over any commutative semiring `R`. -/
theorem totalDegree_X_le_one {R : Type} [CommSemiring R] {ι : Type} (v : ι) :
    (MvPolynomial.X v : MvPolynomial ι R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single v 1) (1 : R)) ?_
  simp

/-- Negation never changes `MvPolynomial.totalDegree`. -/
private theorem coeff_neg_eq {R : Type} [CommRing R] {ι : Type}
    (p : MvPolynomial ι R) (e : ι →₀ Nat) :
    (-p).coeff e = -(p.coeff e) := by
  have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add (-p) p) e
  rw [Finsupp.add_apply] at hadd
  have h0 : (-p + p).coeff e = 0 := by
    rw [neg_add_cancel, AddMonoidAlgebra.coeff_zero]
    rfl
  exact eq_neg_of_add_eq_zero_left (hadd.symm.trans h0)

/-- Negating an `MvPolynomial` preserves `totalDegree`. -/
theorem totalDegree_neg_eq {R : Type} [CommRing R] {ι : Type} (p : MvPolynomial ι R) :
    (-p).totalDegree = p.totalDegree := by
  apply Nat.le_antisymm
  · apply MvPolynomial.totalDegree_le_of_support_subset
    intro e he
    simpa [MvPolynomial.mem_support_iff, coeff_neg_eq] using he
  · apply MvPolynomial.totalDegree_le_of_support_subset
    intro e he
    simpa [MvPolynomial.mem_support_iff, coeff_neg_eq] using he

/-- Total degree of `X v * q` strictly increases by `1` whenever `q ≠ 0` over any commutative ring `R`. -/
theorem totalDegree_X_mul_of_ne_zero {R : Type} [CommRing R] {ι : Type}
    (v : ι) {q : MvPolynomial ι R} (hq : q ≠ 0) :
    (MvPolynomial.X v * q).totalDegree = q.totalDegree + 1 := by
  classical
  have hle : (MvPolynomial.X v * q).totalDegree ≤ q.totalDegree + 1 := by
    calc (MvPolynomial.X v * q).totalDegree
        ≤ (MvPolynomial.X v : MvPolynomial ι R).totalDegree + q.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + q.totalDegree := Nat.add_le_add_right (totalDegree_X_le_one v) _
      _ = q.totalDegree + 1 := Nat.add_comm 1 _
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image q.support (fun m => m.sum fun _ k => k) hne
  have hdeg_e : e.sum (fun _ k => k) = q.totalDegree := by
    apply Nat.le_antisymm
    · exact MvPolynomial.le_totalDegree he
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le (fun m hm => hmax m hm)
  have hcoeff : (MvPolynomial.X v * q).coeff (e + Finsupp.single v 1) = q.coeff e := by
    rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
    simp
  have hce : q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hmem : e + Finsupp.single v 1 ∈ (MvPolynomial.X v * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hce
  have hge : q.totalDegree + 1 ≤ (MvPolynomial.X v * q).totalDegree := by
    have h1 := MvPolynomial.le_totalDegree hmem
    have hsum : (e + Finsupp.single v 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  omega

/-- Boolean assignments `a : Assignment n` satisfy `x v ^ 2 - x v = 0` under `boolAssignToRing`. -/
theorem boolAssignToRing_sq_sub {R : Type} [CommRing R] {n : Nat}
    (a : Assignment n) (v : Fin n) :
    boolAssignToRing R a v ^ 2 - boolAssignToRing R a v = 0 := by
  unfold boolAssignToRing
  cases h : a v <;> simp

/-- `boolAxiomCircuit R v` represents `MvPolynomial.X v ^ 2 - MvPolynomial.X v`. -/
theorem toMvPoly_boolAxiomCircuit {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    (boolAxiomCircuit R v).toMvPoly = MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
  unfold AlgCircuit.toMvPoly boolAxiomCircuit AlgCircuit.evalHom
  simp [evalAlgGates, evalAlgGate, pow_two, sub_eq_add_neg]

/-- `boolAxiomCircuit R v` has formal `totalDegree` at most `2` over every commutative ring `R`. -/
theorem totalDegree_boolAxiomCircuit_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    (boolAxiomCircuit R v).toMvPoly.totalDegree ≤ 2 := by
  rw [toMvPoly_boolAxiomCircuit]
  have h1 : (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R).totalDegree ≤ 2 := by
    calc (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R).totalDegree
        = (MvPolynomial.X v * MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree := by rw [pow_two]
      _ ≤ (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree +
            (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le_one v) (totalDegree_X_le_one v)
      _ = 2 := rfl
  have h2 : (-MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 2 := by
    rw [totalDegree_neg_eq]
    exact le_trans (totalDegree_X_le_one v) (by omega)
  rw [sub_eq_add_neg]
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)

/-- For any finite list of degrees, `foldr max 0` bounds every list element. -/
theorem mem_le_foldr_max {a : Nat} {xs : List Nat} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => nomatch ha
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

/-- If every element of `xs` is `≤ B`, then `xs.foldr max 0 ≤ B`. -/
theorem foldr_max_le {xs : List Nat} {B : Nat} (h : ∀ a ∈ xs, a ≤ B) :
    xs.foldr max 0 ≤ B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_le (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem x ha)))

private theorem list_map_prod_finRange {S : Type} [CommMonoid S] {n : Nat} (f : Fin n → S) :
    ((List.finRange n).map f).prod = ∏ v : Fin n, f v := by
  let s : Finset (Fin n) := ⟨↑(List.finRange n), List.nodup_finRange n⟩
  have hs : s = Finset.univ := by
    ext x
    change x ∈ (↑(List.finRange n) : Multiset (Fin n)) ↔ x ∈ Finset.univ
    simp
  rw [← hs, Finset.prod_eq_multiset_prod]
  simp [s]

private theorem list_map_sum_finRange {S : Type} [AddCommMonoid S] {n : Nat} (f : Fin n → S) :
    ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
  let s : Finset (Fin n) := ⟨↑(List.finRange n), List.nodup_finRange n⟩
  have hs : s = Finset.univ := by
    ext x
    change x ∈ (↑(List.finRange n) : Multiset (Fin n)) ↔ x ∈ Finset.univ
    simp
  rw [← hs, Finset.sum_eq_multiset_sum]
  simp [s]

/-- Canonical sparse list representation of any `MvPolynomial (Fin n) R` with no redundant terms. -/
noncomputable def mvPolyToSparsePoly {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : SparsePoly R n :=
  letI := Classical.decEq R
  p.support.toList.map fun e =>
    (p.coeff e, (List.finRange n).flatMap fun v => List.replicate (e v) v)

/-- `mvPolyToSparsePoly p` evaluates semantically back to `p`. -/
theorem sparsePolyToMvPoly_mvPolyToSparsePoly {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    sparsePolyToMvPoly (mvPolyToSparsePoly p) = p := by
  classical
  unfold mvPolyToSparsePoly
  have hlist : ∀ (es : List (Fin n →₀ Nat)),
      sparsePolyToMvPoly (es.map fun e =>
        (p.coeff e, (List.finRange n).flatMap fun v => List.replicate (e v) v)) =
      (es.map fun e => MvPolynomial.monomial e (p.coeff e)).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
        have hmon :
            ((((List.finRange n).flatMap fun v => List.replicate (e v) v).map
              MvPolynomial.X).prod : MvPolynomial (Fin n) R) = MvPolynomial.monomial e 1 := by
          have hgen : ∀ (vs : List (Fin n)) (f : Fin n → Nat),
              (((vs.flatMap fun v => List.replicate (f v) v).map MvPolynomial.X).prod :
                MvPolynomial (Fin n) R) =
              (vs.map fun v => MvPolynomial.X v ^ f v).prod := by
            intro vs f
            induction vs with
            | nil => simp
            | cons u us ihu =>
                simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
                  List.prod_cons, ihu]
                congr 1
                induction f u with
                | zero => simp
                | succ k ihk => simp [List.replicate_succ, pow_succ']
          rw [hgen (List.finRange n) e]
          have hfin : ((List.finRange n).map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) R) ^ e v).prod =
              ∏ v : Fin n, MvPolynomial.X v ^ e v :=
            list_map_prod_finRange (fun v => (MvPolynomial.X v : MvPolynomial (Fin n) R) ^ e v)
          rw [hfin, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          symm
          exact Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by
            simp only [Finsupp.mem_support_iff, not_not] at hv
            rw [hv, pow_zero])
        simp only [List.map_cons, sparsePolyToMvPoly, SparsePoly.evalHom, List.sum_cons] at ih ⊢
        rw [hmon, MvPolynomial.C_mul_monomial, mul_one, ih]
  rw [hlist p.support.toList]
  have hs : (p.support.toList.map fun e => MvPolynomial.monomial e (p.coeff e)).sum =
      ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList p.support.val]
    simp
  rw [hs]
  exact (MvPolynomial.as_sum p).symm

end PNP.PolynomialCalculusPHP

namespace PNP.IdealProofSystem

/-! ## Section 2: Nullstellensatz (`NSProof`) Degree, Soundness, and `PSimulates` -/

/-- Exact formal degree of a Nullstellensatz refutation `π : NSProof R axioms`, taking the maximum
of `totalDegree P_j + totalDegree axioms[j]` over nonzero axiom products and
`totalDegree Q_i + totalDegree (X i ^ 2 - X i)` over nonzero Boolean products. -/
noncomputable def NSProof.degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) : Nat :=
  letI := Classical.propDecidable
  let axDegs : List Nat := (List.finRange axioms.length).map fun j =>
    let p := PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
    let a := (axioms[j.val]'j.isLt).toMvPoly
    if p = 0 ∨ a = 0 then 0 else p.totalDegree + a.totalDegree
  let boolDegs : List Nat := (List.finRange n).map fun i =>
    let q := PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (π.boolPolys i)
    let b := (boolAxiomCircuit R i).toMvPoly
    if q = 0 ∨ b = 0 then 0 else q.totalDegree + b.totalDegree
  max (axDegs.foldr max 0) (boolDegs.foldr max 0)

/-- Each nonzero axiom product degree in `NSProof` is at most `π.degree`. -/
theorem NSProof.axDeg_le_degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) (j : Fin axioms.length)
    (hp : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) ≠ 0)
    (ha : (axioms[j.val]'j.isLt).toMvPoly ≠ 0) :
    (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
      (axioms[j.val]'j.isLt).toMvPoly.totalDegree ≤ π.degree := by
  let _ := Classical.propDecidable
  unfold NSProof.degree
  have hmem : (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
      (axioms[j.val]'j.isLt).toMvPoly.totalDegree ∈
      ((List.finRange axioms.length).map fun j : Fin axioms.length =>
        let p := PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
        let a := (axioms[j.val]'j.isLt).toMvPoly
        if p = 0 ∨ a = 0 then 0 else p.totalDegree + a.totalDegree) := by
    refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
    simp [hp, ha]
  exact le_trans (PNP.PolynomialCalculusPHP.mem_le_foldr_max hmem) (le_max_left _ _)

/-- Each nonzero Boolean product degree in `NSProof` is at most `π.degree`. -/
theorem NSProof.boolDeg_le_degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) (i : Fin n)
    (hq : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (π.boolPolys i) ≠ 0)
    (hb : (boolAxiomCircuit R i).toMvPoly ≠ 0) :
    (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (π.boolPolys i)).totalDegree +
      (boolAxiomCircuit R i).toMvPoly.totalDegree ≤ π.degree := by
  let _ := Classical.propDecidable
  unfold NSProof.degree
  have hmem : (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (π.boolPolys i)).totalDegree +
      (boolAxiomCircuit R i).toMvPoly.totalDegree ∈
      ((List.finRange n).map fun i : Fin n =>
        let q := PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (π.boolPolys i)
        let b := (boolAxiomCircuit R i).toMvPoly
        if q = 0 ∨ b = 0 then 0 else q.totalDegree + b.totalDegree) := by
    refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
    simp [hq, hb]
  exact le_trans (PNP.PolynomialCalculusPHP.mem_le_foldr_max hmem) (le_max_right _ _)

end PNP.IdealProofSystem

namespace PNP.PolynomialCalculusPHP

/-- General soundness of `NSProof`: over any nontrivial commutative ring `R`, no Boolean assignment
`x ∈ {0, 1}^n` satisfies every axiom circuit in `axioms`. -/
theorem nsProof_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) :
    ∀ x : Fin n → R, (∀ v : Fin n, x v ^ 2 - x v = 0) →
      ∃ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x ≠ 0 := by
  intro x hbool
  by_contra hnone
  push Not at hnone
  have hsum := π.sum_eq_one (RingHom.id R) x
  have h1 : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom (RingHom.id R) (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) x *
        (axioms[j.val]'j.isLt).evalHom (RingHom.id R) x).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    have hj : (axioms[j.val]'j.isLt).evalHom (RingHom.id R) x = 0 := hnone j
    rw [hj, mul_zero]
  have h2 : ((List.finRange n).map fun i =>
      SparsePoly.evalHom (RingHom.id R) (π.boolPolys i) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    rw [hbool i, mul_zero]
  rw [h1, h2, add_zero] at hsum
  exact zero_ne_one hsum

/-- Over any nontrivial commutative ring `R`, `linearIPSCNFSystem R` `p`-simulates `nsCNFSystem R`. -/
theorem linearIPS_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (nsCNFSystem R) := by
  refine ⟨8, 2, fun {n cnf} π => ?_⟩
  obtain ⟨πL, _, hL, _⟩ := ips_p_simulates_ns π
  refine ⟨πL, ?_⟩
  let Z : Nat := π.size + cnfSize cnf + n + 2
  have hnZ : n + 4 ≤ 2 * Z := by dsimp only [Z]; omega
  have hpZ : π.size ≤ Z := by dsimp only [Z]; omega
  calc πL.size ≤ 4 * (n + 4) * π.size := hL
    _ ≤ 4 * (2 * Z) * Z := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hnZ) hpZ
    _ = 8 * Z ^ 2 := by ring

/-! ## Section 3: Arbitrary-Field Polynomial Calculus (`PCProof` and `PCRProof`) -/

/-- Inference rule tag for a single Polynomial Calculus line over `R` in `n` variables. -/
inductive PCRule (R : Type) (n : Nat) where
  | zeroStep
  | axiomStep (idx : Nat)
  | boolStep (v : Fin n)
  | linCombStep (a b : R) (i j : Nat)
  | mulVarStep (v : Fin n) (i : Nat)
  deriving DecidableEq, Repr

/-- Single line of a Polynomial Calculus derivation, pairing its inference tag with an explicit
sparse polynomial `poly : SparsePoly R n`. -/
structure PCLine (R : Type) (n : Nat) where
  rule : PCRule R n
  poly : SparsePoly R n
  deriving DecidableEq, Repr

/-- Local validity predicate asserting that `line` is justified relative to `axioms` and earlier
lines `prev` via formal equality in `MvPolynomial (Fin n) R`. -/
noncomputable def PCLine.Valid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev : List (SparsePoly R n)) (line : PCLine R n) : Prop :=
  match line.rule with
  | .zeroStep => sparsePolyToMvPoly line.poly = 0
  | .axiomStep idx =>
      ∃ hidx : idx < axioms.length, sparsePolyToMvPoly line.poly = (axioms[idx]'hidx).toMvPoly
  | .boolStep v =>
      sparsePolyToMvPoly line.poly = (boolAxiomCircuit R v).toMvPoly
  | .linCombStep a b i j =>
      ∃ (hi : i < prev.length) (hj : j < prev.length),
        sparsePolyToMvPoly line.poly =
          MvPolynomial.C a * sparsePolyToMvPoly prev[i] +
          MvPolynomial.C b * sparsePolyToMvPoly prev[j]
  | .mulVarStep v i =>
      ∃ hi : i < prev.length,
        sparsePolyToMvPoly line.poly = MvPolynomial.X v * sparsePolyToMvPoly prev[i]

/-- List-level sequential validity of a suffix `lines` appended after `prev`. -/
noncomputable def PCValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    List (SparsePoly R n) → List (PCLine R n) → Prop
  | _, [] => True
  | prev, l :: ls => l.Valid axioms prev ∧ PCValid axioms (prev ++ [l.poly]) ls

/-- Appending two `PCValid` derivations preserves validity across the concatenation. -/
theorem pcValid_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    ∀ (prev : List (SparsePoly R n)) (xs ys : List (PCLine R n)),
      PCValid axioms prev xs →
      PCValid axioms (prev ++ xs.map PCLine.poly) ys →
      PCValid axioms prev (xs ++ ys)
  | _, [], _, _, hy => by simpa using hy
  | prev, x :: xs, ys, hx, hy => by
      refine ⟨hx.1, ?_⟩
      apply pcValid_append axioms (prev ++ [x.poly]) xs ys hx.2
      simpa [List.append_assoc] using hy

/-- **Dynamic Polynomial Calculus Refutation (`PCProof R axioms`):**
A nonempty valid derivation deriving `1 : MvPolynomial (Fin n) R` on its final line. -/
structure PCProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) where
  lines : List (PCLine R n)
  valid : PCValid axioms [] lines
  nonempty : lines ≠ []
  derives_one : sparsePolyToMvPoly (lines.getLast nonempty).poly = 1

/-- Syntactic symbol size of a `PCProof`: sum of `SparsePoly.symbolSize line.poly + 1` plus `1`. -/
def PCProof.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : PCProof R axioms) : Nat :=
  (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum + 1

/-- Total number of distinct nonzero monomials summed over all lines of `π`. -/
noncomputable def PCProof.monomialCount {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) : Nat :=
  (π.lines.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum

/-- Formal degree of a `PCProof`: maximum `MvPolynomial.totalDegree` of all derived lines. -/
noncomputable def PCProof.degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) : Nat :=
  (π.lines.map fun l => (sparsePolyToMvPoly l.poly).totalDegree).foldr max 0

/-- Every line `l` satisfies `(sparsePolyToMvPoly l.poly).totalDegree ≤ π.degree`. -/
theorem PCProof.line_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms)
    {l : PCLine R n} (hl : l ∈ π.lines) :
    (sparsePolyToMvPoly l.poly).totalDegree ≤ π.degree :=
  mem_le_foldr_max (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Number of lines in `π` is at most `π.size`. -/
theorem PCProof.lines_length_le_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    π.lines.length ≤ π.size := by
  unfold PCProof.size
  have h : π.lines.length ≤ (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum := by
    induction π.lines with
    | nil => simp
    | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
        omega
  omega

/-- Distinct-monomial count `π.monomialCount` is always bounded above by syntactic `π.size`. -/
theorem PCProof.monomialCount_le_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    π.monomialCount ≤ π.size := by
  unfold PCProof.monomialCount PCProof.size
  have hsum : (π.lines.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum ≤
      (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum := by
    induction π.lines with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        have hc := sparsePoly_support_card_le_length l.poly
        have hs := sparsePoly_length_le_symbolSize l.poly
        omega
  omega

private theorem pcValid_eval_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (x : Fin n → R)
    (hax : ∀ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x = 0)
    (hbool : ∀ v : Fin n, x v ^ 2 - x v = 0) :
    ∀ (prev : List (SparsePoly R n)) (lines : List (PCLine R n)),
      (∀ p ∈ prev, SparsePoly.evalHom (RingHom.id R) p x = 0) →
      PCValid axioms prev lines →
      ∀ l ∈ lines, SparsePoly.evalHom (RingHom.id R) l.poly x = 0
  | _, [], _, _, l, hl => nomatch hl
  | prev, l :: ls, hprev, hval, l₀, hl₀ => by
      have hl_zero : SparsePoly.evalHom (RingHom.id R) l.poly x = 0 := by
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id R) l.poly x]
        rcases hval with ⟨hvl, _⟩
        cases hrule : l.rule with
        | zeroStep =>
            simp only [PCLine.Valid, hrule] at hvl
            rw [hvl, map_zero]
        | axiomStep idx =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            rw [hpoly, AlgCircuit.eval₂Hom_toMvPoly]
            exact hax ⟨idx, hidx⟩
        | boolStep v =>
            simp only [PCLine.Valid, hrule] at hvl
            rw [hvl, toMvPoly_boolAxiomCircuit, map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            exact hbool v
        | linCombStep a b i j =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            have hi0 : SparsePoly.evalHom (RingHom.id R) prev[i] x = 0 := hprev _ (List.getElem_mem hi)
            have hj0 : SparsePoly.evalHom (RingHom.id R) prev[j] x = 0 := hprev _ (List.getElem_mem hj)
            rw [hpoly, map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_C,
              MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly,
              eval₂Hom_sparsePolyToMvPoly, hi0, hj0, mul_zero, mul_zero, add_zero]
        | mulVarStep v i =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            have hi0 : SparsePoly.evalHom (RingHom.id R) prev[i] x = 0 := hprev _ (List.getElem_mem hi)
            rw [hpoly, map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly,
              hi0, mul_zero]
      rcases List.mem_cons.mp hl₀ with rfl | hmem
      · exact hl_zero
      · refine pcValid_eval_zero axioms x hax hbool (prev ++ [l.poly]) ls ?_ hval.2 l₀ hmem
        intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hprev p hp1
        · simp only [List.mem_singleton] at hp2
          subst hp2
          exact hl_zero

/-- Soundness of `PCProof`: no Boolean point in `R^n` simultaneously vanishes on all `axioms`. -/
theorem pcProof_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    ∀ x : Fin n → R, (∀ v : Fin n, x v ^ 2 - x v = 0) →
      ∃ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x ≠ 0 := by
  intro x hbool
  by_contra hnone
  push Not at hnone
  have hlast := pcValid_eval_zero axioms x hnone hbool [] π.lines (fun _ h => nomatch h) π.valid
    (π.lines.getLast π.nonempty) (List.getLast_mem π.nonempty)
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id R), π.derives_one, map_one] at hlast
  exact one_ne_zero hlast

/-- Every `PCProof` of `cnfToPolySystem R cnf` certifies `cnf.Unsatisfiable`. -/
theorem pc_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : PCProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable := by
  intro a
  cases hev : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨j, hj⟩ := pcProof_sound π (boolAssignToRing R a) (boolAssignToRing_sq_sub a)
      have hj' := j.isLt
      simp only [cnfToPolySystem, List.length_map] at hj'
      have hc : (cnf[j.val]'hj').eval a = true :=
        (CNF.eval_eq_true_iff cnf a).mp hev _ (List.getElem_mem hj')
      have hev_c : (clauseToCircuit R (cnf[j.val]'hj')).eval (boolAssignToRing R a) = 0 := by
        rw [clauseToCircuit_eval_bool, hc]
        rfl
      apply hj
      simpa [cnfToPolySystem] using hev_c

/-- Arbitrary-ring Polynomial Calculus as a `CNFProofSystem`. -/
def pcCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := PCProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := pc_cnf_sound π

/-- **Polynomial Calculus with Resolution (`PCRProof R axioms`):**
Operates in `2 * n` variables where `0 .. n - 1` denote `x_v` and `n .. 2 * n - 1` denote twin
complements `x̄_v`, with built-in complementarity axioms `x_v + x̄_v - 1 = 0`. -/
inductive PCRRule (R : Type) (n : Nat) where
  | zeroStep
  | axiomStep (idx : Nat)
  | boolStep (v : Fin (2 * n))
  | twinStep (v : Fin n)
  | linCombStep (a b : R) (i j : Nat)
  | mulVarStep (v : Fin (2 * n)) (i : Nat)
  deriving DecidableEq, Repr

/-- Single line of a `PCR` derivation in `2 * n` twin-literal variables. -/
structure PCRLine (R : Type) (n : Nat) where
  rule : PCRRule R n
  poly : SparsePoly R (2 * n)
  deriving DecidableEq, Repr

private noncomputable def pcrEmbedAxiom {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.rename (fun v => ⟨v.val, by omega⟩) p

private noncomputable def pcrTwinPoly (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.X ⟨v.val, by omega⟩ + MvPolynomial.X ⟨n + v.val, by omega⟩ - 1

/-- Local validity of a `PCRLine` over `2 * n` twin-literal variables. -/
noncomputable def PCRLine.Valid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev : List (SparsePoly R (2 * n)))
    (line : PCRLine R n) : Prop :=
  match line.rule with
  | .zeroStep => sparsePolyToMvPoly line.poly = 0
  | .axiomStep idx =>
      ∃ hidx : idx < axioms.length,
        sparsePolyToMvPoly line.poly = pcrEmbedAxiom (axioms[idx]'hidx).toMvPoly
  | .boolStep v =>
      sparsePolyToMvPoly line.poly = MvPolynomial.X v ^ 2 - MvPolynomial.X v
  | .twinStep v =>
      sparsePolyToMvPoly line.poly = pcrTwinPoly R v
  | .linCombStep a b i j =>
      ∃ (hi : i < prev.length) (hj : j < prev.length),
        sparsePolyToMvPoly line.poly =
          MvPolynomial.C a * sparsePolyToMvPoly prev[i] +
          MvPolynomial.C b * sparsePolyToMvPoly prev[j]
  | .mulVarStep v i =>
      ∃ hi : i < prev.length,
        sparsePolyToMvPoly line.poly = MvPolynomial.X v * sparsePolyToMvPoly prev[i]

/-- List-level validity of a `PCR` derivation. -/
noncomputable def PCRValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    List (SparsePoly R (2 * n)) → List (PCRLine R n) → Prop
  | _, [] => True
  | prev, l :: ls => l.Valid axioms prev ∧ PCRValid axioms (prev ++ [l.poly]) ls

/-- Polynomial Calculus with Resolution refutation over `R` deriving `1`. -/
structure PCRProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) where
  lines : List (PCRLine R n)
  valid : PCRValid axioms [] lines
  nonempty : lines ≠ []
  derives_one : sparsePolyToMvPoly (lines.getLast nonempty).poly = 1

/-- Degree of a `PCRProof` across all derived twin-variable lines. -/
noncomputable def PCRProof.degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCRProof R axioms) : Nat :=
  (π.lines.map fun l => (sparsePolyToMvPoly l.poly).totalDegree).foldr max 0

private noncomputable def pcrSubstHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin (2 * n)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun v : Fin (2 * n) =>
    if hv : v.val < n then MvPolynomial.X ⟨v.val, hv⟩
    else 1 - MvPolynomial.X ⟨v.val - n, by omega⟩

private theorem pcrSubstHom_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) :
    (pcrSubstHom R n p).totalDegree ≤ p.totalDegree := by
  classical
  have hlin : ∀ v : Fin (2 * n),
      (pcrSubstHom R n (MvPolynomial.X v)).totalDegree ≤ 1 := fun v => by
    unfold pcrSubstHom
    simp only [MvPolynomial.aeval_X]
    split_ifs with hv
    · exact totalDegree_X_le_one _
    · rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · rw [totalDegree_neg_eq]; exact totalDegree_X_le_one _
  have hmon : ∀ e : Fin (2 * n) →₀ Nat,
      (pcrSubstHom R n (MvPolynomial.monomial e 1)).totalDegree ≤ e.sum (fun _ k => k) := by
    intro e
    have hprod : MvPolynomial.monomial e (1 : R) =
        ∏ v ∈ e.support, MvPolynomial.X v ^ (e v) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [hprod, map_prod]
    calc (∏ v ∈ e.support, pcrSubstHom R n (MvPolynomial.X v ^ e v)).totalDegree
        ≤ ∑ v ∈ e.support, (pcrSubstHom R n (MvPolynomial.X v ^ e v)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ v ∈ e.support, e v := by
          apply Finset.sum_le_sum
          intro v _
          rw [map_pow]
          calc (pcrSubstHom R n (MvPolynomial.X v) ^ e v).totalDegree
              ≤ e v * (pcrSubstHom R n (MvPolynomial.X v)).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ e v * 1 := Nat.mul_le_mul_left _ (hlin v)
            _ = e v := Nat.mul_one _
      _ = e.sum (fun _ k => k) := rfl
  rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro e he
  have h1 : MvPolynomial.monomial e (p.coeff e) =
      MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_mul]
  unfold pcrSubstHom
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, Nat.zero_add]
  exact le_trans (hmon e) (MvPolynomial.le_totalDegree (by rwa [← MvPolynomial.as_sum p]))

private theorem pcrSubstHom_embed {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    pcrSubstHom R n (pcrEmbedAxiom p) = p := by
  classical
  unfold pcrEmbedAxiom pcrSubstHom
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X p v ih =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X, ih]
      simp [v.isLt]

private theorem pcrSubstHom_twin {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    pcrSubstHom R n (pcrTwinPoly R v) = 0 := by
  unfold pcrTwinPoly pcrSubstHom
  simp only [map_sub, map_add, map_one, MvPolynomial.aeval_X]
  have h1 : (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)).val < n := v.isLt
  have h2 : ¬ ((⟨n + v.val, by have := v.isLt; omega⟩ : Fin (2 * n)).val < n) := by dsimp; omega
  simp only [h1, ↓reduceDIte, h2]
  have hv : (⟨n + v.val - n, by have := v.isLt; omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
  rw [hv]
  ring

private noncomputable def sparseSubstTwin {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R (2 * n)) : SparsePoly R n :=
  mvPolyToSparsePoly (pcrSubstHom R n (sparsePolyToMvPoly p))

private theorem sparsePolyToMvPoly_sparseSubstTwin {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R (2 * n)) :
    sparsePolyToMvPoly (sparseSubstTwin p) = pcrSubstHom R n (sparsePolyToMvPoly p) :=
  sparsePolyToMvPoly_mvPolyToSparsePoly _

private structure PCRStepOut (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev1 : List (SparsePoly R n))
    (target : MvPolynomial (Fin n) R) (degBound : Nat) where
  stepLines : List (PCLine R n)
  outIdx : Nat
  stepValid : PCValid axioms prev1 stepLines
  outLt : outIdx < (prev1 ++ stepLines.map PCLine.poly).length
  outEq : sparsePolyToMvPoly (GetElem.getElem (prev1 ++ stepLines.map PCLine.poly) outIdx outLt) = target
  degLe : ∀ l ∈ stepLines, (sparsePolyToMvPoly l.poly).totalDegree ≤ degBound
  stepNe : stepLines ≠ []
  lastEq : sparsePolyToMvPoly (stepLines.getLast stepNe).poly = target

private structure PCRCompileOut (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev1 : List (SparsePoly R n))
    (lines2 : List (PCRLine R n)) where
  extra : List (PCLine R n)
  valid : PCValid axioms prev1 extra
  degLe : ∀ l ∈ extra, (sparsePolyToMvPoly l.poly).totalDegree ≤
    (lines2.map fun x => (sparsePolyToMvPoly x.poly).totalDegree).foldr max 0
  lastEq : ∀ hne : lines2 ≠ [], ∃ hex : extra ≠ [],
    sparsePolyToMvPoly (extra.getLast hex).poly =
      pcrSubstHom R n (sparsePolyToMvPoly (lines2.getLast hne).poly)

private noncomputable def pcrCompileStep {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev2 : List (SparsePoly R (2 * n)))
    (l : PCRLine R n) (prev1 : List (SparsePoly R n)) (idxMap : List Nat)
    (_hlen1 : idxMap.length ≤ prev1.length) (hlen2 : idxMap.length = prev2.length)
    (hinv : ∀ k (hk : k < prev2.length),
      ∃ hk1 : idxMap[k]'(by rw [hlen2]; exact hk) < prev1.length,
        sparsePolyToMvPoly (prev1[idxMap[k]'(by rw [hlen2]; exact hk)]'hk1) =
          pcrSubstHom R n (sparsePolyToMvPoly prev2[k]))
    (hvl : l.Valid axioms prev2) :
    PCRStepOut R axioms prev1 (pcrSubstHom R n (sparsePolyToMvPoly l.poly))
      (sparsePolyToMvPoly l.poly).totalDegree := by
  have hsubdeg : (sparsePolyToMvPoly (sparseSubstTwin l.poly)).totalDegree ≤
      (sparsePolyToMvPoly l.poly).totalDegree := by
    rw [sparsePolyToMvPoly_sparseSubstTwin]
    exact pcrSubstHom_totalDegree_le (sparsePolyToMvPoly l.poly)
  cases hrule : l.rule with
  | zeroStep =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      let sl : PCLine R n := { rule := .zeroStep, poly := [] }
      refine ⟨[sl], prev1.length, ⟨by simp [PCLine.Valid, sl], trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
      · simp [sl, hvl]
      · intro u hu; simp at hu; subst hu; simp [sl]
      · simp [sl, hvl]
  | axiomStep idx =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      let sl : PCLine R n := { rule := .axiomStep idx, poly := sparseSubstTwin l.poly }
      refine ⟨[sl], prev1.length, ⟨?_, trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
      · obtain ⟨hidx, hpoly⟩ := hvl
        exact ⟨hidx, by rw [sparsePolyToMvPoly_sparseSubstTwin, hpoly, pcrSubstHom_embed]⟩
      · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
      · intro u hu; simp at hu; subst hu; exact hsubdeg
      · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
  | boolStep v =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      by_cases hv : v.val < n
      · let vf : Fin n := ⟨v.val, hv⟩
        let sl : PCLine R n := { rule := .boolStep vf, poly := sparseSubstTwin l.poly }
        refine ⟨[sl], prev1.length, ⟨?_, trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
        · simp only [PCLine.Valid, sl]
          rw [sparsePolyToMvPoly_sparseSubstTwin, hvl, map_sub, map_pow, pcrSubstHom,
            MvPolynomial.aeval_X]
          simp [hv, vf, toMvPoly_boolAxiomCircuit]
        · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
        · intro u hu; simp at hu; subst hu; exact hsubdeg
        · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
      · let vf : Fin n := ⟨v.val - n, by omega⟩
        let sl : PCLine R n := { rule := .boolStep vf, poly := sparseSubstTwin l.poly }
        refine ⟨[sl], prev1.length, ⟨?_, trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
        · simp only [PCLine.Valid, sl]
          rw [sparsePolyToMvPoly_sparseSubstTwin, hvl, map_sub, map_pow, pcrSubstHom,
            MvPolynomial.aeval_X]
          simp only [hv, ↓reduceDIte]
          rw [toMvPoly_boolAxiomCircuit]
          ring
        · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
        · intro u hu; simp at hu; subst hu; exact hsubdeg
        · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
  | twinStep v =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      let sl : PCLine R n := { rule := .zeroStep, poly := [] }
      refine ⟨[sl], prev1.length, ⟨by simp [PCLine.Valid, sl], trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
      · simp [sl, hvl, pcrSubstHom_twin]
      · intro u hu; simp at hu; subst hu; simp [sl]
      · simp [sl, hvl, pcrSubstHom_twin]
  | linCombStep a b i j =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      if hi : i < prev2.length then
        if hj : j < prev2.length then
          let sl : PCLine R n :=
            { rule := .linCombStep a b (idxMap[i]'(by rw [hlen2]; exact hi))
                (idxMap[j]'(by rw [hlen2]; exact hj))
              poly := sparseSubstTwin l.poly }
          refine ⟨[sl], prev1.length, ⟨?_, trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
          · obtain ⟨_, _, hpoly⟩ := hvl
            obtain ⟨hi1, hmi⟩ := hinv i hi
            obtain ⟨hj1, hmj⟩ := hinv j hj
            refine ⟨hi1, hj1, ?_⟩
            rw [sparsePolyToMvPoly_sparseSubstTwin, hpoly, map_add, map_mul, map_mul, hmi, hmj]
            simp only [pcrSubstHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
          · intro u hu; simp at hu; subst hu; exact hsubdeg
          · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
        else
          exact False.elim (by obtain ⟨_, hj', _⟩ := hvl; exact hj hj')
      else
        exact False.elim (by obtain ⟨hi', _, _⟩ := hvl; exact hi hi')
  | mulVarStep v i =>
      dsimp only [PCRLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
      if hi : i < prev2.length then
        if hv : v.val < n then
          let vf : Fin n := ⟨v.val, hv⟩
          let sl : PCLine R n :=
            { rule := .mulVarStep vf (idxMap[i]'(by rw [hlen2]; exact hi)),
              poly := sparseSubstTwin l.poly }
          refine ⟨[sl], prev1.length, ⟨?_, trivial⟩, by simp, ?_, ?_, by simp, ?_⟩
          · obtain ⟨_, hpoly⟩ := hvl
            obtain ⟨hi1, hmi⟩ := hinv i hi
            refine ⟨hi1, ?_⟩
            rw [sparsePolyToMvPoly_sparseSubstTwin, hpoly, map_mul, pcrSubstHom, MvPolynomial.aeval_X]
            simp [hv, vf, hmi, pcrSubstHom]
          · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
          · intro u hu; simp at hu; subst hu; exact hsubdeg
          · simp [sl, sparsePolyToMvPoly_sparseSubstTwin]
        else
          if hi1 : idxMap[i]'(by rw [hlen2]; exact hi) < prev1.length then
            let vf : Fin n := ⟨v.val - n, by omega⟩
            let mulP := sparsePolyMulVar vf (prev1[idxMap[i]'(by rw [hlen2]; exact hi)]'hi1)
            let sl1 : PCLine R n :=
              { rule := .mulVarStep vf (idxMap[i]'(by rw [hlen2]; exact hi)), poly := mulP }
            let sl2 : PCLine R n :=
              { rule := .linCombStep 1 (-1) (idxMap[i]'(by rw [hlen2]; exact hi)) prev1.length
                poly := sparseSubstTwin l.poly }
            have hmi : sparsePolyToMvPoly (prev1[idxMap[i]'(by rw [hlen2]; exact hi)]'hi1) =
                pcrSubstHom R n (sparsePolyToMvPoly prev2[i]) := by
              obtain ⟨_, hmi'⟩ := hinv i hi
              exact hmi'
            have hmulP : sparsePolyToMvPoly mulP =
                MvPolynomial.X vf * pcrSubstHom R n (sparsePolyToMvPoly prev2[i]) := by
              rw [sparsePolyToMvPoly_mulVar, hmi]
            have hsl2 : sparsePolyToMvPoly sl2.poly =
                MvPolynomial.C 1 * sparsePolyToMvPoly (prev1[idxMap[i]'(by rw [hlen2]; exact hi)]'hi1) +
                  MvPolynomial.C (-1) * sparsePolyToMvPoly mulP := by
              obtain ⟨_, hpoly⟩ := hvl
              simp only [sl2, sparsePolyToMvPoly_sparseSubstTwin, hpoly, map_mul, pcrSubstHom,
                MvPolynomial.aeval_X, hv, ↓reduceDIte, map_one, map_neg, one_mul, neg_one_mul]
              rw [hmi, hmulP]
              unfold pcrSubstHom
              ring
            have hdeg1 : (sparsePolyToMvPoly sl1.poly).totalDegree ≤
                (sparsePolyToMvPoly l.poly).totalDegree := by
              obtain ⟨_, hpoly⟩ := hvl
              change (sparsePolyToMvPoly mulP).totalDegree ≤ (sparsePolyToMvPoly l.poly).totalDegree
              rw [hmulP]
              by_cases h0 : sparsePolyToMvPoly prev2[i] = 0
              · simp [h0]
              · have hxdeg : (sparsePolyToMvPoly l.poly).totalDegree =
                    (sparsePolyToMvPoly prev2[i]).totalDegree + 1 := by
                  rw [hpoly]
                  exact totalDegree_X_mul_of_ne_zero v h0
                have hsub1 : (MvPolynomial.X vf *
                    pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree ≤
                    (pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree + 1 := by
                  calc (MvPolynomial.X vf *
                          pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree
                      ≤ (MvPolynomial.X vf : MvPolynomial (Fin n) R).totalDegree +
                          (pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree :=
                        MvPolynomial.totalDegree_mul _ _
                    _ ≤ 1 + (pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree :=
                        Nat.add_le_add_right (totalDegree_X_le_one vf) _
                    _ = (pcrSubstHom R n (sparsePolyToMvPoly prev2[i])).totalDegree + 1 :=
                        Nat.add_comm 1 _
                have hsub2 := pcrSubstHom_totalDegree_le (sparsePolyToMvPoly prev2[i])
                omega
            have hval12 : PCValid axioms prev1 [sl1, sl2] := by
              refine ⟨⟨hi1, sparsePolyToMvPoly_mulVar vf _⟩, ⟨?_, trivial⟩⟩
              refine ⟨by simp; omega, by simp [sl1], ?_⟩
              rw [List.getElem_append_left hi1]
              simpa [sl1, List.getElem_append_right (le_refl _)] using hsl2
            refine ⟨[sl1, sl2], prev1.length + 1, hval12, by simp, ?_, ?_, by simp, ?_⟩
            · have hgt : prev1.length ≤ prev1.length + 1 := Nat.le_succ _
              rw [List.getElem_append_right hgt]
              simp [sl2, sparsePolyToMvPoly_sparseSubstTwin]
            · intro u hu
              simp only [List.mem_cons] at hu
              rcases hu with rfl | hu
              · exact hdeg1
              · rcases hu with rfl | hu
                · exact hsubdeg
                · nomatch hu
            · simp [sl2, sparsePolyToMvPoly_sparseSubstTwin]
          else
            exact False.elim (by obtain ⟨hi1', _⟩ := hinv i hi; exact hi1 hi1')
      else
        exact False.elim (by obtain ⟨hi', _⟩ := hvl; exact hi hi')

private noncomputable def pcrCompileAux {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    ∀ (prev2 : List (SparsePoly R (2 * n))) (lines2 : List (PCRLine R n))
      (prev1 : List (SparsePoly R n)) (idxMap : List Nat),
      idxMap.length ≤ prev1.length →
      ∀ (hlen2 : idxMap.length = prev2.length),
      (∀ k (hk : k < prev2.length),
        ∃ hk1 : idxMap[k]'(by rw [hlen2]; exact hk) < prev1.length,
          sparsePolyToMvPoly (prev1[idxMap[k]'(by rw [hlen2]; exact hk)]'hk1) =
            pcrSubstHom R n (sparsePolyToMvPoly prev2[k])) →
      PCRValid axioms prev2 lines2 →
      PCRCompileOut R axioms prev1 lines2
  | _, [], prev1, _, _, _, _, _ =>
      ⟨[], trivial, (fun _ h => nomatch h), (fun hne => absurd rfl hne)⟩
  | prev2, l :: ls, prev1, idxMap, hlen1, hlen2, hinv, hval => by
      have step := pcrCompileStep axioms prev2 l prev1 idxMap hlen1 hlen2 hinv hval.1
      let nextPrev1 := prev1 ++ step.stepLines.map PCLine.poly
      let nextMap := idxMap ++ [step.outIdx]
      have hnextLen1 : nextMap.length ≤ nextPrev1.length := by
        have hpos : 0 < step.stepLines.length := by
          cases hsp : step.stepLines with
          | nil => exact absurd hsp step.stepNe
          | cons _ _ => simp
        simp [nextMap, nextPrev1]
        omega
      have hnextLen2 : nextMap.length = (prev2 ++ [l.poly]).length := by
        simp [nextMap, hlen2]
      have hnextInv : ∀ k (hk : k < (prev2 ++ [l.poly]).length),
          ∃ hk1 : nextMap[k]'(by rw [hnextLen2]; exact hk) < nextPrev1.length,
            sparsePolyToMvPoly (nextPrev1[nextMap[k]'(by rw [hnextLen2]; exact hk)]'hk1) =
              pcrSubstHom R n (sparsePolyToMvPoly (GetElem.getElem (prev2 ++ [l.poly]) k hk)) := by
        intro k hk
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        by_cases hklt : k < prev2.length
        · obtain ⟨hk1, hmk⟩ := hinv k hklt
          have hidx_eq : nextMap[k]'(by rw [hnextLen2]; omega) =
              idxMap[k]'(by rw [hlen2]; exact hklt) := by
            simp [nextMap, List.getElem_append_left (by rw [hlen2]; exact hklt)]
          have hk1' : nextMap[k]'(by rw [hnextLen2]; omega) < nextPrev1.length := by
            rw [hidx_eq]; simp [nextPrev1]; omega
          refine ⟨hk1', ?_⟩
          have helem : nextPrev1[nextMap[k]'(by rw [hnextLen2]; omega)]'hk1' =
              prev1[idxMap[k]'(by rw [hlen2]; exact hklt)]'hk1 := by
            simp only [nextPrev1, hidx_eq]
            exact List.getElem_append_left hk1
          rw [helem, hmk, List.getElem_append_left hklt]
        · have hkeq : k = prev2.length := by omega
          subst hkeq
          have hidx_eq : nextMap[prev2.length]'(by simp [nextMap, hlen2]) = step.outIdx := by
            simp [nextMap, hlen2]
          have houtLt' : nextMap[prev2.length]'(by simp [nextMap, hlen2]) < nextPrev1.length := by
            rw [hidx_eq]; exact step.outLt
          refine ⟨houtLt', ?_⟩
          have helem : nextPrev1[nextMap[prev2.length]'(by simp [nextMap, hlen2])]'houtLt' =
              nextPrev1[step.outIdx]'step.outLt := by
            simp only [hidx_eq]
          rw [helem, step.outEq, List.getElem_append_right (le_refl _)]
          simp
      match ls with
      | [] =>
        exact ⟨step.stepLines, step.stepValid,
          (fun u hu => by
            simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
            exact le_trans (step.degLe u hu) (le_max_left _ _)),
          (fun _ => ⟨step.stepNe, by simpa using step.lastEq⟩)⟩
      | l' :: ls' =>
        let rest := pcrCompileAux axioms (prev2 ++ [l.poly]) (l' :: ls') nextPrev1 nextMap
          hnextLen1 hnextLen2 hnextInv hval.2
        have hne2last := rest.lastEq (List.cons_ne_nil l' ls')
        refine ⟨step.stepLines ++ rest.extra,
          pcValid_append axioms prev1 step.stepLines rest.extra step.stepValid rest.valid, ?_, ?_⟩
        · intro u hu
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact le_trans (step.degLe u hu1) (le_max_left _ _)
          · exact le_trans (rest.degLe u hu2) (le_max_right _ _)
        · intro _
          have hne' : step.stepLines ++ rest.extra ≠ [] := by
            intro h
            exact hne2last.1 (List.append_eq_nil_iff.mp h).2
          refine ⟨hne', ?_⟩
          rw [List.getLast_append_of_ne_nil _ hne2last.1, List.getLast_cons (List.cons_ne_nil l' ls')]
          exact hne2last.2

/-- Every `PCRProof R axioms` compiles into a `PCProof R axioms` over the base variables `Fin n`
with no increase in total degree (`(pcr_to_pc π).degree ≤ π.degree`). -/
noncomputable def pcr_to_pc {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCRProof R axioms) : PCProof R axioms :=
  let res := pcrCompileAux axioms [] π.lines [] [] (by simp) rfl (fun k hk => by simp at hk) π.valid
  have hlast := res.lastEq π.nonempty
  { lines := res.extra
    valid := res.valid
    nonempty := hlast.1
    derives_one := by
      rw [hlast.2, π.derives_one, map_one] }

/-- `pcr_to_pc` preserves the formal degree upper bound: `(pcr_to_pc π).degree ≤ π.degree`. -/
theorem pcr_to_pc_same_degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCRProof R axioms) :
    (pcr_to_pc π).degree ≤ π.degree := by
  unfold pcr_to_pc PCProof.degree PCRProof.degree
  dsimp only
  apply foldr_max_le
  intro d hd
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
  exact (pcrCompileAux axioms [] π.lines [] [] (by simp) rfl
    (fun k hk => by simp at hk) π.valid).degLe l hl

/-! ## Section 4: Embedding Nullstellensatz into Polynomial Calculus (`ns_to_pc`) -/

private structure NSMulOut (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (prev : List (SparsePoly R n))
    (target : MvPolynomial (Fin n) R) (maxDeg : Nat) where
  extra : List (PCLine R n)
  valid : PCValid axioms prev extra
  degLe : ∀ l ∈ extra, (sparsePolyToMvPoly l.poly).totalDegree ≤ maxDeg
  outIdx : Nat
  outLt : outIdx < (prev ++ extra.map PCLine.poly).length
  outEq : sparsePolyToMvPoly (GetElem.getElem (prev ++ extra.map PCLine.poly) outIdx outLt) = target

private noncomputable def emitMonomialMul {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (seedIdx : Nat) (seedPoly : SparsePoly R n)
    (prev : List (SparsePoly R n)) (hseedIdx : seedIdx < prev.length)
    (hseedEq : prev[seedIdx] = seedPoly)
    (vs : List (Fin n)) (c : R) (maxDeg : Nat)
    (hdeg : vs.length + (sparsePolyToMvPoly seedPoly).totalDegree ≤ maxDeg) :
    NSMulOut R axioms prev
      (MvPolynomial.C c * (vs.map MvPolynomial.X).prod * sparsePolyToMvPoly seedPoly) maxDeg := by
  induction vs generalizing seedIdx seedPoly prev with
  | nil =>
      let pOut := sparsePolyScale c seedPoly
      let sl : PCLine R n := { rule := .linCombStep c 0 seedIdx seedIdx, poly := pOut }
      refine ⟨[sl], ⟨⟨hseedIdx, hseedIdx, ?_⟩, trivial⟩, ?_, prev.length, by simp, ?_⟩
      · dsimp only [sl, pOut]
        rw [sparsePolyToMvPoly_scale, hseedEq, map_zero]
        ring
      · intro l hl; simp at hl; subst hl
        change (sparsePolyToMvPoly pOut).totalDegree ≤ maxDeg
        rw [sparsePolyToMvPoly_scale]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        simpa using hdeg
      · have hidx : prev.length ≤ prev.length := le_refl _
        simp [sl, pOut, List.getElem_append_right hidx, sparsePolyToMvPoly_scale]
  | cons v vs ih =>
      let pNext := sparsePolyMulVar v seedPoly
      let sl : PCLine R n := { rule := .mulVarStep v seedIdx, poly := pNext }
      have hslVal : sl.Valid axioms prev := ⟨hseedIdx, by rw [hseedEq, sparsePolyToMvPoly_mulVar]⟩
      have hpNextDeg : (sparsePolyToMvPoly pNext).totalDegree ≤
          (sparsePolyToMvPoly seedPoly).totalDegree + 1 := by
        rw [sparsePolyToMvPoly_mulVar]
        calc (MvPolynomial.X v * sparsePolyToMvPoly seedPoly).totalDegree
            ≤ (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree +
                (sparsePolyToMvPoly seedPoly).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + (sparsePolyToMvPoly seedPoly).totalDegree :=
              Nat.add_le_add_right (totalDegree_X_le_one v) _
          _ = (sparsePolyToMvPoly seedPoly).totalDegree + 1 := Nat.add_comm 1 _
      have hslDeg : (sparsePolyToMvPoly sl.poly).totalDegree ≤ maxDeg := by
        change (sparsePolyToMvPoly pNext).totalDegree ≤ maxDeg
        simp only [List.length_cons] at hdeg
        omega
      have ihRes := ih prev.length pNext (prev ++ [sl.poly]) (by simp) (by simp [sl])
        (by simp only [List.length_cons] at hdeg; omega)
      have hout' : ihRes.outIdx < (prev ++ (sl :: ihRes.extra).map PCLine.poly).length := by
        simpa [List.append_assoc] using ihRes.outLt
      refine ⟨sl :: ihRes.extra, ⟨hslVal, ihRes.valid⟩, ?_, ihRes.outIdx, hout', ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact hslDeg
        · exact ihRes.degLe l hm
      · have heq : prev ++ (sl :: ihRes.extra).map PCLine.poly =
            (prev ++ [sl.poly]) ++ ihRes.extra.map PCLine.poly := by simp [List.append_assoc]
        let xs1 := prev ++ (sl :: ihRes.extra).map PCLine.poly
        let xs2 := (prev ++ [sl.poly]) ++ ihRes.extra.map PCLine.poly
        have helem : xs1[ihRes.outIdx]'hout' = xs2[ihRes.outIdx]'ihRes.outLt := by
          simp only [xs1, xs2, heq]
        change sparsePolyToMvPoly (xs1[ihRes.outIdx]'hout') = _
        rw [helem, ihRes.outEq, sparsePolyToMvPoly_mulVar]
        simp only [List.map_cons, List.prod_cons]
        ring

private theorem totalDegree_list_X_prod_le {R : Type} [CommRing R] {n : Nat}
    (vs : List (Fin n)) :
    (vs.map (MvPolynomial.X (R := R))).prod.totalDegree ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons v vs' ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R)
        (vs'.map MvPolynomial.X).prod
      have hx := totalDegree_X_le_one (R := R) v
      omega

private noncomputable def emitTermsAcc {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (seedPoly : SparsePoly R n) (maxDeg : Nat) :
    ∀ (ts : List (R × AlgMonomial n)) (curPrev : List (SparsePoly R n))
      (curSeed : Nat) (hcs : curSeed < curPrev.length), curPrev[curSeed] = seedPoly →
      ∀ (curAcc : Nat) (hca : curAcc < curPrev.length),
      (sparsePolyToMvPoly curPrev[curAcc]).totalDegree ≤ maxDeg →
      (∀ t ∈ ts, t.2.length + (sparsePolyToMvPoly seedPoly).totalDegree ≤ maxDeg) →
      NSMulOut R axioms curPrev
        (sparsePolyToMvPoly curPrev[curAcc] + sparsePolyToMvPoly ts * sparsePolyToMvPoly seedPoly)
        maxDeg
  | [], curPrev, _, _, _, curAcc, hca, _, _ =>
      ⟨[], trivial, (fun _ h => nomatch h), curAcc, (by simpa using hca), by simp⟩
  | (c, vs) :: ts, curPrev, curSeed, hcs, hcse, curAcc, hca, haccDeg, hts => by
      have htd := hts (c, vs) List.mem_cons_self
      dsimp only at htd
      have mOut := emitMonomialMul axioms curSeed seedPoly curPrev hcs hcse vs c maxDeg htd
      let midPrev := curPrev ++ mOut.extra.map PCLine.poly
      have hcurAccMid : curAcc < midPrev.length := by simp [midPrev]; omega
      let cleanSum := mvPolyToSparsePoly
        (sparsePolyToMvPoly curPrev[curAcc] +
          MvPolynomial.C c * (vs.map MvPolynomial.X).prod * sparsePolyToMvPoly seedPoly)
      let addLine : PCLine R n := { rule := .linCombStep 1 1 curAcc mOut.outIdx, poly := cleanSum }
      have haddVal : addLine.Valid axioms midPrev := by
        refine ⟨hcurAccMid, mOut.outLt, ?_⟩
        simp only [addLine, cleanSum, sparsePolyToMvPoly_mvPolyToSparsePoly, map_one, one_mul,
          midPrev, List.getElem_append_left hca]
        rw [mOut.outEq]
      have haddDeg : (sparsePolyToMvPoly addLine.poly).totalDegree ≤ maxDeg := by
        change (sparsePolyToMvPoly cleanSum).totalDegree ≤ maxDeg
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le haccDeg ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 : (MvPolynomial.C c * (vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) R).totalDegree ≤
            vs.length := by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact totalDegree_list_X_prod_le vs
        omega
      let nextPrev := midPrev ++ [addLine.poly]
      have hnextSeed : curSeed < nextPrev.length := by simp [nextPrev, midPrev]; omega
      have hnextSeedEq : nextPrev[curSeed]'hnextSeed = seedPoly := by
        have hlt1 : curSeed < midPrev.length := by simp [midPrev]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_left hcs, hcse]
      have hnextAcc : midPrev.length < nextPrev.length := by simp [nextPrev]
      have hnextAccEq : nextPrev[midPrev.length]'hnextAcc = cleanSum := by
        simp [nextPrev, addLine]
      have hnextAccDeg : (sparsePolyToMvPoly (nextPrev[midPrev.length]'hnextAcc)).totalDegree ≤ maxDeg := by
        rw [hnextAccEq]; exact haddDeg
      have rest := emitTermsAcc axioms seedPoly maxDeg ts nextPrev curSeed hnextSeed hnextSeedEq
        midPrev.length hnextAcc hnextAccDeg (fun t ht => hts t (List.mem_cons_of_mem _ ht))
      have hout' : rest.outIdx < (curPrev ++ (mOut.extra ++ [addLine] ++ rest.extra).map PCLine.poly).length := by
        simpa [nextPrev, midPrev, List.append_assoc] using rest.outLt
      refine ⟨mOut.extra ++ [addLine] ++ rest.extra, ?_, ?_, rest.outIdx, hout', ?_⟩
      · refine pcValid_append axioms curPrev (mOut.extra ++ [addLine]) rest.extra ?_ ?_
        · exact pcValid_append axioms curPrev mOut.extra [addLine] mOut.valid ⟨haddVal, trivial⟩
        · simpa [nextPrev, midPrev, List.append_assoc] using rest.valid
      · intro l hl
        rcases List.mem_append.mp hl with hl1 | hl2
        · rcases List.mem_append.mp hl1 with hla | hlb
          · exact mOut.degLe l hla
          · simp at hlb; subst hlb; exact haddDeg
        · exact rest.degLe l hl2
      · have heq : curPrev ++ (mOut.extra ++ [addLine] ++ rest.extra).map PCLine.poly =
            nextPrev ++ rest.extra.map PCLine.poly := by
          simp [nextPrev, midPrev, List.append_assoc]
        let xs1 := curPrev ++ (mOut.extra ++ [addLine] ++ rest.extra).map PCLine.poly
        let xs2 := nextPrev ++ rest.extra.map PCLine.poly
        have helem : xs1[rest.outIdx]'hout' = xs2[rest.outIdx]'rest.outLt := by
          simp only [xs1, xs2, heq]
        change sparsePolyToMvPoly (xs1[rest.outIdx]'hout') = _
        rw [helem, rest.outEq, hnextAccEq, sparsePolyToMvPoly_mvPolyToSparsePoly]
        simp only [sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.sum_cons]
        ring

private theorem mvPolyToSparsePoly_terms_deg_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ∀ t ∈ mvPolyToSparsePoly p, t.2.length ≤ p.totalDegree := by
  intro t ht
  unfold mvPolyToSparsePoly at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  have he_supp : e ∈ p.support := Finset.mem_toList.mp he
  have hlen_e : ((List.finRange n).flatMap fun v => List.replicate (e v) v).length =
      e.sum (fun _ k => k) := by
    have hgen : ∀ (vs : List (Fin n)) (f : Fin n → Nat),
        ((vs.flatMap fun v => List.replicate (f v) v).length) = (vs.map f).sum := by
      intro vs f
      induction vs with
      | nil => simp
      | cons u us ihu => simp [List.flatMap_cons, List.length_replicate, ihu]
    rw [hgen (List.finRange n) e]
    have hfin : ((List.finRange n).map e).sum = ∑ v : Fin n, e v :=
      list_map_sum_finRange e
    rw [hfin]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
      simp only [Finsupp.mem_support_iff, not_not] at hv
      exact hv)).symm
  rw [hlen_e]
  exact MvPolynomial.le_totalDegree he_supp

private noncomputable def emitNSProductList {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (maxDeg : Nat) :
    ∀ (items : List (SparsePoly R n × PCRule R n × MvPolynomial (Fin n) R))
      (prev : List (SparsePoly R n)) (accIdx : Nat) (hacc : accIdx < prev.length),
      (sparsePolyToMvPoly prev[accIdx]).totalDegree ≤ maxDeg →
      (∀ it ∈ items,
        (∀ prev0 : List (SparsePoly R n),
            (PCLine.mk it.2.1 (mvPolyToSparsePoly it.2.2)).Valid axioms prev0) ∧
        (sparsePolyToMvPoly it.1 = 0 ∨ it.2.2 = 0 ∨
          (sparsePolyToMvPoly it.1).totalDegree + it.2.2.totalDegree ≤ maxDeg)) →
      NSMulOut R axioms prev
        (sparsePolyToMvPoly prev[accIdx] +
          (items.map fun it => sparsePolyToMvPoly it.1 * it.2.2).sum) maxDeg
  | [], prev, accIdx, hacc, _, _ =>
      ⟨[], trivial, (fun _ h => nomatch h), accIdx, (by simpa using hacc), by simp⟩
  | (pPoly, seedRule, seedMv) :: rest, prev, accIdx, hacc, haccDeg, hitems => by
      have hit := hitems (pPoly, seedRule, seedMv) List.mem_cons_self
      obtain ⟨hruleOk, hdegCond⟩ := hit
      by_cases hp0 : sparsePolyToMvPoly pPoly = 0
      · have ih := emitNSProductList axioms maxDeg rest prev accIdx hacc haccDeg
          (fun it h => hitems it (List.mem_cons_of_mem _ h))
        refine ⟨ih.extra, ih.valid, ih.degLe, ih.outIdx, ih.outLt, ?_⟩
        rw [ih.outEq]; simp [hp0]
      · by_cases hs0 : seedMv = 0
        · have ih := emitNSProductList axioms maxDeg rest prev accIdx hacc haccDeg
            (fun it h => hitems it (List.mem_cons_of_mem _ h))
          refine ⟨ih.extra, ih.valid, ih.degLe, ih.outIdx, ih.outLt, ?_⟩
          rw [ih.outEq]; simp [hs0]
        · have hdegSum : (sparsePolyToMvPoly pPoly).totalDegree + seedMv.totalDegree ≤ maxDeg := by
            rcases hdegCond with h | h | h
            · exact absurd h hp0
            · exact absurd h hs0
            · exact h
          let seedSp := mvPolyToSparsePoly seedMv
          let seedLine : PCLine R n := { rule := seedRule, poly := seedSp }
          have hseedVal : seedLine.Valid axioms prev := hruleOk prev
          have hseedDeg : (sparsePolyToMvPoly seedSp).totalDegree ≤ maxDeg := by
            rw [sparsePolyToMvPoly_mvPolyToSparsePoly]; omega
          let midPrev := prev ++ [seedLine.poly]
          have hseedIdx : prev.length < midPrev.length := by simp [midPrev]
          have hseedEq : midPrev[prev.length]'hseedIdx = seedSp := by simp [midPrev, seedLine]
          have haccMid : accIdx < midPrev.length := by simp [midPrev]; omega
          have haccMidEq : (sparsePolyToMvPoly (midPrev[accIdx]'haccMid)) =
              sparsePolyToMvPoly prev[accIdx] := by
            simp [midPrev, List.getElem_append_left hacc]
          have haccMidDeg : (sparsePolyToMvPoly (midPrev[accIdx]'haccMid)).totalDegree ≤ maxDeg := by
            rw [haccMidEq]; exact haccDeg
          let pMv := sparsePolyToMvPoly pPoly
          let ts := mvPolyToSparsePoly pMv
          have hts : ∀ t ∈ ts, t.2.length + (sparsePolyToMvPoly seedSp).totalDegree ≤ maxDeg := by
            intro t ht
            have h1 := mvPolyToSparsePoly_terms_deg_le pMv t ht
            dsimp only [pMv] at h1
            rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
            omega
          have mulOut := emitTermsAcc axioms seedSp maxDeg ts midPrev prev.length hseedIdx hseedEq
            accIdx haccMid haccMidDeg hts
          let mid2Prev := midPrev ++ mulOut.extra.map PCLine.poly
          have houtDeg : (sparsePolyToMvPoly (mid2Prev[mulOut.outIdx]'mulOut.outLt)).totalDegree ≤
              maxDeg := by
            rw [mulOut.outEq, haccMidEq, sparsePolyToMvPoly_mvPolyToSparsePoly,
              sparsePolyToMvPoly_mvPolyToSparsePoly]
            refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le haccDeg ?_)
            exact le_trans (MvPolynomial.totalDegree_mul _ _) hdegSum
          have ih := emitNSProductList axioms maxDeg rest mid2Prev mulOut.outIdx mulOut.outLt houtDeg
            (fun it h => hitems it (List.mem_cons_of_mem _ h))
          have hout' : ih.outIdx <
              (prev ++ ((seedLine :: mulOut.extra) ++ ih.extra).map PCLine.poly).length := by
            simpa [mid2Prev, midPrev, List.append_assoc] using ih.outLt
          refine ⟨(seedLine :: mulOut.extra) ++ ih.extra, ?_, ?_, ih.outIdx, hout', ?_⟩
          · refine pcValid_append axioms prev (seedLine :: mulOut.extra) ih.extra
              ⟨hseedVal, mulOut.valid⟩ ?_
            simpa [mid2Prev, midPrev, List.append_assoc] using ih.valid
          · intro l hl
            rcases List.mem_append.mp hl with hl1 | hl2
            · rcases List.mem_cons.mp hl1 with rfl | hlm
              · exact hseedDeg
              · exact mulOut.degLe l hlm
            · exact ih.degLe l hl2
          · have heq : prev ++ ((seedLine :: mulOut.extra) ++ ih.extra).map PCLine.poly =
                mid2Prev ++ ih.extra.map PCLine.poly := by
              simp [mid2Prev, midPrev, List.append_assoc]
            let xs1 := prev ++ ((seedLine :: mulOut.extra) ++ ih.extra).map PCLine.poly
            let xs2 := mid2Prev ++ ih.extra.map PCLine.poly
            have helem : xs1[ih.outIdx]'hout' = xs2[ih.outIdx]'ih.outLt := by
              simp only [xs1, xs2, heq]
            change sparsePolyToMvPoly (xs1[ih.outIdx]'hout') = _
            rw [helem, ih.outEq, mulOut.outEq, haccMidEq,
              sparsePolyToMvPoly_mvPolyToSparsePoly, sparsePolyToMvPoly_mvPolyToSparsePoly]
            simp only [List.map_cons, List.sum_cons, pMv]
            ring

/-- Compile any Nullstellensatz refutation `π : NSProof R axioms` into a dynamic Polynomial
Calculus refutation `ns_to_pc π : PCProof R axioms` of degree at most `π.degree`. -/
noncomputable def ns_to_pc {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) : PCProof R axioms :=
  let axItems : List (SparsePoly R n × PCRule R n × MvPolynomial (Fin n) R) :=
    (List.finRange axioms.length).map fun j =>
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt), .axiomStep j.val, (axioms[j.val]'j.isLt).toMvPoly)
  let boolItems : List (SparsePoly R n × PCRule R n × MvPolynomial (Fin n) R) :=
    (List.finRange n).map fun i =>
      (π.boolPolys i, .boolStep i, (boolAxiomCircuit R i).toMvPoly)
  let allItems := axItems ++ boolItems
  let zeroLine : PCLine R n := { rule := .zeroStep, poly := [] }
  have hzeroVal : PCValid axioms [] [zeroLine] := ⟨by simp [PCLine.Valid, zeroLine], trivial⟩
  have hzeroDeg : (sparsePolyToMvPoly zeroLine.poly).totalDegree ≤ π.degree := by
    simp [zeroLine]
  have hitems : ∀ it ∈ allItems,
      (∀ prev0 : List (SparsePoly R n),
          (PCLine.mk it.2.1 (mvPolyToSparsePoly it.2.2)).Valid axioms prev0) ∧
      (sparsePolyToMvPoly it.1 = 0 ∨ it.2.2 = 0 ∨
        (sparsePolyToMvPoly it.1).totalDegree + it.2.2.totalDegree ≤ π.degree) := by
    intro it hit
    rcases List.mem_append.mp hit with hax | hbool
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hax
      refine ⟨fun _ => ⟨j.isLt, sparsePolyToMvPoly_mvPolyToSparsePoly _⟩, ?_⟩
      by_cases hp : sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0
      · exact Or.inl hp
      · by_cases ha : (axioms[j.val]'j.isLt).toMvPoly = 0
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr (π.axDeg_le_degree j hp ha))
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbool
      refine ⟨fun _ => sparsePolyToMvPoly_mvPolyToSparsePoly _, ?_⟩
      by_cases hq : sparsePolyToMvPoly (π.boolPolys i) = 0
      · exact Or.inl hq
      · by_cases hb : (boolAxiomCircuit R i).toMvPoly = 0
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (π.boolDeg_le_degree i hq hb))
  let res := emitNSProductList axioms π.degree allItems [zeroLine.poly] 0 (by simp) hzeroDeg hitems
  let finalLine : PCLine R n :=
    { rule := .linCombStep 1 0 res.outIdx 0
      poly := GetElem.getElem ([zeroLine.poly] ++ res.extra.map PCLine.poly) res.outIdx res.outLt }
  let allLines := (zeroLine :: res.extra) ++ [finalLine]
  have hval_pre : PCValid axioms [] (zeroLine :: res.extra) :=
    ⟨hzeroVal.1, res.valid⟩
  have hfinalVal : finalLine.Valid axioms ([] ++ (zeroLine :: res.extra).map PCLine.poly) := by
    have hlt1 : res.outIdx < ([] ++ (zeroLine :: res.extra).map PCLine.poly).length := by
      simpa [zeroLine] using res.outLt
    have hlt2 : 0 < ([] ++ (zeroLine :: res.extra).map PCLine.poly).length := by simp
    refine ⟨hlt1, hlt2, ?_⟩
    simp only [finalLine, List.nil_append, List.map_cons, List.getElem_cons_zero, map_one,
      map_zero, one_mul, zero_mul, add_zero]
    rfl
  have hval : PCValid axioms [] allLines :=
    pcValid_append axioms [] (zeroLine :: res.extra) [finalLine] hval_pre ⟨hfinalVal, trivial⟩
  have hone : sparsePolyToMvPoly (allLines.getLast (by simp [allLines])).poly = 1 := by
    simp only [allLines, List.getLast_append_singleton]
    change sparsePolyToMvPoly
      (GetElem.getElem ([zeroLine.poly] ++ res.extra.map PCLine.poly) res.outIdx res.outLt) = 1
    rw [res.outEq]
    simp only [zeroLine, List.getElem_cons_zero, sparsePolyToMvPoly_nil, zero_add]
    have hsum := π.sum_eq_one MvPolynomial.C MvPolynomial.X
    have hmap : allItems.map (fun it => sparsePolyToMvPoly it.1 * it.2.2) =
        ((List.finRange axioms.length).map fun j =>
          sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
            (axioms[j.val]'j.isLt).toMvPoly) ++
        ((List.finRange n).map fun i =>
          sparsePolyToMvPoly (π.boolPolys i) * (boolAxiomCircuit R i).toMvPoly) := by
      simp [allItems, axItems, boolItems, List.map_map, Function.comp_def]
    rw [hmap, List.sum_append]
    have h1 : ((List.finRange axioms.length).map fun j =>
        sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
          (axioms[j.val]'j.isLt).toMvPoly) =
        ((List.finRange axioms.length).map fun j =>
          SparsePoly.evalHom MvPolynomial.C (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) MvPolynomial.X *
            (axioms[j.val]'j.isLt).evalHom MvPolynomial.C MvPolynomial.X) := rfl
    have h2 : ((List.finRange n).map fun i =>
        sparsePolyToMvPoly (π.boolPolys i) * (boolAxiomCircuit R i).toMvPoly) =
        ((List.finRange n).map fun i =>
          SparsePoly.evalHom MvPolynomial.C (π.boolPolys i) MvPolynomial.X *
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
      apply List.map_congr_left
      intro i _
      rw [toMvPoly_boolAxiomCircuit]
      rfl
    rw [h1, h2]
    exact hsum
  { lines := allLines
    valid := hval
    nonempty := by simp [allLines]
    derives_one := hone }

/-- `ns_to_pc` never exceeds the Nullstellensatz degree: `(ns_to_pc π).degree ≤ π.degree`. -/
theorem ns_embeds_in_pc_degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) :
    (ns_to_pc π).degree ≤ π.degree := by
  unfold PCProof.degree ns_to_pc
  dsimp only
  apply foldr_max_le
  intro d hd
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
  rcases List.mem_append.mp hl with hl1 | hl2
  · rcases List.mem_cons.mp hl1 with rfl | hres
    · simp
    · exact (emitNSProductList axioms π.degree _ _ 0 (by simp) _ _).degLe l hres
  · simp only [List.mem_singleton] at hl2
    have hlast_eq : (ns_to_pc π).lines.getLast (ns_to_pc π).nonempty = l := by
      unfold ns_to_pc
      simp only [List.getLast_append_singleton]
      exact hl2.symm
    have h1 : sparsePolyToMvPoly l.poly = 1 := by
      rw [← hlast_eq]
      exact (ns_to_pc π).derives_one
    rw [h1]
    simp

/-! ## Section 5: General-Field `IPS` and `LinearIPS` Simulation of `PCProof` -/

private def emitPCStep {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (b : AlgBuilder R (n + axioms.length + n)) (lineWires : List Nat)
    (l : PCLine R n) : AlgBuilder R (n + axioms.length + n) × Nat :=
  match l.rule with
  | .zeroStep => (b, 0)
  | .axiomStep idx =>
      if h : idx < axioms.length then b.emitVar ⟨n + idx, by omega⟩ else (b, 0)
  | .boolStep v => b.emitVar ⟨n + axioms.length + v.val, by omega⟩
  | .linCombStep a c i j =>
      let wi := lineWires.getD i 0
      let wj := lineWires.getD j 0
      let s1 := b.emitConst a
      let s2 := s1.1.emitMul s1.2 wi
      let s3 := s2.1.emitConst c
      let s4 := s3.1.emitMul s3.2 wj
      s4.1.emitAdd s2.2 s4.2
  | .mulVarStep v i =>
      let wi := lineWires.getD i 0
      b.emitMul (3 + v.val) wi

private def emitPCSteps {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (b : AlgBuilder R (n + axioms.length + n)) (lineWires : List Nat) :
    List (PCLine R n) → AlgBuilder R (n + axioms.length + n) × List Nat
  | [] => (b, lineWires)
  | l :: ls =>
      let s := emitPCStep axioms b lineWires l
      emitPCSteps axioms s.1 (lineWires ++ [s.2]) ls

private theorem emitPCSteps_length {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (steps : List (PCLine R n)) (b : AlgBuilder R (n + axioms.length + n))
    (lineWires : List Nat) :
    (emitPCSteps axioms b lineWires steps).2.length = lineWires.length + steps.length := by
  induction steps generalizing b lineWires with
  | nil => rfl
  | cons l ls ih =>
      simp only [emitPCSteps]
      rw [ih]
      simp [List.length_append]
      omega

private theorem emitPCSteps_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S) :
    ∀ (steps : List (PCLine R n))
      {b : AlgBuilder R (n + axioms.length + n)}
      {prev : List (SparsePoly R n)} {lineWires : List Nat},
      b.Seeded →
      (∀ v : Fin n, 3 + v.val < b.gates.length ∧ PureInX b (3 + v.val) ∧
        ∀ xyz : Fin (n + axioms.length + n) → S,
          b.evalWire ι xyz (3 + v.val) = xyz ⟨v.val, by omega⟩) →
      lineWires.length = prev.length →
      (∀ w ∈ lineWires, w < b.gates.length ∧ LinearInYZ b w) →
      (∀ k (hk : k < prev.length),
        b.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x)
          (lineWires.getD k 0) = SparsePoly.evalHom ι prev[k] x) →
      PCValid axioms prev steps →
      let res := emitPCSteps axioms b lineWires steps
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 5 * steps.length ∧
      res.2.length = lineWires.length + steps.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length ∧ LinearInYZ res.1 w) ∧
      (steps ≠ [] →
        ∀ hne : steps ≠ [],
          res.1.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x)
            (res.2.getLast (by
              intro h
              have hlen : (emitPCSteps axioms b lineWires steps).2.length = 0 := by
                change res.2.length = 0
                rw [h]
                simp
              rw [emitPCSteps_length] at hlen
              have hne2 : steps.length = 0 := by omega
              exact hne (List.eq_nil_of_length_eq_zero hne2))) =
          SparsePoly.evalHom ι (steps.getLast hne).poly x) := by
  intro steps
  induction steps with
  | nil =>
      intro b prev lineWires _ _ _ hw _ _
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitPCSteps], by simp [emitPCSteps], hw,
        fun hne => absurd rfl hne⟩
  | cons l ls ih =>
      intro b prev lineWires hs hbase hlen hw hev hval
      let xyzAx : Fin (n + axioms.length + n) → S :=
        fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      have hstep : b.IsPrefix (emitPCStep axioms b lineWires l).1 ∧
          (emitPCStep axioms b lineWires l).1.gates.length ≤ b.gates.length + 5 ∧
          (emitPCStep axioms b lineWires l).2 < (emitPCStep axioms b lineWires l).1.gates.length ∧
          LinearInYZ (emitPCStep axioms b lineWires l).1 (emitPCStep axioms b lineWires l).2 ∧
          (emitPCStep axioms b lineWires l).1.evalWire ι xyzAx
            (emitPCStep axioms b lineWires l).2 = SparsePoly.evalHom ι l.poly x := by
        rcases hval with ⟨hvl, _⟩
        cases hrule : l.rule with
        | zeroStep =>
            simp only [PCLine.Valid, hrule] at hvl
            simp only [emitPCStep, hrule]
            refine ⟨AlgBuilder.IsPrefix.refl b, by omega, by have := (hs.base_wires ι xyzAx).1; omega,
              linearInYZ_zero hs, ?_⟩
            rw [(hs.base_wires ι xyzAx).2.1, ← eval₂Hom_sparsePolyToMvPoly ι l.poly x, hvl, map_zero]
        | axiomStep idx =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            simp only [emitPCStep, hrule, hidx, ↓reduceDIte]
            have hspec := b.emitVar_spec ⟨n + idx, by omega⟩ ι xyzAx
            refine ⟨hspec.1, by rw [hspec.2.1]; omega, hspec.2.2.1,
              linearInYZ_emitVarY b ⟨idx, hidx⟩, ?_⟩
            rw [hspec.2.2.2.1]
            dsimp only [xyzAx, ipsAxiomSub]
            have hnot : ¬ (n + idx < n) := by omega
            have hlt : n + idx < n + axioms.length := by omega
            simp only [hnot, ↓reduceDIte, hlt]
            have hsub : n + idx - n = idx := by omega
            simp only [hsub, ← eval₂Hom_sparsePolyToMvPoly ι l.poly x, hpoly, AlgCircuit.eval₂Hom_toMvPoly]
        | boolStep v =>
            simp only [PCLine.Valid, hrule] at hvl
            simp only [emitPCStep, hrule]
            have hspec := b.emitVar_spec ⟨n + axioms.length + v.val, by omega⟩ ι xyzAx
            refine ⟨hspec.1, by rw [hspec.2.1]; omega, hspec.2.2.1,
              linearInYZ_emitVarZ b v, ?_⟩
            rw [hspec.2.2.2.1]
            dsimp only [xyzAx, ipsAxiomSub]
            have h1 : ¬ (n + axioms.length + v.val < n) := by omega
            have h2 : ¬ (n + axioms.length + v.val < n + axioms.length) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hv : n + axioms.length + v.val - (n + axioms.length) = v.val := by omega
            simp only [hv, ← eval₂Hom_sparsePolyToMvPoly ι l.poly x, hvl, toMvPoly_boolAxiomCircuit,
              map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            unfold boolAxiomCircuit AlgCircuit.evalHom
            simp [evalAlgGates, evalAlgGate, pow_two, sub_eq_add_neg]
        | linCombStep a c i j =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            simp only [emitPCStep, hrule]
            let wi := lineWires.getD i 0
            let wj := lineWires.getD j 0
            have hwi : wi < b.gates.length ∧ LinearInYZ b wi := by
              have hmem : wi ∈ lineWires := by
                simp only [wi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < lineWires.length),
                  Option.getD_some]
                exact List.getElem_mem _
              exact hw wi hmem
            have hwj : wj < b.gates.length ∧ LinearInYZ b wj := by
              have hmem : wj ∈ lineWires := by
                simp only [wj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < lineWires.length),
                  Option.getD_some]
                exact List.getElem_mem _
              exact hw wj hmem
            let s1 := b.emitConst a
            have hs1 := b.emitConst_spec a ι xyzAx
            have hp1 : PureInX s1.1 s1.2 := pureInX_emitConst b a
            have hl_wi1 : LinearInYZ s1.1 wi := linearInYZ_mono hs1.1 hwi.1 hwi.2
            let s2 := s1.1.emitMul s1.2 wi
            have hs2 := s1.1.emitMul_spec s1.2 wi ι xyzAx
            have hl_s2 : LinearInYZ s2.1 s2.2 := linearInYZ_emitMul_pure_left hp1 hl_wi1
            let s3 := s2.1.emitConst c
            have hs3 := s2.1.emitConst_spec c ι xyzAx
            have hp3 : PureInX s3.1 s3.2 := pureInX_emitConst s2.1 c
            have hl_wj3 : LinearInYZ s3.1 wj :=
              linearInYZ_mono (hs1.1.trans (hs2.1.trans hs3.1)) hwj.1 hwj.2
            let s4 := s3.1.emitMul s3.2 wj
            have hs4 := s3.1.emitMul_spec s3.2 wj ι xyzAx
            have hl_s4 : LinearInYZ s4.1 s4.2 := linearInYZ_emitMul_pure_left hp3 hl_wj3
            have hl_s2_4 : LinearInYZ s4.1 s2.2 :=
              linearInYZ_mono (R := R) (hs3.1.trans hs4.1) hs2.2.2.1 hl_s2
            let s5 := s4.1.emitAdd s2.2 s4.2
            have hs5 := s4.1.emitAdd_spec s2.2 s4.2 ι xyzAx
            refine ⟨hs1.1.trans (hs2.1.trans (hs3.1.trans (hs4.1.trans hs5.1))), ?_,
              hs5.2.2.1, linearInYZ_emitAdd hl_s2_4 hl_s4, ?_⟩
            · rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]
            · have hewi1 : s1.1.evalWire ι xyzAx wi = b.evalWire ι xyzAx wi :=
                hs1.1.evalWire_eq hwi.1 ι xyzAx
              have hewj3 : s3.1.evalWire ι xyzAx wj = b.evalWire ι xyzAx wj :=
                (hs1.1.trans (hs2.1.trans hs3.1)).evalWire_eq hwj.1 ι xyzAx
              have hes2_4 : s4.1.evalWire ι xyzAx s2.2 = s2.1.evalWire ι xyzAx s2.2 :=
                (hs3.1.trans hs4.1).evalWire_eq hs2.2.2.1 ι xyzAx
              rw [hs5.2.2.2.1, hes2_4, hs2.2.2.2.1, hs1.2.2.2.1, hewi1,
                hs4.2.2.2.1, hs3.2.2.2.1, hewj3, hev i hi, hev j hj,
                ← eval₂Hom_sparsePolyToMvPoly ι l.poly x, hpoly, map_add, map_mul, map_mul,
                MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
                eval₂Hom_sparsePolyToMvPoly, eval₂Hom_sparsePolyToMvPoly]
        | mulVarStep v i =>
            simp only [PCLine.Valid, hrule] at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            simp only [emitPCStep, hrule]
            let wi := lineWires.getD i 0
            have hwi : wi < b.gates.length ∧ LinearInYZ b wi := by
              have hmem : wi ∈ lineWires := by
                simp only [wi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < lineWires.length),
                  Option.getD_some]
                exact List.getElem_mem _
              exact hw wi hmem
            obtain ⟨hv_lt, hv_pure, hv_ev⟩ := hbase v
            have hs1 := b.emitMul_spec (3 + v.val) wi ι xyzAx
            refine ⟨hs1.1, by rw [hs1.2.1]; omega, hs1.2.2.1,
              linearInYZ_emitMul_pure_left hv_pure hwi.2, ?_⟩
            rw [hs1.2.2.2.1, hv_ev xyzAx, hev i hi,
              ← eval₂Hom_sparsePolyToMvPoly ι l.poly x, hpoly, map_mul, MvPolynomial.eval₂Hom_X',
              eval₂Hom_sparsePolyToMvPoly]
            dsimp only [xyzAx, ipsAxiomSub]
            simp [v.isLt]
      obtain ⟨hp1, hlen1, hwl, hlz, hev1⟩ := hstep
      let s := emitPCStep axioms b lineWires l
      have hs_eq : s = emitPCStep axioms b lineWires l := rfl
      have h1_le : b.gates.length ≤ s.1.gates.length := by rw [hs_eq]; exact hp1.length_le
      have h1_ub : s.1.gates.length ≤ b.gates.length + 5 := by rw [hs_eq]; exact hlen1
      have hwl' : s.2 < s.1.gates.length := by rw [hs_eq]; exact hwl
      have hlz' : LinearInYZ s.1 s.2 := by rw [hs_eq]; exact hlz
      have ihRes := ih (b := s.1) (prev := prev ++ [l.poly]) (lineWires := lineWires ++ [s.2])
        (hs.mono hp1)
        (fun v => by
          obtain ⟨hv_lt, hv_pure, hv_ev⟩ := hbase v
          exact ⟨by omega,
            pureInX_mono hp1 hv_lt hv_pure,
            fun xyz => by rw [hp1.evalWire_eq hv_lt, hv_ev xyz]⟩)
        (by rw [List.length_append, hlen, List.length_append]; simp)
        (fun w hw_mem => by
          rcases List.mem_append.mp hw_mem with hw1 | hw2
          · obtain ⟨hwt, hwlz⟩ := hw w hw1
            exact ⟨by omega, linearInYZ_mono hp1 hwt hwlz⟩
          · simp at hw2; subst hw2; exact ⟨hwl', hlz'⟩)
        (fun k hk => by
          simp only [List.length_append, List.length_cons, List.length_nil] at hk
          by_cases hklt : k < prev.length
          · have hlt_w : k < lineWires.length := by omega
            have hget : (lineWires ++ [s.2]).getD k 0 = lineWires.getD k 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_w]
            have hmem : lineWires.getD k 0 ∈ lineWires := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_w, Option.getD_some]
              exact List.getElem_mem _
            rw [hget, hp1.evalWire_eq (hw _ hmem).1, hev k hklt, List.getElem_append_left hklt]
          · have hkeq : k = prev.length := by omega
            subst hkeq
            have hget : (lineWires ++ [s.2]).getD prev.length 0 = s.2 := by
              simp [List.getD_eq_getElem?_getD, hlen]
            rw [hget, hev1, List.getElem_append_right (le_refl _)]
            simp)
        hval.2
      obtain ⟨hp2, hlen2, hlenRes, hwRes, hlastRes⟩ := ihRes
      have hlen_res : (emitPCSteps axioms b lineWires (l :: ls)).1.gates.length ≤
          b.gates.length + 5 * (l :: ls).length := by
        change (emitPCSteps axioms s.1 (lineWires ++ [s.2]) ls).1.gates.length ≤
            b.gates.length + 5 * (l :: ls).length
        simp only [List.length_cons]
        omega
      have hlen2_res : (emitPCSteps axioms b lineWires (l :: ls)).2.length =
          lineWires.length + (l :: ls).length := by
        change (emitPCSteps axioms s.1 (lineWires ++ [s.2]) ls).2.length =
            lineWires.length + (l :: ls).length
        rw [hlenRes, List.length_append, List.length_cons, List.length_nil, List.length_cons]
        omega
      refine ⟨hp1.trans hp2, hlen_res, hlen2_res, hwRes, ?_⟩
      intro _ _
      by_cases hls : ls = []
      · subst hls
        change s.1.evalWire ι xyzAx ((lineWires ++ [s.2]).getLast (by simp)) =
          SparsePoly.evalHom ι l.poly x
        simp only [List.getLast_append_singleton]
        exact hev1
      · change (emitPCSteps axioms s.1 (lineWires ++ [s.2]) ls).1.evalWire ι xyzAx
            ((emitPCSteps axioms s.1 (lineWires ++ [s.2]) ls).2.getLast _) =
          SparsePoly.evalHom ι ((l :: ls).getLast (by simp)).poly x
        rw [List.getLast_cons hls]
        exact hlastRes hls hls

private theorem pc_to_ips_res_ne {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    (emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).2 ≠ [] := by
  intro h
  have hinit := initIPSBuilder_spec R n axioms.length
  have hs := (emitPCSteps_spec axioms (RingHom.id R) (fun _ => 0) π.lines
    (b := initIPSBuilder R n axioms.length) (prev := []) (lineWires := [])
    hinit.1
    (fun v => ⟨by rw [hinit.2.1]; omega, (hinit.2.2.1 v).1,
      fun xyz => hinit.2.2.2 (RingHom.id R) xyz v⟩)
    rfl (fun _ hmem => nomatch hmem) (fun _ hk => by simp at hk) π.valid).2.2.1
  rw [h] at hs
  simp only [List.length_nil] at hs
  exact π.nonempty (List.eq_nil_of_length_eq_zero (by omega))

private theorem pc_to_ips_wOut_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) :
    let res := emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines
    let wOut := res.2.getLast (pc_to_ips_res_ne π)
    LinearInYZ res.1 wOut ∧
    res.1.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x) wOut = 1 := by
  dsimp only
  have hinit := initIPSBuilder_spec R n axioms.length
  have hrun := emitPCSteps_spec axioms ι x π.lines
    (b := initIPSBuilder R n axioms.length) (prev := []) (lineWires := []) hinit.1
    (fun v => ⟨by rw [hinit.2.1]; omega, (hinit.2.2.1 v).1, fun xyz => hinit.2.2.2 ι xyz v⟩)
    rfl (fun _ hmem => nomatch hmem) (fun _ hk => by simp at hk) π.valid
  refine ⟨(hrun.2.2.2.1 _ (List.getLast_mem (pc_to_ips_res_ne π))).2, ?_⟩
  rw [hrun.2.2.2.2 π.nonempty π.nonempty, ← eval₂Hom_sparsePolyToMvPoly ι, π.derives_one, map_one]

/-- Compile any `PCProof R axioms` into a pair `(IPSProof R axioms, LinearIPSProof R axioms)`
over any commutative ring `R`. -/
def pc_to_ips_and_linearIPS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    IPSProof R axioms × LinearIPSProof R axioms :=
  let res := emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines
  let wOut := res.2.getLast (pc_to_ips_res_ne π)
  extractIPSAndLinearIPS axioms res.1 wOut
    (pc_to_ips_wOut_spec π (RingHom.id R) (fun _ => 0)).1
    (fun ι x => (pc_to_ips_wOut_spec π ι x).2)

/-- Linear size bound for the `IPSProof` compiled from `PCProof`. -/
theorem pc_to_ips_size_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    (pc_to_ips_and_linearIPS π).1.size ≤ 6 * (π.size + n + 2) := by
  unfold pc_to_ips_and_linearIPS
  dsimp only
  have hinit := initIPSBuilder_spec R n axioms.length
  have hrun := emitPCSteps_spec axioms (RingHom.id R) (fun _ => 0) π.lines
    (b := initIPSBuilder R n axioms.length) (prev := []) (lineWires := [])
    hinit.1 (fun v => ⟨by rw [hinit.2.1]; omega, (hinit.2.2.1 v).1,
      fun xyz => hinit.2.2.2 (RingHom.id R) xyz v⟩)
    rfl (fun _ hmem => nomatch hmem) (fun _ hk => by simp at hk) π.valid
  have hbounds := extractIPSAndLinearIPS_size_bounds axioms
    (emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).1
    ((emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).2.getLast (pc_to_ips_res_ne π))
    (pc_to_ips_wOut_spec π (RingHom.id R) (fun _ => 0)).1
    (fun ι x => (pc_to_ips_wOut_spec π ι x).2)
  rw [hbounds.1]
  have hlen := π.lines_length_le_size
  have h1 := hrun.2.1
  rw [hinit.2.1] at h1
  omega

/-- Quadratic size bound for the `LinearIPSProof` compiled from `PCProof`. -/
theorem pc_to_linearIPS_size_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : PCProof R axioms) :
    (pc_to_ips_and_linearIPS π).2.size ≤ 6 * (π.size + axioms.length + n + 2) ^ 2 := by
  unfold pc_to_ips_and_linearIPS
  dsimp only
  have hinit := initIPSBuilder_spec R n axioms.length
  have hrun := emitPCSteps_spec axioms (RingHom.id R) (fun _ => 0) π.lines
    (b := initIPSBuilder R n axioms.length) (prev := []) (lineWires := [])
    hinit.1 (fun v => ⟨by rw [hinit.2.1]; omega, (hinit.2.2.1 v).1,
      fun xyz => hinit.2.2.2 (RingHom.id R) xyz v⟩)
    rfl (fun _ hmem => nomatch hmem) (fun _ hk => by simp at hk) π.valid
  have hbounds := extractIPSAndLinearIPS_size_bounds axioms
    (emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).1
    ((emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).2.getLast (pc_to_ips_res_ne π))
    (pc_to_ips_wOut_spec π (RingHom.id R) (fun _ => 0)).1
    (fun ι x => (pc_to_ips_wOut_spec π ι x).2)
  refine le_trans hbounds.2 ?_
  have hlen := π.lines_length_le_size
  have h1 := hrun.2.1
  rw [hinit.2.1] at h1
  let Z := π.size + axioms.length + n + 2
  have hb1 : axioms.length + n ≤ Z := by dsimp only [Z]; omega
  have hb2 : (emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).1.gates.length +
      3 * n + axioms.length + 4 ≤ 5 * Z := by dsimp only [Z]; omega
  calc (axioms.length + n) *
          ((emitPCSteps axioms (initIPSBuilder R n axioms.length) [] π.lines).1.gates.length +
            3 * n + axioms.length + 4) + 1
      ≤ Z * (5 * Z) + 1 := by
          have := Nat.mul_le_mul hb1 hb2
          omega
    _ ≤ 6 * Z ^ 2 := by
          have hZ : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by dsimp only [Z]; omega)
          calc Z * (5 * Z) + 1 = 5 * Z ^ 2 + 1 := by ring
            _ ≤ 5 * Z ^ 2 + Z ^ 2 := Nat.add_le_add_left hZ _
            _ = 6 * Z ^ 2 := by ring

private theorem cnfToPolySystem_length_le_cnfSize (R : Type) [CommRing R] {n : Nat} :
    ∀ cnf : CNF n, (cnfToPolySystem R cnf).length ≤ cnfSize cnf
  | [] => by simp [cnfToPolySystem, cnfSize]
  | c :: cs => by
      have ih := cnfToPolySystem_length_le_cnfSize R cs
      simp only [cnfToPolySystem, List.length_map, List.length_cons, cnfSize] at ih ⊢
      omega

/-- Over any nontrivial commutative ring `R` (every field `F`), `linearIPSCNFSystem R` `p`-simulates `pcCNFSystem R`. -/
theorem linearIPS_p_simulates_pc (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (pcCNFSystem R) := by
  refine ⟨6, 2, fun {n cnf} π => ?_⟩
  refine ⟨(pc_to_ips_and_linearIPS π).2, ?_⟩
  have hle := pc_to_linearIPS_size_le π
  have hlen := cnfToPolySystem_length_le_cnfSize R cnf
  have hbase : π.size + (cnfToPolySystem R cnf).length + n + 2 ≤ π.size + cnfSize cnf + n + 2 := by
    omega
  calc (pc_to_ips_and_linearIPS π).2.size
      ≤ 6 * (π.size + (cnfToPolySystem R cnf).length + n + 2) ^ 2 := hle
    _ ≤ 6 * (π.size + cnfSize cnf + n + 2) ^ 2 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left hbase 2

/-- Over any nontrivial commutative ring `R`, `ipsCNFSystem R` `p`-simulates `pcCNFSystem R`. -/
theorem ips_p_simulates_pc (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (pcCNFSystem R) := by
  refine ⟨6, 1, fun {n cnf} π => ?_⟩
  refine ⟨(pc_to_ips_and_linearIPS π).1, ?_⟩
  have hle := pc_to_ips_size_le π
  calc (pc_to_ips_and_linearIPS π).1.size ≤ 6 * (π.size + n + 2) := hle
    _ ≤ 6 * (π.size + cnfSize cnf + n + 2) ^ 1 := by simp

/-! ## Section 6: Algebraic `PHP_n^m`, `FPHP_n^m`, `OntoFPHP_n^m`, and `phpCNF` Bridge -/

/-- Variable index `(i, j) ↦ i * n + j` in `Fin (m * n)` for `m` pigeons and `n` holes.
When `m = n + 1`, this coincides definitionally with `phpVar n i j`. -/
def phpVarIdx (m n : Nat) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < n := j.isLt
    have hmul : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at hmul
    omega⟩

/-- Injectivity of `phpVarIdx m n`. -/
theorem phpVarIdx_inj {m n : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : phpVarIdx m n i₁ j₁ = phpVarIdx m n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
        have hle : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hle
        omega
    | inr hge =>
        rcases hge with heq | hgt
        · exact heq
        · have hle : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
          rw [Nat.succ_mul] at hle
          omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- When `m = n + 1`, `phpVarIdx (n + 1) n` is definitionally equal to `phpVar n`. -/
theorem phpVarIdx_succ_eq_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    phpVarIdx (n + 1) n i j = phpVar n i j := rfl

private def emitVars {R : Type} {N : Nat} (b : AlgBuilder R N) :
    List (Fin N) → AlgBuilder R N × List Nat
  | [] => (b, [])
  | v :: vs =>
      let s1 := b.emitVar v
      let rest := emitVars s1.1 vs
      (rest.1, s1.2 :: rest.2)

private theorem emitVars_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (vars : List (Fin N)) (b : AlgBuilder R N) (ι : R →+* S) (x : Fin N → S) :
    b.IsPrefix (emitVars b vars).1 ∧
    (emitVars b vars).1.gates.length = b.gates.length + vars.length ∧
    (emitVars b vars).2.length = vars.length ∧
    (∀ w ∈ (emitVars b vars).2, w < (emitVars b vars).1.gates.length) ∧
    ((emitVars b vars).2.map fun w => (emitVars b vars).1.evalWire ι x w) = vars.map x := by
  induction vars generalizing b with
  | nil =>
      dsimp only [emitVars] at *
      refine ⟨AlgBuilder.IsPrefix.refl b, rfl, rfl, (fun _ h => nomatch h), rfl⟩
  | cons v vs ih =>
      dsimp only [emitVars]
      let s1 := b.emitVar v
      have hs1 := b.emitVar_spec v ι x
      have ihRes := ih s1.1
      dsimp only [s1] at ihRes
      refine ⟨hs1.1.trans ihRes.1, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [ihRes.2.1, hs1.2.1]
        omega
      · simp only [List.length_cons, ihRes.2.2.1]
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hm
        · exact Nat.lt_of_lt_of_le hs1.2.2.1 ihRes.1.length_le
        · exact ihRes.2.2.2.1 w hm
      · simp only [List.map_cons]
        congr 1
        · rw [ihRes.1.evalWire_eq hs1.2.2.1, hs1.2.2.2.1]
        · exact ihRes.2.2.2.2

/-- Functional PHP linear totality circuit for pigeon `i`: `1 - ∑_{j < n} x_{i, j}`. -/
def fphpPigeonCircuit (R : Type) [CommRing R] (m n : Nat) (i : Fin m) : AlgCircuit R (m * n) :=
  let b₀ := AlgBuilder.init R (m * n)
  let sVars := emitVars b₀ ((List.finRange n).map fun j => phpVarIdx m n i j)
  let sSum := sVars.1.emitSum sVars.2
  let sOut := sSum.1.emitOneSub sSum.2
  sOut.1.toCircuit sOut.2

/-- Exact `R`-algebra evaluation of `fphpPigeonCircuit R m n i`: `1 - ∑_{j < n} x_{i, j}`. -/
theorem evalHom_fphpPigeonCircuit {R S : Type} [CommRing R] [CommRing S]
    (m n : Nat) (i : Fin m) (ι : R →+* S) (x : Fin (m * n) → S) :
    (fphpPigeonCircuit R m n i).evalHom ι x =
      1 - ((List.finRange n).map fun j => x (phpVarIdx m n i j)).sum := by
  unfold fphpPigeonCircuit
  have hinit := AlgBuilder.init_seeded R (m * n)
  let vars := (List.finRange n).map fun j => phpVarIdx m n i j
  have hbs := emitVars_spec vars (AlgBuilder.init R (m * n)) ι x
  let sVars := emitVars (AlgBuilder.init R (m * n)) vars
  let sSum := sVars.1.emitSum sVars.2
  have hsum := sVars.1.emitSum_spec sVars.2 (hinit.1.mono hbs.1) hbs.2.2.2.1 ι x
  have hone := sSum.1.emitOneSub_spec (hinit.1.mono (hbs.1.trans hsum.1)) sSum.2 ι x
  rw [AlgBuilder.evalHom_toCircuit, hone.2.2.2.1, hsum.2.2.2.1, hbs.2.2.2.2]
  simp [vars, Function.comp_def]

/-- Formal `MvPolynomial` of `fphpPigeonCircuit R m n i`: `1 - ∑_{j : Fin n} X (phpVarIdx m n i j)`. -/
theorem toMvPoly_fphpPigeonCircuit {R : Type} [CommRing R] (m n : Nat) (i : Fin m) :
    (fphpPigeonCircuit R m n i).toMvPoly =
      1 - ∑ j : Fin n, MvPolynomial.X (phpVarIdx m n i j) := by
  unfold AlgCircuit.toMvPoly
  rw [evalHom_fphpPigeonCircuit, list_map_sum_finRange]

/-- Degree of `fphpPigeonCircuit R m n i` is at most `1`. -/
theorem totalDegree_fphpPigeonCircuit_le {R : Type} [CommRing R] (m n : Nat) (i : Fin m) :
    (fphpPigeonCircuit R m n i).toMvPoly.totalDegree ≤ 1 := by
  rw [toMvPoly_fphpPigeonCircuit, sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  rw [totalDegree_neg_eq]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  exact Finset.sup_le (fun j _ => totalDegree_X_le_one _)

/-- Hole collision circuit `x_{i₁, j} * x_{i₂, j}`. -/
def fphpColCircuit (R : Type) (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) : AlgCircuit R (m * n) :=
  AlgCircuit.boolAndVars R (phpVarIdx m n i₁ j) (phpVarIdx m n i₂ j)

/-- Exact evaluation of `fphpColCircuit`: `x_{i₁, j} * x_{i₂, j}`. -/
@[simp] theorem evalHom_fphpColCircuit {R S : Type} [CommRing R] [CommRing S]
    (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) (ι : R →+* S) (x : Fin (m * n) → S) :
    (fphpColCircuit R m n i₁ i₂ j).evalHom ι x =
      x (phpVarIdx m n i₁ j) * x (phpVarIdx m n i₂ j) := by
  unfold fphpColCircuit AlgCircuit.boolAndVars AlgCircuit.evalHom
  simp [evalAlgGates, evalAlgGate]

/-- Formal `MvPolynomial` of `fphpColCircuit`: `X (i₁, j) * X (i₂, j)`. -/
theorem toMvPoly_fphpColCircuit {R : Type} [CommRing R]
    (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) :
    (fphpColCircuit R m n i₁ i₂ j).toMvPoly =
      MvPolynomial.X (phpVarIdx m n i₁ j) * MvPolynomial.X (phpVarIdx m n i₂ j) := by
  unfold AlgCircuit.toMvPoly
  exact evalHom_fphpColCircuit m n i₁ i₂ j MvPolynomial.C MvPolynomial.X

/-- Degree of `fphpColCircuit` is at most `2`. -/
theorem totalDegree_fphpColCircuit_le {R : Type} [CommRing R]
    (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) :
    (fphpColCircuit R m n i₁ i₂ j).toMvPoly.totalDegree ≤ 2 := by
  rw [toMvPoly_fphpColCircuit]
  exact le_trans (MvPolynomial.totalDegree_mul _ _)
    (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))

/-- Functionality circuit `x_{i, j₁} * x_{i, j₂}`. -/
def fphpFuncCircuit (R : Type) (m n : Nat) (i : Fin m) (j₁ j₂ : Fin n) : AlgCircuit R (m * n) :=
  AlgCircuit.boolAndVars R (phpVarIdx m n i j₁) (phpVarIdx m n i j₂)

/-- Exact evaluation of `fphpFuncCircuit`: `x_{i, j₁} * x_{i, j₂}`. -/
@[simp] theorem evalHom_fphpFuncCircuit {R S : Type} [CommRing R] [CommRing S]
    (m n : Nat) (i : Fin m) (j₁ j₂ : Fin n) (ι : R →+* S) (x : Fin (m * n) → S) :
    (fphpFuncCircuit R m n i j₁ j₂).evalHom ι x =
      x (phpVarIdx m n i j₁) * x (phpVarIdx m n i j₂) := by
  unfold fphpFuncCircuit AlgCircuit.boolAndVars AlgCircuit.evalHom
  simp [evalAlgGates, evalAlgGate]

/-- Formal `MvPolynomial` of `fphpFuncCircuit`: `X (i, j₁) * X (i, j₂)`. -/
theorem toMvPoly_fphpFuncCircuit {R : Type} [CommRing R]
    (m n : Nat) (i : Fin m) (j₁ j₂ : Fin n) :
    (fphpFuncCircuit R m n i j₁ j₂).toMvPoly =
      MvPolynomial.X (phpVarIdx m n i j₁) * MvPolynomial.X (phpVarIdx m n i j₂) := by
  unfold AlgCircuit.toMvPoly
  exact evalHom_fphpFuncCircuit m n i j₁ j₂ MvPolynomial.C MvPolynomial.X

/-- Degree of `fphpFuncCircuit` is at most `2`. -/
theorem totalDegree_fphpFuncCircuit_le {R : Type} [CommRing R]
    (m n : Nat) (i : Fin m) (j₁ j₂ : Fin n) :
    (fphpFuncCircuit R m n i j₁ j₂).toMvPoly.totalDegree ≤ 2 := by
  rw [toMvPoly_fphpFuncCircuit]
  exact le_trans (MvPolynomial.totalDegree_mul _ _)
    (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))

/-- Onto hole totality circuit for hole `j`: `1 - ∑_{i < m} x_{i, j}`. -/
def fphpHoleCircuit (R : Type) [CommRing R] (m n : Nat) (j : Fin n) : AlgCircuit R (m * n) :=
  let b₀ := AlgBuilder.init R (m * n)
  let sVars := emitVars b₀ ((List.finRange m).map fun i => phpVarIdx m n i j)
  let sSum := sVars.1.emitSum sVars.2
  let sOut := sSum.1.emitOneSub sSum.2
  sOut.1.toCircuit sOut.2

/-- Exact `R`-algebra evaluation of `fphpHoleCircuit R m n j`: `1 - ∑_{i < m} x_{i, j}`. -/
theorem evalHom_fphpHoleCircuit {R S : Type} [CommRing R] [CommRing S]
    (m n : Nat) (j : Fin n) (ι : R →+* S) (x : Fin (m * n) → S) :
    (fphpHoleCircuit R m n j).evalHom ι x =
      1 - ((List.finRange m).map fun i => x (phpVarIdx m n i j)).sum := by
  unfold fphpHoleCircuit
  have hinit := AlgBuilder.init_seeded R (m * n)
  let vars := (List.finRange m).map fun i => phpVarIdx m n i j
  have hbs := emitVars_spec vars (AlgBuilder.init R (m * n)) ι x
  let sVars := emitVars (AlgBuilder.init R (m * n)) vars
  let sSum := sVars.1.emitSum sVars.2
  have hsum := sVars.1.emitSum_spec sVars.2 (hinit.1.mono hbs.1) hbs.2.2.2.1 ι x
  have hone := sSum.1.emitOneSub_spec (hinit.1.mono (hbs.1.trans hsum.1)) sSum.2 ι x
  rw [AlgBuilder.evalHom_toCircuit, hone.2.2.2.1, hsum.2.2.2.1, hbs.2.2.2.2]
  simp [vars, Function.comp_def]

/-- Pigeon totality axiom block of `fphpAxioms R m n`. -/
def fphpPigeonBlock (R : Type) [CommRing R] (m n : Nat) : List (AlgCircuit R (m * n)) :=
  (List.finRange m).map (fphpPigeonCircuit R m n)

/-- Hole collision axiom block of `fphpAxioms R m n`. -/
def fphpColBlock (R : Type) (m n : Nat) : List (AlgCircuit R (m * n)) :=
  (List.finRange m).flatMap fun i₁ =>
    ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
      (List.finRange n).map fun j => fphpColCircuit R m n i₁ i₂ j

/-- Pigeon functionality axiom block of `fphpAxioms R m n`. -/
def fphpFuncBlock (R : Type) (m n : Nat) : List (AlgCircuit R (m * n)) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).flatMap fun j₁ =>
      ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
        fphpFuncCircuit R m n i j₁ j₂

/-- Full degree-`≤ 2` algebraic `FPHP_n^m` axiom list over `R`: pigeon linear totality, hole
injectivity, and pigeon functionality. -/
def fphpAxioms (R : Type) [CommRing R] (m n : Nat) : List (AlgCircuit R (m * n)) :=
  fphpPigeonBlock R m n ++ fphpColBlock R m n ++ fphpFuncBlock R m n

/-- Onto functional pigeonhole system `OntoFPHP_n^m`, extending `fphpAxioms` with hole surjectivity. -/
def ontoFPHPAxioms (R : Type) [CommRing R] (m n : Nat) : List (AlgCircuit R (m * n)) :=
  fphpAxioms R m n ++ (List.finRange n).map (fphpHoleCircuit R m n)

/-- Every axiom circuit in `fphpAxioms R m n` has `totalDegree ≤ 2`. -/
theorem fphpAxioms_totalDegree_le_two {R : Type} [CommRing R] (m n : Nat)
    {C : AlgCircuit R (m * n)} (hC : C ∈ fphpAxioms R m n) :
    C.toMvPoly.totalDegree ≤ 2 := by
  rcases List.mem_append.mp hC with h1 | hfunc
  · rcases List.mem_append.mp h1 with hpig | hcol
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpig
      exact le_trans (totalDegree_fphpPigeonCircuit_le m n i) (by omega)
    · unfold fphpColBlock at hcol
      obtain ⟨i₁, _, hcol1⟩ := List.mem_flatMap.mp hcol
      obtain ⟨i₂, _, hcol2⟩ := List.mem_flatMap.mp hcol1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol2
      exact totalDegree_fphpColCircuit_le m n i₁ i₂ j
  · unfold fphpFuncBlock at hfunc
    obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hf2
    exact totalDegree_fphpFuncCircuit_le m n i j₁ j₂

/-- Generalized `m`-pigeon, `n`-hole relational CNF `PHP_n^m`. -/
def phpCNFM (m n : Nat) : CNF (m * n) :=
  (List.finRange m).map (fun i => (List.finRange n).map fun j => ⟨phpVarIdx m n i j, true⟩) ++
    (List.finRange m).flatMap (fun i₁ =>
      ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => [⟨phpVarIdx m n i₁ j, false⟩, ⟨phpVarIdx m n i₂ j, false⟩])

/-- Functional `m`-pigeon, `n`-hole CNF `FPHP_n^m`, adding functionality clauses `¬x_{i,j₁} ∨ ¬x_{i,j₂}`. -/
def fphpCNFM (m n : Nat) : CNF (m * n) :=
  phpCNFM m n ++
    (List.finRange m).flatMap (fun i =>
      (List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          [⟨phpVarIdx m n i j₁, false⟩, ⟨phpVarIdx m n i j₂, false⟩])

/-- Algebraic system corresponding to `fphpCNFM m n`. -/
def fphpCNFAxioms (R : Type) [CommRing R] (m n : Nat) : List (AlgCircuit R (m * n)) :=
  cnfToPolySystem R (fphpCNFM m n)

private theorem fphpCNFAxioms_getElem_left {R : Type} [CommRing R] (m n idx : Nat)
    (hidx : idx < (cnfToPolySystem R (phpCNFM m n)).length)
    (hlt : idx < (fphpCNFAxioms R m n).length) :
    GetElem.getElem (fphpCNFAxioms R m n) idx hlt =
      GetElem.getElem (cnfToPolySystem R (phpCNFM m n)) idx hidx := by
  let fsys := fphpCNFAxioms R m n
  let psys := cnfToPolySystem R (phpCNFM m n)
  change fsys[idx]'hlt = psys[idx]'hidx
  simp only [fsys, psys, fphpCNFAxioms, fphpCNFM, cnfToPolySystem, List.getElem_map]
  congr 1
  exact List.getElem_append_left (by simpa [cnfToPolySystem] using hidx)

private theorem liftValid_pc_php_to_fphp {R : Type} [CommRing R] {m n : Nat} :
    ∀ (prev : List (SparsePoly R (m * n))) (lines : List (PCLine R (m * n))),
      PCValid (cnfToPolySystem R (phpCNFM m n)) prev lines →
      PCValid (fphpCNFAxioms R m n) prev lines
  | _, [], _ => trivial
  | prev, l :: ls, ⟨hvl, hrest⟩ => by
      refine ⟨?_, liftValid_pc_php_to_fphp (prev ++ [l.poly]) ls hrest⟩
      cases hrule : l.rule with
      | zeroStep =>
          dsimp only [PCLine.Valid] at hvl ⊢; rw [hrule] at hvl ⊢; exact hvl
      | boolStep v =>
          dsimp only [PCLine.Valid] at hvl ⊢; rw [hrule] at hvl ⊢; exact hvl
      | linCombStep a b i j =>
          dsimp only [PCLine.Valid] at hvl ⊢; rw [hrule] at hvl ⊢; exact hvl
      | mulVarStep v i =>
          dsimp only [PCLine.Valid] at hvl ⊢; rw [hrule] at hvl ⊢; exact hvl
      | axiomStep idx =>
          dsimp only [PCLine.Valid] at hvl ⊢; rw [hrule] at hvl ⊢; dsimp only at hvl ⊢
          obtain ⟨hidx, hpoly⟩ := hvl
          have hlt : idx < (fphpCNFAxioms R m n).length := by
            simp only [fphpCNFAxioms, fphpCNFM, cnfToPolySystem, List.length_map, List.length_append]
            simp only [cnfToPolySystem, List.length_map] at hidx
            omega
          refine ⟨hlt, ?_⟩
          let psys := cnfToPolySystem R (phpCNFM m n)
          have hpoly' : sparsePolyToMvPoly l.poly = (psys[idx]'hidx).toMvPoly := hpoly
          rw [hpoly', ← fphpCNFAxioms_getElem_left m n idx hidx hlt]

/-- Degree- and size-preserving reduction from relational `phpCNFM m n` to functional `fphpCNFM m n`. -/
def pc_php_to_fphp_cnf {R : Type} [CommRing R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    PCProof R (fphpCNFAxioms R m n) :=
  { lines := π.lines
    valid := liftValid_pc_php_to_fphp [] π.lines π.valid
    nonempty := π.nonempty
    derives_one := π.derives_one }

/-- Exact degree preservation of `pc_php_to_fphp_cnf`. -/
theorem pc_php_implies_fphp_same_degree {R : Type} [CommRing R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    (pc_php_to_fphp_cnf π).degree = π.degree := rfl

/-- Exact syntactic size preservation of `pc_php_to_fphp_cnf`. -/
theorem pc_php_implies_fphp_same_size {R : Type} [CommRing R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    (pc_php_to_fphp_cnf π).size = π.size := rfl

/-- Any `PCProof` of `phpCNFM m n` over a nontrivial ring must invoke at least one totality axiom
(`idx < m`), because `x = 0` satisfies all injectivity clauses and all Boolean axioms. -/
theorem pc_phpCNF_uses_totality {R : Type} [CommRing R] [Nontrivial R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    ∃ l ∈ π.lines, ∃ idx : Nat, l.rule = .axiomStep idx ∧ idx < m := by
  by_contra hnone
  push Not at hnone
  let x0 : Fin (m * n) → R := fun _ => 0
  have hbool : ∀ v : Fin (m * n), x0 v ^ 2 - x0 v = 0 := fun _ => by simp [x0]
  have hvalid0 : ∀ (prev : List (SparsePoly R (m * n))) (lines : List (PCLine R (m * n))),
      (∀ p ∈ prev, SparsePoly.evalHom (RingHom.id R) p x0 = 0) →
      (∀ l ∈ lines, ∀ idx, l.rule = .axiomStep idx → m ≤ idx) →
      PCValid (cnfToPolySystem R (phpCNFM m n)) prev lines →
      ∀ l ∈ lines, SparsePoly.evalHom (RingHom.id R) l.poly x0 = 0 := by
    intro prev lines
    induction lines generalizing prev with
    | nil => intro _ _ _ l hl; nomatch hl
    | cons l ls ih =>
        intro hprev hno hval l₀ hl₀
        have hl_zero : SparsePoly.evalHom (RingHom.id R) l.poly x0 = 0 := by
          rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id R) l.poly x0]
          rcases hval with ⟨hvl, _⟩
          cases hrule : l.rule with
          | zeroStep =>
              dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
              rw [hvl, map_zero]
          | boolStep v =>
              dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
              rw [hvl, toMvPoly_boolAxiomCircuit, map_sub, map_pow, MvPolynomial.eval₂Hom_X']
              exact hbool v
          | linCombStep a b i j =>
              dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
              obtain ⟨hi, hj, hpoly⟩ := hvl
              rw [hpoly, map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
                eval₂Hom_sparsePolyToMvPoly, eval₂Hom_sparsePolyToMvPoly,
                hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj),
                mul_zero, mul_zero, add_zero]
          | mulVarStep v i =>
              dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
              obtain ⟨hi, hpoly⟩ := hvl
              rw [hpoly, map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly,
                hprev _ (List.getElem_mem hi), mul_zero]
          | axiomStep idx =>
              have hge := hno l List.mem_cons_self idx hrule
              dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
              obtain ⟨hidx, hpoly⟩ := hvl
              rw [hpoly, AlgCircuit.eval₂Hom_toMvPoly]
              have hidx_c : idx < (phpCNFM m n).length := by
                simpa [cnfToPolySystem] using hidx
              let psys := cnfToPolySystem R (phpCNFM m n)
              let cs := phpCNFM m n
              have hget : psys[idx]'hidx = clauseToCircuit R (cs[idx]'hidx_c) := by
                simp [psys, cs, cnfToPolySystem]
              change ((psys[idx]'hidx).evalHom (RingHom.id R) x0) = 0
              rw [hget, evalHom_clauseToCircuit]
              have hlen_tot : ((List.finRange m).map
                  (fun i => (List.finRange n).map fun j => (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))).length = m := by
                simp
              let injClauses : List (Clause (m * n)) :=
                (List.finRange m).flatMap (fun i₁ =>
                  ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
                    (List.finRange n).map fun j =>
                      [⟨phpVarIdx m n i₁ j, false⟩, ⟨phpVarIdx m n i₂ j, false⟩])
              have hmem_inj : cs[idx]'hidx_c ∈ injClauses := by
                have hgt : ((List.finRange m).map (fun i => (List.finRange n).map
                    fun j => (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))).length ≤ idx := by
                  simpa using hge
                have hk_lt : idx - m < injClauses.length := by
                  simp only [phpCNFM, List.length_append, hlen_tot] at hidx_c
                  exact Nat.sub_lt_left_of_lt_add hge hidx_c
                have hk_inj := List.getElem_mem hk_lt
                have hpeq : cs[idx]'hidx_c = injClauses[idx - m]'hk_lt := by
                  let totClauses := (List.finRange m).map (fun i =>
                    (List.finRange n).map fun j => (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))
                  let app := totClauses ++ injClauses
                  have happ : idx < app.length := by
                    simpa [cs, phpCNFM, totClauses, injClauses, app] using hidx_c
                  have hget_app : app[idx]'happ = injClauses[idx - m]'hk_lt := by
                    simp [app, List.getElem_append_right hgt, totClauses]
                  exact hget_app
                rw [hpeq]
                exact hk_inj
              obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hmem_inj
              obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
              obtain ⟨j, _, hj_eq⟩ := List.mem_map.mp h2
              rw [← hj_eq]
              simp [x0]
        rcases List.mem_cons.mp hl₀ with rfl | hm
        · exact hl_zero
        · refine ih (prev ++ [l.poly]) ?_ (fun u hu => hno u (List.mem_cons_of_mem l hu))
            hval.2 l₀ hm
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hprev p hp1
          · simp at hp2; subst hp2; exact hl_zero
  have hlast := hvalid0 [] π.lines (fun _ h => nomatch h)
    (fun l hl idx hr => hnone l hl idx hr) π.valid (π.lines.getLast π.nonempty)
    (List.getLast_mem π.nonempty)
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id R), π.derives_one, map_one] at hlast
  exact one_ne_zero hlast

private theorem list_finRange_succ_last (k : Nat) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_finRange] at h1
    by_cases hi : i < k
    · have hlt : i < ((List.finRange k).map Fin.castSucc).length := by simp [hi]
      rw [List.getElem_append_left hlt]
      simp
    · have hieq : i = k := by omega
      have hge : ((List.finRange k).map Fin.castSucc).length ≤ i := by
        rw [hieq]
        simp
      rw [List.getElem_append_right hge]
      simp only [List.getElem_singleton]
      exact Fin.ext (by simp [hieq])

private theorem coeff_X_mul_add_single {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (v : ι) (p : MvPolynomial ι R) (e : ι →₀ Nat) :
    (MvPolynomial.X v * p).coeff (e + Finsupp.single v 1) = p.coeff e := by
  have hX : (MvPolynomial.X v : MvPolynomial ι R) = MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
  rw [hX, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (Finsupp.single v 1, e)]
  · simp [MvPolynomial.coeff_monomial]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    rcases ab with ⟨a, b⟩
    dsimp only at hab hne ⊢
    by_cases ha : a = Finsupp.single v 1
    · subst ha
      exfalso
      apply hne
      rw [add_comm (e : ι →₀ Nat)] at hab
      exact Prod.ext rfl (add_left_cancel hab)
    · rw [MvPolynomial.coeff_monomial]
      simp [Ne.symm ha]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal, add_comm]

private theorem coeff_X_mul_of_zero {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (v : ι) (p : MvPolynomial ι R) (e : ι →₀ Nat) (hev : e v = 0) :
    (MvPolynomial.X v * p).coeff e = 0 := by
  have hX : (MvPolynomial.X v : MvPolynomial ι R) = MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
  rw [hX, MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_antidiagonal] at hab
  rcases ab with ⟨a, b⟩
  dsimp only at hab ⊢
  by_cases ha : a = Finsupp.single v 1
  · subst ha
    have hev1 : e v = 1 + b v := by rw [← hab]; simp
    omega
  · rw [MvPolynomial.coeff_monomial]
    simp [Ne.symm ha]

private theorem coeff_sub_eq {R : Type} [CommRing R] {ι : Type}
    (p q : MvPolynomial ι R) (e : ι →₀ Nat) :
    (p - q).coeff e = p.coeff e - q.coeff e := by
  have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p (-q)) e
  rw [Finsupp.add_apply] at hadd
  change (p + -q).coeff e = p.coeff e + (-q).coeff e at hadd
  rw [sub_eq_add_neg, hadd, coeff_neg_eq, sub_eq_add_neg]

/-- Evaluating `prod_{j < n} (1 - X (phpVarIdx m n i j))` in `MvPolynomial (Fin (m * n)) R`:
every `Fin n → Bool` support vector appears with coefficient `±1 ≠ 0`, yielding exact
`totalDegree = n` and exact monomial count `2 ^ n` over every nontrivial ring `R`. -/
theorem phpTotalityPoly_degree_and_support {R : Type} [CommRing R] [Nontrivial R]
    (m n : Nat) (i : Fin m) :
    let totPoly : MvPolynomial (Fin (m * n)) R :=
      ((List.finRange n).map fun j => 1 - MvPolynomial.X (phpVarIdx m n i j)).prod
    totPoly.totalDegree = n ∧ totPoly.support.card = 2 ^ n := by
  classical
  have hgen : ∀ (k : Nat) (hk : k ≤ n),
      let p : MvPolynomial (Fin (m * n)) R :=
        ((List.finRange k).map fun j =>
          1 - MvPolynomial.X (phpVarIdx m n i ⟨j.val, by omega⟩)).prod
      p.support.card = 2 ^ k ∧
      (∀ e ∈ p.support, (∀ j : Fin n, k ≤ j.val → e (phpVarIdx m n i j) = 0) ∧
        (∀ i' j, i' ≠ i → e (phpVarIdx m n i' j) = 0) ∧
        (∀ j : Fin k, e (phpVarIdx m n i ⟨j.val, by omega⟩) ≤ 1) ∧
        e.sum (fun _ c => c) ≤ k) ∧
      ∃ emax ∈ p.support, emax.sum (fun _ c => c) = k := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨by simp, fun e he => ?_, 0, by simp, by simp⟩
        simp only [List.finRange_zero, List.map_nil, List.prod_nil, MvPolynomial.support_one,
          Finset.mem_singleton] at he
        subst he
        refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun j => Fin.elim0 j, by simp⟩
    | succ k ih =>
        obtain ⟨hcard, hsupp, emax, hemax_supp, hemax_deg⟩ := ih (by omega)
        let p : MvPolynomial (Fin (m * n)) R :=
          ((List.finRange k).map fun j =>
            1 - MvPolynomial.X (phpVarIdx m n i ⟨j.val, by omega⟩)).prod
        let v : Fin (m * n) := phpVarIdx m n i ⟨k, hk⟩
        have hv_zero : ∀ e ∈ p.support, e v = 0 := fun e he => (hsupp e he).1 ⟨k, hk⟩ (le_refl k)
        have hp_succ : ((List.finRange (k + 1)).map fun j =>
            1 - MvPolynomial.X (phpVarIdx m n i ⟨j.val, by omega⟩)).prod =
            p - MvPolynomial.X v * p := by
          rw [list_finRange_succ_last, List.map_append, List.prod_append]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
          have hfin : ((List.finRange k).map fun j : Fin k =>
              (1 - MvPolynomial.X (phpVarIdx m n i ⟨j.val, by omega⟩) :
                MvPolynomial (Fin (m * n)) R)).prod = p := rfl
          rw [hfin]
          change p * (1 - MvPolynomial.X v) = p - MvPolynomial.X v * p
          ring
        rw [hp_succ]
        have hdisj : Disjoint p.support (MvPolynomial.X v * p).support := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have hev0 := hv_zero e he1
          rw [MvPolynomial.mem_support_iff, coeff_X_mul_of_zero v p e hev0] at he2
          exact he2 rfl
        have hcard_mul : (MvPolynomial.X v * p).support.card = p.support.card := by
          have him : (MvPolynomial.X v * p).support = p.support.image (· + Finsupp.single v 1) := by
            ext e
            simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
            constructor
            · intro he
              by_cases hev : e v = 0
              · exact absurd (coeff_X_mul_of_zero v p e hev) he
              · refine ⟨e - Finsupp.single v 1, ?_, ?_⟩
                · have heq : (e - Finsupp.single v 1) + Finsupp.single v 1 = e := by
                    ext u; by_cases hu : u = v <;> simp [hu]; omega
                  rw [← coeff_X_mul_add_single v p, heq]
                  exact he
                · ext u; by_cases hu : u = v <;> simp [hu]; omega
            · rintro ⟨a, ha, rfl⟩
              rw [coeff_X_mul_add_single]
              exact ha
          rw [him, Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab)]
        have hsupp_sub : (p - MvPolynomial.X v * p).support = p.support ∪ (MvPolynomial.X v * p).support := by
          ext e
          simp only [Finset.mem_union, MvPolynomial.mem_support_iff, coeff_sub_eq]
          by_cases he1 : p.coeff e = 0
          · by_cases he2 : (MvPolynomial.X v * p).coeff e = 0
            · simp [he1, he2]
            · simp [he1, he2]
          · have he2 : (MvPolynomial.X v * p).coeff e = 0 := by
              by_contra hne
              have hm1 : e ∈ p.support := MvPolynomial.mem_support_iff.mpr he1
              have hm2 : e ∈ (MvPolynomial.X v * p).support := MvPolynomial.mem_support_iff.mpr hne
              exact Finset.disjoint_left.mp hdisj hm1 hm2
            simp [he1, he2]
        refine ⟨?_, ?_, emax + Finsupp.single v 1, ?_, ?_⟩
        · rw [hsupp_sub, Finset.card_union_of_disjoint hdisj, hcard_mul, hcard, pow_succ']
          ring
        · intro e he
          rw [hsupp_sub, Finset.mem_union] at he
          rcases he with he1 | he2
          · obtain ⟨h1, h2, h3, h4⟩ := hsupp e he1
            refine ⟨fun j hj => h1 j (by omega), h2, fun j => ?_, by omega⟩
            by_cases hjk : j.val < k
            · exact h3 ⟨j.val, hjk⟩
            · have hjeq : j.val = k := by omega
              have hjv : phpVarIdx m n i ⟨j.val, by omega⟩ = phpVarIdx m n i ⟨k, hk⟩ := by
                congr 1; exact Fin.ext hjeq
              rw [hjv, h1 ⟨k, hk⟩ (le_refl k)]
              simp
          · have hev : 1 ≤ e v := by
              by_contra hlt
              have h0 : e v = 0 := by omega
              rw [MvPolynomial.mem_support_iff, coeff_X_mul_of_zero v p e h0] at he2
              exact he2 rfl
            let e0 := e - Finsupp.single v 1
            have he0_eq : e0 + Finsupp.single v 1 = e := by
              ext u; by_cases hu : u = v <;> simp [e0, hu]; omega
            have he0_supp : e0 ∈ p.support := by
              rw [MvPolynomial.mem_support_iff, ← coeff_X_mul_add_single v p e0, he0_eq]
              exact MvPolynomial.mem_support_iff.mp he2
            obtain ⟨h1, h2, h3, h4⟩ := hsupp e0 he0_supp
            have hev_single : ∀ u, e u = e0 u + (Finsupp.single v 1) u := by
              intro u; rw [← he0_eq]; simp
            refine ⟨fun j hj => ?_, fun i' j hi' => ?_, fun j => ?_, ?_⟩
            · have hne : phpVarIdx m n i j ≠ v := by
                intro heq; obtain ⟨_, hjeq⟩ := phpVarIdx_inj heq
                have := congrArg Fin.val hjeq; dsimp at this; omega
              rw [hev_single, Finsupp.single_eq_of_ne hne, add_zero]
              exact h1 j (by omega)
            · have hne : phpVarIdx m n i' j ≠ v := by
                intro heq; obtain ⟨hieq, _⟩ := phpVarIdx_inj heq; exact hi' hieq
              rw [hev_single, Finsupp.single_eq_of_ne hne, add_zero]
              exact h2 i' j hi'
            · by_cases hjk : j.val < k
              · have hne : phpVarIdx m n i ⟨j.val, by omega⟩ ≠ v := by
                  intro heq; obtain ⟨_, hjeq⟩ := phpVarIdx_inj heq
                  have := congrArg Fin.val hjeq; dsimp at this; omega
                rw [hev_single, Finsupp.single_eq_of_ne hne, add_zero]
                exact h3 ⟨j.val, hjk⟩
              · have hjeq : j.val = k := by omega
                have hjv : phpVarIdx m n i ⟨j.val, by omega⟩ = v := by
                  congr 1; exact Fin.ext hjeq
                rw [hjv, hev_single, Finsupp.single_eq_same, h1 ⟨k, hk⟩ (le_refl k), zero_add]
            · rw [← he0_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
              omega
        · rw [hsupp_sub, Finset.mem_union]
          right
          rw [MvPolynomial.mem_support_iff, coeff_X_mul_add_single]
          exact MvPolynomial.mem_support_iff.mp hemax_supp
        · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, hemax_deg]
  obtain ⟨hcard, hsupp, emax, hemax_supp, hemax_deg⟩ := hgen n (le_refl n)
  refine ⟨?_, ?_⟩
  · apply Nat.le_antisymm
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le (fun e he => (hsupp e he).2.2.2)
    · calc n = emax.sum (fun _ c => c) := hemax_deg.symm
        _ ≤ _ := MvPolynomial.le_totalDegree hemax_supp
  · exact hcard

private theorem pc_phpCNF_totality_line_mv {R : Type} [CommRing R] [Nontrivial R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    ∃ l ∈ π.lines, ∃ idx : Nat, ∃ hidx_m : idx < m,
      sparsePolyToMvPoly l.poly =
        ((List.finRange n).map fun j => 1 - MvPolynomial.X (phpVarIdx m n ⟨idx, hidx_m⟩ j)).prod := by
  obtain ⟨l, hl, idx, hrule, hidx_m⟩ := pc_phpCNF_uses_totality π
  have hval : ∃ prev', l.Valid (cnfToPolySystem R (phpCNFM m n)) prev' := by
    have hgen : ∀ prev lines, PCValid (cnfToPolySystem R (phpCNFM m n)) prev lines →
        ∀ u ∈ lines, ∃ prev', u.Valid (cnfToPolySystem R (phpCNFM m n)) prev' := by
      intro prev lines
      induction lines generalizing prev with
      | nil => intro _ u hu; nomatch hu
      | cons x xs ih =>
          intro hx u hu
          rcases List.mem_cons.mp hu with rfl | hm
          · exact ⟨prev, hx.1⟩
          · exact ih (prev ++ [x.poly]) hx.2 u hm
    exact hgen [] π.lines π.valid l hl
  obtain ⟨_, hvl⟩ := hval
  simp only [PCLine.Valid, hrule] at hvl
  obtain ⟨hidx_len, hpoly⟩ := hvl
  have hidx_c : idx < (phpCNFM m n).length := by
    simpa [cnfToPolySystem] using hidx_len
  let psys := cnfToPolySystem R (phpCNFM m n)
  let cs := phpCNFM m n
  have hget : psys[idx]'hidx_len = clauseToCircuit R (cs[idx]'hidx_c) := by
    simp [psys, cs, cnfToPolySystem]
  have hclause : cs[idx]'hidx_c =
      (List.finRange n).map fun j => ⟨phpVarIdx m n ⟨idx, hidx_m⟩ j, true⟩ := by
    let tot := (List.finRange m).map (fun i =>
      (List.finRange n).map fun j => (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))
    let inj := (List.finRange m).flatMap fun i₁ =>
      ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j =>
          [(⟨phpVarIdx m n i₁ j, false⟩ : Lit (m * n)), ⟨phpVarIdx m n i₂ j, false⟩]
    let app := tot ++ inj
    have hlt : idx < tot.length := by simp [tot, hidx_m]
    have happ : idx < app.length := by simpa [phpCNFM, cs, tot, inj, app] using hidx_c
    have hget_app : app[idx]'happ = tot[idx]'hlt := by
      simp [app, List.getElem_append_left hlt]
    exact hget_app.trans (by simp [tot])
  refine ⟨l, hl, idx, hidx_m, ?_⟩
  have hpoly' : sparsePolyToMvPoly l.poly = (psys[idx]'hidx_len).toMvPoly := hpoly
  rw [hpoly', hget, hclause, AlgCircuit.toMvPoly, evalHom_clauseToCircuit]
  simp [List.map_map, Function.comp_def]

/-- Any `PCProof` of `phpCNFM m n` (`1 ≤ m`) has `degree ≥ n`. -/
theorem pc_phpCNF_degree_ge_n {R : Type} [CommRing R] [Nontrivial R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    n ≤ π.degree := by
  obtain ⟨l, hl, idx, hidx_m, hmv⟩ := pc_phpCNF_totality_line_mv π
  have hdeg := (phpTotalityPoly_degree_and_support (R := R) m n ⟨idx, hidx_m⟩).1
  rw [← hmv] at hdeg
  calc n = (sparsePolyToMvPoly l.poly).totalDegree := hdeg.symm
    _ ≤ π.degree := π.line_totalDegree_le hl

/-- Any `PCProof` of `phpCNFM m n` has `monomialCount ≥ 2 ^ n` (and hence `size ≥ 2 ^ n`). -/
theorem pc_phpCNF_monomialCount_ge_exp {R : Type} [CommRing R] [Nontrivial R] {m n : Nat}
    (π : PCProof R (cnfToPolySystem R (phpCNFM m n))) :
    2 ^ n ≤ π.monomialCount := by
  obtain ⟨l, hl, idx, hidx_m, hmv⟩ := pc_phpCNF_totality_line_mv π
  have hcard := (phpTotalityPoly_degree_and_support (R := R) m n ⟨idx, hidx_m⟩).2
  rw [← hmv] at hcard
  have hmem_sum : (sparsePolyToMvPoly l.poly).support.card ≤ π.monomialCount := by
    have hgen : ∀ ls : List (PCLine R (m * n)), l ∈ ls →
        (sparsePolyToMvPoly l.poly).support.card ≤
          (ls.map fun ln => (sparsePolyToMvPoly ln.poly).support.card).sum := by
      intro ls hm
      induction ls with
      | nil => nomatch hm
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have := ih hm'; omega
    exact hgen π.lines hl
  omega

/-- Product-prefix helper `∏_{k < j₁} (1 - x_{i, k})` used to lift `phpCNF n` `LinearIPS` proofs
to degree-`≤ 2` `fphpAxioms R (n + 1) n`. -/
private def fphpPrefixProdCircuit (R : Type) [CommRing R] (n : Nat) (i : Fin (n + 1)) (j₁ : Fin n) :
    AlgCircuit R ((n + 1) * n) :=
  clauseToCircuit R ((List.finRange j₁.val).map fun k => ⟨phpVar n i ⟨k.val, by omega⟩, true⟩)

private theorem evalHom_fphpPrefixProdCircuit {R S : Type} [CommRing R] [CommRing S]
    (n : Nat) (i : Fin (n + 1)) (j₁ : Fin n) (ι : R →+* S) (x : Fin ((n + 1) * n) → S) :
    (fphpPrefixProdCircuit R n i j₁).evalHom ι x =
      ((List.finRange j₁.val).map fun k => 1 - x (phpVar n i ⟨k.val, by omega⟩)).prod := by
  unfold fphpPrefixProdCircuit
  rw [evalHom_clauseToCircuit]
  simp [List.map_map, Function.comp_def]

private theorem fphpPrefixProdCircuit_numGates_le {R : Type} [CommRing R]
    (n : Nat) (i : Fin (n + 1)) (j₁ : Fin n) :
    (fphpPrefixProdCircuit R n i j₁).numGates ≤ 4 * n + 3 := by
  unfold fphpPrefixProdCircuit
  have h := (clauseToCircuit_bounds R
    ((List.finRange j₁.val).map fun k => (⟨phpVar n i ⟨k.val, by omega⟩, true⟩ : Lit ((n + 1) * n)))).1
  simp only [List.length_map, List.length_finRange] at h
  have hj : j₁.val ≤ n := Nat.le_of_lt j₁.isLt
  omega

private def mulAlgCircuits {R : Type} [CommRing R] {n : Nat} (A B : AlgCircuit R n) : AlgCircuit R n :=
  (AlgCircuit.boolAndVars R (0 : Fin 2) 1).subst (fun k : Fin 2 => if k = 0 then A else B)

private theorem evalHom_mulAlgCircuits {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (A B : AlgCircuit R n) (ι : R →+* S) (x : Fin n → S) :
    (mulAlgCircuits A B).evalHom ι x = A.evalHom ι x * B.evalHom ι x := by
  unfold mulAlgCircuits
  rw [AlgCircuit.evalHom_subst]
  unfold AlgCircuit.boolAndVars AlgCircuit.evalHom
  simp [evalAlgGates, evalAlgGate]

private theorem numGates_mulAlgCircuits_le {R : Type} [CommRing R] {n : Nat}
    (A B : AlgCircuit R n) :
    (mulAlgCircuits A B).numGates ≤ A.numGates + B.numGates + n + 6 := by
  unfold mulAlgCircuits
  rw [AlgCircuit.numGates_subst]
  have hsum : sumSubNumGates (fun k : Fin 2 => if k = 0 then A else B) =
      A.numGates + B.numGates := by
    unfold sumSubNumGates
    simp [List.finRange_succ]
  have hand : (AlgCircuit.boolAndVars R (0 : Fin 2) 1).numGates = 3 := rfl
  rw [hsum, hand]
  omega

private theorem filter_cons_zero_finRange (k : Nat) (p : Fin (k + 1) → Bool)
    (h0 : p 0 = false) (hs : ∀ j : Fin k, p j.succ = true) :
    List.filter p ((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ) =
      (List.finRange k).map Fin.succ := by
  rw [List.filter_cons, h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  exact hs u

private theorem prod_one_sub_eq_linear_plus_pairs {S : Type} [CommRing S] :
    ∀ (k : Nat) (x : Nat → S),
      ((List.finRange k).map fun j => 1 - x j.val).prod =
        (1 - ((List.finRange k).map fun j => x j.val).sum) +
        ((List.finRange k).map fun j₁ =>
          ((List.finRange j₁.val).map fun t => 1 - x t.val).prod *
          (((List.finRange k).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
            x j₁.val * x j₂.val).sum).sum
  | 0, _ => by simp
  | k + 1, x => by
      have ih := prod_one_sub_eq_linear_plus_pairs k (fun t => x (t + 1))
      rw [List.finRange_succ]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      simp only [List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ] at ih ⊢
      rw [ih]
      have hrest : ∀ (u : Fin k),
          (((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ).filter fun j₂ : Fin (k + 1) =>
            decide (u.val + 1 < j₂.val)) =
          ((List.finRange k).filter fun j₂ : Fin k => decide (u.val < j₂.val)).map Fin.succ := by
        intro u
        rw [List.filter_cons]
        have hfalse : decide (u.val + 1 < (0 : Fin (k + 1)).val) = false := by
          simp
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_map]
        apply congrArg (List.map Fin.succ)
        apply List.filter_congr
        intro j₂ _
        simp
      have hsum_left : ((List.finRange k).map fun j : Fin k =>
          (1 - x 0) * (((List.finRange j.val).map fun t => 1 - x (t.val + 1)).prod *
            (((List.finRange k).filter fun j₂ => decide (j.val < j₂.val)).map fun j₂ =>
              x (j.val + 1) * x (j₂.val + 1)).sum)).sum =
          ((List.finRange k).map fun j : Fin k =>
            ((List.finRange (j.val + 1)).map fun t : Fin (j.val + 1) => 1 - x t.val).prod *
            (((List.finRange k).filter fun j₂ => decide (j.val < j₂.val)).map fun j₂ =>
              x (j.val + 1) * x (j₂.val + 1)).sum).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro j _
        rw [List.finRange_succ, List.map_cons, List.prod_cons]
        simp [List.map_map, Function.comp_def, Fin.val_succ, mul_assoc]
      simp only [List.finRange_zero, List.map_nil, List.prod_nil, one_mul]
      have hmul_sum : ∀ (xs : List (Fin k)) (c : S) (f : Fin k → S),
          c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
        intro xs c f; induction xs with | nil => simp | cons a xs ihx => simp [mul_add, ihx]
      have hsub_map : ((List.finRange k).map fun u : Fin k =>
          ((List.finRange (u.val + 1)).map fun t : Fin (u.val + 1) => 1 - x t.val).prod *
          ((((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ).filter fun j₂ : Fin (k + 1) =>
            decide (u.val + 1 < j₂.val)).map fun j₂ => x (u.val + 1) * x j₂.val).sum).sum =
          ((List.finRange k).map fun j : Fin k =>
            (1 - x 0) * (((List.finRange j.val).map fun t : Fin j.val => 1 - x (t.val + 1)).prod *
              (((List.finRange k).filter fun j₂ => decide (j.val < j₂.val)).map fun j₂ =>
                x (j.val + 1) * x (j₂.val + 1)).sum)).sum := by
        rw [hsum_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro u _
        rw [hrest u, List.map_map]
        simp only [Fin.val_succ, Function.comp_def]
      conv_rhs =>
        rw [filter_cons_zero_finRange k _ (by simp) (fun j => by simp)]
        simp only [List.map_map, Function.comp_def, Fin.val_succ]
      rw [hsub_map, ← hmul_sum, ← hmul_sum]
      ring

private theorem linearIPS_phpCNF_tot_id {R S : Type} [CommRing R] [CommRing S]
    (n : Nat) (i : Fin (n + 1)) (ι : R →+* S) (x : Fin ((n + 1) * n) → S) :
    (clauseToCircuit R (phpTotalityClause n i)).evalHom ι x =
      (fphpPigeonCircuit R (n + 1) n i).evalHom ι x +
      ((List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          (fphpPrefixProdCircuit R n i j₁).evalHom ι x *
            (fphpFuncCircuit R (n + 1) n i j₁ j₂).evalHom ι x).sum := by
  rw [evalHom_clauseToCircuit, evalHom_fphpPigeonCircuit]
  simp only [phpTotalityClause, List.map_map, Function.comp_def, ↓reduceIte]
  have h1 := prod_one_sub_eq_linear_plus_pairs n (fun k =>
    if hk : k < n then x (phpVar n i ⟨k, hk⟩) else 0)
  have hL : ((List.finRange n).map fun j : Fin n =>
      1 - x (phpVar n i j)).prod =
      ((List.finRange n).map fun j : Fin n =>
        1 - (if hk : j.val < n then x (phpVar n i ⟨j.val, hk⟩) else 0)).prod := by
    apply congrArg List.prod; apply List.map_congr_left; intro j _
    simp [j.isLt]
  have hS : ((List.finRange n).map fun j : Fin n => x (phpVarIdx (n + 1) n i j)).sum =
      ((List.finRange n).map fun j : Fin n =>
        if hk : j.val < n then x (phpVar n i ⟨j.val, hk⟩) else 0).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro j _
    simp [j.isLt, phpVarIdx_succ_eq_phpVar]
  rw [hL, hS, h1]
  congr 1
  have hflat : ∀ (xs : List (Fin n)) (g : Fin n → List S),
      ((xs.flatMap g).sum) = (xs.map fun a => (g a).sum).sum := by
    intro xs g; induction xs with | nil => simp | cons a xs ih => simp [List.flatMap_cons, ih]
  rw [hflat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j₁ _
  have hmul_sum : ∀ (xs : List (Fin n)) (c : S) (f : Fin n → S),
      c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
    intro xs c f; induction xs with | nil => simp | cons a xs ih => simp [mul_add, ih]
  rw [evalHom_fphpPrefixProdCircuit, hmul_sum]
  have hp_eq : ((List.finRange j₁.val).map fun t : Fin j₁.val =>
      1 - (if hk : t.val < n then x (phpVar n i ⟨t.val, hk⟩) else 0)).prod =
      ((List.finRange j₁.val).map fun k : Fin j₁.val =>
        1 - x (phpVar n i ⟨k.val, by omega⟩)).prod := by
    apply congrArg List.prod; apply List.map_congr_left; intro t _
    have ht : t.val < n := lt_trans t.isLt j₁.isLt
    simp [ht]
  rw [hp_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j₂ _
  simp only [evalHom_fphpFuncCircuit, j₁.isLt, j₂.isLt, ↓reduceDIte]
  rfl

private theorem list_flatMap_length_eq {α β γ : Type} (xs : List α)
    (f : α → List β) (g : α → List γ) (h : ∀ a ∈ xs, (f a).length = (g a).length) :
    (xs.flatMap f).length = (xs.flatMap g).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem list_flatMap_congr_left {α β : Type} (xs : List α)
    (f g : α → List β) (h : ∀ a ∈ xs, f a = g a) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem list_sum_zipWith_eq_aux {S : Type} [CommRing S] {α β : Type} :
    ∀ (k : Nat) (xs : List α) (ys : List β) (hx : xs.length = k) (hy : ys.length = k)
      (f : α → β → S),
      ((List.finRange k).map fun j =>
        f (xs[j.val]'(by rw [hx]; exact j.isLt)) (ys[j.val]'(by rw [hy]; exact j.isLt))).sum =
      ((List.zipWith f xs ys).sum)
  | 0, xs, ys, hx, hy, f => by
      cases xs with
      | nil =>
          cases ys with
          | nil => simp
          | cons _ _ => simp at hy
      | cons _ _ => simp at hx
  | k + 1, xs, ys, hx, hy, f => by
      cases xs with
      | nil => simp at hx
      | cons x xs =>
          cases ys with
          | nil => simp at hy
          | cons y ys =>
              have hx' : xs.length = k := by simpa using hx
              have hy' : ys.length = k := by simpa using hy
              rw [List.finRange_succ, List.map_cons, List.sum_cons, List.zipWith_cons_cons,
                List.sum_cons, ← list_sum_zipWith_eq_aux k xs ys hx' hy' f, List.map_map]
              simp only [Fin.val_zero, List.getElem_cons_zero]
              congr 1

private theorem list_sum_zipWith_eq {S : Type} [CommRing S] {α β : Type}
    (xs : List α) (ys : List β) (h : xs.length = ys.length) (f : α → β → S) :
    ((List.finRange ys.length).map fun j =>
      f (xs[j.val]'(by rw [h]; exact j.isLt)) (ys[j.val]'j.isLt)).sum =
    ((List.zipWith f xs ys).sum) :=
  list_sum_zipWith_eq_aux ys.length xs ys h rfl f

private theorem phpCNF_ax_lt {R : Type} [CommRing R] {n : Nat}
    (π : LinearIPSProof R (cnfToPolySystem R (phpCNF n))) (i : Fin (n + 1)) :
    i.val < π.axMults.length := by
  rw [π.axLen]
  simp only [cnfToPolySystem, phpCNF, List.length_map, List.length_append, List.length_finRange]
  have := i.isLt
  omega

/-- Every `LinearIPSProof R (cnfToPolySystem R (phpCNF n))` lifts to a `LinearIPSProof R
(fphpAxioms R (n + 1) n)` of polynomial size `≤ 10 * (n + 2)^3 * (π.size + n + 2)` over every `[CommRing R]`. -/
def linearIPS_phpCNF_to_fphpAxioms {R : Type} [CommRing R] (n : Nat)
    (π : LinearIPSProof R (cnfToPolySystem R (phpCNF n))) :
    LinearIPSProof R (fphpAxioms R (n + 1) n) :=
  let gTot : Fin (n + 1) → AlgCircuit R ((n + 1) * n) := fun i =>
    π.axMults[i.val]'(phpCNF_ax_lt π i)
  let gCol : List (AlgCircuit R ((n + 1) * n)) := π.axMults.drop (n + 1)
  let gFunc : List (AlgCircuit R ((n + 1) * n)) :=
    (List.finRange (n + 1)).flatMap fun i =>
      (List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
          mulAlgCircuits (gTot i) (fphpPrefixProdCircuit R n i j₁)
  let allMults := (List.finRange (n + 1)).map gTot ++ gCol ++ gFunc
  have htotLen : ((List.finRange (n + 1)).map gTot).length =
      (fphpPigeonBlock R (n + 1) n).length := by
    simp [fphpPigeonBlock]
  have hcolLen : gCol.length = (fphpColBlock R (n + 1) n).length := by
    simp only [gCol, List.length_drop, π.axLen, cnfToPolySystem, phpCNF, List.length_map,
      List.length_append, List.length_finRange, fphpColBlock]
    have hflat_len : ((List.finRange (n + 1)).flatMap fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun j =>
            phpInjectivityClause n i₁ i₂ j).length =
        ((List.finRange (n + 1)).flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j =>
              fphpColCircuit R (n + 1) n i₁ i₂ j).length := by
      refine list_flatMap_length_eq _ _ _ (fun i₁ _ => list_flatMap_length_eq _ _ _ (fun i₂ _ => by simp))
    omega
  have hfuncLen : gFunc.length = (fphpFuncBlock R (n + 1) n).length := by
    simp only [gFunc, fphpFuncBlock]
    refine list_flatMap_length_eq _ _ _ (fun i _ => list_flatMap_length_eq _ _ _ (fun j₁ _ => by simp))
  have hlen : allMults.length = (fphpAxioms R (n + 1) n).length := by
    simp only [allMults, fphpAxioms, List.length_append, htotLen, hcolLen, hfuncLen]
  { axMults := allMults
    axLen := hlen
    boolMults := π.boolMults
    sum_eq_one := fun {S} _ ι x => by
      have hzip : ∀ {α β : Type} (as : List α) (bs : List β) (hl : as.length = bs.length)
          (f : α → β → S),
          ((List.finRange bs.length).map fun j =>
            f (as[j.val]'(by rw [hl]; exact j.isLt)) (bs[j.val]'j.isLt)).sum =
          List.sum (List.zipWith f as bs) := fun as bs hl f => by
        rw [list_sum_zipWith_eq as bs hl f]
      have hlhs := hzip allMults (fphpAxioms R (n + 1) n) hlen
        (fun c d => c.evalHom ι x * d.evalHom ι x)
      rw [hlhs]
      have hsplit1 : List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
          allMults (fphpAxioms R (n + 1) n) =
          List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            ((List.finRange (n + 1)).map gTot) (fphpPigeonBlock R (n + 1) n) ++
          List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            gCol (fphpColBlock R (n + 1) n) ++
          List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            gFunc (fphpFuncBlock R (n + 1) n) := by
        simp only [allMults, fphpAxioms]
        rw [List.zipWith_append (by simp [htotLen, hcolLen]),
          List.zipWith_append htotLen]
      rw [hsplit1, List.sum_append, List.sum_append]
      -- Identify original `phpCNF` sum:
      have horig := π.sum_eq_one ι x
      let phpInjCircs : List (AlgCircuit R ((n + 1) * n)) :=
        ((List.finRange (n + 1)).flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j).map (clauseToCircuit R)
      have hcol_zip : List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
          gCol (fphpColBlock R (n + 1) n) =
          List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x) gCol phpInjCircs := by
        have hinj_eq : (fphpColBlock R (n + 1) n).map (fun c => c.evalHom ι x) =
            phpInjCircs.map (fun c => c.evalHom ι x) := by
          simp only [fphpColBlock, phpInjCircs]
          have hflat_map : ∀ {α β : Type} (xs : List α) (g : α → List β) (f : β → S),
              (xs.flatMap g).map f = xs.flatMap fun a => (g a).map f := by
            intro α β xs g f
            induction xs with
            | nil => simp
            | cons a xs ih => rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
          rw [List.map_map, hflat_map, hflat_map]
          refine list_flatMap_congr_left _ _ _ (fun i₁ _ => ?_)
          rw [hflat_map, hflat_map]
          refine list_flatMap_congr_left _ _ _ (fun i₂ _ => ?_)
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left; intro j _
          rw [evalHom_clauseToCircuit, evalHom_fphpColCircuit]
          simp [phpInjectivityClause, phpVarIdx_succ_eq_phpVar]
        -- ZipWith depending on second argument only via `evalHom`:
        have hzw_gen : ∀ (as bs cs : List (AlgCircuit R ((n + 1) * n))),
            bs.map (fun c => c.evalHom ι x) = cs.map (fun c => c.evalHom ι x) →
            List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x) as bs =
            List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x) as cs := by
          intro as bs cs hmap
          induction as generalizing bs cs with
          | nil => simp
          | cons a as ih =>
              cases bs with
              | nil => cases cs with | nil => simp | cons _ _ => simp at hmap
              | cons b bs =>
                  cases cs with
                  | nil => simp at hmap
                  | cons c cs =>
                      simp only [List.map_cons, List.cons.injEq] at hmap
                      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, hmap.1, ih bs cs hmap.2]
        exact hzw_gen gCol (fphpColBlock R (n + 1) n) phpInjCircs hinj_eq
      have htot_and_func :
          (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            ((List.finRange (n + 1)).map gTot) (fphpPigeonBlock R (n + 1) n)).sum +
          (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            gFunc (fphpFuncBlock R (n + 1) n)).sum =
          (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            (π.axMults.take (n + 1))
            (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R))).sum := by
        have htot_zip : List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            ((List.finRange (n + 1)).map gTot) (fphpPigeonBlock R (n + 1) n) =
            (List.finRange (n + 1)).map fun i =>
              (gTot i).evalHom ι x * (fphpPigeonCircuit R (n + 1) n i).evalHom ι x := by
          unfold fphpPigeonBlock
          rw [List.zipWith_map_left, List.zipWith_map_right]
          have hdiag : ∀ {α : Type} (xs : List α) (f : α → α → S),
              List.zipWith f xs xs = xs.map fun a => f a a := by
            intro α xs f
            induction xs with
            | nil => simp
            | cons a xs ih => rw [List.zipWith_cons_cons, List.map_cons, ih]
          exact hdiag (List.finRange (n + 1)) _
        have htake_eq : π.axMults.take (n + 1) = (List.finRange (n + 1)).map gTot := by
          apply List.ext_getElem
          · simp [π.axLen, cnfToPolySystem, phpCNF]
          · intro k hk1 hk2
            simp [gTot, List.getElem_take]
        rw [htot_zip, htake_eq, List.zipWith_map_left, List.map_map, List.zipWith_map_right]
        dsimp only [Function.comp_def]
        have hdiag2 : List.zipWith (fun a b => (gTot a).evalHom ι x *
            (clauseToCircuit R (phpTotalityClause n b)).evalHom ι x)
            (List.finRange (n + 1)) (List.finRange (n + 1)) =
            (List.finRange (n + 1)).map fun i =>
              (gTot i).evalHom ι x * (clauseToCircuit R (phpTotalityClause n i)).evalHom ι x := by
          induction (List.finRange (n + 1)) with
          | nil => simp
          | cons a xs ih => rw [List.zipWith_cons_cons, List.map_cons, ih]
        rw [hdiag2]
        have hfunc_sum : (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            gFunc (fphpFuncBlock R (n + 1) n)).sum =
            ((List.finRange (n + 1)).map fun i =>
              (gTot i).evalHom ι x *
                ((List.finRange n).flatMap fun j₁ =>
                  ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
                    (fphpPrefixProdCircuit R n i j₁).evalHom ι x *
                      (fphpFuncCircuit R (n + 1) n i j₁ j₂).evalHom ι x).sum).sum := by
          have hflat_zw : ∀ {α : Type} (xs : List α)
              (f g : α → List (AlgCircuit R ((n + 1) * n))),
              (∀ a ∈ xs, (f a).length = (g a).length) →
              (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
                (xs.flatMap f) (xs.flatMap g)).sum =
              (xs.map fun a => (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
                (f a) (g a)).sum).sum := by
            intro α xs f g hfl
            induction xs with
            | nil => simp
            | cons a xs ih =>
                simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
                rw [List.zipWith_append (hfl a List.mem_cons_self), List.sum_append,
                  ih (fun b hb => hfl b (List.mem_cons_of_mem a hb))]
          unfold gFunc fphpFuncBlock
          rw [hflat_zw _ _ _ (fun i _ =>
            list_flatMap_length_eq _ _ _ (fun j₁ _ => by simp))]
          apply congrArg List.sum; apply List.map_congr_left; intro i _
          rw [hflat_zw _ _ _ (fun j₁ _ => by simp)]
          have hflat_s : ∀ (js : List (Fin n)) (h : Fin n → List S),
              (js.flatMap h).sum = (js.map fun a => (h a).sum).sum := by
            intro js h
            induction js with
            | nil => simp
            | cons a js ih =>
                rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
          rw [hflat_s]
          have hmul_s : ∀ (xs : List (Fin n)) (c : S) (f : Fin n → S),
              c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
            intro xs c f
            induction xs with
            | nil => simp
            | cons a xs ih =>
                rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
          rw [hmul_s]
          apply congrArg List.sum; apply List.map_congr_left; intro j₁ _
          rw [hmul_s, List.zipWith_map_left, List.zipWith_map_right]
          have hdiag_j : ∀ (js : List (Fin n)),
              (List.zipWith (fun (_ j₂ : Fin n) =>
                (mulAlgCircuits (gTot i) (fphpPrefixProdCircuit R n i j₁)).evalHom ι x *
                  (fphpFuncCircuit R (n + 1) n i j₁ j₂).evalHom ι x) js js).sum =
              (js.map fun j₂ => (gTot i).evalHom ι x *
                ((fphpPrefixProdCircuit R n i j₁).evalHom ι x *
                  (fphpFuncCircuit R (n + 1) n i j₁ j₂).evalHom ι x)).sum := by
            intro js
            induction js with
            | nil => simp
            | cons j₂ js ih =>
                simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
                rw [ih, evalHom_mulAlgCircuits, mul_assoc]
          exact hdiag_j _
        rw [hfunc_sum]
        have hadd : ∀ (xs : List (Fin (n + 1))) (f g : Fin (n + 1) → S),
            (xs.map f).sum + (xs.map g).sum = (xs.map fun i => f i + g i).sum := by
          intro xs f g
          induction xs with
          | nil => simp
          | cons a xs ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [← ih]
              ring
        rw [hadd]
        apply congrArg List.sum; apply List.map_congr_left; intro i _
        rw [← mul_add, ← linearIPS_phpCNF_tot_id n i ι x]
      rw [← horig, hcol_zip]
      let csys := cnfToPolySystem R (phpCNF n)
      have horig_split :
          ((List.finRange csys.length).map fun j =>
            (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom ι x *
              (csys[j.val]'j.isLt).evalHom ι x).sum =
          (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x)
            (π.axMults.take (n + 1))
            (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R))).sum +
          (List.zipWith (fun c d => c.evalHom ι x * d.evalHom ι x) gCol phpInjCircs).sum := by
        rw [list_sum_zipWith_eq π.axMults csys π.axLen (fun c d => c.evalHom ι x * d.evalHom ι x)]
        have hc_split : csys =
            ((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R) ++
            phpInjCircs := by
          simp [csys, cnfToPolySystem, phpCNF, phpInjCircs, List.map_append]
        have hm_split : π.axMults = π.axMults.take (n + 1) ++ gCol := (List.take_append_drop _ _).symm
        have hlen_t : (π.axMults.take (n + 1)).length =
            (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R)).length := by
          simp [π.axLen, cnfToPolySystem, phpCNF]
        conv_lhs => rw [hc_split, hm_split, List.zipWith_append hlen_t, List.sum_append]
      change _ =
        ((List.finRange csys.length).map fun j =>
          (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom ι x *
            (csys[j.val]'j.isLt).evalHom ι x).sum + _
      rw [horig_split, ← htot_and_func]
      ring }

private theorem mem_le_sum_numGates {R : Type} [CommRing R] {n : Nat} {c : AlgCircuit R n} :
    ∀ cs : List (AlgCircuit R n), c ∈ cs → c.numGates ≤ (cs.map AlgCircuit.numGates).sum
  | [], h => nomatch h
  | a :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := mem_le_sum_numGates xs hm; omega

private theorem list_flatMap_length_le_mul {α β : Type} (xs : List α) (g : α → List β) (B : Nat)
    (hg : ∀ a ∈ xs, (g a).length ≤ B) :
    (xs.flatMap g).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hg a List.mem_cons_self
      have hxs := ih (fun u hu => hg u (List.mem_cons_of_mem a hu))
      omega

/-- Polynomial size bound for `linearIPS_phpCNF_to_fphpAxioms`: size `≤ 12 * (n + 2)^4 * π.size`. -/
theorem linearIPS_phpCNF_to_fphpAxioms_size_le {R : Type} [CommRing R] (n : Nat)
    (π : LinearIPSProof R (cnfToPolySystem R (phpCNF n))) :
    (linearIPS_phpCNF_to_fphpAxioms n π).size ≤ 12 * (n + 2) ^ 4 * π.size := by
  have hpi_parts : (List.map (fun i => (π.boolMults i).numGates) (List.finRange ((n + 1) * n))).sum +
      (List.map AlgCircuit.numGates π.axMults).sum + (n + 1) + (n + 1) * n + 1 ≤ π.size := by
    have hax_ge : n + 1 ≤ (cnfToPolySystem R (phpCNF n)).length := by
      simp [cnfToPolySystem, phpCNF]
    change _ ≤ (π.axMults.map AlgCircuit.numGates).sum + sumSubNumGates π.boolMults +
      (cnfToPolySystem R (phpCNF n)).length + (n + 1) * n + 1
    unfold sumSubNumGates
    omega
  have h1_size : 1 ≤ π.size := by omega
  have hdrop : ((π.axMults.drop (n + 1)).map AlgCircuit.numGates).sum ≤
      (π.axMults.map AlgCircuit.numGates).sum := by
    have hsplit : π.axMults.map AlgCircuit.numGates =
        (π.axMults.take (n + 1)).map AlgCircuit.numGates ++
        (π.axMults.drop (n + 1)).map AlgCircuit.numGates := by
      rw [← List.map_append, List.take_append_drop]
    conv_rhs => rw [hsplit]
    rw [List.sum_append]
    exact Nat.le_add_left _ _
  have hgtot_bound : ∀ i : Fin (n + 1),
      (π.axMults[i.val]'(phpCNF_ax_lt π i)).numGates ≤ π.size := fun i => by
    have hle := mem_le_sum_numGates π.axMults (List.getElem_mem (phpCNF_ax_lt π i))
    omega
  have hsum_take : (((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
      π.axMults[i.val]'(phpCNF_ax_lt π i)).map AlgCircuit.numGates).sum ≤ (n + 1) * π.size := by
    rw [List.map_map]
    have hbound : ∀ (xs : List (Fin (n + 1))) (f : Fin (n + 1) → Nat),
        (∀ i ∈ xs, f i ≤ π.size) → (xs.map f).sum ≤ xs.length * π.size := by
      intro xs f hf
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hfa := hf a List.mem_cons_self
          have hxs := ih (fun i hi => hf i (List.mem_cons_of_mem a hi))
          omega
    exact le_trans (hbound (List.finRange (n + 1)) _ (fun i _ => hgtot_bound i)) (by simp)
  have hfunc_bound : ∀ i : Fin (n + 1), ∀ j₁ : Fin n,
      (mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
        (fphpPrefixProdCircuit R n i j₁)).numGates ≤
        π.size + (n + 1) * n + 4 * n + 9 := by
    intro i j₁
    have hm := numGates_mulAlgCircuits_le
      (π.axMults[i.val]'(phpCNF_ax_lt π i))
      (fphpPrefixProdCircuit R n i j₁)
    have h1 := hgtot_bound i
    have h2 := fphpPrefixProdCircuit_numGates_le (R := R) n i j₁
    omega
  have hsum_func : (((List.finRange (n + 1)).flatMap fun i =>
      (List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
          mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
            (fphpPrefixProdCircuit R n i j₁)).map AlgCircuit.numGates).sum ≤
      (n + 1) * n * n * (π.size + (n + 1) * n + 4 * n + 9) := by
    have hlen_f : ((List.finRange (n + 1)).flatMap fun i : Fin (n + 1) =>
        (List.finRange n).flatMap fun j₁ : Fin n =>
          ((List.finRange n).filter fun j₂ : Fin n => decide (j₁.val < j₂.val)).map fun _ =>
            mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
              (fphpPrefixProdCircuit R n i j₁)).length ≤ (n + 1) * n * n := by
      have h1 := list_flatMap_length_le_mul (List.finRange (n + 1))
        (fun i : Fin (n + 1) => (List.finRange n).flatMap fun j₁ : Fin n =>
          ((List.finRange n).filter fun j₂ : Fin n => decide (j₁.val < j₂.val)).map fun _ =>
            mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i)) (fphpPrefixProdCircuit R n i j₁))
        (n * n)
        (fun i _ => by
          have h2 := list_flatMap_length_le_mul (List.finRange n)
            (fun j₁ : Fin n =>
              ((List.finRange n).filter fun j₂ : Fin n => decide (j₁.val < j₂.val)).map fun _ =>
                mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i)) (fphpPrefixProdCircuit R n i j₁))
            n
            (fun j₁ _ => by
              simp only [List.length_map]
              exact le_trans (List.length_filter_le _ _) (by simp))
          simpa [List.length_finRange] using h2)
      simp only [List.length_finRange] at h1
      simpa [Nat.mul_assoc] using h1
    have hbound_mem : ∀ c ∈ ((List.finRange (n + 1)).flatMap fun i : Fin (n + 1) =>
        (List.finRange n).flatMap fun j₁ : Fin n =>
          ((List.finRange n).filter fun j₂ : Fin n => decide (j₁.val < j₂.val)).map fun _ =>
            mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
              (fphpPrefixProdCircuit R n i j₁)),
        c.numGates ≤ π.size + (n + 1) * n + 4 * n + 9 := by
      intro c hc
      obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc
      obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      exact hfunc_bound i j₁
    have hlist_le : ∀ (cs : List (AlgCircuit R ((n + 1) * n))) (B : Nat),
        (∀ c ∈ cs, c.numGates ≤ B) → (cs.map AlgCircuit.numGates).sum ≤ cs.length * B := by
      intro cs B hB
      induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hB c List.mem_cons_self
          have := ih (fun u hu => hB u (List.mem_cons_of_mem c hu))
          omega
    exact le_trans (hlist_le _ _ hbound_mem) (Nat.mul_le_mul_right _ hlen_f)
  have hlen_fphp : (fphpAxioms R (n + 1) n).length ≤ (n + 2) ^ 4 := by
    unfold fphpAxioms fphpPigeonBlock fphpColBlock fphpFuncBlock
    simp only [List.length_append, List.length_map, List.length_finRange]
    have hfunc_len : ((List.finRange (n + 1)).flatMap fun i : Fin (n + 1) =>
        (List.finRange n).flatMap fun j₁ : Fin n =>
          ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
            fphpFuncCircuit R (n + 1) n i j₁ j₂).length ≤ (n + 1) * n * n := by
      have hb := list_flatMap_length_le_mul (List.finRange (n + 1))
        (fun i : Fin (n + 1) => (List.finRange n).flatMap fun j₁ : Fin n =>
          ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
            fphpFuncCircuit R (n + 1) n i j₁ j₂)
        (n * n)
        (fun i _ => by
          have hb2 := list_flatMap_length_le_mul (List.finRange n)
            (fun j₁ : Fin n =>
              ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
                fphpFuncCircuit R (n + 1) n i j₁ j₂)
            n
            (fun _ _ => by simp only [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp))
          simpa [List.length_finRange] using hb2)
      simp only [List.length_finRange] at hb
      simpa [Nat.mul_assoc] using hb
    have hcol_le : ((List.finRange (n + 1)).flatMap fun i₁ : Fin (n + 1) =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun j => fphpColCircuit R (n + 1) n i₁ i₂ j).length ≤
        (n + 1) * (n + 1) * n := by
      have hb := list_flatMap_length_le_mul (List.finRange (n + 1))
        (fun i₁ : Fin (n + 1) =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j => fphpColCircuit R (n + 1) n i₁ i₂ j)
        ((n + 1) * n)
        (fun i₁ _ => by
          have hb2 := list_flatMap_length_le_mul
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val))
            (fun i₂ => (List.finRange n).map fun j => fphpColCircuit R (n + 1) n i₁ i₂ j)
            n
            (fun _ _ => by simp)
          exact le_trans hb2 (Nat.mul_le_mul_right n (le_trans (List.length_filter_le _ _) (by simp))))
      simp only [List.length_finRange] at hb
      simpa [Nat.mul_assoc] using hb
    have hpoly : (n + 1) + (n + 1) * (n + 1) * n + (n + 1) * n * n ≤ (n + 2) ^ 4 := by
      nlinarith
    omega
  have hbound_prod : (n + 1) * n * n * (π.size + (n + 1) * n + 4 * n + 9) ≤
      10 * (n + 2) ^ 4 * π.size := by
    have h1 : (n + 1) * n * n ≤ (n + 2) ^ 3 := by nlinarith
    have hpow34 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by nlinarith
    have h2 : (n + 1) * n + 4 * n + 9 ≤ 6 * π.size := by omega
    calc (n + 1) * n * n * (π.size + (n + 1) * n + 4 * n + 9)
        ≤ (n + 2) ^ 4 * (π.size + 6 * π.size) := by
            apply Nat.mul_le_mul (le_trans h1 hpow34)
            omega
      _ ≤ (n + 2) ^ 4 * (10 * π.size) := by
            apply Nat.mul_le_mul_left
            omega
      _ = 10 * (n + 2) ^ 4 * π.size := by ring
  have htake_le : (((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
      π.axMults[i.val]'(phpCNF_ax_lt π i)).map AlgCircuit.numGates).sum ≤ (n + 2) * π.size :=
    le_trans hsum_take (Nat.mul_le_mul_right π.size (by omega))
  have hrest_le : (n + 2) * π.size + π.size + (n + 2) ^ 4 + (n + 1) * n + 1 ≤
      2 * (n + 2) ^ 4 * π.size := by
    have hsq1 : n + 3 ≤ (n + 2) ^ 2 := by nlinarith
    have hsq2 : (n + 1) * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
    have h4 : 2 * (n + 2) ^ 2 ≤ (n + 2) ^ 4 := by
      have hge4 : 2 ≤ (n + 2) ^ 2 := by nlinarith
      calc 2 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hge4
        _ = (n + 2) ^ 4 := by ring
    have ha : (n + 2) * π.size + π.size ≤ (n + 2) ^ 2 * π.size := by
      calc (n + 2) * π.size + π.size = (n + 3) * π.size := by ring
        _ ≤ (n + 2) ^ 2 * π.size := Nat.mul_le_mul_right π.size hsq1
    have hb : (n + 2) ^ 4 ≤ (n + 2) ^ 4 * π.size := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((n + 2) ^ 4) h1_size
    have hc : (n + 1) * n + 1 ≤ (n + 2) ^ 2 * π.size :=
      le_trans hsq2 (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((n + 2) ^ 2) h1_size)
    calc (n + 2) * π.size + π.size + (n + 2) ^ 4 + (n + 1) * n + 1
        = ((n + 2) * π.size + π.size) + (n + 2) ^ 4 + ((n + 1) * n + 1) := by ring
      _ ≤ (n + 2) ^ 2 * π.size + (n + 2) ^ 4 * π.size + (n + 2) ^ 2 * π.size :=
          Nat.add_le_add (Nat.add_le_add ha hb) hc
      _ = 2 * (n + 2) ^ 2 * π.size + (n + 2) ^ 4 * π.size := by ring
      _ ≤ (n + 2) ^ 4 * π.size + (n + 2) ^ 4 * π.size :=
          Nat.add_le_add_right (Nat.mul_le_mul_right π.size h4) _
      _ = 2 * (n + 2) ^ 4 * π.size := by ring
  conv_lhs =>
    unfold linearIPS_phpCNF_to_fphpAxioms LinearIPSProof.size sumSubNumGates
    simp only [List.map_append, List.sum_append]
  have hsum_mid : (List.map (fun i => (π.boolMults i).numGates) (List.finRange ((n + 1) * n))).sum +
      (List.map AlgCircuit.numGates (π.axMults.drop (n + 1))).sum + 1 ≤ π.size := by
    omega
  calc (List.map AlgCircuit.numGates (List.map (fun i : Fin (n + 1) =>
          π.axMults[i.val]'(phpCNF_ax_lt π i)) (List.finRange (n + 1)))).sum +
        (List.map AlgCircuit.numGates (π.axMults.drop (n + 1))).sum +
        (List.map AlgCircuit.numGates ((List.finRange (n + 1)).flatMap fun i =>
          (List.finRange n).flatMap fun j₁ =>
            ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
              mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
                (fphpPrefixProdCircuit R n i j₁))).sum +
        (List.map (fun v => (π.boolMults v).numGates) (List.finRange ((n + 1) * n))).sum +
        (fphpAxioms R (n + 1) n).length + (n + 1) * n + 1
      = (List.map AlgCircuit.numGates (List.map (fun i : Fin (n + 1) =>
          π.axMults[i.val]'(phpCNF_ax_lt π i)) (List.finRange (n + 1)))).sum +
        ((List.map (fun v => (π.boolMults v).numGates) (List.finRange ((n + 1) * n))).sum +
          (List.map AlgCircuit.numGates (π.axMults.drop (n + 1))).sum + 1) +
        (fphpAxioms R (n + 1) n).length + (n + 1) * n +
        (List.map AlgCircuit.numGates ((List.finRange (n + 1)).flatMap fun i =>
          (List.finRange n).flatMap fun j₁ =>
            ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
              mulAlgCircuits (π.axMults[i.val]'(phpCNF_ax_lt π i))
                (fphpPrefixProdCircuit R n i j₁))).sum := by ring
    _ ≤ ((n + 2) * π.size + π.size + (n + 2) ^ 4 + (n + 1) * n + 1) +
          (n + 1) * n * n * (π.size + (n + 1) * n + 4 * n + 9) := by
          omega
    _ ≤ 2 * (n + 2) ^ 4 * π.size + 10 * (n + 2) ^ 4 * π.size :=
          Nat.add_le_add hrest_le hbound_prod
    _ = 12 * (n + 2) ^ 4 * π.size := by ring

end PNP.PolynomialCalculusPHP
