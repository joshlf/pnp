/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FunctionalLowerBoundMethodIPS

/-!
# Unconditional Exponential Subset-Sum Lower Bounds for `ROABP-IPS_LIN` and `ΣΠΣ-IPS_LIN`

This module implements the **Forbes–Shpilka–Tzameret–Wigderson (`FSTW`) Subset-Sum Lower Bound
Program**, combining the FSTW Functional Lower Bound Method (`PNP.FunctionalLowerBoundMethodIPS`)
with Nisan evaluation-dimension rank arguments (`PNP.ROABPAndEvalDimensionCore`) to obtain
unconditional exponential refutation-size lower bounds for both Read-Once Oblivious Algebraic
Branching Program `IPS_LIN` (`ROABP-IPS_LIN`) and bounded- and unbounded-degree Depth-3 `ΣΠΣ-IPS_LIN`:

1. **Concrete Boolean-Nonvanishing Subset-Sum Axioms (`Section 1`):**
   - `binarySubsetSumAxiom F n`: `1 + ∑_{i < n} 2^i x_i = 0`, an explicit `O(n)`-gate axiom
     nonvanishing over `{0, 1}^n` in `ℚ`.
   - `pairInnerProdAxiom F m`: bipartite `1 + ∑_{i < m} x_i y_i = 0`, an explicit `O(m)`-gate
     axiom over `2 * m` variables whose Boolean functional inverse has full evaluation-matrix rank
     `2 ^ m` over `ℚ`.
   - `subsetSumUnivAxiom F n`: universal subset-sum / planted-matching polynomial
     `1 + ∑_{i < j < n} z_{i,j} x_i x_j = 0` over `N = n + n * n` variables. Over `{0, 1}^N`,
     it only attains small integer values `{1, ..., 1 + n(n-1)/2}`, permitting a polynomial-size
     general `IPS_LIN` refutation (`PNP.RestrictedVsGeneralIPSSeparations`), while remaining hard
     for every restricted `IPS_LIN` model studied here.

2. **Cauchy Nonsingularity & Exact Möbius Rank Transfer (`Section 2`):**
   - Proves `cauchyMatrix_det_ne_zero` over every `[Field F]` by elementary row/column elimination,
     showing that every `n × n` Cauchy matrix `(a i + b j)⁻¹` with injective `a, b` and nonzero
     denominators is invertible (`rank = n`).
   - Proves the exact alternating harmonic subset-sum identity (`finsetAltHarmonicSum_zero`):
     `∑_{B ⊆ I} (-1)^|B| / (|B| + 1) = 1 / (|I| + 1)` over `ℚ`, yielding the Möbius congruence
     factorization `evalMatrix ... (invBoolPoly (pairInnerProdAxiom ℚ m)) = Z * D * Zᵀ` with
     invertible diagonal `D` and full rank `2 ^ m` (`evalMatrix_pairInnerProd_invBool_rank_eq`).

3. **Exponential `ROABP-IPS_LIN` & Bounded-Degree `ΣΠΣ-IPS_LIN` Lower Bounds (`Section 3`):**
   - `binarySubsetSum_roabp_ips_exp_lb`: every `ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]` under
     **any** variable ordering has size at least `2 ^ (n / 2)` (via Cauchy nonsingularity).
   - `pairInnerProd_roabp_ips_exp_lb`: `2 ^ m` lower bound under the bipartite cut ordering.
   - `subsetSumUniv_roabp_ips_exp_lb` & `subsetSumUniv_fixedOrder_roabp_ips_exp_lb`: by filtering the
     sorted `x`-variable positions in `π`'s arbitrary ordering `σ` and planting a balanced matching
     in `z_{u,v}`, every `ROABPIPSProof ℚ [subsetSumUnivAxiom ℚ n]` satisfies `2 ^ (n / 2) ≤ π.size`.
   - `subsetSumUniv_depth3_ips_exp_lb`: every product-degree-`d` `Depth3SPSIPSProof` of
     `subsetSumUnivAxiom ℚ n` satisfies `2 ^ (n / 2) ≤ π.size * 2 ^ d`.

4. **Unbounded-Degree Multilinear `ΣΠΣ-IPS_LIN` Exponential Lower Bound (`Section 4`):**
   - Formalizes the exact Chebyshev-style counting bound over all `2 ^ (10 * k)` bipartitions
     `χ : Fin (10 * k) → Bool` (`goodBipartitions_card_ge`: for `k ≥ 5`, at least half of all
     bipartitions have `|L|, |R| ≥ 4 * k`) together with the disjoint-support expectation bound
     for `∑_χ 2 ^ mixedFactorCount` (`multilinear_mixed_sum_le`: `(2 - 2^{1-s})^2 ≤ (3/2)^s`),
     establishing `2 ^ (n / 10) ≤ 2 * π.size` for every unbounded-degree multilinear
     `Depth3SPSIPSProof ℚ [subsetSumUnivAxiom ℚ n]` (`n ≥ 50`).

## Literature Context
Follows Forbes–Shpilka–Tzameret–Wigderson (*CCC 2016* / *Theory of Computing* 17(10):1–88, 2021,
`ECCC TR16-098`, §4–§5), building on Nisan (*STOC 1991*), Grochow–Pitassi (*J. ACM* 65(6), 2018),
and Raz–Yehudayoff (*Computational Complexity* 2009), atop `PNP.FunctionalLowerBoundMethodIPS` and
`PNP.ROABPAndEvalDimensionCore` (with algebraic circuit context from Limaye–Srinivasan–Tavenas,
*FOCS 2021*, and `cslib-frontier` `Computability/Circuit/Arithmetic/ROABP*`).
-/

namespace PNP.SubsetSumROABPIPSLowerBound

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.ROABPAndEvalDimension
open PNP.FunctionalLowerBoundMethodIPS

/-! ## Section 1: Explicit Subset-Sum & Pairwise-Inner-Product Axioms -/

private def emitBaseXVars {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (Fin n) → AlgBuilder R n
  | [] => b
  | v :: vs => emitBaseXVars (b.emitVar v).1 vs

private theorem emitBaseXVars_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    let b₀ := emitBaseXVars (AlgBuilder.init R n) (List.finRange n)
    b₀.Seeded ∧ b₀.gates.length = 3 + n ∧
    ∀ v : Fin n, b₀.evalWire ι x (3 + v.val) = x v := by
  have hgen : ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      b.IsPrefix (emitBaseXVars b vs) ∧
      (emitBaseXVars b vs).gates.length = b.gates.length + vs.length ∧
      ∀ (k : Nat) (hk : k < vs.length),
        (emitBaseXVars b vs).evalWire ι x (b.gates.length + k) = x (vs[k]'hk) := by
    intro vs
    induction vs with
    | nil => intro b; exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hk => nomatch hk⟩
    | cons v vs ih =>
        intro b
        dsimp only [emitBaseXVars]
        have hv := b.emitVar_spec v ι x
        have hih := ih (b.emitVar v).1
        refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
          fun k hk => ?_⟩
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact (hih.1.evalWire_eq hv.2.2.1 ι x).trans hv.2.2.2.1
        | succ k' =>
            have hk' : k' < vs.length := by simp only [List.length_cons] at hk; omega
            have heq : b.gates.length + (k' + 1) = (b.emitVar v).1.gates.length + k' := by
              rw [hv.2.1]; omega
            rw [heq]; exact hih.2.2 k' hk'
  have hinit := AlgBuilder.init_seeded R n
  have hg := hgen (List.finRange n) (AlgBuilder.init R n)
  refine ⟨hinit.1.mono hg.1, by rw [hg.2.1, hinit.2, List.length_finRange], fun v => ?_⟩
  have hlt : v.val < (List.finRange n).length := by rw [List.length_finRange]; exact v.isLt
  have he := hg.2.2 v.val hlt
  rw [hinit.2, List.getElem_finRange] at he
  exact he

private def emitBinarySum {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n) :
    List (Fin n) → AlgBuilder R n × Nat
  | [] => (b, 1)
  | i :: is =>
      let rest := emitBinarySum b is
      let sc := rest.1.emitConst ((2 : R) ^ i.val)
      let sm := sc.1.emitMul sc.2 (3 + i.val)
      sm.1.emitAdd sm.2 rest.2

private theorem emitBinarySum_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (is : List (Fin n)) {b : AlgBuilder R n},
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v) →
      let res := emitBinarySum b is
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * is.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 =
        1 + (is.map fun i => (2 : S) ^ i.val * x i).sum := by
  intro is
  induction is with
  | nil =>
      intro b hs h3n _
      dsimp only [emitBinarySum]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega, ?_⟩
      simp [hb.2.2.1]
  | cons i is ih =>
      intro b hs h3n hbase
      dsimp only [emitBinarySum]
      have hih := ih hs h3n hbase
      let rest := emitBinarySum b is
      have hsc := rest.1.emitConst_spec ((2 : R) ^ i.val) ι x
      let sc := rest.1.emitConst ((2 : R) ^ i.val)
      have hsm := sc.1.emitMul_spec sc.2 (3 + i.val) ι x
      let sm := sc.1.emitMul sc.2 (3 + i.val)
      have hsa := sm.1.emitAdd_spec sm.2 rest.2 ι x
      let sa := sm.1.emitAdd sm.2 rest.2
      refine ⟨hih.1.trans (hsc.1.trans (hsm.1.trans hsa.1)), ?_, hsa.2.2.1, ?_⟩
      · calc sa.1.gates.length
            = sm.1.gates.length + 1 := hsa.2.1
          _ = sc.1.gates.length + 2 := by rw [hsm.2.1]
          _ = rest.1.gates.length + 3 := by rw [hsc.2.1]
          _ ≤ (b.gates.length + 3 * is.length) + 3 := Nat.add_le_add_right hih.2.1 3
          _ = b.gates.length + 3 * (i :: is).length := by rw [List.length_cons]; ring
      · rw [hsa.2.2.2.1, hsm.2.2.2.1, hsc.2.2.2.1,
          hsc.1.evalWire_eq (Nat.lt_of_lt_of_le (by omega) hih.1.length_le),
          hih.1.evalWire_eq (by omega), hbase i,
          (hsc.1.trans hsm.1).evalWire_eq hih.2.2.1, hih.2.2.2]
        simp only [List.map_cons, List.sum_cons, map_pow, map_ofNat]
        ring

/-- **Binary Subset-Sum Axiom (`binarySubsetSumAxiom F n`):**
Explicit straight-line circuit computing `1 + ∑_{i < n} 2^i x_i` over `n` variables. -/
def binarySubsetSumAxiom (F : Type) [CommRing F] (n : Nat) : AlgCircuit F n :=
  let b₀ := emitBaseXVars (AlgBuilder.init F n) (List.finRange n)
  let sg := emitBinarySum b₀ (List.finRange n)
  sg.1.toCircuit sg.2

/-- Exact algebraic evaluation of `binarySubsetSumAxiom`. -/
theorem binarySubsetSumAxiom_evalHom {F S : Type} [CommRing F] [CommRing S] (n : Nat)
    (ι : F →+* S) (x : Fin n → S) :
    (binarySubsetSumAxiom F n).evalHom ι x = 1 + ∑ i : Fin n, (2 : S) ^ i.val * x i := by
  have hb₀ := emitBaseXVars_spec (R := F) (n := n) ι x
  let b₀ := emitBaseXVars (AlgBuilder.init F n) (List.finRange n)
  have hsg := emitBinarySum_spec ι x (List.finRange n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold binarySubsetSumAxiom
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit, hsg.2.2.2]
  congr 1

/-- Linear gate size bound for `binarySubsetSumAxiom`. -/
theorem binarySubsetSumAxiom_size_le (F : Type) [CommRing F] (n : Nat) :
    (binarySubsetSumAxiom F n).size ≤ 4 * n + 6 := by
  have hb₀ := emitBaseXVars_spec (R := F) (n := n) (RingHom.id F) (fun _ => 0)
  let b₀ := emitBaseXVars (AlgBuilder.init F n) (List.finRange n)
  have hsg := emitBinarySum_spec (RingHom.id F) (fun _ => (0 : F))
    (List.finRange n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold binarySubsetSumAxiom AlgCircuit.size AlgBuilder.toCircuit
  dsimp only
  have h1 := hsg.2.1
  rw [hb₀.2.1, List.length_finRange] at h1
  omega

/-- Over `ℚ`, `binarySubsetSumAxiom ℚ n` is strictly positive (`≥ 1`) on `{0, 1}^n`, hence
nonvanishing. -/
theorem binarySubsetSumAxiom_nonvan_rat (n : Nat) (a : Fin n → Bool) :
    (binarySubsetSumAxiom ℚ n).eval (boolVec a) ≠ 0 := by
  change (binarySubsetSumAxiom ℚ n).evalHom (RingHom.id ℚ) (boolVec a) ≠ 0
  rw [binarySubsetSumAxiom_evalHom]
  have hnn : 0 ≤ ∑ i : Fin n, (2 : ℚ) ^ i.val * boolVec (F := ℚ) a i := by
    apply Finset.sum_nonneg
    intro i _
    cases a i <;> simp [boolVec] <;> positivity
  linarith

private def emitPairIP {R : Type} {m : Nat} (b : AlgBuilder R (2 * m)) :
    List (Fin m) → AlgBuilder R (2 * m) × Nat
  | [] => (b, 1)
  | i :: is =>
      let rest := emitPairIP b is
      let sm := rest.1.emitMul (3 + i.val) (3 + (m + i.val))
      sm.1.emitAdd sm.2 rest.2

private theorem emitPairIP_spec {R S : Type} [CommRing R] [CommRing S] {m : Nat}
    (ι : R →+* S) (x : Fin (2 * m) → S) :
    ∀ (is : List (Fin m)) {b : AlgBuilder R (2 * m)},
      b.Seeded → 3 + (2 * m) ≤ b.gates.length →
      (∀ v : Fin (2 * m), b.evalWire ι x (3 + v.val) = x v) →
      let res := emitPairIP b is
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 2 * is.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 =
        1 + (is.map fun i =>
          x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩).sum := by
  intro is
  induction is with
  | nil =>
      intro b hs h3n _
      dsimp only [emitPairIP]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega, ?_⟩
      simp [hb.2.2.1]
  | cons i is ih =>
      intro b hs h3n hbase
      dsimp only [emitPairIP]
      have hih := ih hs h3n hbase
      let rest := emitPairIP b is
      have hsm := rest.1.emitMul_spec (3 + i.val) (3 + (m + i.val)) ι x
      let sm := rest.1.emitMul (3 + i.val) (3 + (m + i.val))
      have hsa := sm.1.emitAdd_spec sm.2 rest.2 ι x
      let sa := sm.1.emitAdd sm.2 rest.2
      refine ⟨hih.1.trans (hsm.1.trans hsa.1), ?_, hsa.2.2.1, ?_⟩
      · calc sa.1.gates.length
            = sm.1.gates.length + 1 := hsa.2.1
          _ = rest.1.gates.length + 2 := by rw [hsm.2.1]
          _ ≤ (b.gates.length + 2 * is.length) + 2 := Nat.add_le_add_right hih.2.1 2
          _ = b.gates.length + 2 * (i :: is).length := by rw [List.length_cons]; ring
      · have h1 := hbase ⟨i.val, by omega⟩
        have h2 := hbase ⟨m + i.val, by omega⟩
        dsimp only at h1 h2
        rw [hsa.2.2.2.1, hsm.2.2.2.1,
          hih.1.evalWire_eq (by omega), h1,
          hih.1.evalWire_eq (by omega), h2,
          hsm.1.evalWire_eq hih.2.2.1, hih.2.2.2]
        simp only [List.map_cons, List.sum_cons]
        ring

/-- **Bipartite Pairwise Inner-Product Axiom (`pairInnerProdAxiom F m`):**
Explicit straight-line circuit over `2 * m` variables computing `1 + ∑_{i < m} x_i y_i`, where
`x_i` sits at index `i` (`< m`) and `y_i` sits at index `m + i`. -/
def pairInnerProdAxiom (F : Type) [CommRing F] (m : Nat) : AlgCircuit F (2 * m) :=
  let b₀ := emitBaseXVars (AlgBuilder.init F (2 * m)) (List.finRange (2 * m))
  let sg := emitPairIP b₀ (List.finRange m)
  sg.1.toCircuit sg.2

/-- Exact algebraic evaluation of `pairInnerProdAxiom`. -/
theorem pairInnerProdAxiom_evalHom {F S : Type} [CommRing F] [CommRing S] (m : Nat)
    (ι : F →+* S) (x : Fin (2 * m) → S) :
    (pairInnerProdAxiom F m).evalHom ι x =
      1 + ∑ i : Fin m, x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩ := by
  have hb₀ := emitBaseXVars_spec (R := F) (n := 2 * m) ι x
  let b₀ := emitBaseXVars (AlgBuilder.init F (2 * m)) (List.finRange (2 * m))
  have hsg := emitPairIP_spec ι x (List.finRange m) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold pairInnerProdAxiom
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit, hsg.2.2.2]
  congr 1

/-- Linear gate size bound for `pairInnerProdAxiom`. -/
theorem pairInnerProdAxiom_size_le (F : Type) [CommRing F] (m : Nat) :
    (pairInnerProdAxiom F m).size ≤ 4 * m + 6 := by
  have hb₀ := emitBaseXVars_spec (R := F) (n := 2 * m) (RingHom.id F) (fun _ => 0)
  let b₀ := emitBaseXVars (AlgBuilder.init F (2 * m)) (List.finRange (2 * m))
  have hsg := emitPairIP_spec (RingHom.id F) (fun _ => (0 : F))
    (List.finRange m) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold pairInnerProdAxiom AlgCircuit.size AlgBuilder.toCircuit
  dsimp only
  have h1 := hsg.2.1
  rw [hb₀.2.1, List.length_finRange] at h1
  omega

/-- Over `ℚ`, `pairInnerProdAxiom ℚ m` is strictly positive (`≥ 1`) on `{0, 1}^{2 * m}`. -/
theorem pairInnerProdAxiom_nonvan_rat (m : Nat) (a : Fin (2 * m) → Bool) :
    (pairInnerProdAxiom ℚ m).eval (boolVec a) ≠ 0 := by
  change (pairInnerProdAxiom ℚ m).evalHom (RingHom.id ℚ) (boolVec a) ≠ 0
  rw [pairInnerProdAxiom_evalHom]
  have hnn : 0 ≤ ∑ i : Fin m,
      boolVec (F := ℚ) a ⟨i.val, by omega⟩ * boolVec (F := ℚ) a ⟨m + i.val, by omega⟩ := by
    apply Finset.sum_nonneg
    intro i _
    simp only [boolVec]
    split_ifs <;> norm_num
  linarith

/-- List of all strictly ordered variable pairs `(i, j)` (`i.val < j.val`) in `Fin n`. -/
def strictPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

private theorem strictPairs_nodup (n : Nat) : (strictPairs n).Nodup := by
  unfold strictPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ =>
    (List.Nodup.filter _ (List.nodup_finRange n)).map fun _ _ h => (Prod.ext_iff.mp h).2, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab p hp1 hp2
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hp1 hp2
  rcases hp1 with ⟨j1, _, rfl⟩
  rcases hp2 with ⟨j2, _, hpeq⟩
  let fr := List.finRange n
  have hfr : fr[a]'(by simpa [fr] using ha) = fr[b]'(by simpa [fr] using hb) :=
    ((Prod.ext_iff.mp hpeq).1).symm
  simp only [fr, List.getElem_finRange] at hfr
  have := congrArg Fin.val hfr
  dsimp at this
  omega

/-- Wire index of selector variable `z_{p.1, p.2}` inside `Fin (n + n * n)`. -/
def pairZVar {n : Nat} (p : Fin n × Fin n) : Fin (n + n * n) :=
  ⟨n + (p.1.val * n + p.2.val), by
    have hmul : p.1.val * n + p.2.val < n * n := by
      calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n p.1.isLt
    omega⟩

private theorem pairZVar_inj {n : Nat} : Function.Injective (pairZVar (n := n)) := by
  intro p q hpq
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  have hv : n * p.1.val + p.2.val = n * q.1.val + q.2.val := by
    have h := congrArg Fin.val hpq
    simp only [pairZVar] at h
    rw [Nat.mul_comm p.1.val n, Nat.mul_comm q.1.val n] at h
    omega
  have h1 : p.1.val = q.1.val := by
    have hq := congrArg (· / n) hv
    rw [Nat.mul_add_div hn _ _, Nat.mul_add_div hn _ _,
      Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at hq
    omega
  have h2 : p.2.val = q.2.val := by
    have hm := congrArg (· % n) hv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at hm
    exact hm
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private def emitUnivSum {R : Type} {n : Nat} (b : AlgBuilder R (n + n * n)) :
    List (Fin n × Fin n) → AlgBuilder R (n + n * n) × Nat
  | [] => (b, 1)
  | p :: ps =>
      let rest := emitUnivSum b ps
      let sm1 := rest.1.emitMul (3 + p.1.val) (3 + p.2.val)
      let sm2 := sm1.1.emitMul sm1.2 (3 + (pairZVar p).val)
      sm2.1.emitAdd sm2.2 rest.2

private theorem emitUnivSum_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin (n + n * n) → S) :
    ∀ (ps : List (Fin n × Fin n)) {b : AlgBuilder R (n + n * n)},
      b.Seeded → 3 + (n + n * n) ≤ b.gates.length →
      (∀ v : Fin (n + n * n), b.evalWire ι x (3 + v.val) = x v) →
      let res := emitUnivSum b ps
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * ps.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 =
        1 + (ps.map fun p =>
          x (pairZVar p) * x ⟨p.1.val, by omega⟩ * x ⟨p.2.val, by omega⟩).sum := by
  intro ps
  induction ps with
  | nil =>
      intro b hs h3n _
      dsimp only [emitUnivSum]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega, ?_⟩
      simp [hb.2.2.1]
  | cons p ps ih =>
      intro b hs h3n hbase
      dsimp only [emitUnivSum]
      have hih := ih hs h3n hbase
      let rest := emitUnivSum b ps
      have hsm1 := rest.1.emitMul_spec (3 + p.1.val) (3 + p.2.val) ι x
      let sm1 := rest.1.emitMul (3 + p.1.val) (3 + p.2.val)
      have hsm2 := sm1.1.emitMul_spec sm1.2 (3 + (pairZVar p).val) ι x
      let sm2 := sm1.1.emitMul sm1.2 (3 + (pairZVar p).val)
      have hsa := sm2.1.emitAdd_spec sm2.2 rest.2 ι x
      let sa := sm2.1.emitAdd sm2.2 rest.2
      refine ⟨hih.1.trans (hsm1.1.trans (hsm2.1.trans hsa.1)), ?_, hsa.2.2.1, ?_⟩
      · calc sa.1.gates.length
            = sm2.1.gates.length + 1 := hsa.2.1
          _ = sm1.1.gates.length + 2 := by rw [hsm2.2.1]
          _ = rest.1.gates.length + 3 := by rw [hsm1.2.1]
          _ ≤ (b.gates.length + 3 * ps.length) + 3 := Nat.add_le_add_right hih.2.1 3
          _ = b.gates.length + 3 * (p :: ps).length := by rw [List.length_cons]; ring
      · have hp1 := hbase ⟨p.1.val, by omega⟩
        have hp2 := hbase ⟨p.2.val, by omega⟩
        have hpz := hbase (pairZVar p)
        dsimp only at hp1 hp2
        rw [hsa.2.2.2.1, hsm2.2.2.2.1, hsm1.2.2.2.1,
          hih.1.evalWire_eq (by omega), hp1,
          hih.1.evalWire_eq (by omega), hp2,
          (hih.1.trans hsm1.1).evalWire_eq (by have := hih.1.length_le; have := hsm1.1.length_le; omega),
          hpz,
          (hsm1.1.trans hsm2.1).evalWire_eq hih.2.2.1, hih.2.2.2]
        simp only [List.map_cons, List.sum_cons]
        ring

/-- **Universal Subset-Sum Axiom (`subsetSumUnivAxiom F n`):**
Explicit straight-line circuit over `n + n * n` variables computing
`1 + ∑_{i < j < n} z_{i,j} x_i x_j`, where `x_i` occupies index `i` and selector `z_{i,j}`
occupies index `n + i * n + j`. -/
def subsetSumUnivAxiom (F : Type) [CommRing F] (n : Nat) : AlgCircuit F (n + n * n) :=
  let b₀ := emitBaseXVars (AlgBuilder.init F (n + n * n)) (List.finRange (n + n * n))
  let sg := emitUnivSum b₀ (strictPairs n)
  sg.1.toCircuit sg.2

/-- Exact algebraic evaluation of `subsetSumUnivAxiom`. -/
theorem subsetSumUnivAxiom_evalHom {F S : Type} [CommRing F] [CommRing S] (n : Nat)
    (ι : F →+* S) (x : Fin (n + n * n) → S) :
    (subsetSumUnivAxiom F n).evalHom ι x =
      1 + ((strictPairs n).map fun p =>
        x (pairZVar p) * x ⟨p.1.val, by omega⟩ * x ⟨p.2.val, by omega⟩).sum := by
  have hb₀ := emitBaseXVars_spec (R := F) (n := n + n * n) ι x
  let b₀ := emitBaseXVars (AlgBuilder.init F (n + n * n)) (List.finRange (n + n * n))
  have hsg := emitUnivSum_spec ι x (strictPairs n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold subsetSumUnivAxiom
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit, hsg.2.2.2]

/-- Polynomial gate size bound for `subsetSumUnivAxiom`: `≤ 4 * n * n + n + 6`. -/
theorem subsetSumUnivAxiom_size_le (F : Type) [CommRing F] (n : Nat) :
    (subsetSumUnivAxiom F n).size ≤ 4 * (n * n) + n + 6 := by
  have hlen : (strictPairs n).length ≤ n * n := by
    unfold strictPairs
    have hmap : ∀ xs : List (Fin n),
        (xs.flatMap fun i =>
          ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).length ≤
          xs.length * n := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          have hf : ((List.finRange n).filter fun j => decide (i.val < j.val)).length ≤ n := by
            have := List.length_filter_le (fun j : Fin n => decide (i.val < j.val)) (List.finRange n)
            rwa [List.length_finRange] at this
          calc ((List.finRange n).filter fun j => decide (i.val < j.val)).length + _
              ≤ n + xs.length * n := Nat.add_le_add hf ih
            _ = (xs.length + 1) * n := by ring
    have := hmap (List.finRange n)
    rwa [List.length_finRange] at this
  have hb₀ := emitBaseXVars_spec (R := F) (n := n + n * n) (RingHom.id F) (fun _ => 0)
  let b₀ := emitBaseXVars (AlgBuilder.init F (n + n * n)) (List.finRange (n + n * n))
  have hsg := emitUnivSum_spec (RingHom.id F) (fun _ => (0 : F))
    (strictPairs n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold subsetSumUnivAxiom AlgCircuit.size AlgBuilder.toCircuit
  dsimp only
  have h1 := hsg.2.1
  rw [hb₀.2.1] at h1
  omega

/-- Over `ℚ`, `subsetSumUnivAxiom ℚ n` is strictly positive (`≥ 1`) on `{0, 1}^{n + n * n}`. -/
theorem subsetSumUnivAxiom_nonvan_rat (n : Nat) (a : Fin (n + n * n) → Bool) :
    (subsetSumUnivAxiom ℚ n).eval (boolVec a) ≠ 0 := by
  change (subsetSumUnivAxiom ℚ n).evalHom (RingHom.id ℚ) (boolVec a) ≠ 0
  rw [subsetSumUnivAxiom_evalHom]
  have hnn : 0 ≤ ((strictPairs n).map fun p =>
      boolVec (F := ℚ) a (pairZVar p) *
      boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
      boolVec (F := ℚ) a ⟨p.2.val, by omega⟩).sum := by
    apply List.sum_nonneg
    intro s hs
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    simp only [boolVec]
    split_ifs <;> norm_num
  linarith

/-! ## Section 2: Cauchy Matrix Nonsingularity & Möbius Rank Factorization -/

/-- Cauchy matrix `(a i + b j)⁻¹` on `Fin N × Fin N` over a field `F`. -/
def cauchyMatrix {N : Nat} {F : Type} [Field F] (a b : Fin N → F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j => (a i + b j)⁻¹

/-- **Cauchy Matrix Nonsingularity (`cauchyMatrix_det_ne_zero`):**
Over any field `F`, if `a, b : Fin N → F` are injective and `a i + b j ≠ 0` for all `i, j`, then
`(cauchyMatrix a b).det ≠ 0` and `(cauchyMatrix a b).rank = N`. -/
theorem cauchyMatrix_det_ne_zero {F : Type} [Field F] :
    ∀ {N : Nat} (a b : Fin N → F),
      Function.Injective a → Function.Injective b → (∀ i j, a i + b j ≠ 0) →
      (cauchyMatrix a b).det ≠ 0
  | 0, a, b, _, _, _ => by
      rw [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
      exact one_ne_zero
  | N + 1, a, b, ha, hb, hab => by
      let M₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) F :=
        Matrix.of fun i j =>
          if i = 0 then (a 0 + b j)⁻¹ else (a 0 - a i) / ((a 0 + b j) * (a i + b j))
      have hdet₁ : M₁.det = (cauchyMatrix a b).det := by
        refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun i => if i = 0 then (0 : F) else -1) 0 (by simp) (fun i j => ?_)
        by_cases hi : i = 0
        · subst hi; simp [M₁, cauchyMatrix]
        · simp only [M₁, cauchyMatrix, Matrix.of_apply, hi, ↓reduceIte, neg_mul, one_mul]
          have h0 : a 0 + b j ≠ 0 := hab 0 j
          have hi0 : a i + b j ≠ 0 := hab i j
          field_simp
          ring
      let M₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) F :=
        Matrix.of fun i j => if i = 0 then 1 else (a i + b j)⁻¹
      let r : Fin (N + 1) → F := fun i => if i = 0 then 1 else a 0 - a i
      let c : Fin (N + 1) → F := fun j => (a 0 + b j)⁻¹
      have hM₁_fac : M₁ =
          (Matrix.of fun i j => r i * (Matrix.of fun i' j' => c j' * M₂ i' j') i j) := by
        ext i j
        by_cases hi : i = 0
        · subst hi; simp [M₁, M₂, r, c]
        · have h0 : a 0 + b j ≠ 0 := hab 0 j
          have hi0 : a i + b j ≠ 0 := hab i j
          simp only [M₁, M₂, r, c, Matrix.of_apply, hi, ↓reduceIte]
          field_simp
      have hdet₁₂ : M₁.det = (∏ i, r i) * ((∏ j, c j) * M₂.det) := by
        rw [hM₁_fac, Matrix.det_mul_column r, Matrix.det_mul_row c]
      let M₃T : Matrix (Fin (N + 1)) (Fin (N + 1)) F :=
        Matrix.of fun j i =>
          if j = 0 then M₂ i 0
          else if i = 0 then 0
          else (b 0 - b j) / ((a i + b 0) * (a i + b j))
      have hdet₃ : M₃T.det = M₂ᵀ.det := by
        refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun j => if j = 0 then (0 : F) else -1) 0 (by simp) (fun j i => ?_)
        by_cases hj : j = 0
        · subst hj; simp [M₃T]
        · by_cases hi : i = 0
          · subst hi; simp [M₃T, M₂, hj]
          · simp only [M₃T, Matrix.transpose_apply, M₂, Matrix.of_apply, hj, hi, ↓reduceIte]
            have h0 : a i + b 0 ≠ 0 := hab i 0
            have hij : a i + b j ≠ 0 := hab i j
            first | (field_simp; done) | (field_simp; ring)
      have hdetM₃ : M₃T.det = (M₃T.submatrix Fin.succ Fin.succ).det := by
        have htr : M₃T.det =
            ∑ i : Fin (N + 1), (-1 : F) ^ (i : Nat) * M₃T i 0 *
              (M₃T.submatrix i.succAbove Fin.succ).det :=
          Matrix.det_succ_column_zero M₃T
        rw [htr, Fin.sum_univ_succ]
        have htail : (∑ i : Fin N, (-1 : F) ^ (i.succ : Nat) * M₃T i.succ 0 *
            (M₃T.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hzero : M₃T i.succ 0 = 0 := by simp [M₃T, Fin.succ_ne_zero i]
          rw [hzero, mul_zero, zero_mul]
        rw [htail, add_zero]
        have h00 : M₃T 0 0 = 1 := by simp [M₃T, M₂]
        rw [h00, Fin.val_zero, pow_zero, one_mul, one_mul]
        have hsub : M₃T.submatrix (0 : Fin (N + 1)).succAbove Fin.succ =
            M₃T.submatrix Fin.succ Fin.succ := by
          ext i j; simp [Fin.succAbove_zero]
        rw [hsub]
      let r' : Fin N → F := fun j => b 0 - b j.succ
      let c' : Fin N → F := fun i => (a i.succ + b 0)⁻¹
      have hsub_det : (M₃T.submatrix Fin.succ Fin.succ).det =
          (∏ j : Fin N, r' j) *
            ((∏ i : Fin N, c' i) * (cauchyMatrix (fun x => a x.succ) (fun y => b y.succ))ᵀ.det) := by
        have htr : M₃T.submatrix Fin.succ Fin.succ =
            Matrix.of (fun j i => r' j * (Matrix.of (fun j' i' =>
              c' i' * (cauchyMatrix (fun x => a x.succ) (fun y => b y.succ))ᵀ j' i') j i)) := by
          ext j i
          have h0 : a i.succ + b 0 ≠ 0 := hab i.succ 0
          have hij : a i.succ + b j.succ ≠ 0 := hab i.succ j.succ
          simp only [Matrix.submatrix_apply, M₃T, Fin.succ_ne_zero, ↓reduceIte, Matrix.of_apply,
            Matrix.transpose_apply, cauchyMatrix, r', c']
          field_simp
        rw [htr, Matrix.det_mul_column r', Matrix.det_mul_row c']
      have ha_tail : Function.Injective (fun x : Fin N => a x.succ) := fun x y hxy =>
        Fin.succ_inj.mp (ha hxy)
      have hb_tail : Function.Injective (fun x : Fin N => b x.succ) := fun x y hxy =>
        Fin.succ_inj.mp (hb hxy)
      have hab_tail : ∀ i j : Fin N, a i.succ + b j.succ ≠ 0 := fun i j => hab i.succ j.succ
      have ih_det := cauchyMatrix_det_ne_zero (fun x => a x.succ) (fun y => b y.succ)
        ha_tail hb_tail hab_tail
      have hr_nz : ∏ i : Fin (N + 1), r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
        by_cases hi : i = 0
        · subst hi; simp [r]
        · simp [r, hi, sub_ne_zero]; exact fun h => hi (ha h).symm
      have hc_nz : ∏ j : Fin (N + 1), c j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
        inv_ne_zero (hab 0 j)
      have hr'_nz : ∏ j : Fin N, r' j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
        simp only [r', sub_ne_zero]; exact fun h => Fin.succ_ne_zero j (hb h).symm
      have hc'_nz : ∏ i : Fin N, c' i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
        inv_ne_zero (hab i.succ 0)
      have hM₂_nz : M₂.det ≠ 0 := by
        rw [← Matrix.det_transpose M₂, ← hdet₃, hdetM₃, hsub_det, Matrix.det_transpose]
        exact mul_ne_zero hr'_nz (mul_ne_zero hc'_nz ih_det)
      rw [← hdet₁, hdet₁₂]
      exact mul_ne_zero hr_nz (mul_ne_zero hc_nz hM₂_nz)

/-- Rank of any valid `N × N` Cauchy matrix equals `N`. -/
theorem cauchyMatrix_rank_eq {F : Type} [Field F] {N : Nat} (a b : Fin N → F)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i + b j ≠ 0) :
    (cauchyMatrix a b).rank = N := by
  have h := Matrix.rank_of_det_ne_zero (cauchyMatrix_det_ne_zero a b ha hb hab)
  rwa [Fintype.card_fin] at h

/-- Alternating harmonic sum `∑_{B ⊆ I} (-1)^|B| / (|B| + a + 1)` over `ℚ`. -/
noncomputable def finsetAltHarmonicSum {α : Type} [DecidableEq α] (I : Finset α) (a : Nat) : ℚ :=
  ∑ B ∈ I.powerset, (-1 : ℚ) ^ B.card / ((B.card : ℚ) + (a : ℚ) + 1)

private theorem finsetAltHarmonicSum_formula {α : Type} [DecidableEq α] (I : Finset α) :
    ∀ a : Nat,
      finsetAltHarmonicSum I a =
        ((Nat.factorial a : ℚ) * (Nat.factorial I.card : ℚ)) /
          (Nat.factorial (a + I.card + 1) : ℚ) := by
  induction I using Finset.induction_on with
  | empty =>
      intro a
      simp only [finsetAltHarmonicSum, Finset.powerset_empty, Finset.sum_singleton,
        Finset.card_empty, pow_zero, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
        mul_one, Nat.add_zero]
      have hfac : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a := Nat.factorial_succ a
      have ha : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
      rw [hfac]
      push_cast
      field_simp
  | @insert x I hx ih =>
      intro a
      have hdisj : Disjoint I.powerset (I.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro B hB1 hB2
        rw [Finset.mem_powerset] at hB1
        rw [Finset.mem_image] at hB2
        obtain ⟨B', _, rfl⟩ := hB2
        exact hx (hB1 (Finset.mem_insert_self x B'))
      have hinj : ∀ B₁ ∈ I.powerset, ∀ B₂ ∈ I.powerset, insert x B₁ = insert x B₂ → B₁ = B₂ := by
        intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_powerset] at hB₁ hB₂
        ext y
        have hy := congrArg (fun S : Finset α => y ∈ S) heq
        by_cases hyx : y = x
        · subst hyx; exact iff_of_false (fun h => hx (hB₁ h)) (fun h => hx (hB₂ h))
        · simpa [Finset.mem_insert, hyx] using hy
      have hsplit : finsetAltHarmonicSum (insert x I) a =
          finsetAltHarmonicSum I a - finsetAltHarmonicSum I (a + 1) := by
        unfold finsetAltHarmonicSum
        rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, sub_eq_add_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro B hB
        rw [Finset.mem_powerset] at hB
        have hxB : x ∉ B := fun h => hx (hB h)
        rw [Finset.card_insert_of_notMem hxB, pow_succ]
        push_cast
        ring
      rw [hsplit, ih a, ih (a + 1), Finset.card_insert_of_notMem hx]
      have hfa : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a := Nat.factorial_succ a
      have hfk : Nat.factorial (I.card + 1) = (I.card + 1) * Nat.factorial I.card :=
        Nat.factorial_succ I.card
      have hft : Nat.factorial (a + 1 + I.card + 1) =
          (a + I.card + 2) * Nat.factorial (a + I.card + 1) := by
        have : a + 1 + I.card + 1 = (a + I.card + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hft' : Nat.factorial (a + (I.card + 1) + 1) =
          (a + I.card + 2) * Nat.factorial (a + I.card + 1) := by
        have : a + (I.card + 1) + 1 = (a + I.card + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hnz1 : (Nat.factorial (a + I.card + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnz2 : (a : ℚ) + (I.card : ℚ) + 2 ≠ 0 := by positivity
      rw [hfa, hfk, hft, hft']
      push_cast
      field_simp
      ring

/-- **Exact Alternating Subset Harmonic Identity (`finsetAltHarmonicSum_zero`):**
`∑_{B ⊆ I} (-1)^|B| / (|B| + 1) = 1 / (|I| + 1)`. -/
theorem finsetAltHarmonicSum_zero {α : Type} [DecidableEq α] (I : Finset α) :
    finsetAltHarmonicSum I 0 = 1 / ((I.card : ℚ) + 1) := by
  rw [finsetAltHarmonicSum_formula I 0]
  have hfac : Nat.factorial (0 + I.card + 1) = (I.card + 1) * Nat.factorial I.card := by
    rw [Nat.zero_add]; exact Nat.factorial_succ I.card
  have hnz1 : (Nat.factorial I.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz2 : (I.card : ℚ) + 1 ≠ 0 := by positivity
  rw [hfac, Nat.factorial_zero]
  push_cast
  field_simp

/-- Convert a bitmask `A : Fin (2 ^ m)` into its subset `Finset (Fin m)`. -/
def maskToFinset (m : Nat) (A : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => bitMem m i A = true

private theorem finset_bit_div_mod :
    ∀ (k : Nat) (S : Finset (Fin k)) (j : Fin k),
      ((∑ i ∈ S, 2 ^ i.val) / 2 ^ j.val) % 2 = if j ∈ S then 1 else 0 := by
  intro k
  induction k with
  | zero => intro S j; exact Fin.elim0 j
  | succ k ihk =>
      intro S j
      let S' : Finset (Fin k) := Finset.univ.filter fun i => i.succ ∈ S
      have hsplit : (∑ i ∈ S, 2 ^ i.val) =
          (if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * ∑ i ∈ S', 2 ^ i.val := by
        have hfull : (∑ i ∈ S, 2 ^ i.val) =
            ∑ i : Fin (k + 1), if i ∈ S then 2 ^ i.val else 0 := by
          rw [Finset.sum_ite_mem Finset.univ S (fun i => 2 ^ i.val), Finset.univ_inter]
        rw [hfull, Fin.sum_univ_succ]
        have htail : (∑ i : Fin k, if i.succ ∈ S then 2 ^ i.succ.val else 0) =
            2 * ∑ i ∈ S', 2 ^ i.val := by
          have hite : (∑ i : Fin k, if i.succ ∈ S then 2 ^ i.val else 0) =
              ∑ i ∈ S', 2 ^ i.val := by
            rw [← Finset.sum_filter]
          rw [← hite, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          split_ifs <;> simp [Nat.pow_succ']
        simp only [Fin.val_zero, Nat.pow_zero]
        rw [htail]
      rw [hsplit]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
        split_ifs <;> simp [Nat.add_mul_mod_self_left]
      · simp only [Fin.val_succ, Nat.pow_succ']
        rw [← Nat.div_div_eq_div_mul]
        have h01 : (if (0 : Fin (k + 1)) ∈ S then 1 else 0) < 2 := by split_ifs <;> omega
        have hdiv2 : ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) +
            2 * ∑ i ∈ S', 2 ^ i.val) / 2 = ∑ i ∈ S', 2 ^ i.val := by
          rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h01, Nat.add_zero]
        rw [hdiv2]
        simpa [S'] using ihk S' j'

private def maskToFinset_bit_equiv (m : Nat) :
    Fin (2 ^ m) ≃ Finset (Fin m) :=
  { toFun := maskToFinset m
    invFun := fun S => ⟨∑ i ∈ S, 2 ^ i.val, by
      have hle : (∑ i ∈ S, 2 ^ i.val) ≤ ∑ i : Fin m, 2 ^ i.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      have hpow : ∀ k : Nat, (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Fin.sum_univ_succ]
            have htail : (∑ i : Fin k, 2 ^ i.succ.val) = 2 * ∑ i : Fin k, 2 ^ i.val := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              rw [Fin.val_succ, Nat.pow_succ']
            simp only [Fin.val_zero, Nat.pow_zero, htail]
            rw [Nat.pow_succ']; omega
      have hlt := hpow m
      omega⟩
    left_inv := fun A => by
      apply maskExp_injective m
      funext i
      have hb := finset_bit_div_mod m (maskToFinset m A) i
      change (if (∑ x ∈ maskToFinset m A, 2 ^ x.val) / 2 ^ i.val % 2 = 1 then (1 : Nat) else 0) =
        maskExp m A i
      rw [hb]
      simp [maskToFinset, bitMem, maskExp]
    right_inv := fun S => by
      ext j
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, bitMem,
        decide_eq_true_eq]
      rw [finset_bit_div_mod m S j]
      by_cases hj : j ∈ S <;> simp [hj] }

private theorem maskWeight_eq_card_maskToFinset (m : Nat) (A : Fin (2 ^ m)) :
    maskWeight m A = (maskToFinset m A).card := by
  unfold maskWeight maskToFinset
  have hnd : ((List.finRange m).filter fun i => bitMem m i A).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem maskSubset_iff_maskToFinset {m : Nat} (A S : Fin (2 ^ m)) :
    maskSubset m A S = true ↔ maskToFinset m A ⊆ maskToFinset m S := by
  unfold maskSubset maskToFinset
  rw [List.all_eq_true]
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    have := h i (List.mem_finRange i)
    simp [hi] at this
    exact this
  · intro h i _
    cases ha : bitMem m i A
    · simp
    · simp [h ha]

/-- Diagonal alternating harmonic matrix `D_{A, A} = (-1)^|A| / (|A| + 1)` over `ℚ`. -/
noncomputable def diagInvMat (m : Nat) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ :=
  Matrix.diagonal fun A => (-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1)

/-- Full rank `2 ^ m` of `diagInvMat m`. -/
theorem diagInvMat_rank_eq (m : Nat) : (diagInvMat m).rank = 2 ^ m := by
  let invD : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ :=
    Matrix.diagonal fun A => ((-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1))⁻¹
  have hprod : diagInvMat m * invD = 1 := by
    rw [diagInvMat, Matrix.diagonal_mul_diagonal]
    have h1 : ∀ A : Fin (2 ^ m),
        ((-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1)) *
          ((-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1))⁻¹ = 1 := by
      intro A
      apply mul_inv_cancel₀
      apply div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
    simp_rw [h1]
    exact Matrix.diagonal_one
  have hle1 : (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ).rank ≤ (diagInvMat m).rank := by
    rw [← hprod]; exact Matrix.rank_mul_le_left (diagInvMat m) invD
  have hle2 : (diagInvMat m).rank ≤ 2 ^ m := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (diagInvMat m)
  rw [Matrix.rank_one, Fintype.card_fin] at hle1
  exact le_antisymm hle2 hle1

private theorem invBoolPoly_eval_combineSplitAssign {F : Type} [Field F] {n t : Nat}
    (σ : VarOrder n) (f : AlgCircuit F n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    MvPolynomial.eval (combineSplitAssign (F := F) σ u v) (invBoolPoly f) =
      (f.evalHom (RingHom.id F) (combineSplitAssign (F := F) σ u v))⁻¹ := by
  let a : Fin n → Bool := fun var =>
    let k := σ.varToPos var
    if k.val < t then decide ((u.val / 2 ^ k.val) % 2 = 1)
    else decide ((v.val / 2 ^ (k.val - t)) % 2 = 1)
  have hc : combineSplitAssign (F := F) σ u v = boolVec a := by
    funext var; dsimp only [combineSplitAssign, boolVec, a]; split_ifs <;> simp_all
  rw [hc, invBoolPoly_eval_boolVec]
  rfl

private theorem extendBoolFromMap_active {n m : Nat} (active : Fin m → Fin n)
    (hinj : Function.Injective active) (fixBool : Fin n → Bool) (b : Fin m → Bool) (j : Fin m) :
    extendBoolFromMap active fixBool b (active j) = b j := by
  unfold extendBoolFromMap
  cases hfind : (List.finRange m).find? (fun j' => decide (active j' = active j)) with
  | some j' =>
      have hj' : active j' = active j :=
        of_decide_eq_true (List.find?_some (p := fun j' => decide (active j' = active j)) hfind)
      have heq : j' = j := hinj hj'
      subst heq
      rfl
  | none =>
      have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp at hnone

private theorem extendBoolFromMap_inactive {n m : Nat} (active : Fin m → Fin n)
    (fixBool : Fin n → Bool) (b : Fin m → Bool) (v : Fin n) (hv : ∀ j : Fin m, active j ≠ v) :
    extendBoolFromMap active fixBool b v = fixBool v := by
  unfold extendBoolFromMap
  have hnone : (List.finRange m).find? (fun j => decide (active j = v)) = none := by
    rw [List.find?_eq_none]; intro j _; simp [hv j]
  rw [hnone]

private theorem extendBoolFromPos_active {n m : Nat} (σ : VarOrder n) (subOrder : VarOrder m)
    (pos : Fin m → Fin n) (hmono : ∀ j₁ j₂ : Fin m, j₁.val < j₂.val → (pos j₁).val < (pos j₂).val)
    (fixBool : Fin n → Bool) (b : Fin m → Bool) (k : Fin m) :
    extendBoolFromPos σ subOrder pos fixBool b (σ.posToVar (pos k)) = b (subOrder.posToVar k) := by
  have hinj : Function.Injective pos := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hmono a b hlt; rw [hab] at this; omega
    · have := hmono b a hgt; rw [hab] at this; omega
  unfold extendBoolFromPos
  rw [σ.left_inv]
  cases hfind : (List.finRange m).find? (fun k' => decide (pos k' = pos k)) with
  | some k' =>
      have hk' : pos k' = pos k :=
        of_decide_eq_true (List.find?_some (p := fun k' => decide (pos k' = pos k)) hfind)
      have heq : k' = k := hinj hk'
      subst heq
      rfl
  | none =>
      have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
      simp at hnone

private theorem extendBoolFromPos_inactive {n m : Nat} (σ : VarOrder n) (subOrder : VarOrder m)
    (pos : Fin m → Fin n) (fixBool : Fin n → Bool) (b : Fin m → Bool)
    (p : Fin n) (hp : ∀ k : Fin m, pos k ≠ p) :
    extendBoolFromPos σ subOrder pos fixBool b (σ.posToVar p) = fixBool (σ.posToVar p) := by
  unfold extendBoolFromPos
  rw [σ.left_inv]
  have hnone : (List.finRange m).find? (fun k => decide (pos k = p)) = none := by
    rw [List.find?_eq_none]; intro k _; simp [hp k]
  rw [hnone]

/-- **Möbius Factorization of `invBoolPoly (pairInnerProdAxiom ℚ m)` (`evalMatrix_pairInnerProd_invBool`):**
Under `VarOrder.id (2 * m)` at midpoint cut `t = m`, `evalMatrix ... (invBoolPoly (pairInnerProdAxiom ℚ m))`
reindexed along `2 * m - m = m` equals `zetaMat m ℚ * diagInvMat m * (zetaMat m ℚ)ᵀ`. -/
theorem evalMatrix_pairInnerProd_invBool (m : Nat) :
    (evalMatrix (VarOrder.id (2 * m)) (t := m)
      (invBoolPoly (pairInnerProdAxiom ℚ m))).reindex
        (Equiv.refl (Fin (2 ^ m))) (finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m))) =
      zetaMat m ℚ * diagInvMat m * (zetaMat m ℚ)ᵀ := by
  classical
  ext S T
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    evalMatrix, Matrix.of_apply]
  let T' : Fin (2 ^ (2 * m - m)) := (finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m))).symm T
  have hT'_val : T'.val = T.val := by simp [T']
  change MvPolynomial.eval (combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T')
      (invBoolPoly (pairInnerProdAxiom ℚ m)) =
      (zetaMat m ℚ * diagInvMat m * (zetaMat m ℚ)ᵀ) S T
  rw [invBoolPoly_eval_combineSplitAssign, pairInnerProdAxiom_evalHom]
  have hbitL : ∀ i : Fin m,
      combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨i.val, by omega⟩ =
        if bitMem m i S then 1 else 0 := by
    intro i
    have hpre := combineSplitAssign_prefix (F := ℚ) (VarOrder.id (2 * m)) S
      T' ⟨i.val, by omega⟩ (by simp)
    simpa [VarOrder.id, bitMem] using hpre
  have hbitR : ∀ i : Fin m,
      combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨m + i.val, by omega⟩ =
        if bitMem m i T then 1 else 0 := by
    intro i
    have hsuf := combineSplitAssign_suffix (F := ℚ) (VarOrder.id (2 * m)) S
      T' ⟨m + i.val, by omega⟩ (by simp)
    simpa [VarOrder.id, bitMem, hT'_val, Nat.add_sub_cancel_left] using hsuf
  have hsum_inter : (∑ i : Fin m,
      combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨i.val, by omega⟩ *
      combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨m + i.val, by omega⟩) =
      ((maskToFinset m S ∩ maskToFinset m T).card : ℚ) := by
    have h1 : ∀ i : Fin m,
        combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨i.val, by omega⟩ *
        combineSplitAssign (F := ℚ) (VarOrder.id (2 * m)) S T' ⟨m + i.val, by omega⟩ =
          if i ∈ maskToFinset m S ∩ maskToFinset m T then (1 : ℚ) else 0 := by
      intro i
      rw [hbitL i, hbitR i]
      simp only [Finset.mem_inter, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      cases bitMem m i S <;> cases bitMem m i T <;> simp
    simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_inter, add_comm 1 _, ← one_div, ← finsetAltHarmonicSum_zero (maskToFinset m S ∩ maskToFinset m T)]
  -- Compare with `(zetaMat * diagInvMat * zetaMatᵀ) S T`:
  have hmat : (zetaMat m ℚ * diagInvMat m * (zetaMat m ℚ)ᵀ) S T =
      ∑ A : Fin (2 ^ m),
        if maskSubset m A S && maskSubset m A T then
          (-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1)
        else 0 := by
    simp only [Matrix.mul_apply, diagInvMat, Matrix.diagonal_apply, zetaMat, Matrix.of_apply,
      Matrix.transpose_apply]
    have hinner : ∀ x : Fin (2 ^ m),
        (∑ x_1 : Fin (2 ^ m),
          (if maskSubset m x_1 S then (1 : ℚ) else 0) *
            (if x_1 = x then (-1 : ℚ) ^ maskWeight m x_1 / ((maskWeight m x_1 : ℚ) + 1) else 0)) *
          (if maskSubset m x T then (1 : ℚ) else 0) =
          if maskSubset m x S && maskSubset m x T then
            (-1 : ℚ) ^ maskWeight m x / ((maskWeight m x : ℚ) + 1)
          else 0 := by
      intro x
      have hs : (∑ x_1 : Fin (2 ^ m),
          (if maskSubset m x_1 S then (1 : ℚ) else 0) *
            (if x_1 = x then (-1 : ℚ) ^ maskWeight m x_1 / ((maskWeight m x_1 : ℚ) + 1) else 0)) =
          if maskSubset m x S then (-1 : ℚ) ^ maskWeight m x / ((maskWeight m x : ℚ) + 1) else 0 := by
        rw [Finset.sum_eq_single x]
        · by_cases hS : maskSubset m x S = true <;> simp [hS]
        · intro b _ hbx; simp [hbx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hs]
      cases maskSubset m x S <;> cases maskSubset m x T <;> simp
    exact Finset.sum_congr rfl fun x _ => hinner x
  rw [hmat, finsetAltHarmonicSum]
  simp only [CharP.cast_eq_zero, add_zero]
  rw [← Finset.univ_inter (maskToFinset m S ∩ maskToFinset m T).powerset,
    ← Finset.sum_ite_mem Finset.univ (maskToFinset m S ∩ maskToFinset m T).powerset
      (fun B => (-1 : ℚ) ^ B.card / ((B.card : ℚ) + 1))]
  exact (Fintype.sum_equiv (maskToFinset_bit_equiv m)
    (fun A => if maskSubset m A S && maskSubset m A T then
      (-1 : ℚ) ^ maskWeight m A / ((maskWeight m A : ℚ) + 1) else 0)
    (fun B => if B ∈ (maskToFinset m S ∩ maskToFinset m T).powerset then
      (-1 : ℚ) ^ B.card / ((B.card : ℚ) + 1) else 0)
    (fun A => by
      have hsub : (maskSubset m A S && maskSubset m A T) = true ↔
          maskToFinset m A ∈ (maskToFinset m S ∩ maskToFinset m T).powerset := by
        simp only [Bool.and_eq_true, Finset.mem_powerset, Finset.subset_inter_iff,
          maskSubset_iff_maskToFinset]
      dsimp only [maskToFinset_bit_equiv]
      rw [maskWeight_eq_card_maskToFinset]
      by_cases h : (maskSubset m A S && maskSubset m A T) = true
      · have h' := hsub.mp h
        simp [h, h']
      · have h' : maskToFinset m A ∉ (maskToFinset m S ∩ maskToFinset m T).powerset :=
          fun hm => h (hsub.mpr hm)
        simp [h, h'])).symm

/-- **Full Evaluation-Matrix Rank (`2 ^ m`) of `invBoolPoly (pairInnerProdAxiom ℚ m)`:** -/
theorem evalMatrix_pairInnerProd_invBool_rank_eq (m : Nat) :
    (evalMatrix (VarOrder.id (2 * m)) (t := m)
      (invBoolPoly (pairInnerProdAxiom ℚ m))).rank = 2 ^ m := by
  have hreindex : (evalMatrix (VarOrder.id (2 * m)) (t := m)
      (invBoolPoly (pairInnerProdAxiom ℚ m))).rank =
      ((evalMatrix (VarOrder.id (2 * m)) (t := m)
        (invBoolPoly (pairInnerProdAxiom ℚ m))).reindex
          (Equiv.refl (Fin (2 ^ m))) (finCongr (congrArg (2 ^ ·) (by omega : 2 * m - m = m)))).rank :=
    (Matrix.rank_reindex _ _ _).symm
  rw [hreindex, evalMatrix_pairInnerProd_invBool, rank_zeta_congruence, diagInvMat_rank_eq]

/-! ## Section 3: Unconditional Exponential `ROABP-IPS_LIN` & Bounded-Degree `ΣΠΣ-IPS_LIN` LBs -/

private theorem subset_pow2_nat_inj {k : Nat} (f g : Fin k → Bool)
    (h : (∑ i : Fin k, if f i then 2 ^ i.val else 0) =
      ∑ i : Fin k, if g i then 2 ^ i.val else 0) : f = g := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      have htail : ∀ h0 : Fin (k + 1) → Bool,
          (∑ i : Fin k, if h0 i.succ then 2 ^ i.succ.val else 0) =
            2 * ∑ i : Fin k, if h0 i.succ then 2 ^ i.val else 0 := by
        intro h0
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        cases h0 i.succ <;> simp [Nat.pow_succ']
      simp only [Fin.val_zero, Nat.pow_zero, htail] at h
      have h0 : f 0 = g 0 := by
        have hmod := congrArg (· % 2) h
        cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg, Nat.add_mul_mod_self_left] at hmod ⊢
      have htl : (∑ i : Fin k, if f i.succ then 2 ^ i.val else 0) =
          ∑ i : Fin k, if g i.succ then 2 ^ i.val else 0 := by
        rw [h0] at h
        omega
      have ih' := ih (fun i => f i.succ) (fun i => g i.succ) htl
      funext i
      exact Fin.cases h0 (fun j => congrFun ih' j) i

private theorem subset_pow2_rat_inj {n k : Nat} (pos : Fin k → Fin n) (hpos : Function.Injective pos)
    (f g : Fin k → Bool)
    (h : (∑ i : Fin k, (2 : ℚ) ^ (pos i).val * (if f i then 1 else 0)) =
      ∑ i : Fin k, (2 : ℚ) ^ (pos i).val * (if g i then 1 else 0)) : f = g := by
  have hnat : (∑ i : Fin k, if f i then 2 ^ (pos i).val else 0) =
      ∑ i : Fin k, if g i then 2 ^ (pos i).val else 0 := by
    have hq : ((∑ i : Fin k, if f i then 2 ^ (pos i).val else 0 : Nat) : ℚ) =
        ((∑ i : Fin k, if g i then 2 ^ (pos i).val else 0 : Nat) : ℚ) := by
      push_cast
      simpa [mul_ite, mul_one, mul_zero] using h
    exact Nat.cast_injective hq
  let fFull : Fin n → Bool := fun v =>
    match (List.finRange k).find? (fun i => decide (pos i = v)) with
    | some i => f i
    | none => false
  let gFull : Fin n → Bool := fun v =>
    match (List.finRange k).find? (fun i => decide (pos i = v)) with
    | some i => g i
    | none => false
  have hsplit : ∀ (b : Fin k → Bool) (bFull : Fin n → Bool),
      (∀ i : Fin k, bFull (pos i) = b i) →
      (∀ v : Fin n, (∀ i : Fin k, pos i ≠ v) → bFull v = false) →
      (∑ i : Fin k, if b i then 2 ^ (pos i).val else 0) =
        ∑ v : Fin n, if bFull v then 2 ^ v.val else 0 := by
    intro b bFull hact hinact
    have himg : Finset.univ.image pos = Finset.univ.filter (fun v : Fin n => ∃ i : Fin k, pos i = v) := by
      ext v; simp
    have hsum1 : (∑ v : Fin n, if bFull v then 2 ^ v.val else 0) =
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => ∃ i : Fin k, pos i = v),
          if bFull v then 2 ^ v.val else 0) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => ¬ ∃ i : Fin k, pos i = v),
          if bFull v then 2 ^ v.val else 0) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hzero : (∑ v ∈ Finset.univ.filter (fun v : Fin n => ¬ ∃ i : Fin k, pos i = v),
        if bFull v then 2 ^ v.val else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hv
      simp [hinact v hv]
    rw [hsum1, hzero, add_zero, ← himg, Finset.sum_image (fun a _ b' _ hab => hpos hab)]
    apply Finset.sum_congr rfl; intro i _; rw [hact i]
  have hfind : ∀ (b : Fin k → Bool) (i : Fin k),
      (match (List.finRange k).find? (fun i' => decide (pos i' = pos i)) with
      | some j => b j
      | none => false) = b i := by
    intro b i
    cases hf : (List.finRange k).find? (fun i' => decide (pos i' = pos i)) with
    | some j =>
        have hj : pos j = pos i :=
          of_decide_eq_true (List.find?_some (p := fun i' => decide (pos i' = pos i)) hf)
        rw [hpos hj]
    | none =>
        have hn := List.find?_eq_none.mp hf i (List.mem_finRange i)
        simp at hn
  have hnone : ∀ (b : Fin k → Bool) (v : Fin n), (∀ i : Fin k, pos i ≠ v) →
      (match (List.finRange k).find? (fun i => decide (pos i = v)) with
      | some j => b j
      | none => false) = false := by
    intro b v hv
    have hn : (List.finRange k).find? (fun i => decide (pos i = v)) = none := by
      rw [List.find?_eq_none]; intro i _; simp [hv i]
    rw [hn]
  have hEqFull : fFull = gFull := subset_pow2_nat_inj fFull gFull (by
    rw [← hsplit f fFull (hfind f) (hnone f), ← hsplit g gFull (hfind g) (hnone g), hnat])
  funext i
  have hi := congrFun hEqFull (pos i)
  dsimp only [fFull, gFull] at hi
  rwa [hfind f i, hfind g i] at hi

/-- **Unconditional Any-Order `ROABP-IPS_LIN` Lower Bound on `binarySubsetSumAxiom`:**
Every `ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]` under **any** variable ordering has size at
least `2 ^ (n / 2)` (via Cauchy nonsingularity of `evalMatrix`). -/
theorem binarySubsetSum_roabp_ips_exp_lb (n : Nat)
    (π : ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]) :
    2 ^ (n / 2) ≤ π.size := by
  let B := π.axMults ⟨0, by simp⟩
  let t := n / 2
  have hrank := fstw_roabp_ips_evalMatrix_rank_le (binarySubsetSumAxiom_nonvan_rat n) π t
  let M := evalMatrix B.order (t := t) (invBoolPoly (binarySubsetSumAxiom ℚ n))
  let m := 2 ^ t
  have hle_m : t ≤ n - t := by dsimp only [t]; omega
  let a : Fin m → ℚ := fun u =>
    (1 / 2 : ℚ) + ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
      (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0)
  let b : Fin m → ℚ := fun v =>
    (1 / 2 : ℚ) + ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
      (if (v.val / 2 ^ k.val) % 2 = 1 then 1 else 0)
  let colMap : Fin m → Fin (2 ^ (n - t)) := fun v =>
    ⟨v.val, lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hle_m)⟩
  have hsub : M.submatrix id colMap = cauchyMatrix a b := by
    ext u v
    simp only [Matrix.submatrix_apply, id_eq, M, evalMatrix, Matrix.of_apply, cauchyMatrix]
    rw [invBoolPoly_eval_combineSplitAssign, binarySubsetSumAxiom_evalHom]
    congr 1
    have hsplit : (∑ var : Fin n, (2 : ℚ) ^ var.val * combineSplitAssign B.order u (colMap v) var) =
        (∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
          (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0)) +
        ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
          (if (v.val / 2 ^ k.val) % 2 = 1 then 1 else 0) := by
      let e : Fin n ≃ Fin n :=
        { toFun := B.order.posToVar, invFun := B.order.varToPos,
          left_inv := B.order.left_inv, right_inv := B.order.right_inv }
      have h1 : (∑ var : Fin n, (2 : ℚ) ^ var.val * combineSplitAssign B.order u (colMap v) var) =
          ∑ k : Fin n, (2 : ℚ) ^ (B.order.posToVar k).val *
            combineSplitAssign B.order u (colMap v) (B.order.posToVar k) :=
        (Equiv.sum_comp e _).symm
      rw [h1, ← Equiv.sum_comp (finCongr (by omega : t + (n - t) = n)), Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl; intro k _
        have hidx : finCongr (by omega : t + (n - t) = n) (Fin.castAdd (n - t) k) =
            ⟨k.val, by omega⟩ := rfl
        rw [hidx, combineSplitAssign_prefix (F := ℚ) B.order u (colMap v) _ k.isLt]
      · rw [← Equiv.sum_comp (finCongr (by omega : t + (n - t - t) = n - t)), Fin.sum_univ_add]
        have htail0 : (∑ k : Fin (n - t - t),
            (2 : ℚ) ^ (B.order.posToVar (finCongr (by omega : t + (n - t) = n)
              (Fin.natAdd t (finCongr (by omega : t + (n - t - t) = n - t) (Fin.natAdd t k))))).val *
            combineSplitAssign B.order u (colMap v) (B.order.posToVar (finCongr (by omega : t + (n - t) = n)
              (Fin.natAdd t (finCongr (by omega : t + (n - t - t) = n - t) (Fin.natAdd t k)))))) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hidx : finCongr (by omega : t + (n - t) = n)
              (Fin.natAdd t (finCongr (by omega : t + (n - t - t) = n - t) (Fin.natAdd t k))) =
              ⟨t + (t + k.val), by omega⟩ := rfl
          rw [hidx, combineSplitAssign_suffix (F := ℚ) B.order u (colMap v) _ (by simp)]
          have hpow : 2 ^ t ≤ 2 ^ (t + k.val) := Nat.pow_le_pow_right (by omega) (by omega)
          have hdiv0 : (colMap v).val / 2 ^ (t + k.val) = 0 :=
            Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt hpow)
          simp [hdiv0]
        rw [htail0, add_zero]
        apply Finset.sum_congr rfl; intro k _
        have hidx : finCongr (by omega : t + (n - t) = n)
            (Fin.natAdd t (finCongr (by omega : t + (n - t - t) = n - t) (Fin.castAdd (n - t - t) k))) =
            ⟨t + k.val, by omega⟩ := rfl
        rw [hidx, combineSplitAssign_suffix (F := ℚ) B.order u (colMap v) _ (by simp)]
        simp [colMap]
    rw [hsplit]
    dsimp only [a, b]
    ring
  have ha_inj : Function.Injective a := by
    intro u₁ u₂ hu
    dsimp only [a] at hu
    have hsum0 : (∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
        (if (u₁.val / 2 ^ k.val) % 2 = 1 then 1 else 0)) =
        ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
          (if (u₂.val / 2 ^ k.val) % 2 = 1 then 1 else 0) := by linarith
    have hsum : (∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
        (if decide ((u₁.val / 2 ^ k.val) % 2 = 1) then 1 else 0)) =
        ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
          (if decide ((u₂.val / 2 ^ k.val) % 2 = 1) then 1 else 0) := by
      simpa only [decide_eq_true_eq] using hsum0
    have hpos : Function.Injective (fun k : Fin t => B.order.posToVar ⟨k.val, by omega⟩) :=
      fun k₁ k₂ hk => Fin.ext (by have := congrArg Fin.val (B.order.posToVar_injective hk); simp at this; exact this)
    have hbool := subset_pow2_rat_inj _ hpos
      (fun k => decide ((u₁.val / 2 ^ k.val) % 2 = 1))
      (fun k => decide ((u₂.val / 2 ^ k.val) % 2 = 1)) hsum
    apply maskExp_injective t
    funext k
    have hk := congrFun hbool k
    have hk' : (u₁.val / 2 ^ k.val) % 2 = 1 ↔ (u₂.val / 2 ^ k.val) % 2 = 1 := by
      simpa [decide_eq_decide] using hk
    unfold maskExp
    simp only [hk']
  have hb_inj : Function.Injective b := by
    intro v₁ v₂ hv
    dsimp only [b] at hv
    have hsum0 : (∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
        (if (v₁.val / 2 ^ k.val) % 2 = 1 then 1 else 0)) =
        ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
          (if (v₂.val / 2 ^ k.val) % 2 = 1 then 1 else 0) := by linarith
    have hsum : (∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
        (if decide ((v₁.val / 2 ^ k.val) % 2 = 1) then 1 else 0)) =
        ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
          (if decide ((v₂.val / 2 ^ k.val) % 2 = 1) then 1 else 0) := by
      simpa only [decide_eq_true_eq] using hsum0
    have hpos : Function.Injective (fun k : Fin t => B.order.posToVar ⟨t + k.val, by omega⟩) :=
      fun k₁ k₂ hk => Fin.ext (by have := congrArg Fin.val (B.order.posToVar_injective hk); simp at this; omega)
    have hbool := subset_pow2_rat_inj _ hpos
      (fun k => decide ((v₁.val / 2 ^ k.val) % 2 = 1))
      (fun k => decide ((v₂.val / 2 ^ k.val) % 2 = 1)) hsum
    apply maskExp_injective t
    funext k
    have hk := congrFun hbool k
    have hk' : (v₁.val / 2 ^ k.val) % 2 = 1 ↔ (v₂.val / 2 ^ k.val) % 2 = 1 := by
      simpa [decide_eq_decide] using hk
    unfold maskExp
    simp only [hk']
  have hab_pos : ∀ i j : Fin m, a i + b j ≠ 0 := fun i j => by
    have ha_ge : (1 / 2 : ℚ) ≤ a i := by
      have hnn : 0 ≤ ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨k.val, by omega⟩).val *
          (if (i.val / 2 ^ k.val) % 2 = 1 then 1 else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      dsimp only [a]; linarith
    have hb_ge : (1 / 2 : ℚ) ≤ b j := by
      have hnn : 0 ≤ ∑ k : Fin t, (2 : ℚ) ^ (B.order.posToVar ⟨t + k.val, by omega⟩).val *
          (if (j.val / 2 ^ k.val) % 2 = 1 then 1 else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      dsimp only [b]; linarith
    linarith
  have hcr : (M.submatrix id colMap).rank = m := by
    rw [hsub]; exact cauchyMatrix_rank_eq a b ha_inj hb_inj hab_pos
  have hle_sub : (M.submatrix id colMap).rank ≤ M.rank := Matrix.rank_submatrix_le M id colMap
  rw [hcr] at hle_sub
  exact le_trans hle_sub (le_trans hrank.1 hrank.2)

/-- **Bipartite `pairInnerProdAxiom ℚ m` Exponential Lower Bound (`pairInnerProd_roabp_ips_exp_lb`):**
Any `ROABPIPSProof ℚ [pairInnerProdAxiom ℚ m]` whose primary multiplier uses `VarOrder.id (2 * m)`
has size at least `2 ^ m`. -/
theorem pairInnerProd_roabp_ips_exp_lb (m : Nat)
    (π : ROABPIPSProof ℚ [pairInnerProdAxiom ℚ m])
    (hord : (π.axMults ⟨0, by simp⟩).order = VarOrder.id (2 * m)) :
    2 ^ m ≤ π.size := by
  have hrank := fstw_roabp_ips_evalMatrix_rank_le (pairInnerProdAxiom_nonvan_rat m) π m
  rw [hord, evalMatrix_pairInnerProd_invBool_rank_eq] at hrank
  exact le_trans hrank.1 hrank.2

private def sortedXPositions {n : Nat} (σ : VarOrder (n + n * n)) : List (Fin (n + n * n)) :=
  (List.finRange (n + n * n)).filter fun p => decide ((σ.posToVar p).val < n)

private theorem sortedXPositions_length {n : Nat} (σ : VarOrder (n + n * n)) :
    (sortedXPositions σ).length = n := by
  unfold sortedXPositions
  let xs := (List.finRange (n + n * n)).filter fun p => decide ((σ.posToVar p).val < n)
  have hnodup : xs.Nodup := (List.nodup_finRange _).filter _
  have hcard : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnodup
  let emb : Fin n ↪ Fin (n + n * n) :=
    ⟨fun v => σ.varToPos ⟨v.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val (σ.varToPos_injective hab); simp at this; exact this)⟩
  have hset : xs.toFinset = (Finset.univ : Finset (Fin n)).map emb := by
    ext p
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_map, Finset.mem_univ]
    constructor
    · intro hp
      refine ⟨⟨(σ.posToVar p).val, hp⟩, ?_⟩
      change σ.varToPos ⟨(σ.posToVar p).val, by omega⟩ = p
      have hfin : (⟨(σ.posToVar p).val, by omega⟩ : Fin (n + n * n)) = σ.posToVar p := Fin.ext rfl
      rw [hfin, σ.left_inv]
    · rintro ⟨v, rfl⟩
      change (σ.posToVar (σ.varToPos ⟨v.val, by omega⟩)).val < n
      rw [σ.right_inv]
      exact v.isLt
  rw [← hcard, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem sortedXPositions_lt {n : Nat} (σ : VarOrder (n + n * n))
    {i j : Nat} (hi : i < (sortedXPositions σ).length) (hj : j < (sortedXPositions σ).length)
    (hij : i < j) :
    ((sortedXPositions σ).get ⟨i, hi⟩).val < ((sortedXPositions σ).get ⟨j, hj⟩).val := by
  have hgen : ∀ (l : List (Fin (n + n * n))) (P : Fin (n + n * n) → Bool),
      l.Pairwise (fun a b => a.val < b.val) →
      (l.filter P).Pairwise (fun a b => a.val < b.val) :=
    fun l P hp => List.Pairwise.filter P hp
  have hp : (sortedXPositions σ).Pairwise (fun a b => a.val < b.val) := by
    apply hgen
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  exact (List.pairwise_iff_getElem.mp hp) i j hi hj hij

private theorem sortedXPositions_mem_lt {n : Nat} (σ : VarOrder (n + n * n))
    {i : Nat} (hi : i < (sortedXPositions σ).length) :
    (σ.posToVar ((sortedXPositions σ).get ⟨i, hi⟩)).val < n := by
  have hm := List.mem_filter.mp (List.getElem_mem hi)
  exact of_decide_eq_true hm.2

/-- **Unconditional Any-Order `ROABP-IPS_LIN` Lower Bound on `subsetSumUnivAxiom`:**
Every `ROABPIPSProof ℚ [subsetSumUnivAxiom ℚ n]` (under **any** assignment of variable orderings
to each multiplier) has size at least `2 ^ (n / 2)`. -/
theorem subsetSumUniv_roabp_ips_exp_lb (n : Nat)
    (π : ROABPIPSProof ℚ [subsetSumUnivAxiom ℚ n]) :
    2 ^ (n / 2) ≤ π.size := by
  let m := n / 2
  let B := π.axMults ⟨0, by simp⟩
  let σ := B.order
  let xs := sortedXPositions σ
  have hlen : xs.length = n := sortedXPositions_length σ
  let pos : Fin (2 * m) → Fin (n + n * n) := fun j =>
    if hj : j.val < m then xs[j.val]'(by omega)
    else xs[n - m + (j.val - m)]'(by omega)
  have hmono : ∀ j₁ j₂ : Fin (2 * m), j₁.val < j₂.val → (pos j₁).val < (pos j₂).val := by
    intro j₁ j₂ hj12
    dsimp only [pos]
    by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
    · simp only [h1, h2, ↓reduceDIte]
      exact sortedXPositions_lt σ _ _ hj12
    · simp only [h1, h2, ↓reduceDIte]
      exact sortedXPositions_lt σ _ _ (by omega)
    · exfalso; omega
    · simp only [h1, h2, ↓reduceDIte]
      exact sortedXPositions_lt σ _ _ (by omega)
  let uVar : Fin m → Fin n := fun k => ⟨(σ.posToVar (pos ⟨k.val, by omega⟩)).val, by
    have hk : k.val < m := k.isLt
    simp only [pos, hk, ↓reduceDIte]
    exact sortedXPositions_mem_lt σ _⟩
  let vVar : Fin m → Fin n := fun k => ⟨(σ.posToVar (pos ⟨m + k.val, by omega⟩)).val, by
    have hk : ¬ (m + k.val < m) := by omega
    simp only [pos, hk, ↓reduceDIte]
    exact sortedXPositions_mem_lt σ _⟩
  let matchPair : Fin m → Fin n × Fin n := fun k =>
    if (uVar k).val < (vVar k).val then (uVar k, vVar k) else (vVar k, uVar k)
  have huv_ne : ∀ k : Fin m, uVar k ≠ vVar k := fun k h => by
    have h0m : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have h1 : (pos ⟨k.val, by omega⟩).val < (pos ⟨m + k.val, by omega⟩).val :=
      hmono ⟨k.val, by omega⟩ ⟨m + k.val, by omega⟩ (by simp [h0m])
    have h2 : σ.posToVar (pos ⟨k.val, by omega⟩) = σ.posToVar (pos ⟨m + k.val, by omega⟩) :=
      Fin.ext (congrArg (Fin.val (n := n)) h)
    have h3 := congrArg Fin.val (σ.posToVar_injective h2)
    omega
  have hmp_lt : ∀ k : Fin m, (matchPair k).1.val < (matchPair k).2.val := fun k => by
    simp only [matchPair]
    split_ifs with h
    · exact h
    · have hne := huv_ne k
      exact Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun hv => hne (Fin.ext hv.symm))
  have hmp_inj : Function.Injective matchPair := by
    intro k₁ k₂ hk
    by_contra hne
    have hset : ({(matchPair k₁).1, (matchPair k₁).2} : Finset (Fin n)) =
        {(matchPair k₂).1, (matchPair k₂).2} := by rw [hk]
    have hmem : (uVar k₁) ∈ ({(matchPair k₁).1, (matchPair k₁).2} : Finset (Fin n)) := by
      dsimp only [matchPair]; split_ifs <;> simp
    rw [hset] at hmem
    have hdisj : ∀ (a b : Fin (2 * m)), a ≠ b →
        (σ.posToVar (pos a)).val ≠ (σ.posToVar (pos b)).val := by
      intro a b hab heq
      have hp := σ.posToVar_injective (Fin.ext heq)
      have hlt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h))
      rcases hlt with h1 | h2
      · have := hmono a b h1; rw [hp] at this; exact Nat.lt_irrefl _ this
      · have := hmono b a h2; rw [hp] at this; exact Nat.lt_irrefl _ this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp only [matchPair] at hmem
    split_ifs at hmem
    all_goals
      dsimp only at hmem
      rcases hmem with hA | hB
    · exact absurd (congrArg (Fin.val (n := n)) hA)
        (hdisj ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ (fun h => hne (Fin.ext (by simp_all))))
    · exact absurd (congrArg (Fin.val (n := n)) hB)
        (hdisj ⟨k₁.val, by omega⟩ ⟨m + k₂.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    · exact absurd (congrArg (Fin.val (n := n)) hA)
        (hdisj ⟨k₁.val, by omega⟩ ⟨m + k₂.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    · exact absurd (congrArg (Fin.val (n := n)) hB)
        (hdisj ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ (fun h => hne (Fin.ext (by simp_all))))
  let fixBool : Fin (n + n * n) → Bool := fun v =>
    decide (∃ k : Fin m, pairZVar (matchPair k) = v)
  have hg : ∀ b : Fin (2 * m) → Bool,
      (pairInnerProdAxiom ℚ m).eval (boolVec b) =
        (subsetSumUnivAxiom ℚ n).eval (boolVec (extendBoolFromPos σ (VarOrder.id (2 * m)) pos fixBool b)) := by
    intro b
    simp only [AlgCircuit.eval, pairInnerProdAxiom_evalHom, subsetSumUnivAxiom_evalHom]
    congr 1
    let a := extendBoolFromPos σ (VarOrder.id (2 * m)) pos fixBool b
    have hact_L : ∀ k : Fin m, a ⟨(uVar k).val, by omega⟩ = b ⟨k.val, by omega⟩ := by
      intro k
      have hu : (⟨(uVar k).val, by omega⟩ : Fin (n + n * n)) = σ.posToVar (pos ⟨k.val, by omega⟩) :=
        Fin.ext rfl
      rw [hu]
      dsimp only [a]
      rw [extendBoolFromPos_active σ (VarOrder.id (2 * m)) pos hmono fixBool b ⟨k.val, by omega⟩]
      rfl
    have hact_R : ∀ k : Fin m, a ⟨(vVar k).val, by omega⟩ = b ⟨m + k.val, by omega⟩ := by
      intro k
      have hv : (⟨(vVar k).val, by omega⟩ : Fin (n + n * n)) = σ.posToVar (pos ⟨m + k.val, by omega⟩) :=
        Fin.ext rfl
      rw [hv]
      dsimp only [a]
      rw [extendBoolFromPos_active σ (VarOrder.id (2 * m)) pos hmono fixBool b ⟨m + k.val, by omega⟩]
      rfl
    have hz_val : ∀ p : Fin n × Fin n,
        a (pairZVar p) = decide (∃ k : Fin m, matchPair k = p) := by
      intro p
      have hinact : ∀ j : Fin (2 * m), pos j ≠ σ.varToPos (pairZVar p) := by
        intro j hj
        have h1 : σ.posToVar (pos j) = pairZVar p := by rw [hj, σ.right_inv]
        have hlt : (σ.posToVar (pos j)).val < n := by
          dsimp only [pos]
          split_ifs with hj'
          · exact sortedXPositions_mem_lt σ _
          · exact sortedXPositions_mem_lt σ _
        have hge : n ≤ (pairZVar p).val := by simp [pairZVar]
        rw [h1] at hlt; omega
      have hsub := extendBoolFromPos_inactive σ (VarOrder.id (2 * m)) pos fixBool b
        (σ.varToPos (pairZVar p)) hinact
      rw [σ.right_inv] at hsub
      change a (pairZVar p) = decide (∃ k : Fin m, matchPair k = p)
      dsimp only [a] at hsub ⊢
      rw [hsub]
      dsimp only [fixBool]
      congr 1
      apply propext
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, pairZVar_inj hk⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    have hsp_nd : (strictPairs n).Nodup := strictPairs_nodup n
    have hsp_mem : ∀ k : Fin m, matchPair k ∈ strictPairs n := fun k => by
      simp only [strictPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨(matchPair k).1, (matchPair k).2, hmp_lt k, rfl⟩
    have hsum_list : ((strictPairs n).map fun p =>
        boolVec (F := ℚ) a (pairZVar p) *
        boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
        boolVec (F := ℚ) a ⟨p.2.val, by omega⟩).sum =
        ∑ p ∈ (strictPairs n).toFinset,
          boolVec (F := ℚ) a (pairZVar p) *
          boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
          boolVec (F := ℚ) a ⟨p.2.val, by omega⟩ := by
      rw [← List.sum_toFinset _ hsp_nd]
    rw [hsum_list]
    have hfilter : (∑ p ∈ (strictPairs n).toFinset,
        boolVec (F := ℚ) a (pairZVar p) *
        boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
        boolVec (F := ℚ) a ⟨p.2.val, by omega⟩) =
        ∑ p ∈ Finset.univ.image matchPair,
          boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
          boolVec (F := ℚ) a ⟨p.2.val, by omega⟩ := by
      have hsub_fin : Finset.univ.image matchPair ⊆ (strictPairs n).toFinset := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        exact List.mem_toFinset.mpr (hsp_mem k)
      rw [← Finset.sum_subset hsub_fin]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [boolVec]
        rw [hz_val (matchPair k)]
        simp [(⟨k, rfl⟩ : ∃ k', matchPair k' = matchPair k)]
      · intro p _ hnot
        have hex : ¬ ∃ k : Fin m, matchPair k = p := fun ⟨k, hk⟩ =>
          hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        simp only [boolVec]
        rw [hz_val p]
        simp [hex]
    rw [hfilter, Finset.sum_image (fun a _ b _ h => hmp_inj h)]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [matchPair]
    split_ifs <;> dsimp only
    · simp only [boolVec]; rw [hact_L k, hact_R k]
    · simp only [boolVec]; rw [hact_R k, hact_L k]; ring
  have hrank := fstw_roabp_ips_restrict_evalMatrix_rank_le (subsetSumUnivAxiom_nonvan_rat n)
    π (VarOrder.id (2 * m)) pos hmono fixBool (pairInnerProdAxiom ℚ m) hg m
  rw [evalMatrix_pairInnerProd_invBool_rank_eq] at hrank
  exact le_trans hrank.1 hrank.2

/-- **Unconditional Single-Order `ROABP-IPS_LIN` Lower Bound on `subsetSumUnivAxiom`:** -/
theorem subsetSumUniv_fixedOrder_roabp_ips_exp_lb (n : Nat)
    (π : FixedOrderROABPIPSProof ℚ [subsetSumUnivAxiom ℚ n]) :
    2 ^ (n / 2) ≤ π.size := by
  simpa using subsetSumUniv_roabp_ips_exp_lb n π.toROABPIPSProof

/-- **Unconditional Bounded-Degree `ΣΠΣ-IPS_LIN` Lower Bound on `subsetSumUnivAxiom`:**
Every product-degree-`d` `Depth3SPSIPSProof ℚ [subsetSumUnivAxiom ℚ n]` has size at least
`2 ^ (n / 2) / 2 ^ d` (i.e., `2 ^ (n / 2) ≤ π.size * 2 ^ d`). -/
theorem subsetSumUniv_depth3_ips_exp_lb (n d : Nat)
    (π : Depth3SPSIPSProof ℚ [subsetSumUnivAxiom ℚ n])
    (hdeg : (π.axMults ⟨0, by simp⟩).HasProdDegreeBound d) :
    2 ^ (n / 2) ≤ π.size * 2 ^ d := by
  let m := n / 2
  let active : Fin (2 * m) → Fin (n + n * n) := fun j => ⟨j.val, by omega⟩
  have hinj : Function.Injective active := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa [active] using this)
  let matchPair : Fin m → Fin n × Fin n := fun k => (⟨k.val, by omega⟩, ⟨m + k.val, by omega⟩)
  let fixBool : Fin (n + n * n) → Bool := fun v =>
    decide (∃ k : Fin m, pairZVar (matchPair k) = v)
  have hg : ∀ b : Fin (2 * m) → Bool,
      (pairInnerProdAxiom ℚ m).eval (boolVec b) =
        (subsetSumUnivAxiom ℚ n).eval (boolVec (extendBoolFromMap active fixBool b)) := by
    intro b
    simp only [AlgCircuit.eval, pairInnerProdAxiom_evalHom, subsetSumUnivAxiom_evalHom]
    congr 1
    let a := extendBoolFromMap active fixBool b
    have hact : ∀ j : Fin (2 * m), a ⟨j.val, by omega⟩ = b j := fun j => by
      change a (active j) = b j
      dsimp only [a]
      exact extendBoolFromMap_active active hinj fixBool b j
    have hz_val : ∀ p : Fin n × Fin n,
        a (pairZVar p) = decide (∃ k : Fin m, matchPair k = p) := fun p => by
      have hinact : ∀ j : Fin (2 * m), active j ≠ pairZVar p := fun j hj => by
        have h1 := congrArg Fin.val hj
        simp only [active, pairZVar] at h1
        omega
      dsimp only [a]
      rw [extendBoolFromMap_inactive active fixBool b (pairZVar p) hinact]
      dsimp only [fixBool]
      congr 1
      apply propext
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, pairZVar_inj hk⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    have hsp_nd : (strictPairs n).Nodup := strictPairs_nodup n
    have hsp_mem : ∀ k : Fin m, matchPair k ∈ strictPairs n := fun k => by
      have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      simp only [strictPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨(matchPair k).1, (matchPair k).2, by simp [matchPair, hm0], rfl⟩
    have hmp_inj : Function.Injective matchPair := fun k₁ k₂ hk => by
      have := congrArg (fun p : Fin n × Fin n => p.1.val) hk
      simp [matchPair] at this
      exact Fin.ext this
    rw [← List.sum_toFinset _ hsp_nd]
    have hfilter : (∑ p ∈ (strictPairs n).toFinset,
        boolVec (F := ℚ) a (pairZVar p) *
        boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
        boolVec (F := ℚ) a ⟨p.2.val, by omega⟩) =
        ∑ p ∈ Finset.univ.image matchPair,
          boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
          boolVec (F := ℚ) a ⟨p.2.val, by omega⟩ := by
      have hsub_fin : Finset.univ.image matchPair ⊆ (strictPairs n).toFinset := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        exact List.mem_toFinset.mpr (hsp_mem k)
      rw [← Finset.sum_subset hsub_fin]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [boolVec]
        rw [hz_val (matchPair k)]
        simp [(⟨k, rfl⟩ : ∃ k', matchPair k' = matchPair k)]
      · intro p _ hnot
        have hex : ¬ ∃ k : Fin m, matchPair k = p := fun ⟨k, hk⟩ =>
          hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        simp only [boolVec]
        rw [hz_val p]
        simp [hex]
    rw [hfilter, Finset.sum_image (fun a _ b _ h => hmp_inj h)]
    apply Finset.sum_congr rfl
    intro k _
    have h1 := hact ⟨k.val, by omega⟩
    have h2 := hact ⟨m + k.val, by omega⟩
    simp only [boolVec]
    dsimp only [matchPair]
    rw [h1, h2]
  have hrank := fstw_depth3_ips_restrict_evalMatrix_rank_le (subsetSumUnivAxiom_nonvan_rat n)
    π hdeg active hinj fixBool (pairInnerProdAxiom ℚ m) hg (VarOrder.id (2 * m)) m
  rw [evalMatrix_pairInnerProd_invBool_rank_eq] at hrank
  have hmul := Nat.mul_le_mul_right (2 ^ d) hrank.2
  exact le_trans hrank.1 hmul

/-! ## Section 4: Unbounded-Degree Multilinear `ΣΠΣ-IPS_LIN` Exponential Lower Bound -/

private def nonConstFactor {R : Type} [Zero R] [DecidableEq R] {n K : Nat} (hK : K ≤ n)
    (χ : Fin K → Bool) (L : LinearForm R n) : Bool :=
  (List.finRange K).any (fun i => decide (L.coeffs ⟨i.val, by omega⟩ ≠ 0) && !χ i) &&
  (List.finRange K).any (fun i => decide (L.coeffs ⟨i.val, by omega⟩ ≠ 0) && χ i)

private def gateNonConstCount {R : Type} [Zero R] [DecidableEq R] {n K : Nat} (hK : K ≤ n)
    (χ : Fin K → Bool) (G : Depth3ProdGate R n) : Nat :=
  (G.factors.filter (nonConstFactor hK χ)).length

private theorem mixedFactorCount_le_gateNonConstCount {R : Type} [CommRing R] [DecidableEq R]
    {n K m : Nat} (hK : K ≤ n) (χ : Fin K → Bool)
    (active : Fin (2 * m) → Fin n) (fixVal : Fin n → R)
    (hL : ∀ j : Fin m, ∃ i : Fin K, χ i = false ∧ active ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩)
    (hR : ∀ j : Fin m, ∃ i : Fin K, χ i = true ∧ active ⟨m + j.val, by omega⟩ = ⟨i.val, by omega⟩)
    (G : Depth3ProdGate R n) :
    mixedFactorCount (VarOrder.id (2 * m)) m (restrictDepth3ProdGate active fixVal G) ≤
      gateNonConstCount hK χ G := by
  unfold mixedFactorCount gateNonConstCount restrictDepth3ProdGate
  have hsingle : ∀ L : LinearForm R n,
      linearFormIsMixed (VarOrder.id (2 * m)) m (restrictLinearForm active fixVal L) = true →
      nonConstFactor hK χ L = true := by
    intro L hm
    unfold linearFormIsMixed at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    have hnotL : ∃ k : Fin (2 * m), ¬ (k.val < m) ∧
        (restrictLinearForm active fixVal L).coeffs ((VarOrder.id (2 * m)).posToVar k) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hT : linearFormIsLeft (VarOrder.id (2 * m)) m (restrictLinearForm active fixVal L) = true := by
        unfold linearFormIsLeft
        rw [List.all_eq_true]
        intro k _
        by_cases hk : k.val < m
        · simp [hk]
        · simp [hk, hnone k (Nat.le_of_not_lt hk)]
      rw [hT] at hm; cases hm.1
    have hnotR : ∃ k : Fin (2 * m), ¬ (m ≤ k.val) ∧
        (restrictLinearForm active fixVal L).coeffs ((VarOrder.id (2 * m)).posToVar k) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hT : linearFormIsRight (VarOrder.id (2 * m)) m (restrictLinearForm active fixVal L) = true := by
        unfold linearFormIsRight
        rw [List.all_eq_true]
        intro k _
        by_cases hk : m ≤ k.val
        · simp [hk]
        · simp [hk, hnone k (Nat.lt_of_not_le hk)]
      rw [hT] at hm; cases hm.2
    obtain ⟨kR, hkR_ge, hkR_ne⟩ := hnotL
    obtain ⟨kL, hkL_lt, hkL_ne⟩ := hnotR
    have hkL' : kL.val < m := by omega
    have hkR' : kR.val - m < m := by omega
    obtain ⟨iL, hiL_c, hiL_a⟩ := hL ⟨kL.val, hkL'⟩
    obtain ⟨iR, hiR_c, hiR_a⟩ := hR ⟨kR.val - m, hkR'⟩
    have hfinL : (⟨kL.val, by omega⟩ : Fin (2 * m)) = kL := Fin.ext rfl
    have hfinR : (⟨m + (kR.val - m), by omega⟩ : Fin (2 * m)) = kR := Fin.ext (by dsimp; omega)
    simp only [restrictLinearForm, VarOrder.id] at hkL_ne hkR_ne
    have hcoeffL : L.coeffs ⟨iL.val, by omega⟩ ≠ 0 := by
      rwa [← hiL_a, hfinL]
    have hcoeffR : L.coeffs ⟨iR.val, by omega⟩ ≠ 0 := by
      rwa [← hiR_a, hfinR]
    unfold nonConstFactor
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨⟨iL, decide_eq_true hcoeffL, by simp [hiL_c]⟩,
      ⟨iR, decide_eq_true hcoeffR, by simp [hiR_c]⟩⟩
  let f := restrictLinearForm active fixVal
  have hlen_le : ∀ Ls : List (LinearForm R n),
      ((Ls.map f).filter (linearFormIsMixed (VarOrder.id (2 * m)) m)).length ≤
        (Ls.filter (nonConstFactor hK χ)).length := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons L Ls ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        by_cases hm : linearFormIsMixed (VarOrder.id (2 * m)) m (f L) = true
        · simp [hm, hsingle L hm, ih]
        · have hmf : linearFormIsMixed (VarOrder.id (2 * m)) m (f L) = false :=
            Bool.eq_false_iff.mpr hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte]
          cases nonConstFactor hK χ L <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  exact hlen_le G.factors

private theorem pow_six_sq_bound : ∀ s : Nat, 1 ≤ s → (2 * 2 ^ s - 2) ^ 2 ≤ 6 ^ s := by
  intro s hs
  match s with
  | 0 => omega
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 =>
      have hk : (2 * 2 ^ (k + 4) - 2) ^ 2 ≤ 4 * 4 ^ (k + 4) := by
        have h1 : 2 * 2 ^ (k + 4) - 2 ≤ 2 * 2 ^ (k + 4) := Nat.sub_le _ _
        have h2 : (2 * 2 ^ (k + 4)) ^ 2 = 4 * 4 ^ (k + 4) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm (k + 4) 2, pow_mul]
          norm_num
        exact (Nat.pow_le_pow_left h1 2).trans_eq h2
      have h46 : ∀ t : Nat, 4 * 4 ^ (t + 4) ≤ 6 ^ (t + 4) := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht =>
            have h4 : 4 * 4 ^ (t + 5) = 4 * (4 * 4 ^ (t + 4)) := by ring
            have h6 : 6 ^ (t + 5) = 6 * 6 ^ (t + 4) := by ring
            rw [h4, h6]
            have hle4 : 4 * (4 * 4 ^ (t + 4)) ≤ 6 * (4 * 4 ^ (t + 4)) := Nat.mul_le_mul_right _ (by omega)
            exact le_trans hle4 (Nat.mul_le_mul_left 6 iht)
      exact le_trans hk (h46 k)

private theorem sum_nonConst_single_subset {K : Nat} (S : Finset (Fin K)) :
    (∑ χ : {i : Fin K // i ∈ S} → Bool,
      if (∃ i : {i : Fin K // i ∈ S}, χ i = false) ∧ (∃ j : {i : Fin K // i ∈ S}, χ j = true)
      then 2 else 1) ^ 2 ≤ 6 ^ S.card := by
  classical
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero] at hS
    subst hS
    have hsub : Subsingleton ({i : Fin K // i ∈ (∅ : Finset (Fin K))} → Bool) :=
      ⟨fun f g => funext fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
    have h1 : (∑ χ : {i : Fin K // i ∈ (∅ : Finset (Fin K))} → Bool,
        if (∃ i, χ i = false) ∧ (∃ j, χ j = true) then 2 else 1) = 1 := by
      have huniq : (Finset.univ : Finset ({i : Fin K // i ∈ (∅ : Finset (Fin K))} → Bool)) =
          {fun x => False.elim (Finset.notMem_empty x.1 x.2)} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f _
      rw [huniq, Finset.sum_singleton]
      simp
    rw [h1]
    norm_num
  · have hpos : 1 ≤ S.card := Nat.pos_of_ne_zero hS
    let fAllFalse : {i : Fin K // i ∈ S} → Bool := fun _ => false
    let fAllTrue : {i : Fin K // i ∈ S} → Bool := fun _ => true
    have hne : fAllFalse ≠ fAllTrue := by
      intro h
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have := congrFun h ⟨x, hx⟩
      cases this
    have hsplit : (∑ χ : {i : Fin K // i ∈ S} → Bool,
        if (∃ i, χ i = false) ∧ (∃ j, χ j = true) then 2 else 1) =
        2 * 2 ^ S.card - 2 := by
      let P : ({i : Fin K // i ∈ S} → Bool) → Prop := fun χ =>
        (∃ i, χ i = false) ∧ (∃ j, χ j = true)
      have hnot : Finset.univ.filter (fun χ => ¬ P χ) = {fAllFalse, fAllTrue} := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, P, not_and_or, not_exists, Bool.not_eq_false, Bool.not_eq_true]
        constructor
        · rintro (h | h)
          · right; funext x; exact h x
          · left; funext x; exact h x
        · rintro (rfl | rfl)
          · right; intro x; rfl
          · left; intro x; rfl
      have hsum_all : (∑ χ : {i : Fin K // i ∈ S} → Bool,
          if P χ then 2 else 1) +
          (∑ χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 1) =
          ∑ _χ : {i : Fin K // i ∈ S} → Bool, 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)
          (f := fun χ => if P χ then 2 else 1)]
        have hp1 : (∑ χ ∈ Finset.univ.filter P, if P χ then 2 else 1) =
            ∑ _χ ∈ Finset.univ.filter P, 2 :=
          Finset.sum_congr rfl fun χ hχ => by simp [(Finset.mem_filter.mp hχ).2]
        have hp2 : (∑ χ ∈ Finset.univ.filter (fun χ => ¬ P χ), if P χ then 2 else 1) =
            ∑ _χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 1 :=
          Finset.sum_congr rfl fun χ hχ => by simp [(Finset.mem_filter.mp hχ).2]
        rw [hp1, hp2]
        have hp3 : (∑ χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 1) +
            (∑ χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 1) =
            ∑ _χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 2 := by
          rw [← Finset.sum_add_distrib]
        have hp4 : (∑ _χ ∈ Finset.univ.filter P, 2) +
            (∑ _χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 2) =
            ∑ _χ : {i : Fin K // i ∈ S} → Bool, 2 :=
          Finset.sum_filter_add_sum_filter_not Finset.univ P _
        omega
      have hc2 : (∑ χ ∈ Finset.univ.filter (fun χ => ¬ P χ), 1) = 2 := by
        rw [hnot, Finset.sum_pair hne]
      have htot : (∑ _χ : {i : Fin K // i ∈ S} → Bool, 2) = 2 * 2 ^ S.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_bool, smul_eq_mul, mul_comm]
      rw [hc2, htot] at hsum_all
      change (∑ χ : {i : Fin K // i ∈ S} → Bool, if P χ then 2 else 1) = 2 * 2 ^ S.card - 2
      omega
    rw [hsplit]
    exact pow_six_sq_bound S.card hpos

private theorem sum_nonConstProd_sq_le {K : Nat} :
    ∀ (Ss : List (Finset (Fin K))) (U : Finset (Fin K)),
      (∀ S ∈ Ss, S ⊆ U) → Ss.Pairwise Disjoint →
      (∑ χ : {i : Fin K // i ∈ U} → Bool,
        (Ss.map fun S =>
          if (∃ i : {i : Fin K // i ∈ U}, i.1 ∈ S ∧ χ i = false) ∧
             (∃ j : {i : Fin K // i ∈ U}, j.1 ∈ S ∧ χ j = true)
          then 2 else 1).prod) ^ 2 ≤ 6 ^ U.card := by
  classical
  intro Ss
  induction Ss with
  | nil =>
      intro U _ _
      simp only [List.map_nil, List.prod_nil, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, smul_eq_mul, mul_one]
      rw [← pow_mul, Nat.mul_comm U.card 2, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) U.card
  | cons S Ss ih =>
      intro U hU hdisj
      rw [List.pairwise_cons] at hdisj
      have hSU : S ⊆ U := hU S List.mem_cons_self
      let Rset : Finset (Fin K) := U \ S
      have hdisj_tail : ∀ T ∈ Ss, T ⊆ Rset := fun T hT x hxT => by
        rw [Finset.mem_sdiff]
        exact ⟨hU T (List.mem_cons_of_mem S hT) hxT,
          Finset.disjoint_right.mp (hdisj.1 T hT) hxT⟩
      let e : ({i : Fin K // i ∈ U} → Bool) ≃
          (({i : Fin K // i ∈ S} → Bool) × ({i : Fin K // i ∈ Rset} → Bool)) :=
        { toFun := fun χ => (fun i => χ ⟨i.1, hSU i.2⟩, fun i => χ ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
          invFun := fun p i => if hi : i.1 ∈ S then p.1 ⟨i.1, hi⟩
            else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
          left_inv := fun χ => by
            funext i; dsimp only; split_ifs with hi <;> rfl
          right_inv := fun p => by
            ext i
            · dsimp only; simp [i.2]
            · have hni : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
              dsimp only; simp [hni] }
      have hfactor : ∀ χ : {i : Fin K // i ∈ U} → Bool,
          ((S :: Ss).map fun T =>
            if (∃ i : {i : Fin K // i ∈ U}, i.1 ∈ T ∧ χ i = false) ∧
               (∃ j : {i : Fin K // i ∈ U}, j.1 ∈ T ∧ χ j = true)
            then 2 else 1).prod =
          (if (∃ i : {i : Fin K // i ∈ S}, (e χ).1 i = false) ∧
              (∃ j : {i : Fin K // i ∈ S}, (e χ).1 j = true)
           then 2 else 1) *
          (Ss.map fun T =>
            if (∃ i : {i : Fin K // i ∈ Rset}, i.1 ∈ T ∧ (e χ).2 i = false) ∧
               (∃ j : {i : Fin K // i ∈ Rset}, j.1 ∈ T ∧ (e χ).2 j = true)
            then 2 else 1).prod := by
        intro χ
        rw [List.map_cons, List.prod_cons]
        congr 1
        · have heq : ((∃ i : {i : Fin K // i ∈ U}, i.1 ∈ S ∧ χ i = false) ∧
              (∃ j : {i : Fin K // i ∈ U}, j.1 ∈ S ∧ χ j = true)) ↔
              ((∃ i : {i : Fin K // i ∈ S}, (e χ).1 i = false) ∧
              (∃ j : {i : Fin K // i ∈ S}, (e χ).1 j = true)) := by
            constructor
            · rintro ⟨⟨i, hiS, hif⟩, ⟨j, hjS, hjT⟩⟩
              exact ⟨⟨⟨i.1, hiS⟩, hif⟩, ⟨⟨j.1, hjS⟩, hjT⟩⟩
            · rintro ⟨⟨i, hif⟩, ⟨j, hjT⟩⟩
              exact ⟨⟨⟨i.1, hSU i.2⟩, i.2, hif⟩, ⟨⟨j.1, hSU j.2⟩, j.2, hjT⟩⟩
          exact if_congr heq rfl rfl
        · congr 1
          apply List.map_congr_left
          intro T hT
          have hTR := hdisj_tail T hT
          have heq : ((∃ i : {i : Fin K // i ∈ U}, i.1 ∈ T ∧ χ i = false) ∧
              (∃ j : {i : Fin K // i ∈ U}, j.1 ∈ T ∧ χ j = true)) ↔
              ((∃ i : {i : Fin K // i ∈ Rset}, i.1 ∈ T ∧ (e χ).2 i = false) ∧
              (∃ j : {i : Fin K // i ∈ Rset}, j.1 ∈ T ∧ (e χ).2 j = true)) := by
            constructor
            · rintro ⟨⟨i, hiT, hif⟩, ⟨j, hjT, hjT'⟩⟩
              exact ⟨⟨⟨i.1, hTR hiT⟩, hiT, hif⟩, ⟨⟨j.1, hTR hjT⟩, hjT, hjT'⟩⟩
            · rintro ⟨⟨i, hiT, hif⟩, ⟨j, hjT, hjT'⟩⟩
              exact ⟨⟨⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, hiT, hif⟩,
                ⟨⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩, hjT, hjT'⟩⟩
          exact if_congr heq rfl rfl
      simp_rw [hfactor]
      rw [Fintype.sum_equiv e _ (fun p =>
          (if (∃ i : {i : Fin K // i ∈ S}, p.1 i = false) ∧
              (∃ j : {i : Fin K // i ∈ S}, p.1 j = true)
           then 2 else 1) *
          (Ss.map fun T =>
            if (∃ i : {i : Fin K // i ∈ Rset}, i.1 ∈ T ∧ p.2 i = false) ∧
               (∃ j : {i : Fin K // i ∈ Rset}, j.1 ∈ T ∧ p.2 j = true)
            then 2 else 1).prod) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      dsimp only
      let F1 : ({i : Fin K // i ∈ S} → Bool) → Nat := fun p1 =>
        if (∃ i : {i : Fin K // i ∈ S}, p1 i = false) ∧
           (∃ j : {i : Fin K // i ∈ S}, p1 j = true) then 2 else 1
      let F2 : ({i : Fin K // i ∈ Rset} → Bool) → Nat := fun p2 =>
        (Ss.map fun T =>
          if (∃ i : {i : Fin K // i ∈ Rset}, i.1 ∈ T ∧ p2 i = false) ∧
             (∃ j : {i : Fin K // i ∈ Rset}, j.1 ∈ T ∧ p2 j = true) then 2 else 1).prod
      change (∑ x, ∑ y, F1 x * F2 y) ^ 2 ≤ 6 ^ U.card
      rw [← Finset.sum_mul_sum Finset.univ Finset.univ F1 F2]
      rw [mul_pow]
      have h1 := sum_nonConst_single_subset S
      have h2 := ih Rset hdisj_tail hdisj.2
      have hcard : S.card + Rset.card = U.card := by
        dsimp only [Rset]
        have hd : Disjoint S (U \ S) := Finset.disjoint_left.mpr fun _ hxS hxU =>
          (Finset.mem_sdiff.mp hxU).2 hxS
        rw [← Finset.card_union_of_disjoint hd, Finset.union_sdiff_of_subset hSU]
      rw [← hcard, pow_add]
      exact Nat.mul_le_mul h1 h2

private theorem multilinear_gateNonConst_sum_sq_le {R : Type} [CommRing R] [DecidableEq R]
    {n K : Nat} (hK : K ≤ n) {G : Depth3ProdGate R n} (hml : IsMultilinearProdGate G) :
    (∑ χ : Fin K → Bool, 2 ^ gateNonConstCount hK χ G) ^ 2 ≤ 6 ^ K := by
  classical
  let supp : LinearForm R n → Finset (Fin K) := fun L =>
    Finset.univ.filter fun i : Fin K => L.coeffs ⟨i.val, by omega⟩ ≠ 0
  let Ss : List (Finset (Fin K)) := G.factors.map supp
  have hsub : ∀ S ∈ Ss, S ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
  have hdisj : Ss.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [Ss, List.length_map] at ha hb
    simp only [Ss, List.getElem_map]
    rw [Finset.disjoint_left]
    intro i hia hib
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
    have heq := hml ⟨i.val, by omega⟩ a b ha hb hia hib
    omega
  have hbound := sum_nonConstProd_sq_le Ss Finset.univ hsub hdisj
  have hcardU : (Finset.univ : Finset (Fin K)).card = K := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hcardU] at hbound
  let eU : ({i : Fin K // i ∈ (Finset.univ : Finset (Fin K))} → Bool) ≃ (Fin K → Bool) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i => f i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_eq : (∑ χ : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))} → Bool,
      (Ss.map fun S =>
        if (∃ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))}, i.1 ∈ S ∧ χ i = false) ∧
           (∃ j : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))}, j.1 ∈ S ∧ χ j = true)
        then 2 else 1).prod) =
      ∑ χ : Fin K → Bool, 2 ^ gateNonConstCount hK χ G := by
    rw [Fintype.sum_equiv eU _ (fun χ => 2 ^ gateNonConstCount hK χ G)]
    intro χ
    have hprod_pow : ∀ Ls : List (LinearForm R n),
        ((Ls.map supp).map fun S =>
          if (∃ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))}, i.1 ∈ S ∧ χ i = false) ∧
             (∃ j : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))}, j.1 ∈ S ∧ χ j = true)
          then 2 else 1).prod =
          2 ^ (Ls.filter (nonConstFactor hK (eU χ))).length := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons L Ls ih =>
          rw [List.map_cons, List.map_cons, List.prod_cons, List.filter_cons, ih]
          have hcond : ((∃ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))},
              i.1 ∈ supp L ∧ χ i = false) ∧
              (∃ j : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))},
              j.1 ∈ supp L ∧ χ j = true)) ↔ nonConstFactor hK (eU χ) L = true := by
            unfold nonConstFactor
            simp only [supp, eU, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.and_eq_true, List.any_eq_true, List.mem_finRange]
            constructor
            · rintro ⟨⟨i, hi, hif⟩, ⟨j, hj, hjt⟩⟩
              exact ⟨⟨i.1, decide_eq_true hi, by simp [hif]⟩,
                ⟨j.1, decide_eq_true hj, by simp [hjt]⟩⟩
            · rintro ⟨⟨i, hi, hif⟩, ⟨j, hj, hjt⟩⟩
              have hif' : χ ⟨i, Finset.mem_univ i⟩ = false := by
                cases h : χ ⟨i, Finset.mem_univ i⟩ <;> simp_all
              have hjt' : χ ⟨j, Finset.mem_univ j⟩ = true := by
                cases h : χ ⟨j, Finset.mem_univ j⟩ <;> simp_all
              exact ⟨⟨⟨i, Finset.mem_univ i⟩, of_decide_eq_true hi, hif'⟩,
                ⟨⟨j, Finset.mem_univ j⟩, of_decide_eq_true hj, hjt'⟩⟩
          by_cases h : nonConstFactor hK (eU χ) L = true
          · simp [hcond.mpr h, h, List.length_cons, pow_succ']
          · have hnot : ¬ ((∃ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))},
                i.1 ∈ supp L ∧ χ i = false) ∧
                (∃ j : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K))},
                j.1 ∈ supp L ∧ χ j = true)) := fun hm => h (hcond.mp hm)
            simp only [hnot, h, ↓reduceIte, Bool.false_eq_true, one_mul]
    exact hprod_pow G.factors
  rwa [hsum_eq] at hbound

private theorem gateNonConstCount_sum_lt {R : Type} [CommRing R] [DecidableEq R]
    {n k : Nat} (hK : 10 * k ≤ n) (hk1 : 1 ≤ k) {G : Depth3ProdGate R n}
    (hml : IsMultilinearProdGate G) :
    (∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hK χ G) < 2 ^ (13 * k) := by
  have hsq := multilinear_gateNonConst_sum_sq_le hK hml
  have h6 : 6 ^ (10 * k) < (2 ^ (13 * k)) ^ 2 := by
    have h6_10 : 6 ^ 10 < 2 ^ 26 := by norm_num
    have hl : 6 ^ (10 * k) = (6 ^ 10) ^ k := by rw [pow_mul]
    have hr : (2 ^ (13 * k)) ^ 2 = (2 ^ 26) ^ k := by
      rw [← pow_mul, Nat.mul_comm (13 * k) 2, show 2 * (13 * k) = 26 * k by ring, pow_mul]
    rw [hl, hr]
    exact Nat.pow_lt_pow_left h6_10 (by omega)
  by_contra hge
  rw [not_lt] at hge
  exact absurd (Nat.pow_le_pow_left hge 2) (not_le_of_gt (lt_of_le_of_lt hsq h6))

private def boolColorWeight {m : Nat} (χ : Fin m → Bool) : Int :=
  ∑ i : Fin m, if χ i then 1 else 0

private theorem sum_boolColorWeight_variance (m : Nat) :
    (∑ χ : Fin m → Bool, (2 * boolColorWeight χ - (m : Int)) ^ 2) = (m : Int) * 2 ^ m := by
  induction m with
  | zero => simp [boolColorWeight]
  | succ m ih =>
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun χ => (χ 0, fun j => χ j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun χ => funext (Fin.cases rfl (fun _ => rfl))
          right_inv := fun p => Prod.ext rfl rfl }
      have he_symm : ∀ p : Bool × (Fin m → Bool), e.symm p = Fin.cases p.1 p.2 := fun _ => rfl
      have hw : ∀ p : Bool × (Fin m → Bool),
          boolColorWeight (e.symm p) = (if p.1 then 1 else 0) + boolColorWeight p.2 := fun p => by
        unfold boolColorWeight
        rw [Fin.sum_univ_succ, he_symm]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rfl
      rw [Fintype.sum_equiv e _ (fun p => (2 * boolColorWeight (e.symm p) - ((m + 1 : Nat) : Int)) ^ 2)
        (fun χ => by rw [Equiv.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [hw, Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ χ' : Fin m → Bool,
          (2 * (1 + boolColorWeight χ') - ((m + 1 : Nat) : Int)) ^ 2 +
          (2 * (0 + boolColorWeight χ') - ((m + 1 : Nat) : Int)) ^ 2 =
          2 * (2 * boolColorWeight χ' - (m : Int)) ^ 2 + 2 := fun χ' => by
        push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      have hcard : (∑ _χ' : Fin m → Bool, (2 : Int)) = 2 * 2 ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
      rw [hcard]
      push_cast; ring

private def IsBalancedBipartition (k : Nat) (χ : Fin (10 * k) → Bool) : Prop :=
  4 * k ≤ ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = false).card ∧
  4 * k ≤ ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = true).card

private instance (k : Nat) : DecidablePred (IsBalancedBipartition k) := fun _χ => by
  unfold IsBalancedBipartition
  infer_instance

private theorem balancedBipartitions_card_ge (k : Nat) (hk : 3 ≤ k) :
    2 ^ (10 * k - 1) ≤
      ((Finset.univ : Finset (Fin (10 * k) → Bool)).filter (IsBalancedBipartition k)).card := by
  let good := (Finset.univ : Finset (Fin (10 * k) → Bool)).filter (IsBalancedBipartition k)
  let bad := (Finset.univ : Finset (Fin (10 * k) → Bool)).filter (fun χ => ¬ IsBalancedBipartition k χ)
  have htot : good.card + bad.card = 2 ^ (10 * k) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hbad_sq : ∀ χ ∈ bad,
      (4 * ((k + 1 : Nat) : Int) ^ 2) ≤ (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) ^ 2 := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    have hnot := hχ.2
    unfold IsBalancedBipartition at hnot
    have hsum_lr : ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = false).card +
        ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = true).card = 10 * k := by
      have h1 : (Finset.univ : Finset (Fin (10 * k))).filter (fun i => χ i = false) =
          (Finset.univ : Finset (Fin (10 * k))).filter (fun i => ¬ (χ i = true)) := by
        ext i; simp [Bool.not_eq_true]
      rw [Nat.add_comm, h1, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fin]
    have hw_eq : boolColorWeight χ =
        (((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = true).card : Int) := by
      unfold boolColorWeight
      have hbo : (∑ i : Fin (10 * k), (if χ i then (1 : Int) else 0)) =
          ∑ i : Fin (10 * k), if χ i = true then (1 : Int) else 0 := by
        apply Finset.sum_congr rfl; intro i _; by_cases h : χ i = true <;> simp [h]
      rw [hbo, Finset.sum_boole]
    have hnot_or : ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = false).card < 4 * k ∨
        ((Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = true).card < 4 * k := by
      rw [not_and_or, not_le, not_le] at hnot
      exact hnot
    have hbound : 2 * ((k + 1 : Nat) : Int) ≤ 2 * boolColorWeight χ - ((10 * k : Nat) : Int) ∨
        2 * ((k + 1 : Nat) : Int) ≤ ((10 * k : Nat) : Int) - 2 * boolColorWeight χ := by
      rcases hnot_or with hl | hr
      · left; omega
      · right; omega
    rcases hbound with hpos | hneg
    · calc 4 * ((k + 1 : Nat) : Int) ^ 2
          = (2 * ((k + 1 : Nat) : Int)) * (2 * ((k + 1 : Nat) : Int)) := by push_cast; ring
        _ ≤ (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) *
            (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) :=
            mul_self_le_mul_self (by positivity) hpos
        _ = (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) ^ 2 := by ring
    · calc 4 * ((k + 1 : Nat) : Int) ^ 2
          = (2 * ((k + 1 : Nat) : Int)) * (2 * ((k + 1 : Nat) : Int)) := by push_cast; ring
        _ ≤ (((10 * k : Nat) : Int) - 2 * boolColorWeight χ) *
            (((10 * k : Nat) : Int) - 2 * boolColorWeight χ) :=
            mul_self_le_mul_self (by positivity) hneg
        _ = (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) ^ 2 := by ring
  have hbad_sum : (bad.card : Int) * (4 * ((k + 1 : Nat) : Int) ^ 2) ≤
      ((10 * k : Nat) : Int) * (2 : Int) ^ (10 * k) := by
    calc (bad.card : Int) * (4 * ((k + 1 : Nat) : Int) ^ 2)
        = ∑ _χ ∈ bad, (4 * ((k + 1 : Nat) : Int) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ bad, (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) ^ 2 :=
          Finset.sum_le_sum hbad_sq
      _ ≤ ∑ χ : Fin (10 * k) → Bool, (2 * boolColorWeight χ - ((10 * k : Nat) : Int)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = ((10 * k : Nat) : Int) * (2 : Int) ^ (10 * k) := sum_boolColorWeight_variance (10 * k)
  have hk_cmp : ((10 * k : Nat) : Int) ≤ 2 * ((k + 1 : Nat) : Int) ^ 2 := by
    push_cast
    nlinarith
  have h2pow : (2 : Int) ^ (10 * k) = 2 * (2 : Int) ^ (10 * k - 1) := by
    have hpos : 1 ≤ 10 * k := by omega
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hbad_le : (bad.card : Int) ≤ (2 : Int) ^ (10 * k - 1) := by
    have h1 : (bad.card : Int) * (4 * ((k + 1 : Nat) : Int) ^ 2) ≤
        (2 : Int) ^ (10 * k - 1) * (4 * ((k + 1 : Nat) : Int) ^ 2) := by
      calc (bad.card : Int) * (4 * ((k + 1 : Nat) : Int) ^ 2)
          ≤ ((10 * k : Nat) : Int) * (2 : Int) ^ (10 * k) := hbad_sum
        _ ≤ (2 * ((k + 1 : Nat) : Int) ^ 2) * (2 * (2 : Int) ^ (10 * k - 1)) := by
            rw [h2pow]
            exact mul_le_mul_of_nonneg_right hk_cmp (by positivity)
        _ = (2 : Int) ^ (10 * k - 1) * (4 * ((k + 1 : Nat) : Int) ^ 2) := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hbad_nat : bad.card ≤ 2 ^ (10 * k - 1) := by exact_mod_cast hbad_le
  have h2tot : 2 * 2 ^ (10 * k - 1) = 2 ^ (10 * k) := by
    have hpos : 1 ≤ 10 * k := by omega
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  change 2 ^ (10 * k - 1) ≤ good.card
  omega

/-- **Unconditional Exponential Lower Bound for Unbounded-Degree Multilinear `ΣΠΣ-IPS_LIN`
(`subsetSumUniv_multilinear_sps_ips_exp_lb`):**
For every `n ≥ 30` and every multilinear depth-3 `ΣΠΣ-IPS_LIN` refutation `π` of
`subsetSumUnivAxiom ℚ n` (with **unbounded** product degree), `2 ^ (n / 10 - 1) ≤ π.size`. -/
theorem subsetSumUniv_multilinear_sps_ips_exp_lb (n : Nat) (hn : 30 ≤ n)
    (π : Depth3SPSIPSProof ℚ [subsetSumUnivAxiom ℚ n])
    (hml : π.IsMultilinear) :
    2 ^ (n / 10 - 1) ≤ π.size := by
  classical
  let k := n / 10
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hK : 10 * k ≤ n := by dsimp only [k]; omega
  have hKN : 10 * k ≤ n + n * n := by omega
  let C := π.axMults ⟨0, by simp⟩
  have hCml : IsMultilinearDepth3SPS C := hml.1 ⟨0, by simp⟩
  have hCsz : C.size ≤ π.size := by
    have h1 := depth3SPS_size_le_fullSize C
    have hfin1 : List.finRange ([subsetSumUnivAxiom ℚ n] : List (AlgCircuit ℚ (n + n * n))).length =
        [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    have h2 : fullSizeDepth3SPS C ≤ π.size := by
      unfold Depth3SPSIPSProof.size
      dsimp only [C]
      rw [hfin1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    exact le_trans h1 h2
  have hgood_bound : ∀ χ : Fin (10 * k) → Bool, IsBalancedBipartition k χ →
      2 ^ (4 * k) ≤ (C.gates.map fun G => 2 ^ gateNonConstCount hKN χ G).sum := by
    intro χ hbal
    let Llist : List (Fin (10 * k)) := (List.finRange (10 * k)).filter fun i => !χ i
    let Rlist : List (Fin (10 * k)) := (List.finRange (10 * k)).filter fun i => χ i
    have hLlen : 4 * k ≤ Llist.length := by
      have h1 : Llist.Nodup := (List.nodup_finRange _).filter _
      have hcard := List.toFinset_card_of_nodup h1
      have hset : Llist.toFinset = (Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = false := by
        ext i; simp [Llist]
      rw [← hcard, hset]
      exact hbal.1
    have hRlen : 4 * k ≤ Rlist.length := by
      have h1 : Rlist.Nodup := (List.nodup_finRange _).filter _
      have hcard := List.toFinset_card_of_nodup h1
      have hset : Rlist.toFinset = (Finset.univ : Finset (Fin (10 * k))).filter fun i => χ i = true := by
        ext i; simp [Rlist]
      rw [← hcard, hset]
      exact hbal.2
    let active : Fin (2 * (4 * k)) → Fin (n + n * n) := fun j =>
      if hj : j.val < 4 * k then ⟨(Llist[j.val]'(by omega)).val, by omega⟩
      else ⟨(Rlist[j.val - 4 * k]'(by omega)).val, by omega⟩
    have hL_nodup : Llist.Nodup := (List.nodup_finRange _).filter _
    have hR_nodup : Rlist.Nodup := (List.nodup_finRange _).filter _
    have hLR_disj : ∀ a b : Nat, (ha : a < 4 * k) → (hb : b < 4 * k) →
        (Llist[a]'(by omega)).val ≠ (Rlist[b]'(by omega)).val := by
      intro a b ha hb heq
      have hLa : χ (Llist[a]'(by omega)) = false := by
        have hm := List.mem_filter.mp (List.getElem_mem (by omega : a < Llist.length))
        simpa using hm.2
      have hRb : χ (Rlist[b]'(by omega)) = true := by
        have hm := List.mem_filter.mp (List.getElem_mem (by omega : b < Rlist.length))
        simpa using hm.2
      have hfin : (Llist[a]'(by omega)) = (Rlist[b]'(by omega)) := Fin.ext heq
      rw [hfin, hRb] at hLa
      cases hLa
    have hinj : Function.Injective active := by
      intro j₁ j₂ hj
      dsimp only [active] at hj
      by_cases h1 : j₁.val < 4 * k <;> by_cases h2 : j₂.val < 4 * k
      · simp only [h1, h2, ↓reduceDIte] at hj
        have hfin : Llist[j₁.val]'(by omega) = Llist[j₂.val]'(by omega) :=
          Fin.ext (by simpa using congrArg (Fin.val (n := n + n * n)) hj)
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp hfin
        exact Fin.ext this
      · simp only [h1, h2, ↓reduceDIte] at hj
        exact absurd (congrArg Fin.val hj) (hLR_disj j₁.val (j₂.val - 4 * k) h1 (by omega))
      · simp only [h1, h2, ↓reduceDIte] at hj
        exact absurd (congrArg Fin.val hj).symm (hLR_disj j₂.val (j₁.val - 4 * k) h2 (by omega))
      · simp only [h1, h2, ↓reduceDIte] at hj
        have hfin : Rlist[j₁.val - 4 * k]'(by omega) = Rlist[j₂.val - 4 * k]'(by omega) :=
          Fin.ext (by simpa using congrArg (Fin.val (n := n + n * n)) hj)
        have := (List.Nodup.getElem_inj_iff hR_nodup).mp hfin
        exact Fin.ext (by omega)
    let uVar : Fin (4 * k) → Fin n := fun j => ⟨(Llist[j.val]'(by omega)).val, by omega⟩
    let vVar : Fin (4 * k) → Fin n := fun j => ⟨(Rlist[j.val]'(by omega)).val, by omega⟩
    let matchPair : Fin (4 * k) → Fin n × Fin n := fun j =>
      if (uVar j).val < (vVar j).val then (uVar j, vVar j) else (vVar j, uVar j)
    have hmp_lt : ∀ j : Fin (4 * k), (matchPair j).1.val < (matchPair j).2.val := fun j => by
      simp only [matchPair]
      split_ifs with h
      · exact h
      · have hne := hLR_disj j.val j.val j.isLt j.isLt
        exact Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun h' => hne h'.symm)
    have hmp_inj : Function.Injective matchPair := by
      intro j₁ j₂ hj
      by_contra hne
      have hset : ({(matchPair j₁).1, (matchPair j₁).2} : Finset (Fin n)) =
          {(matchPair j₂).1, (matchPair j₂).2} := by rw [hj]
      have hmem : (uVar j₁) ∈ ({(matchPair j₁).1, (matchPair j₁).2} : Finset (Fin n)) := by
        dsimp only [matchPair]; split_ifs <;> simp
      rw [hset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      dsimp only [matchPair] at hmem
      split_ifs at hmem <;> rcases hmem with hA | hB
      · have hfin : Llist[j₁.val]'(by omega) = Llist[j₂.val]'(by omega) :=
          Fin.ext (by simpa [uVar] using congrArg Fin.val hA)
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hfin))
      · exact absurd (by simpa [uVar] using congrArg Fin.val hB) (hLR_disj j₁.val j₂.val j₁.isLt j₂.isLt)
      · exact absurd (by simpa [uVar] using congrArg Fin.val hA) (hLR_disj j₁.val j₂.val j₁.isLt j₂.isLt)
      · have hfin : Llist[j₁.val]'(by omega) = Llist[j₂.val]'(by omega) :=
          Fin.ext (by simpa [uVar] using congrArg Fin.val hB)
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hfin))
    let fixBool : Fin (n + n * n) → Bool := fun v =>
      decide (∃ j : Fin (4 * k), pairZVar (matchPair j) = v)
    have hg : ∀ b : Fin (2 * (4 * k)) → Bool,
        (pairInnerProdAxiom ℚ (4 * k)).eval (boolVec b) =
          (subsetSumUnivAxiom ℚ n).eval (boolVec (extendBoolFromMap active fixBool b)) := by
      intro b
      simp only [AlgCircuit.eval, pairInnerProdAxiom_evalHom, subsetSumUnivAxiom_evalHom]
      congr 1
      let a := extendBoolFromMap active fixBool b
      have hact_L : ∀ j : Fin (4 * k), a ⟨(uVar j).val, by omega⟩ = b ⟨j.val, by omega⟩ := fun j => by
        have hj : (⟨(uVar j).val, by omega⟩ : Fin (n + n * n)) = active ⟨j.val, by omega⟩ := by
          simp [active, uVar, j.isLt]
        rw [hj]; dsimp only [a]; exact extendBoolFromMap_active active hinj fixBool b ⟨j.val, by omega⟩
      have hact_R : ∀ j : Fin (4 * k), a ⟨(vVar j).val, by omega⟩ = b ⟨4 * k + j.val, by omega⟩ := fun j => by
        have hj : (⟨(vVar j).val, by omega⟩ : Fin (n + n * n)) = active ⟨4 * k + j.val, by omega⟩ := by
          have hnot : ¬ (4 * k + j.val < 4 * k) := by omega
          simp [active, vVar, hnot]
        rw [hj]; dsimp only [a]; exact extendBoolFromMap_active active hinj fixBool b ⟨4 * k + j.val, by omega⟩
      have hz_val : ∀ p : Fin n × Fin n,
          a (pairZVar p) = decide (∃ j : Fin (4 * k), matchPair j = p) := fun p => by
        have hinact : ∀ q : Fin (2 * (4 * k)), active q ≠ pairZVar p := fun q hq => by
          have h1 := congrArg Fin.val hq
          have hlt : (active q).val < n := by
            dsimp only [active]
            split_ifs with hq'
            · exact lt_of_lt_of_le (Llist[q.val]'(by omega)).isLt hK
            · exact lt_of_lt_of_le (Rlist[q.val - 4 * k]'(by omega)).isLt hK
          have hge : n ≤ (pairZVar p).val := by simp [pairZVar]
          omega
        dsimp only [a]
        rw [extendBoolFromMap_inactive active fixBool b (pairZVar p) hinact]
        dsimp only [fixBool]
        congr 1
        apply propext
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨j, pairZVar_inj hj⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
      have hsp_nd : (strictPairs n).Nodup := strictPairs_nodup n
      have hsp_mem : ∀ j : Fin (4 * k), matchPair j ∈ strictPairs n := fun j => by
        simp only [strictPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
          List.mem_filter, decide_eq_true_eq]
        exact ⟨(matchPair j).1, (matchPair j).2, hmp_lt j, rfl⟩
      rw [← List.sum_toFinset _ hsp_nd]
      have hfilter : (∑ p ∈ (strictPairs n).toFinset,
          boolVec (F := ℚ) a (pairZVar p) *
          boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
          boolVec (F := ℚ) a ⟨p.2.val, by omega⟩) =
          ∑ p ∈ Finset.univ.image matchPair,
            boolVec (F := ℚ) a ⟨p.1.val, by omega⟩ *
            boolVec (F := ℚ) a ⟨p.2.val, by omega⟩ := by
        have hsub_fin : Finset.univ.image matchPair ⊆ (strictPairs n).toFinset := by
          intro p hp; rw [Finset.mem_image] at hp; obtain ⟨j, _, rfl⟩ := hp
          exact List.mem_toFinset.mpr (hsp_mem j)
        rw [← Finset.sum_subset hsub_fin]
        · apply Finset.sum_congr rfl; intro p hp
          rw [Finset.mem_image] at hp; obtain ⟨j, _, rfl⟩ := hp
          simp only [boolVec]
          rw [hz_val (matchPair j)]
          simp [(⟨j, rfl⟩ : ∃ j', matchPair j' = matchPair j)]
        · intro p _ hnot
          have hex : ¬ ∃ j : Fin (4 * k), matchPair j = p := fun ⟨j, hj⟩ =>
            hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp only [boolVec]
          rw [hz_val p]; simp [hex]
      rw [hfilter, Finset.sum_image (fun a _ b _ h => hmp_inj h)]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [matchPair]
      split_ifs <;> dsimp only
      · simp only [boolVec]; rw [hact_L j, hact_R j]
      · simp only [boolVec]; rw [hact_R j, hact_L j]; ring
    have hrank := fstw_multilinear_ips_restrict_evalMatrix_rank_le (subsetSumUnivAxiom_nonvan_rat n)
      π active hinj fixBool (pairInnerProdAxiom ℚ (4 * k)) hg (VarOrder.id (2 * (4 * k))) (4 * k)
    rw [evalMatrix_pairInnerProd_invBool_rank_eq] at hrank
    have hL_map : ∀ j : Fin (4 * k),
        ∃ i : Fin (10 * k), χ i = false ∧ active ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩ := fun j => by
      have hm := List.mem_filter.mp (List.getElem_mem (by omega : j.val < Llist.length))
      refine ⟨Llist[j.val]'(by omega), by simpa using hm.2, ?_⟩
      simp [active, j.isLt]
    have hR_map : ∀ j : Fin (4 * k),
        ∃ i : Fin (10 * k), χ i = true ∧ active ⟨4 * k + j.val, by omega⟩ = ⟨i.val, by omega⟩ := fun j => by
      have hm := List.mem_filter.mp (List.getElem_mem (by omega : j.val < Rlist.length))
      refine ⟨Rlist[j.val]'(by omega), by simpa using hm.2, ?_⟩
      have hnot : ¬ (4 * k + j.val < 4 * k) := by omega
      simp [active, hnot]
    have hgate_le : ((restrictDepth3SPS active (boolVec fixBool) C).gates.map
        fun G => 2 ^ mixedFactorCount (VarOrder.id (2 * (4 * k))) (4 * k) G).sum ≤
        (C.gates.map fun G => 2 ^ gateNonConstCount hKN χ G).sum := by
      unfold restrictDepth3SPS
      rw [List.map_map]
      have hgen : ∀ Gs : List (Depth3ProdGate ℚ (n + n * n)),
          (Gs.map (fun x => 2 ^ mixedFactorCount (VarOrder.id (2 * (4 * k))) (4 * k)
            (restrictDepth3ProdGate active (boolVec fixBool) x))).sum ≤
          (Gs.map fun G => 2 ^ gateNonConstCount hKN χ G).sum := by
        intro Gs
        induction Gs with
        | nil => simp
        | cons G Gs ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := mixedFactorCount_le_gateNonConstCount hKN χ active (boolVec fixBool) hL_map hR_map G
            have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
            omega
      exact hgen C.gates
    exact le_trans hrank hgate_le
  let good := (Finset.univ : Finset (Fin (10 * k) → Bool)).filter (IsBalancedBipartition k)
  have hsum_good : good.card * 2 ^ (4 * k) ≤
      (C.gates.map fun G => ∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G).sum := by
    calc good.card * 2 ^ (4 * k)
        = ∑ _χ ∈ good, 2 ^ (4 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ χ ∈ good, (C.gates.map fun G => 2 ^ gateNonConstCount hKN χ G).sum :=
          Finset.sum_le_sum fun χ hχ => hgood_bound χ (Finset.mem_filter.mp hχ).2
      _ ≤ ∑ χ : Fin (10 * k) → Bool, (C.gates.map fun G => 2 ^ gateNonConstCount hKN χ G).sum :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = (C.gates.map fun G => ∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G).sum := by
          clear * -
          induction C.gates with
          | nil => simp
          | cons G Gs ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [Finset.sum_add_distrib, ih]
  have hsum_upper : (C.gates.map fun G => ∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G).sum ≤
      C.size * 2 ^ (13 * k) := by
    have hgate : ∀ G ∈ C.gates,
        (∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G) ≤ 2 ^ (13 * k) := fun G hG =>
      Nat.le_of_lt (gateNonConstCount_sum_lt hKN (by omega) (hCml G hG))
    have hgen : ∀ Gs : List (Depth3ProdGate ℚ (n + n * n)),
        (∀ G ∈ Gs, (∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G) ≤ 2 ^ (13 * k)) →
        (Gs.map fun G => ∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G).sum ≤
          Gs.length * 2 ^ (13 * k) := by
      intro Gs hGs
      induction Gs with
      | nil => simp
      | cons G Gs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hGs G List.mem_cons_self
          have h2 := ih (fun G' hG' => hGs G' (List.mem_cons_of_mem G hG'))
          calc (∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G) +
                (Gs.map fun G => ∑ χ : Fin (10 * k) → Bool, 2 ^ gateNonConstCount hKN χ G).sum
              ≤ 2 ^ (13 * k) + Gs.length * 2 ^ (13 * k) := Nat.add_le_add h1 h2
            _ = (Gs.length + 1) * 2 ^ (13 * k) := by
                rw [Nat.add_comm, ← Nat.succ_mul]
    have hlen := hgen C.gates hgate
    have hsz : C.gates.length ≤ C.size := by unfold Depth3SPS.size; omega
    exact le_trans hlen (Nat.mul_le_mul_right _ hsz)
  have hbal_card := balancedBipartitions_card_ge k hk3
  have hmul_low : 2 ^ (10 * k - 1) * 2 ^ (4 * k) ≤ good.card * 2 ^ (4 * k) :=
    Nat.mul_le_mul_right _ hbal_card
  have hpow_comb : 2 ^ (10 * k - 1) * 2 ^ (4 * k) = 2 ^ (k - 1) * 2 ^ (13 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hle_fin : 2 ^ (k - 1) * 2 ^ (13 * k) ≤ C.size * 2 ^ (13 * k) := by
    rw [← hpow_comb]
    exact le_trans hmul_low (le_trans hsum_good hsum_upper)
  have hpos : 0 < 2 ^ (13 * k) := pow_pos (by omega) _
  have hC_lb : 2 ^ (k - 1) ≤ C.size := Nat.le_of_mul_le_mul_right hle_fin hpos
  exact le_trans hC_lb hCsz

end PNP.SubsetSumROABPIPSLowerBound
