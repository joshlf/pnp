/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OntoAndBijectivePHPCore
import PNP.GraphBijectivePHPExpanderResLB
import PNP.BIKPPWBijectivePHPAC0FregeLB
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.QueryTFNPProofComplexityBridge

/-!
# Pigeonhole Variants, Algebraic/Logical Lattice, and `QueryTFNP` Atlas

Synthesizes the complete proof-complexity and black-box `QueryTFNP` taxonomy of the pigeonhole
variants (`PHP`, `FPHP`, `OntoPHP`, `BijectivePHP` = `OntoFPHP`, and `GraphOntoFPHP`) across all
four modules of this development:

1. **All-Ring Polynomial-Size `PCR` Collapse of Dense `bijectivePHPCNF n`:**
   Constructs an explicit twin-literal Polynomial Calculus with Resolution (`PCRProof`) refutation
   of dense `bijectivePHPCNF n` (`pcr_refutes_bijectivePHPCNF_poly`) of monomial size `O(n^4)` over
   *every* nontrivial commutative ring `R`, pairing with cubic Cutting Planes
   (`cp_refutes_bijectivePHPCNF_cubic`) and quartic `LinearIPS`
   (`linearIPS_refutes_bijectivePHPCNF_quartic`).
2. **4-Tier Pigeonhole Proof-Complexity Lattice & Separation Matrix:**
   Transfers the BIKPPW exponential `AC⁰_d`-Frege lower bound downward from `bijectivePHPCNF` to
   `fphpCNF`, `ontoPHPCNF`, and `phpCNF` (`fphpCNF_ac0Frege_exp_lb`, `ontoPHPCNF_ac0Frege_exp_lb`,
   `phpCNF_ac0Frege_exp_lb`), and assembles `fourTierPigeonholeLattice` contrasting `TreeRes`,
   `DAGRes`, `AC⁰_d-Frege`, `PK-Frege`, `Frege`, `CP`, `NS_F`, `AlgNS_F`, `PC_F`, `PCR_F`,
   `LinearIPS_F`, and `IPS_F` across all four PHP tiers and bounded-degree `GraphOntoFPHP`.
3. **`QueryTFNP` Pentagram, `BijectivePigeon ∈ PPA ∩ PPP`, and Degree-Reduction Dichotomy:**
   Defines `bijectivePigeonProblem`, proves `BijectivePigeon ∈ PPA ∩ PPP` (`bijectivePigeon_in_ppa`,
   `bijectivePigeon_in_ppp`) in sharp contrast with `Pigeon ∈ PPP \ PPA` (and `∉ PPA_p` for all
   primes `p`), connects BCEIP Nullstellensatz degree barriers (`> n/2` on `FPHP` vs. `≤ 1` on
   `ontoFPHPAxioms` and `≤ Δ` on `graphBijectivePHPCNF`) to the full `TFNP` pentagram separations,
   and proves `pigeonhole_variants_proof_and_tfnp_grand_atlas`.

## References

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, Pavel Pudlák, and Alan Woods,
  *Exponential lower bounds for the pigeonhole principle*, in *Proceedings of the 24th Annual ACM
  Symposium on Theory of Computing (STOC 1992)*, pp. 200–219, 1992.
- Eli Ben-Sasson and Avi Wigderson, *Short proofs are narrow—resolution made simple*, Journal of
  the ACM 48(2):149–169, 2001, `doi:10.1145/375827.375835`.
- Alexander A. Razborov, *Lower bounds for the polynomial calculus*, Computational Complexity
  7(4):291–324, 1998.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi, *The relative
  complexity of NP search problems*, Journal of Computer and System Sciences 57(1):3–19, 1998.
- Søren Riis, *A complexity gap for tree resolution*, Computational Complexity 10(3):179–209,
  2001.
-/

namespace PNP.PigeonholeVariantsAndTFNPAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.IdealProofSystem
  (NSProof nsCNFSystem cnfToPolySystem linearIPSCNFSystem ipsCNFSystem fregeSymbolSystem)
open PNP.PolynomialCalculusPHP
  (fphpAxioms ontoFPHPAxioms fphpCNFAxioms phpCNFM fphpCNFM
   linearIPS_p_simulates_ns linearIPS_p_simulates_pc ips_p_simulates_pc)
open PNP.AlgebraicProofCore (pcCNFSystem)
open PNP.AC0FregeTseitinCore (ontoHoleClause pigeonFuncClause)
open PNP.AlgebraicProofCore
  (AlgNSRefutation algNSCNFSystem pcrCNFSystem PCRProof PCStep pcEvalStep pcLinesAux pcLines
   pcLinesAux_append pcLinesAux_getD_lt pcLinesAux_length_eq pcrAxioms pcrVar pcrClausePoly
   twinBoolAx polySize polySize_add_le polySize_mul_le polySize_smul_le polySize_neg
   polySize_C_le polySize_X_le)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.AC02FregeWRPBarrier (AC02Formula)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation ac0PKFregeSystem)
open PNP.AC0FregeTseitinCore (ac0Frege_fOntoPhp_exp_lower_bound_of_pow)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ModularFregeHierarchy (pkFrege_strictly_p_dominates_ac0PKFrege psimulates_trans)
open PNP.PKFregeToFregeCompiler (frege_p_simulates_pkFrege)
open PNP.RazborovPCPHPLowerBound
  (pc_fphp_degree_lower_bound pcr_fphp_degree_lower_bound ns_fphp_degree_lower_bound
   pc_fphpCNF_degree_lower_bound pcr_fphpCNF_degree_lower_bound ns_fphpCNF_degree_lower_bound
   pc_php_degree_lower_bound ns_php_degree_lower_bound
   pc_fphp_exponential_monomial_size_lower_bound pc_php_exponential_monomial_size_lower_bound
   ns_fphp_exponential_size_lower_bound ns_php_exponential_size_lower_bound
   ips_lin_exponentially_beats_ns_and_pc_on_php)
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BIKPPWBijectivePHPAC0FregeLB
open PNP.QueryTFNP
open PNP.BCEIPTFNP
open PNP.QueryTFNPBridge

/-! ## Section 1: All-Ring Polynomial-Size `PCR` Refutation of Dense `bijectivePHPCNF n` -/

private theorem polySize_X_mul_le_pat {R : Type} [CommRing R] {m : Nat}
    (v : Fin m) (p : MvPolynomial (Fin m) R) :
    polySize (MvPolynomial.X v * p) ≤ polySize p := by
  have h1 := polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin m) R) p
  have h2 := Nat.mul_le_mul_right (polySize p) (polySize_X_le (R := R) v)
  simpa only [Nat.one_mul] using le_trans h1 h2

private theorem polySize_sub_le_pat {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polySize (p - q) ≤ polySize p + polySize q := by
  rw [sub_eq_add_neg]
  simpa only [polySize_neg] using polySize_add_le p (-q)

private theorem polySize_twinBoolAx_le_pat {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polySize (twinBoolAx R v) ≤ 3 := by
  dsimp only [twinBoolAx]
  have h1 := polySize_sub_le_pat
    (MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false) : MvPolynomial (Fin (2 * n)) R)
    (1 : MvPolynomial (Fin (2 * n)) R)
  have h2 := polySize_add_le
    (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * n)) R)
    (MvPolynomial.X (pcrVar v false))
  have h3 := polySize_X_le (R := R) (pcrVar v true)
  have h4 := polySize_X_le (R := R) (pcrVar v false)
  have h5 : polySize (1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
    rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R))]
    exact polySize_C_le 1
  omega

private theorem polySize_pcrClausePoly_le_pat {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) : polySize (pcrClausePoly R c) ≤ 1 := by
  dsimp only [pcrClausePoly]
  induction c with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R))]
      exact polySize_C_le 1
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons]
      exact le_trans (polySize_X_mul_le_pat _ _) ih

private theorem polySize_list_sum_le_pat {R : Type} [CommRing R] {m : Nat} :
    ∀ xs : List (MvPolynomial (Fin m) R),
      polySize xs.sum ≤ (xs.map polySize).sum
  | [] => by simp [polySize]
  | x :: xs => by
      simp only [List.sum_cons, List.map_cons]
      exact le_trans (polySize_add_le x xs.sum) (Nat.add_le_add_left (polySize_list_sum_le_pat xs) _)

private theorem polySize_map_X_le_pat {R α : Type} [CommRing R] {m : Nat}
    (f : α → Fin m) (xs : List α) :
    polySize (xs.map fun a => (MvPolynomial.X (f a) : MvPolynomial (Fin m) R)).sum ≤ xs.length := by
  refine le_trans (polySize_list_sum_le_pat _) ?_
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := polySize_X_le (R := R) (f a)
      omega

private def clausePosPat {n : Nat} (c : Clause n) : List (Clause n) → Nat
  | [] => 0
  | x :: xs => if c = x then 0 else clausePosPat c xs + 1

private theorem clausePosPat_spec {n : Nat} (c : Clause n) :
    ∀ (xs : List (Clause n)), c ∈ xs →
      ∃ hlt : clausePosPat c xs < xs.length, xs[clausePosPat c xs]'hlt = c
  | [], h => nomatch h
  | x :: xs, h => by
      by_cases hcx : c = x
      · subst hcx; refine ⟨by simp [clausePosPat], ?_⟩; simp [clausePosPat]
      · have hxs : c ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hcx
          · exact hr
        obtain ⟨hlt, heq⟩ := clausePosPat_spec c xs hxs
        refine ⟨by simp [clausePosPat, hcx, hlt], ?_⟩
        simp [clausePosPat, hcx, heq]

private structure PCRBuilderPat {R : Type} [CommRing R] {m : Nat}
    (ax : List (MvPolynomial (Fin m) R)) where
  steps : List (PCStep R m)
  sizeSum : Nat
  sum_le : ((pcLines ax steps).map polySize).sum ≤ sizeSum

private theorem pcLines_length_pat {R : Type} [CommRing R] {m : Nat}
    (ax : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)) :
    (pcLines ax steps).length = steps.length := by
  dsimp only [pcLines]
  rw [pcLinesAux_length_eq, List.length_nil, Nat.zero_add]

private theorem pcLines_snoc_pat {R : Type} [CommRing R] {m : Nat}
    (ax : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)) (st : PCStep R m) :
    pcLines ax (steps ++ [st]) =
      pcLines ax steps ++ [pcEvalStep ax (pcLines ax steps) st] := by
  dsimp only [pcLines]
  rw [pcLinesAux_append]
  rfl

private theorem prod_X_pcrVar_polySize_le_pat {R : Type} [CommRing R] {n : Nat}
    (xs : List (Fin n)) :
    polySize ((xs.map fun w =>
      (MvPolynomial.X (pcrVar w false) : MvPolynomial (Fin (2 * n)) R)).prod) ≤ 1 := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R))]
      exact polySize_C_le 1
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact le_trans (polySize_X_mul_le_pat _ _) ih

private theorem nat_smul_one_polySize_le_pat {R : Type} [CommRing R] {m : Nat} (k : Nat) :
    polySize (((k : Nat) : R) • (1 : MvPolynomial (Fin m) R)) ≤ 1 := by
  have hcoe : ((k : Nat) : R) • (1 : MvPolynomial (Fin m) R) = MvPolynomial.C ((k : Nat) : R) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [hcoe]
  exact polySize_C_le _

private def pcrPushPat {R : Type} [CommRing R] {m : Nat} {ax : List (MvPolynomial (Fin m) R)}
    (b : PCRBuilderPat ax) (st : PCStep R m) (B : Nat)
    (hB : polySize (pcEvalStep ax (pcLines ax b.steps) st) ≤ B) :
    { p : PCRBuilderPat ax × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      p.1.sizeSum ≤ b.sizeSum + B ∧
      p.2 = b.steps.length ∧
      (∀ j < b.steps.length, (pcLines ax p.1.steps).getD j 0 = (pcLines ax b.steps).getD j 0) ∧
      (pcLines ax p.1.steps).getD p.2 0 = pcEvalStep ax (pcLines ax b.steps) st } := by
  let b' : PCRBuilderPat ax :=
    { steps := b.steps ++ [st]
      sizeSum := b.sizeSum + B
      sum_le := by
        rw [pcLines_snoc_pat, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hs := b.sum_le
        omega }
  refine ⟨(b', b.steps.length), ?_, le_refl _, rfl, ?_, ?_⟩
  · simp [b']
  · intro j hj
    have hj' : j < (pcLines ax b.steps).length := by rw [pcLines_length_pat]; exact hj
    dsimp only [b', pcLines]
    rw [pcLinesAux_append]
    exact pcLinesAux_getD_lt ax (pcLinesAux ax [] b.steps) [st] j hj'
  · dsimp only [b']
    rw [pcLines_snoc_pat, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [pcLines_length_pat])]
    rw [pcLines_length_pat, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private noncomputable def pcrMulChainPat {R : Type} [CommRing R] {m : Nat} {ax : List (MvPolynomial (Fin m) R)}
    (B : Nat) :
    ∀ (vs : List (Fin m)) (b : PCRBuilderPat ax) (idx : Nat),
      idx < b.steps.length →
      polySize ((pcLines ax b.steps).getD idx 0) ≤ B →
      { p : PCRBuilderPat ax × Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.1.steps.length ≤ b.steps.length + vs.length ∧
        p.1.sizeSum ≤ b.sizeSum + vs.length * B ∧
        p.2 < p.1.steps.length ∧
        polySize ((pcLines ax p.1.steps).getD p.2 0) ≤ B ∧
        (∀ j < b.steps.length, (pcLines ax p.1.steps).getD j 0 = (pcLines ax b.steps).getD j 0) ∧
        (pcLines ax p.1.steps).getD p.2 0 =
          (vs.map MvPolynomial.X).prod * (pcLines ax b.steps).getD idx 0 }
  | [], b, idx, hidx, hsz =>
      ⟨(b, idx), le_refl _, by simp, by simp, hidx, hsz, fun _ _ => rfl, by simp⟩
  | v :: vs, b, idx, hidx, hsz => by
      obtain ⟨⟨b1, i1⟩, hlen1, hsz1, hi1, hpres1, hval1⟩ :=
        pcrPushPat b (.mulVar idx v) B (by
          dsimp only [pcEvalStep]
          exact le_trans (polySize_X_mul_le_pat v _) hsz)
      dsimp only at hlen1 hsz1 hi1 hpres1 hval1
      have hi1_lt : i1 < b1.steps.length := by omega
      have hsz_i1 : polySize ((pcLines ax b1.steps).getD i1 0) ≤ B := by
        rw [hval1]; dsimp only [pcEvalStep]
        exact le_trans (polySize_X_mul_le_pat v _) hsz
      obtain ⟨⟨b2, i2⟩, hle2, hlen2, hsz2, hi2, hsz_i2, hpres2, hval2⟩ :=
        pcrMulChainPat B vs b1 i1 hi1_lt hsz_i1
      dsimp only at hle2 hlen2 hsz2 hi2 hsz_i2 hpres2 hval2
      refine ⟨(b2, i2), by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega,
        ?_, by dsimp only; exact hi2, by dsimp only; exact hsz_i2, fun j hj => ?_, ?_⟩
      · dsimp only
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only
        rw [hpres2 j (by omega), hpres1 j hj]
      · dsimp only
        rw [hval2, hval1]
        dsimp only [pcEvalStep]
        simp only [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm]

private theorem list_prod_map_X_pcrVar_pat {R : Type} [CommRing R] {n : Nat}
    (us : List (Fin n)) :
    (us.map fun w => MvPolynomial.X (pcrVar w false) : List (MvPolynomial (Fin (2 * n)) R)).prod =
      ((us.map fun w => pcrVar w false).map MvPolynomial.X).prod := by
  simp [List.map_map, Function.comp_def]

private noncomputable def pcrDeriveProdMulXSubXPat {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (u_k : Fin n) :
    ∀ (us : List (Fin n)) (b : PCRBuilderPat (pcrAxioms R cnf)),
      (∀ v ∈ us, [⟨u_k, false⟩, ⟨v, false⟩] ∈ cnf) →
      { p : PCRBuilderPat (pcrAxioms R cnf) × Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.1.steps.length ≤ b.steps.length + 3 * (us.length + 1) ^ 2 ∧
        p.1.sizeSum ≤ b.sizeSum + 9 * (us.length + 1) ^ 2 ∧
        p.2 < p.1.steps.length ∧
        (∀ j < b.steps.length,
          (pcLines (pcrAxioms R cnf) p.1.steps).getD j 0 =
            (pcLines (pcrAxioms R cnf) b.steps).getD j 0) ∧
        (pcLines (pcrAxioms R cnf) p.1.steps).getD p.2 0 =
          (us.map fun w => MvPolynomial.X (pcrVar w false)).prod *
            MvPolynomial.X (pcrVar u_k true) - MvPolynomial.X (pcrVar u_k true) }
  | [], b, _ => by
      obtain ⟨⟨b1, i1⟩, hlen1, hsz1, hi1, hpres1, hval1⟩ :=
        pcrPushPat b (.lincomb 0 0 0 0) 3 (by
          dsimp only [pcEvalStep]; simp [polySize])
      dsimp only at hlen1 hsz1 hi1 hpres1 hval1
      refine ⟨(b1, i1), by dsimp only; omega, by dsimp only; simp; omega,
        by dsimp only; simp; omega, by dsimp only; omega, hpres1, ?_⟩
      dsimp only
      rw [hval1]
      dsimp only [pcEvalStep]
      simp
  | v :: rest, b, hmem => by
      let ax := pcrAxioms R cnf
      let P_rest : MvPolynomial (Fin (2 * n)) R :=
        (rest.map fun w => MvPolynomial.X (pcrVar w false)).prod
      have hv_mem : [⟨u_k, false⟩, ⟨v, false⟩] ∈ cnf := hmem v List.mem_cons_self
      obtain ⟨⟨b1, iRest⟩, hle1, hlen1, hsz1, hiRest, hpres1, hval1⟩ :=
        pcrDeriveProdMulXSubXPat cnf u_k rest b (fun w hw => hmem w (List.mem_cons_of_mem v hw))
      dsimp only at hle1 hlen1 hsz1 hiRest hpres1 hval1
      have hv_idx : (cnf.length + v.val) < ax.length := by
        simp [ax, pcrAxioms]
      obtain ⟨⟨b2, iTwin⟩, hlen2, hsz2, hiTwin, hpres2, hval2⟩ :=
        pcrPushPat b1 (.axiomStep (cnf.length + v.val)) 3 (by
          dsimp only [pcEvalStep, ax, pcrAxioms]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp), List.length_map,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_map, List.getElem_finRange]
          exact polySize_twinBoolAx_le_pat v)
      dsimp only at hlen2 hsz2 hiTwin hpres2 hval2
      have htwin_eq : (pcLines ax b2.steps).getD iTwin 0 = twinBoolAx R v := by
        rw [hval2]
        dsimp only [pcEvalStep, ax, pcrAxioms]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp), List.length_map,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
        rfl
      let chainVs : List (Fin (2 * n)) :=
        pcrVar u_k true :: rest.map (fun w => pcrVar w false)
      obtain ⟨⟨b3, iTmul⟩, hle3, hlen3, hsz3, hiTmul, _, hpres3, hval3⟩ :=
        pcrMulChainPat 3 chainVs b2 iTwin (by omega)
          (by rw [htwin_eq]; exact polySize_twinBoolAx_le_pat v)
      dsimp only at hle3 hlen3 hsz3 hiTmul hpres3 hval3
      have hlt_cl : clausePosPat [⟨u_k, false⟩, ⟨v, false⟩] cnf < cnf.length :=
        (clausePosPat_spec [⟨u_k, false⟩, ⟨v, false⟩] cnf hv_mem).1
      have hcl_eq : cnf[clausePosPat [⟨u_k, false⟩, ⟨v, false⟩] cnf]'hlt_cl =
          [⟨u_k, false⟩, ⟨v, false⟩] :=
        (clausePosPat_spec [⟨u_k, false⟩, ⟨v, false⟩] cnf hv_mem).2
      let cIdx := clausePosPat [⟨u_k, false⟩, ⟨v, false⟩] cnf
      obtain ⟨⟨b4, iC⟩, hlen4, hsz4, hiC, hpres4, hval4⟩ :=
        pcrPushPat b3 (.axiomStep cIdx) 1 (by
          dsimp only [pcEvalStep, ax, pcrAxioms]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp; exact hlt_cl),
            List.getElem?_eq_getElem (by simp; exact hlt_cl), Option.getD_some,
            List.getElem_map, hcl_eq]
          exact polySize_pcrClausePoly_le_pat _)
      dsimp only at hlen4 hsz4 hiC hpres4 hval4
      have hC_eq : (pcLines ax b4.steps).getD iC 0 =
          MvPolynomial.X (pcrVar v true) * MvPolynomial.X (pcrVar u_k true) := by
        rw [hval4]
        dsimp only [pcEvalStep, ax, pcrAxioms]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; exact hlt_cl),
          List.getElem?_eq_getElem (by simp; exact hlt_cl), Option.getD_some,
          List.getElem_map, hcl_eq]
        simp [pcrClausePoly, mul_comm]
      obtain ⟨⟨b5, iCmul⟩, hle5, hlen5, hsz5, hiCmul, _, hpres5, hval5⟩ :=
        pcrMulChainPat 1 (rest.map fun w => pcrVar w false) b4 iC (by omega) (by
          rw [hC_eq]; exact le_trans (polySize_X_mul_le_pat _ _) (polySize_X_le _))
      dsimp only at hle5 hlen5 hsz5 hiCmul hpres5 hval5
      have hiTmul_5 : (pcLines ax b5.steps).getD iTmul 0 =
          P_rest * MvPolynomial.X (pcrVar u_k true) * twinBoolAx R v := by
        rw [hpres5 _ (by omega), hpres4 _ (by omega), hval3, htwin_eq]
        dsimp only [chainVs, P_rest]
        rw [List.map_cons, List.prod_cons, ← list_prod_map_X_pcrVar_pat rest]
        ring
      have hiCmul_5 : (pcLines ax b5.steps).getD iCmul 0 =
          P_rest * MvPolynomial.X (pcrVar u_k true) * MvPolynomial.X (pcrVar v true) := by
        rw [hval5, hC_eq]
        dsimp only [P_rest]
        rw [← list_prod_map_X_pcrVar_pat rest]
        ring
      have hdiff_val :
          (1 : R) • (pcLines ax b5.steps).getD iTmul 0 +
            (-1 : R) • (pcLines ax b5.steps).getD iCmul 0 =
          (MvPolynomial.X (pcrVar v false) * P_rest) * MvPolynomial.X (pcrVar u_k true) -
            P_rest * MvPolynomial.X (pcrVar u_k true) := by
        rw [hiTmul_5, hiCmul_5]
        simp only [one_smul, neg_smul, twinBoolAx]
        ring
      have hdiff_sz :
          polySize ((1 : R) • (pcLines ax b5.steps).getD iTmul 0 +
            (-1 : R) • (pcLines ax b5.steps).getD iCmul 0) ≤ 2 := by
        rw [hdiff_val]
        have h1 : polySize (P_rest * MvPolynomial.X (pcrVar u_k true)) ≤ 1 := by
          have hmul :
              P_rest * MvPolynomial.X (pcrVar u_k true) =
              MvPolynomial.X (pcrVar u_k true) * P_rest := mul_comm _ _
          rw [hmul]; dsimp only [P_rest]
          exact le_trans (polySize_X_mul_le_pat _ _) (prod_X_pcrVar_polySize_le_pat rest)
        have h2 : polySize ((MvPolynomial.X (pcrVar v false) * P_rest) *
            MvPolynomial.X (pcrVar u_k true)) ≤ 1 := by
          rw [mul_assoc]
          exact le_trans (polySize_X_mul_le_pat _ _) h1
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b6, iDiff⟩, hlen6, hsz6, hiDiff, hpres6, hval6⟩ :=
        pcrPushPat b5 (.lincomb 1 iTmul (-1) iCmul) 2 (by
          dsimp only [pcEvalStep]; exact hdiff_sz)
      dsimp only at hlen6 hsz6 hiDiff hpres6 hval6
      have hiRest_6 : (pcLines ax b6.steps).getD iRest 0 =
          P_rest * MvPolynomial.X (pcrVar u_k true) - MvPolynomial.X (pcrVar u_k true) := by
        rw [hpres6 _ (by omega), hpres5 _ (by omega), hpres4 _ (by omega),
          hpres3 _ (by omega), hpres2 _ (by omega)]
        exact hval1
      have hiDiff_6 : (pcLines ax b6.steps).getD iDiff 0 =
          (MvPolynomial.X (pcrVar v false) * P_rest) * MvPolynomial.X (pcrVar u_k true) -
            P_rest * MvPolynomial.X (pcrVar u_k true) := by
        rw [hval6]; dsimp only [pcEvalStep]; exact hdiff_val
      have hcomb_val :
          (1 : R) • (pcLines ax b6.steps).getD iDiff 0 +
            (1 : R) • (pcLines ax b6.steps).getD iRest 0 =
          (MvPolynomial.X (pcrVar v false) * P_rest) * MvPolynomial.X (pcrVar u_k true) -
            MvPolynomial.X (pcrVar u_k true) := by
        rw [hiDiff_6, hiRest_6]; simp only [one_smul]; ring
      have hcomb_sz :
          polySize ((1 : R) • (pcLines ax b6.steps).getD iDiff 0 +
            (1 : R) • (pcLines ax b6.steps).getD iRest 0) ≤ 2 := by
        rw [hcomb_val]
        have h1 : polySize (P_rest * MvPolynomial.X (pcrVar u_k true)) ≤ 1 := by
          have hmul :
              P_rest * MvPolynomial.X (pcrVar u_k true) =
              MvPolynomial.X (pcrVar u_k true) * P_rest := mul_comm _ _
          rw [hmul]; dsimp only [P_rest]
          exact le_trans (polySize_X_mul_le_pat _ _) (prod_X_pcrVar_polySize_le_pat rest)
        have h2 : polySize ((MvPolynomial.X (pcrVar v false) * P_rest) *
            MvPolynomial.X (pcrVar u_k true)) ≤ 1 := by
          rw [mul_assoc]; exact le_trans (polySize_X_mul_le_pat _ _) h1
        have h1_uk :
            polySize (MvPolynomial.X (pcrVar u_k true) : MvPolynomial (Fin (2 * n)) R) ≤ 1 :=
          polySize_X_le _
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b7, iOut⟩, hlen7, hsz7, hiOut, hpres7, hval7⟩ :=
        pcrPushPat b6 (.lincomb 1 iDiff 1 iRest) 2 (by
          dsimp only [pcEvalStep]; exact hcomb_sz)
      dsimp only at hlen7 hsz7 hiOut hpres7 hval7
      refine ⟨(b7, iOut), by dsimp only; omega, ?_, ?_, by dsimp only; omega, fun j hj => ?_, ?_⟩
      · dsimp only
        have hc : chainVs.length = rest.length + 1 := by simp [chainVs]
        have hcm : (rest.map fun w => pcrVar w false).length = rest.length := List.length_map _
        have hexp :
            3 * (rest.length + 1) ^ 2 + (2 * rest.length + 6) + (4 * rest.length + 3) =
            3 * ((rest.length + 1) + 1) ^ 2 := by
          clear * -; ring
        simp only [List.length_cons]
        omega
      · dsimp only
        have hc : chainVs.length = rest.length + 1 := by simp [chainVs]
        have hcm : (rest.map fun w => pcrVar w false).length = rest.length := List.length_map _
        have hexp :
            9 * (rest.length + 1) ^ 2 + (4 * rest.length + 14) + (14 * rest.length + 13) =
            9 * ((rest.length + 1) + 1) ^ 2 := by
          clear * -; ring
        simp only [List.length_cons]
        omega
      · dsimp only
        rw [hpres7 j (by omega), hpres6 j (by omega), hpres5 j (by omega),
          hpres4 j (by omega), hpres3 j (by omega), hpres2 j (by omega), hpres1 j hj]
      · dsimp only
        rw [hval7]
        dsimp only [pcEvalStep]
        rw [hcomb_val]
        simp [P_rest, List.map_cons, List.prod_cons]

private noncomputable def pcrDerivePrefixSumAuxPat {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) :
    ∀ (us : List (Fin n)) (b : PCRBuilderPat (pcrAxioms R cnf)),
      (∀ (a bIdx : Nat) (hab : a < bIdx) (hb : bIdx < us.length),
        [⟨us[a]'(by omega), false⟩, ⟨us[bIdx]'hb, false⟩] ∈ cnf) →
      { p : PCRBuilderPat (pcrAxioms R cnf) × Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.1.steps.length ≤ b.steps.length + 4 * (us.length + 1) ^ 3 ∧
        p.1.sizeSum ≤ b.sizeSum + 12 * (us.length + 1) ^ 3 ∧
        p.2 < p.1.steps.length ∧
        (∀ j < b.steps.length,
          (pcLines (pcrAxioms R cnf) p.1.steps).getD j 0 =
            (pcLines (pcrAxioms R cnf) b.steps).getD j 0) ∧
        (pcLines (pcrAxioms R cnf) p.1.steps).getD p.2 0 =
          (us.map fun w => MvPolynomial.X (pcrVar w true)).sum +
            (us.map fun w => MvPolynomial.X (pcrVar w false)).prod - 1 }
  | [], b, _ => by
      obtain ⟨⟨b1, i1⟩, hlen1, hsz1, hi1, hpres1, hval1⟩ :=
        pcrPushPat b (.lincomb 0 0 0 0) 3 (by
          dsimp only [pcEvalStep]; simp [polySize])
      dsimp only at hlen1 hsz1 hi1 hpres1 hval1
      refine ⟨(b1, i1), by dsimp only; omega, by dsimp only; simp; omega,
        by dsimp only; simp; omega, by dsimp only; omega, hpres1, ?_⟩
      dsimp only
      rw [hval1]
      dsimp only [pcEvalStep]
      simp
  | u :: rest, b, hpairs => by
      let ax := pcrAxioms R cnf
      let P_rest : MvPolynomial (Fin (2 * n)) R :=
        (rest.map fun w => MvPolynomial.X (pcrVar w false)).prod
      have hP_rest_sz : polySize P_rest ≤ 1 := prod_X_pcrVar_polySize_le_pat rest
      have hpairs_rest : ∀ (a bIdx : Nat) (hab : a < bIdx) (hb : bIdx < rest.length),
          [⟨rest[a]'(by omega), false⟩, ⟨rest[bIdx]'hb, false⟩] ∈ cnf := by
        intro a bIdx hab hb
        have h := hpairs (a + 1) (bIdx + 1) (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb)
        simpa only [List.getElem_cons_succ] using h
      have hmem_u : ∀ w ∈ rest, [⟨u, false⟩, ⟨w, false⟩] ∈ cnf := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        exact hpairs 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      obtain ⟨⟨b1, iSrest⟩, hle1, hlen1, hsz1, hiSrest, hpres1, hval1⟩ :=
        pcrDerivePrefixSumAuxPat cnf rest b hpairs_rest
      dsimp only at hle1 hlen1 hsz1 hiSrest hpres1 hval1
      obtain ⟨⟨b2, iDiff⟩, hle2, hlen2, hsz2, hiDiff, hpres2, hval2⟩ :=
        pcrDeriveProdMulXSubXPat cnf u rest b1 hmem_u
      dsimp only at hle2 hlen2 hsz2 hiDiff hpres2 hval2
      obtain ⟨⟨b3, iTwin⟩, hlen3, hsz3, hiTwin, hpres3, hval3⟩ :=
        pcrPushPat b2 (.axiomStep (cnf.length + u.val)) 3 (by
          dsimp only [pcEvalStep, ax, pcrAxioms]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp), List.length_map,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_map, List.getElem_finRange]
          exact polySize_twinBoolAx_le_pat u)
      dsimp only at hlen3 hsz3 hiTwin hpres3 hval3
      have htwin_eq : (pcLines ax b3.steps).getD iTwin 0 = twinBoolAx R u := by
        rw [hval3]
        dsimp only [pcEvalStep, ax, pcrAxioms]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp), List.length_map,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
        rfl
      obtain ⟨⟨b4, iTmul⟩, hle4, hlen4, hsz4, hiTmul, _, hpres4, hval4⟩ :=
        pcrMulChainPat 3 (rest.map fun w => pcrVar w false) b3 iTwin (by omega)
          (by rw [htwin_eq]; exact polySize_twinBoolAx_le_pat u)
      dsimp only at hle4 hlen4 hsz4 hiTmul hpres4 hval4
      have hiTmul_4 : (pcLines ax b4.steps).getD iTmul 0 = P_rest * twinBoolAx R u := by
        rw [hval4, htwin_eq]; dsimp only [P_rest]; rw [← list_prod_map_X_pcrVar_pat rest]
      have hiDiff_4 : (pcLines ax b4.steps).getD iDiff 0 =
          P_rest * MvPolynomial.X (pcrVar u true) - MvPolynomial.X (pcrVar u true) := by
        rw [hpres4 _ (by omega), hpres3 _ (by omega)]; exact hval2
      have hstep_val :
          (1 : R) • (pcLines ax b4.steps).getD iTmul 0 +
            (-1 : R) • (pcLines ax b4.steps).getD iDiff 0 =
          MvPolynomial.X (pcrVar u true) + MvPolynomial.X (pcrVar u false) * P_rest - P_rest := by
        rw [hiTmul_4, hiDiff_4]; simp only [one_smul, neg_smul, twinBoolAx]; ring
      have hstep_sz :
          polySize ((1 : R) • (pcLines ax b4.steps).getD iTmul 0 +
            (-1 : R) • (pcLines ax b4.steps).getD iDiff 0) ≤ 3 := by
        rw [hstep_val]
        have hx1 := polySize_X_le (R := R) (pcrVar u true)
        have hxp : polySize (MvPolynomial.X (pcrVar u false) * P_rest) ≤ 1 :=
          le_trans (polySize_X_mul_le_pat _ _) hP_rest_sz
        have ha := polySize_add_le
          (MvPolynomial.X (pcrVar u true)) (MvPolynomial.X (pcrVar u false) * P_rest)
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b5, iStep⟩, hlen5, hsz5, hiStep, hpres5, hval5⟩ :=
        pcrPushPat b4 (.lincomb 1 iTmul (-1) iDiff) 3 (by
          dsimp only [pcEvalStep]; exact hstep_sz)
      dsimp only at hlen5 hsz5 hiStep hpres5 hval5
      have hiStep_5 : (pcLines ax b5.steps).getD iStep 0 =
          MvPolynomial.X (pcrVar u true) + MvPolynomial.X (pcrVar u false) * P_rest - P_rest := by
        rw [hval5]; dsimp only [pcEvalStep]; exact hstep_val
      have hiSrest_5 : (pcLines ax b5.steps).getD iSrest 0 =
          (rest.map fun w => MvPolynomial.X (pcrVar w true)).sum + P_rest - 1 := by
        rw [hpres5 _ (by omega), hpres4 _ (by omega), hpres3 _ (by omega), hpres2 _ (by omega)]
        exact hval1
      have hsum_val :
          (1 : R) • (pcLines ax b5.steps).getD iStep 0 +
            (1 : R) • (pcLines ax b5.steps).getD iSrest 0 =
          ((u :: rest).map fun w => MvPolynomial.X (pcrVar w true)).sum +
            ((u :: rest).map fun w => MvPolynomial.X (pcrVar w false)).prod - 1 := by
        rw [hiStep_5, hiSrest_5]
        simp only [one_smul, List.map_cons, List.sum_cons, List.prod_cons, P_rest]
        ring
      have hsum_sz :
          polySize ((1 : R) • (pcLines ax b5.steps).getD iStep 0 +
            (1 : R) • (pcLines ax b5.steps).getD iSrest 0) ≤ (u :: rest).length + 2 := by
        rw [hsum_val]
        have hs := polySize_map_X_le_pat (R := R) (fun w => pcrVar w true) (u :: rest)
        have hp : polySize (((u :: rest).map fun w => MvPolynomial.X (pcrVar w false)).prod :
            MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
          simp only [List.map_cons, List.prod_cons]
          exact le_trans (polySize_X_mul_le_pat _ _) hP_rest_sz
        have h1 : polySize (1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
          rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R))]
          exact polySize_C_le 1
        have ha := polySize_add_le
          (((u :: rest).map fun w =>
            (MvPolynomial.X (pcrVar w true) : MvPolynomial (Fin (2 * n)) R)).sum)
          (((u :: rest).map fun w =>
            (MvPolynomial.X (pcrVar w false) : MvPolynomial (Fin (2 * n)) R)).prod)
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b6, iOut⟩, hlen6, hsz6, hiOut, hpres6, hval6⟩ :=
        pcrPushPat b5 (.lincomb 1 iStep 1 iSrest) ((u :: rest).length + 2) (by
          dsimp only [pcEvalStep]; exact hsum_sz)
      dsimp only at hlen6 hsz6 hiOut hpres6 hval6
      refine ⟨(b6, iOut), by dsimp only; omega, ?_, ?_, by dsimp only; omega, fun j hj => ?_, ?_⟩
      · dsimp only
        have hexp :
            4 * (rest.length + 1) ^ 3 + 3 * (rest.length + 1) ^ 2 + (rest.length + 3) +
              (9 * rest.length ^ 2 + 29 * rest.length + 22) =
            4 * ((rest.length + 1) + 1) ^ 3 := by
          clear * -; ring
        have hrm : (rest.map fun w => pcrVar w false).length = rest.length := List.length_map _
        simp only [List.length_cons] at hlen6 ⊢
        omega
      · dsimp only
        have hexp :
            12 * (rest.length + 1) ^ 3 + 9 * (rest.length + 1) ^ 2 +
              3 * rest.length + (rest.length + 1) + 8 +
              (27 * rest.length ^ 2 + 86 * rest.length + 66) =
            12 * ((rest.length + 1) + 1) ^ 3 := by
          clear * -; ring
        have hrm : (rest.map fun w => pcrVar w false).length = rest.length := List.length_map _
        simp only [List.length_cons] at hsz6 ⊢
        omega
      · dsimp only
        rw [hpres6 j (by omega), hpres5 j (by omega), hpres4 j (by omega),
          hpres3 j (by omega), hpres2 j (by omega), hpres1 j hj]
      · dsimp only
        rw [hval6]; dsimp only [pcEvalStep]; exact hsum_val

private noncomputable def pcrDeriveSumSubOnePat {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (us : List (Fin n)) (b : PCRBuilderPat (pcrAxioms R cnf))
    (htot : (us.map fun v => (⟨v, true⟩ : Lit n)) ∈ cnf)
    (hpairs : ∀ (a bIdx : Nat) (hab : a < bIdx) (hb : bIdx < us.length),
      [⟨us[a]'(by omega), false⟩, ⟨us[bIdx]'hb, false⟩] ∈ cnf) :
    { p : PCRBuilderPat (pcrAxioms R cnf) × Nat //
      b.steps.length ≤ p.1.steps.length ∧
      p.1.steps.length ≤ b.steps.length + 4 * (us.length + 1) ^ 3 + 2 ∧
      p.1.sizeSum ≤ b.sizeSum + 12 * (us.length + 1) ^ 3 + us.length + 2 ∧
      p.2 < p.1.steps.length ∧
      (∀ j < b.steps.length,
        (pcLines (pcrAxioms R cnf) p.1.steps).getD j 0 =
          (pcLines (pcrAxioms R cnf) b.steps).getD j 0) ∧
      (pcLines (pcrAxioms R cnf) p.1.steps).getD p.2 0 =
        (us.map fun w => MvPolynomial.X (pcrVar w true)).sum - 1 } := by
  let ax := pcrAxioms R cnf
  obtain ⟨⟨b1, iPre⟩, hle1, hlen1, hsz1, hiPre, hpres1, hval1⟩ :=
    pcrDerivePrefixSumAuxPat cnf us b hpairs
  dsimp only at hle1 hlen1 hsz1 hiPre hpres1 hval1
  let clTot : Clause n := us.map fun v => ⟨v, true⟩
  have hlt_tot : clausePosPat clTot cnf < cnf.length :=
    (clausePosPat_spec clTot cnf htot).1
  have htot_eq : cnf[clausePosPat clTot cnf]'hlt_tot = clTot :=
    (clausePosPat_spec clTot cnf htot).2
  let tIdx := clausePosPat clTot cnf
  obtain ⟨⟨b2, iTot⟩, hlen2, hsz2, hiTot, hpres2, hval2⟩ :=
    pcrPushPat b1 (.axiomStep tIdx) 1 (by
      dsimp only [pcEvalStep, ax, pcrAxioms]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; exact hlt_tot),
        List.getElem?_eq_getElem (by simp; exact hlt_tot), Option.getD_some,
        List.getElem_map, htot_eq]
      exact polySize_pcrClausePoly_le_pat _)
  dsimp only at hlen2 hsz2 hiTot hpres2 hval2
  have hTot_eq : (pcLines ax b2.steps).getD iTot 0 =
      (us.map fun w => MvPolynomial.X (pcrVar w false)).prod := by
    rw [hval2]
    dsimp only [pcEvalStep, ax, pcrAxioms]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; exact hlt_tot),
      List.getElem?_eq_getElem (by simp; exact hlt_tot), Option.getD_some,
      List.getElem_map, htot_eq]
    simp [pcrClausePoly, clTot, List.map_map, Function.comp_def]
  have hiPre_2 : (pcLines ax b2.steps).getD iPre 0 =
      (us.map fun w => MvPolynomial.X (pcrVar w true)).sum +
        (us.map fun w => MvPolynomial.X (pcrVar w false)).prod - 1 := by
    rw [hpres2 _ (by omega)]; exact hval1
  have hfin_val :
      (1 : R) • (pcLines ax b2.steps).getD iPre 0 +
        (-1 : R) • (pcLines ax b2.steps).getD iTot 0 =
      (us.map fun w => MvPolynomial.X (pcrVar w true)).sum - 1 := by
    rw [hiPre_2, hTot_eq]; simp only [one_smul, neg_smul]; ring
  have hfin_sz :
      polySize ((1 : R) • (pcLines ax b2.steps).getD iPre 0 +
        (-1 : R) • (pcLines ax b2.steps).getD iTot 0) ≤ us.length + 1 := by
    rw [hfin_val]
    have hs := polySize_map_X_le_pat (R := R) (fun w => pcrVar w true) us
    have h1 : polySize (1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
      rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R))]
      exact polySize_C_le 1
    exact le_trans (polySize_sub_le_pat _ _) (by omega)
  obtain ⟨⟨b3, iOut⟩, hlen3, hsz3, hiOut, hpres3, hval3⟩ :=
    pcrPushPat b2 (.lincomb 1 iPre (-1) iTot) (us.length + 1) (by
      dsimp only [pcEvalStep]; exact hfin_sz)
  dsimp only at hlen3 hsz3 hiOut hpres3 hval3
  refine ⟨(b3, iOut), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, fun j hj => ?_, ?_⟩
  · dsimp only
    rw [hpres3 j (by omega), hpres2 j (by omega), hpres1 j hj]
  · dsimp only
    rw [hval3]; dsimp only [pcEvalStep]; exact hfin_val

private noncomputable def pcrAccumRowsPat {R : Type} [CommRing R] (n : Nat) :
    ∀ (rows : List (Fin (n + 1))) (b : PCRBuilderPat (pcrAxioms R (bijectivePHPCNF n))),
      rows.length ≤ n + 1 →
      { p : PCRBuilderPat (pcrAxioms R (bijectivePHPCNF n)) × Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.1.sizeSum ≤ b.sizeSum + rows.length * (15 * (n + 2) ^ 3) ∧
        p.2 < p.1.steps.length ∧
        (∀ j < b.steps.length,
          (pcLines (pcrAxioms R (bijectivePHPCNF n)) p.1.steps).getD j 0 =
            (pcLines (pcrAxioms R (bijectivePHPCNF n)) b.steps).getD j 0) ∧
        (pcLines (pcrAxioms R (bijectivePHPCNF n)) p.1.steps).getD p.2 0 =
          ((rows.length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) -
            (rows.flatMap fun i => (List.finRange n).map fun j =>
              MvPolynomial.X (pcrVar (phpVar n i j) true)).sum }
  | [], b, _ => by
      obtain ⟨⟨b1, i1⟩, hlen1, hsz1, hi1, hpres1, hval1⟩ :=
        pcrPushPat b (.lincomb 0 0 0 0) 0 (by
          dsimp only [pcEvalStep, polySize]; simp)
      dsimp only at hlen1 hsz1 hi1 hpres1 hval1
      refine ⟨(b1, i1), by dsimp only; omega, by dsimp only; simp; exact hsz1,
        by dsimp only; omega, hpres1, ?_⟩
      dsimp only
      rw [hval1]; dsimp only [pcEvalStep]; simp
  | i :: rest, b, hrowsLen => by
      let ax := pcrAxioms R (bijectivePHPCNF n)
      obtain ⟨⟨b1, iAcc⟩, hle1, hsz1, hiAcc, hpres1, hval1⟩ :=
        pcrAccumRowsPat n rest b (by simp only [List.length_cons] at hrowsLen; omega)
      dsimp only at hle1 hsz1 hiAcc hpres1 hval1
      let rowVs : List (Fin ((n + 1) * n)) := (List.finRange n).map (phpVar n i)
      have htot : (rowVs.map fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) ∈ bijectivePHPCNF n := by
        have hsub : (rowVs.map fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) = phpTotalityClause n i := by
          simp [rowVs, phpTotalityClause, List.map_map, Function.comp_def]
        rw [hsub]
        exact phpCNF_subset_bijectivePHPCNF n _ (phpTotalityClause_mem_phpCNF n i)
      have hpairs : ∀ (a bIdx : Nat) (hab : a < bIdx) (hb : bIdx < rowVs.length),
          [⟨rowVs[a]'(by omega), false⟩, ⟨rowVs[bIdx]'hb, false⟩] ∈ bijectivePHPCNF n := by
        intro a bIdx hab hb
        have ha' : a < n := by simp only [rowVs, List.length_map, List.length_finRange] at hb; omega
        have hb' : bIdx < n := by simp only [rowVs, List.length_map, List.length_finRange] at hb; omega
        have hsub : [⟨rowVs[a]'(by omega), false⟩, ⟨rowVs[bIdx]'hb, false⟩] =
            pigeonFuncClause n i ⟨a, ha'⟩ ⟨bIdx, hb'⟩ := by
          simp [rowVs, pigeonFuncClause]
        rw [hsub]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨⟨a, ha'⟩, List.mem_finRange _,
            List.mem_map.mpr ⟨⟨bIdx, hb'⟩, List.mem_filter.mpr ⟨List.mem_finRange _,
              decide_eq_true hab⟩, rfl⟩⟩⟩)
      obtain ⟨⟨b2, iRow⟩, hle2, hlen2, hsz2, hiRow, hpres2, hval2⟩ :=
        pcrDeriveSumSubOnePat (bijectivePHPCNF n) rowVs b1 htot hpairs
      dsimp only at hle2 hlen2 hsz2 hiRow hpres2 hval2
      have hiAcc_2 : (pcLines ax b2.steps).getD iAcc 0 =
          ((rest.length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) -
            (rest.flatMap fun k => (List.finRange n).map fun j =>
              MvPolynomial.X (pcrVar (phpVar n k j) true)).sum := by
        rw [hpres2 _ hiAcc]; exact hval1
      have hcomb_val :
          (1 : R) • (pcLines ax b2.steps).getD iAcc 0 +
            (-1 : R) • (pcLines ax b2.steps).getD iRow 0 =
          (((i :: rest).length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) -
            ((i :: rest).flatMap fun k => (List.finRange n).map fun j =>
              MvPolynomial.X (pcrVar (phpVar n k j) true)).sum := by
        rw [hiAcc_2, hval2]
        simp only [one_smul, neg_smul, List.length_cons, List.flatMap_cons, List.sum_append,
          rowVs, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_one, add_smul]
        ring
      have hcomb_sz :
          polySize ((1 : R) • (pcLines ax b2.steps).getD iAcc 0 +
            (-1 : R) • (pcLines ax b2.steps).getD iRow 0) ≤
          (i :: rest).length * n + 1 := by
        rw [hcomb_val]
        have h1 : polySize ((((i :: rest).length : Nat) : R) •
            (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R)) ≤ 1 :=
          nat_smul_one_polySize_le_pat _
        have hs := polySize_map_X_le_pat (R := R) (fun p => pcrVar p true)
          ((i :: rest).flatMap fun k => (List.finRange n).map (phpVar n k))
        have hflat : ((i :: rest).flatMap fun k => (List.finRange n).map (phpVar n k)).length =
            (i :: rest).length * n := by
          clear * -
          induction (i :: rest) with
          | nil => simp
          | cons _ rs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
              omega
        have hflat_map :
            ((i :: rest).flatMap fun k => (List.finRange n).map fun j =>
              (MvPolynomial.X (pcrVar (phpVar n k j) true) :
                MvPolynomial (Fin (2 * ((n + 1) * n))) R)).sum =
            (((i :: rest).flatMap fun k => (List.finRange n).map (phpVar n k)).map
              fun p => MvPolynomial.X (pcrVar p true)).sum := by
          clear * -
          induction (i :: rest) with
          | nil => simp
          | cons _ rs ih =>
              simp only [List.flatMap_cons, List.sum_append, List.map_append, List.map_map,
                Function.comp_def, ih]
        rw [hflat_map]
        rw [hflat] at hs
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b3, iOut⟩, hlen3, hsz3, hiOut, hpres3, hval3⟩ :=
        pcrPushPat b2 (.lincomb 1 iAcc (-1) iRow) ((i :: rest).length * n + 1) (by
          dsimp only [pcEvalStep]; exact hcomb_sz)
      dsimp only at hlen3 hsz3 hiOut hpres3 hval3
      refine ⟨(b3, iOut), by dsimp only; omega, ?_, by dsimp only; omega, fun j hj => ?_, ?_⟩
      · dsimp only
        have hrowLen : rowVs.length = n := by simp [rowVs]
        have hm_le : (i :: rest).length * n ≤ (n + 1) * n :=
          Nat.mul_le_mul_right _ hrowsLen
        have hexp :
            12 * (n + 1) ^ 3 + n + 2 + ((n + 1) * n + 1) +
              (3 * n ^ 3 + 53 * n ^ 2 + 142 * n + 105) = 15 * (n + 2) ^ 3 := by
          ring
        have hstep_sum :
            12 * (rowVs.length + 1) ^ 3 + rowVs.length + 2 + ((i :: rest).length * n + 1) ≤
            15 * (n + 2) ^ 3 := by
          rw [hrowLen]; omega
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only
        rw [hpres3 j (by omega), hpres2 j (by omega), hpres1 j hj]
      · dsimp only
        rw [hval3]; dsimp only [pcEvalStep]; exact hcomb_val

private noncomputable def pcrAccumColsPat {R : Type} [CommRing R] (n : Nat) :
    ∀ (cols : List (Fin n)) (b : PCRBuilderPat (pcrAxioms R (bijectivePHPCNF n))),
      cols.length ≤ n →
      { p : PCRBuilderPat (pcrAxioms R (bijectivePHPCNF n)) × Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.1.sizeSum ≤ b.sizeSum + cols.length * (15 * (n + 2) ^ 3) ∧
        p.2 < p.1.steps.length ∧
        (∀ j < b.steps.length,
          (pcLines (pcrAxioms R (bijectivePHPCNF n)) p.1.steps).getD j 0 =
            (pcLines (pcrAxioms R (bijectivePHPCNF n)) b.steps).getD j 0) ∧
        (pcLines (pcrAxioms R (bijectivePHPCNF n)) p.1.steps).getD p.2 0 =
          (cols.flatMap fun j => (List.finRange (n + 1)).map fun i =>
            MvPolynomial.X (pcrVar (phpVar n i j) true)).sum -
            ((cols.length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) }
  | [], b, _ => by
      obtain ⟨⟨b1, i1⟩, hlen1, hsz1, hi1, hpres1, hval1⟩ :=
        pcrPushPat b (.lincomb 0 0 0 0) 0 (by
          dsimp only [pcEvalStep, polySize]; simp)
      dsimp only at hlen1 hsz1 hi1 hpres1 hval1
      refine ⟨(b1, i1), by dsimp only; omega, by dsimp only; simp; exact hsz1,
        by dsimp only; omega, hpres1, ?_⟩
      dsimp only
      rw [hval1]; dsimp only [pcEvalStep]; simp
  | j :: rest, b, hcolsLen => by
      let ax := pcrAxioms R (bijectivePHPCNF n)
      obtain ⟨⟨b1, iAcc⟩, hle1, hsz1, hiAcc, hpres1, hval1⟩ :=
        pcrAccumColsPat n rest b (by simp only [List.length_cons] at hcolsLen; omega)
      dsimp only at hle1 hsz1 hiAcc hpres1 hval1
      let colVs : List (Fin ((n + 1) * n)) := (List.finRange (n + 1)).map fun i => phpVar n i j
      have htot : (colVs.map fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) ∈ bijectivePHPCNF n := by
        have hsub : (colVs.map fun v => (⟨v, true⟩ : Lit ((n + 1) * n))) = ontoHoleClause n j := by
          simp [colVs, ontoHoleClause, List.map_map, Function.comp_def]
        rw [hsub]
        exact ontoPHPCNF_subset_bijectivePHPCNF n _
          (by
            unfold ontoPHPCNF
            exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      have hpairs : ∀ (a bIdx : Nat) (hab : a < bIdx) (hb : bIdx < colVs.length),
          [⟨colVs[a]'(by omega), false⟩, ⟨colVs[bIdx]'hb, false⟩] ∈ bijectivePHPCNF n := by
        intro a bIdx hab hb
        have ha' : a < n + 1 := by simp only [colVs, List.length_map, List.length_finRange] at hb; omega
        have hb' : bIdx < n + 1 := by
          simp only [colVs, List.length_map, List.length_finRange] at hb; omega
        have hsub : [⟨colVs[a]'(by omega), false⟩, ⟨colVs[bIdx]'hb, false⟩] =
            phpInjectivityClause n ⟨a, ha'⟩ ⟨bIdx, hb'⟩ j := by
          simp [colVs, phpInjectivityClause]
        rw [hsub]
        exact phpCNF_subset_bijectivePHPCNF n _ (phpInjectivityClause_mem_phpCNF hab j)
      obtain ⟨⟨b2, iCol⟩, hle2, hlen2, hsz2, hiCol, hpres2, hval2⟩ :=
        pcrDeriveSumSubOnePat (bijectivePHPCNF n) colVs b1 htot hpairs
      dsimp only at hle2 hlen2 hsz2 hiCol hpres2 hval2
      have hiAcc_2 : (pcLines ax b2.steps).getD iAcc 0 =
          (rest.flatMap fun k => (List.finRange (n + 1)).map fun i =>
            MvPolynomial.X (pcrVar (phpVar n i k) true)).sum -
            ((rest.length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) := by
        rw [hpres2 _ hiAcc]; exact hval1
      have hcomb_val :
          (1 : R) • (pcLines ax b2.steps).getD iAcc 0 +
            (1 : R) • (pcLines ax b2.steps).getD iCol 0 =
          ((j :: rest).flatMap fun k => (List.finRange (n + 1)).map fun i =>
            MvPolynomial.X (pcrVar (phpVar n i k) true)).sum -
            (((j :: rest).length : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) := by
        rw [hiAcc_2, hval2]
        simp only [one_smul, List.length_cons, List.flatMap_cons, List.sum_append,
          colVs, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_one, add_smul]
        ring
      have hcomb_sz :
          polySize ((1 : R) • (pcLines ax b2.steps).getD iAcc 0 +
            (1 : R) • (pcLines ax b2.steps).getD iCol 0) ≤
          (j :: rest).length * (n + 1) + 1 := by
        rw [hcomb_val]
        have h1 : polySize ((((j :: rest).length : Nat) : R) •
            (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R)) ≤ 1 :=
          nat_smul_one_polySize_le_pat _
        have hs := polySize_map_X_le_pat (R := R) (fun p => pcrVar p true)
          ((j :: rest).flatMap fun k => (List.finRange (n + 1)).map fun i => phpVar n i k)
        have hflat : ((j :: rest).flatMap fun k =>
            (List.finRange (n + 1)).map fun i => phpVar n i k).length =
            (j :: rest).length * (n + 1) := by
          clear * -
          induction (j :: rest) with
          | nil => simp
          | cons _ rs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
              omega
        have hflat_map :
            ((j :: rest).flatMap fun k => (List.finRange (n + 1)).map fun i =>
              (MvPolynomial.X (pcrVar (phpVar n i k) true) :
                MvPolynomial (Fin (2 * ((n + 1) * n))) R)).sum =
            (((j :: rest).flatMap fun k => (List.finRange (n + 1)).map fun i => phpVar n i k).map
              fun p => MvPolynomial.X (pcrVar p true)).sum := by
          clear * -
          induction (j :: rest) with
          | nil => simp
          | cons _ rs ih =>
              simp only [List.flatMap_cons, List.sum_append, List.map_append, List.map_map,
                Function.comp_def, ih]
        rw [hflat_map]
        rw [hflat] at hs
        exact le_trans (polySize_sub_le_pat _ _) (by omega)
      obtain ⟨⟨b3, iOut⟩, hlen3, hsz3, hiOut, hpres3, hval3⟩ :=
        pcrPushPat b2 (.lincomb 1 iAcc 1 iCol) ((j :: rest).length * (n + 1) + 1) (by
          dsimp only [pcEvalStep]; exact hcomb_sz)
      dsimp only at hlen3 hsz3 hiOut hpres3 hval3
      refine ⟨(b3, iOut), by dsimp only; omega, ?_, by dsimp only; omega, fun q hq => ?_, ?_⟩
      · dsimp only
        have hcolLen : colVs.length = n + 1 := by simp [colVs]
        have hcolLen1 : colVs.length + 1 = n + 2 := by omega
        have hm_le : (j :: rest).length * (n + 1) ≤ n * (n + 1) :=
          Nat.mul_le_mul_right _ hcolsLen
        have hexp :
            12 * (n + 2) ^ 3 + (n + 1) + 2 + (n * (n + 1) + 1) +
              (3 * n ^ 3 + 17 * n ^ 2 + 34 * n + 20) = 15 * (n + 2) ^ 3 := by
          ring
        have hstep_sum :
            12 * (colVs.length + 1) ^ 3 + colVs.length + 2 + ((j :: rest).length * (n + 1) + 1) ≤
            15 * (n + 2) ^ 3 := by
          rw [hcolLen1, hcolLen]; omega
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only
        rw [hpres3 q (by omega), hpres2 q (by omega), hpres1 q hq]
      · dsimp only
        rw [hval3]; dsimp only [pcEvalStep]; exact hcomb_val

/-- **Polynomial-Size All-Ring `PCR` Refutation of Dense `bijectivePHPCNF n`:**
Over *every* nontrivial commutative ring `R` (regardless of characteristic), the canonical CNF
encoding `bijectivePHPCNF n` admits a twin-literal Polynomial Calculus with Resolution (`PCRProof`)
refutation of monomial size at most `32 * (n + 2) ^ 4`. -/
theorem pcr_refutes_bijectivePHPCNF_poly (R : Type) [CommRing R] [Nontrivial R] (n : Nat) :
    ∃ π : (pcrCNFSystem R).Proof (bijectivePHPCNF n),
      (pcrCNFSystem R).size π ≤ 32 * (n + 2) ^ 4 := by
  let ax := pcrAxioms R (bijectivePHPCNF n)
  let b0 : PCRBuilderPat ax := ⟨[], 0, by simp [pcLines, pcLinesAux]⟩
  obtain ⟨⟨b1, iRows⟩, hle1, hsz1, hiRows, _, hval1⟩ :=
    pcrAccumRowsPat n (List.finRange (n + 1)) b0 (by simp)
  dsimp only at hle1 hsz1 hiRows hval1
  obtain ⟨⟨b2, iCols⟩, hle2, hsz2, hiCols, hpres2, hval2⟩ :=
    pcrAccumColsPat n (List.finRange n) b1 (by simp)
  dsimp only at hle2 hsz2 hiCols hpres2 hval2
  have hiRows_2 : (pcLines ax b2.steps).getD iRows 0 =
      (((n + 1 : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) -
        ((List.finRange (n + 1)).flatMap fun i => (List.finRange n).map fun j =>
          MvPolynomial.X (pcrVar (phpVar n i j) true)).sum) := by
    rw [hpres2 _ hiRows, hval1]
    simp [List.length_finRange]
  have hiCols_2 : (pcLines ax b2.steps).getD iCols 0 =
      ((List.finRange n).flatMap fun j => (List.finRange (n + 1)).map fun i =>
        MvPolynomial.X (pcrVar (phpVar n i j) true)).sum -
        ((n : Nat) : R) • (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) := by
    rw [hval2]
    simp [List.length_finRange]
  have hswap :
      ((List.finRange (n + 1)).flatMap fun i => (List.finRange n).map fun j =>
        (MvPolynomial.X (pcrVar (phpVar n i j) true) :
          MvPolynomial (Fin (2 * ((n + 1) * n))) R)).sum =
      ((List.finRange n).flatMap fun j => (List.finRange (n + 1)).map fun i =>
        MvPolynomial.X (pcrVar (phpVar n i j) true)).sum := by
    have hsum_flat : ∀ {α S : Type} [AddCommMonoid S] (xs : List α) (f : α → List S),
        (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
      intro α S _ xs f
      induction xs with
      | nil => simp
      | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [hsum_flat, hsum_flat]
    simp_rw [← Fin.sum_univ_def]
    exact Finset.sum_comm
  have hfin_val :
      (1 : R) • (pcLines ax b2.steps).getD iRows 0 +
        (1 : R) • (pcLines ax b2.steps).getD iCols 0 =
      (1 : MvPolynomial (Fin (2 * ((n + 1) * n))) R) := by
    rw [hiRows_2, hiCols_2, hswap]
    simp only [one_smul, Nat.cast_add, Nat.cast_one, add_smul]
    ring
  have hfin_sz :
      polySize ((1 : R) • (pcLines ax b2.steps).getD iRows 0 +
        (1 : R) • (pcLines ax b2.steps).getD iCols 0) ≤ 1 := by
    rw [hfin_val]
    rw [← (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * ((n + 1) * n))) R))]
    exact polySize_C_le 1
  obtain ⟨⟨b3, iOut⟩, hlen3, hsz3, hiOut, _, hval3⟩ :=
    pcrPushPat b2 (.lincomb 1 iRows 1 iCols) 1 (by
      dsimp only [pcEvalStep]; exact hfin_sz)
  dsimp only at hlen3 hsz3 hiOut hval3
  have hlast : (pcLines ax b3.steps).getLast? = some 1 := by
    have hlen_lines : (pcLines ax b3.steps).length = b2.steps.length + 1 := by
      rw [pcLines_length_pat, hlen3]
    have hev : (pcLines ax b3.steps).getD iOut 0 = 1 := by
      rw [hval3]; dsimp only [pcEvalStep]; exact hfin_val
    have hlt_i : iOut < (pcLines ax b3.steps).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i, Option.getD_some] at hev
    rw [List.getLast?_eq_getElem?, hlen_lines, Nat.add_sub_cancel, ← hiOut,
      List.getElem?_eq_getElem hlt_i, hev]
  refine ⟨⟨b3.steps, hlast⟩, ?_⟩
  change ((pcLines ax b3.steps).map polySize).sum + 1 ≤ 32 * (n + 2) ^ 4
  have hle3 : ((pcLines ax b3.steps).map polySize).sum ≤ b3.sizeSum := b3.sum_le
  have htot_bd : b3.sizeSum + 1 ≤ 32 * (n + 2) ^ 4 := by
    simp only [List.length_finRange] at hsz1 hsz2
    have hm1 : (n + 1) * (15 * (n + 2) ^ 3) ≤ 15 * (n + 2) ^ 4 := by
      calc (n + 1) * (15 * (n + 2) ^ 3) = 15 * ((n + 1) * (n + 2) ^ 3) := by ring
        _ ≤ 15 * ((n + 2) * (n + 2) ^ 3) :=
          Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right _ (by omega))
        _ = 15 * (n + 2) ^ 4 := by ring
    have hm2 : n * (15 * (n + 2) ^ 3) ≤ 15 * (n + 2) ^ 4 := by
      calc n * (15 * (n + 2) ^ 3) = 15 * (n * (n + 2) ^ 3) := by ring
        _ ≤ 15 * ((n + 2) * (n + 2) ^ 3) :=
          Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right _ (by omega))
        _ = 15 * (n + 2) ^ 4 := by ring
    have h1 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow 4 (n + 2) (by omega)
    dsimp only [b0] at hsz1
    omega
  exact le_trans (Nat.add_le_add_right hle3 1) htot_bd

/-! ## Section 2: The 4-Tier Pigeonhole Proof-Complexity Lattice & Separation Matrix -/

/-- **BIKPPW `AC⁰_d`-Frege Exponential Lower Bound on `fphpCNF n`:**
since `fphpCNF n ⊆ bijectivePHPCNF n`, any constant-depth `AC⁰_d`-Frege refutation of `fphpCNF n`
lifts without size blowup to `bijectivePHPCNF n` and inherits size at least `2 ^ m`. -/
theorem fphpCNF_ac0Frege_exp_lb (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (fphpCNF n) d) :
    2 ^ m ≤ π.symbolSize :=
  bijectivePHP_ac0Frege_exp_lb d n m hm hn
    (ac0FregeRefutation_lift_subset (fphpCNF_subset_bijectivePHPCNF n) π)

/-- **BIKPPW `AC⁰_d`-Frege Exponential Lower Bound on `ontoPHPCNF n`:**
since `ontoPHPCNF n ⊆ bijectivePHPCNF n`, every `AC⁰_d`-Frege refutation of `ontoPHPCNF n` has
size at least `2 ^ m`. -/
theorem ontoPHPCNF_ac0Frege_exp_lb (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (ontoPHPCNF n) d) :
    2 ^ m ≤ π.symbolSize :=
  bijectivePHP_ac0Frege_exp_lb d n m hm hn
    (ac0FregeRefutation_lift_subset (ontoPHPCNF_subset_bijectivePHPCNF n) π)

/-- **BIKPPW `AC⁰_d`-Frege Exponential Lower Bound on Relational `phpCNF n`:**
lifts any `AC⁰_d`-Frege refutation of `phpCNF n` directly to `bijectivePHPCNF n`. -/
theorem phpCNF_ac0Frege_exp_lb (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (phpCNF n) d) :
    2 ^ m ≤ π.symbolSize :=
  bijectivePHP_ac0Frege_exp_lb d n m hm hn
    (ac0FregeRefutation_lift_subset (phpCNF_subset_bijectivePHPCNF n) π)

/-- **Complete 4-Tier Pigeonhole Proof-Complexity Lattice (`fourTierPigeonholeLattice`):**
Unifies all four CNF pigeonhole tiers (`phpCNF`, `fphpCNF`, `ontoPHPCNF`, `bijectivePHPCNF`),
their bounded-degree expander graph counterpart (`graphBijectivePHPCNF`), and the exact
separations across `TreeRes`, `DAGRes`, `AC⁰_d-Frege`, `PK-Frege`, `Frege`, `CP`, `NS_F`,
`AlgNS_F`, `PC_F`, `PCR_F`, `LinearIPS_F`, and `IPS_F` over every `[Field F]`. -/
theorem fourTierPigeonholeLattice :
    (∀ n : Nat,
      (∀ c ∈ phpCNF n, c ∈ fphpCNF n) ∧
      (∀ c ∈ phpCNF n, c ∈ ontoPHPCNF n) ∧
      (∀ c ∈ fphpCNF n, c ∈ bijectivePHPCNF n) ∧
      (∀ c ∈ ontoPHPCNF n, c ∈ bijectivePHPCNF n) ∧
      (phpCNF n).Unsatisfiable ∧ (fphpCNF n).Unsatisfiable ∧
      (ontoPHPCNF n).Unsatisfiable ∧ (bijectivePHPCNF n).Unsatisfiable) ∧
    (∀ n : Nat,
      (∀ π : TreeResProof (phpCNF n), 2 ^ n ≤ π.tree.size) ∧
      (∃ π : CPProof (bijectivePHPCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19)) ∧
    (∀ d n m : Nat, 4 ≤ m → m ^ (5 ^ (d + 2)) ≤ n →
      (∀ π : AC0FregeRefutation (phpCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
      (∀ π : AC0FregeRefutation (fphpCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
      (∀ π : AC0FregeRefutation (ontoPHPCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
      (∀ π : AC0FregeRefutation (bijectivePHPCNF n) d, 2 ^ m ≤ π.symbolSize)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (n : Nat),
      (∃ π : (pcrCNFSystem R).Proof (bijectivePHPCNF n),
        (pcrCNFSystem R).size π ≤ 32 * (n + 2) ^ 4) ∧
      (∃ π : NSProof R (ontoFPHPAxioms R (n + 1) n), π.degree ≤ 1)) ∧
    (∀ n : Nat, 6400000 ≤ n →
      ∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
        2 ^ (n / expGraphResConst) ≤ π.size) ∧
    (∀ (F : Type) [Field F],
      (∀ {m n : Nat}, 1 ≤ n →
        (∀ π : NSProof F (fphpCNFAxioms F m n), n / 2 < π.degree) ∧
        (∀ π : PNP.PolynomialCalculusPHP.PCProof F (fphpCNFAxioms F m n), n / 2 < π.degree) ∧
        (∀ π : PNP.PolynomialCalculusPHP.PCRProof F (fphpCNFAxioms F m n), n / 2 < π.degree)) ∧
      (∀ n : Nat,
        (∀ π : NSProof F (cnfToPolySystem F (phpCNF n)), 2 ^ (n / 8) ≤ π.size) ∧
        (∀ π : PNP.PolynomialCalculusPHP.PCProof F (cnfToPolySystem F (phpCNF n)),
          2 ^ n ≤ π.monomialCount)) ∧
      (∀ {R_holes Δ : Nat} (G : BipartitePHPGraph (R_holes + 1) R_holes), G.MaxDegree Δ →
        ∃ π_NS : NSProof F (cnfToPolySystem F (graphBijectivePHPCNF G)),
          π_NS.degree ≤ Δ) ∧
      PIncomparable (nsCNFSystem F) dagResSystem ∧
      PIncomparable (algNSCNFSystem F) dagResSystem ∧
      PIncomparable (pcCNFSystem F) dagResSystem ∧
      (∀ d : Nat, 1 ≤ d →
        PIncomparable (ac0PKFregeSystem d) (nsCNFSystem F) ∧
        PIncomparable (ac0PKFregeSystem d) (algNSCNFSystem F) ∧
        PIncomparable (ac0PKFregeSystem d) (pcCNFSystem F))) := by
  refine ⟨fun n => ?_, fun n => ?_, fun d n m hm hn => ?_, fun R _ _ n => ?_, ?_, fun F _ => ?_⟩
  · exact ⟨phpCNF_subset_fphpCNF n, phpCNF_subset_ontoPHPCNF n,
      fphpCNF_subset_bijectivePHPCNF n, ontoPHPCNF_subset_bijectivePHPCNF n,
      phpCNF_unsat n, fphpCNF_unsat n, ontoPHPCNF_unsat n, bijectivePHPCNF_unsat n⟩
  · exact ⟨fun π => (php_tree_resolution_exp_lower_bound n π.tree π.valid π.root_nil).2.2,
      cp_refutes_bijectivePHPCNF_cubic n, buss_frege_php_poly_proof n⟩
  · exact ⟨phpCNF_ac0Frege_exp_lb d n m hm hn, fphpCNF_ac0Frege_exp_lb d n m hm hn,
      ontoPHPCNF_ac0Frege_exp_lb d n m hm hn, bijectivePHP_ac0Frege_exp_lb d n m hm hn⟩
  · exact ⟨pcr_refutes_bijectivePHPCNF_poly R n,
      ⟨(ontoFPHPAxioms_ns_linear R n).1, (ontoFPHPAxioms_ns_linear R n).2.1⟩⟩
  · exact fun _ hn => (explicitExpanderGraphPHP_dagRes_exp_lb hn).2
  · exact ⟨fun hn =>
        ⟨ns_fphpCNF_degree_lower_bound F hn, pc_fphpCNF_degree_lower_bound F hn,
         pcr_fphpCNF_degree_lower_bound F hn⟩,
      fun n => ⟨ns_php_exponential_size_lower_bound F n,
        pc_php_exponential_monomial_size_lower_bound F n⟩,
      fun G hdeg => ⟨nsProof_graphBijectivePHP F _ G, nsProof_graphBijectivePHP_degree_le F hdeg⟩,
      dagRes_vs_ns_incomparable_all_fields F, dagRes_vs_algNS_incomparable_all_fields F,
      dagRes_vs_pc_incomparable_all_fields F,
      fun _ hd => ⟨ac0PKFrege_vs_ns_incomparable_all_fields hd F,
        ac0PKFrege_vs_algNS_incomparable_all_fields hd F,
        ac0PKFrege_vs_pc_incomparable_all_fields hd F⟩⟩

/-! ## Section 3: `QueryTFNP` Pentagram, `BijectivePigeon ∈ PPA ∩ PPP`, & Degree Dichotomy -/

/-- Solution verifier for `bijectivePigeonProblem n` on bipartite vertex set `Fin (2 * n + 1)`
split into `n + 1` pigeons (`v < n + 1`) and `n` holes (`n + 1 ≤ v`): vertex `v` witnesses a
bijection failure unless `x v` lies on the opposite side and `x (x v) = v`. -/
def bijectivePigeonVerify {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (v : Fin (2 * n + 1)) : Bool :=
  if v.val < n + 1 then !(decide (n + 1 ≤ (x v).val ∧ x (x v) = v))
  else !(decide ((x v).val < n + 1 ∧ x (x v) = v))

/-- Auxiliary oracle transformation embedding any `bijectivePigeonProblem n` oracle into a
valid `lonelyProblem n` involution by snapping non-bipartite pointers to self-loops. -/
def bijectivePigeonToLonelyFn {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (q : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if (q.val < n + 1 ∧ n + 1 ≤ (x q).val) ∨ (n + 1 ≤ q.val ∧ (x q).val < n + 1) then x q else q

private theorem bijectivePigeon_of_lonely_sol_pat {n : Nat}
    (x : Fin (2 * n + 1) → Fin (2 * n + 1)) {v : Fin (2 * n + 1)}
    (hl : lonelyPaired (bijectivePigeonToLonelyFn x) v = false) :
    bijectivePigeonVerify x v = true := by
  let y := bijectivePigeonToLonelyFn x
  have hnot : ¬ (y v ≠ v ∧ y (y v) = v) := by
    intro h
    have hlp : lonelyPaired y v = true := decide_eq_true h
    rw [hlp] at hl
    cases hl
  dsimp only [bijectivePigeonVerify]
  split_ifs with hvL
  · by_contra hfalse
    have hand : n + 1 ≤ (x v).val ∧ x (x v) = v := by
      simp at hfalse
      exact hfalse
    have hy_v : y v = x v := by
      dsimp only [y, bijectivePigeonToLonelyFn]
      split_ifs with hc
      · rfl
      · exfalso; exact hc (Or.inl ⟨hvL, hand.1⟩)
    have hy_xv : y (y v) = v := by
      rw [hy_v]
      dsimp only [y, bijectivePigeonToLonelyFn]
      split_ifs with hc
      · exact hand.2
      · exfalso; exact hc (Or.inr ⟨hand.1, by rw [hand.2]; exact hvL⟩)
    have hne : y v ≠ v := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hy_v] at hval
      omega
    exact hnot ⟨hne, hy_xv⟩
  · by_contra hfalse
    have hvR : n + 1 ≤ v.val := Nat.le_of_not_lt hvL
    have hand : (x v).val < n + 1 ∧ x (x v) = v := by
      simp at hfalse
      exact ⟨Nat.lt_succ_of_le hfalse.1, hfalse.2⟩
    have hy_v : y v = x v := by
      dsimp only [y, bijectivePigeonToLonelyFn]
      split_ifs with hc
      · rfl
      · exfalso; exact hc (Or.inr ⟨hvR, hand.1⟩)
    have hy_xv : y (y v) = v := by
      rw [hy_v]
      dsimp only [y, bijectivePigeonToLonelyFn]
      split_ifs with hc
      · exact hand.2
      · exfalso; exact hc (Or.inl ⟨hand.1, by rw [hand.2]; exact hvR⟩)
    have hne : y v ≠ v := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hy_v] at hval
      omega
    exact hnot ⟨hne, hy_xv⟩

/-- Totality proof for `bijectivePigeonProblem n` reduced to `lonely_total`. -/
theorem bijectivePigeon_total {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    ∃ v : Fin (2 * n + 1), bijectivePigeonVerify x v = true := by
  obtain ⟨v, hv⟩ := lonely_total (bijectivePigeonToLonelyFn x)
  exact ⟨v, bijectivePigeon_of_lonely_sol_pat x hv⟩

/-- Canonical `BijectivePigeon` search problem in `QueryTFNP`: given pointers `x` between
`n + 1` pigeons and `n` holes on `Fin (2 * n + 1)`, find a vertex violating the bipartite
involution condition `x (x v) = v` across `L ↔ R`. -/
def bijectivePigeonProblem (n : Nat) : QueryTFNPProblem where
  Q := Fin (2 * n + 1)
  Ans := Fin (2 * n + 1)
  Sol := Fin (2 * n + 1)
  Verify x v := bijectivePigeonVerify x v = true
  total := bijectivePigeon_total

/-- `BijectivePigeon n` reduces in depth `(1, 0)` to `Lonely n` (`PPA`). -/
def bijectivePigeon_reduces_to_lonely (n : Nat) :
    QueryReduces 1 0 (bijectivePigeonProblem n) (lonelyProblem n) where
  queryMap q := .branch q fun a =>
    .leaf (if (q.val < n + 1 ∧ n + 1 ≤ a.val) ∨ (n + 1 ≤ q.val ∧ a.val < n + 1) then a else q)
  solMap s := .leaf s
  queryDepth _ _ := trivial
  solDepth _ := trivial
  sound x v hv := by
    dsimp only [bijectivePigeonProblem, lonelyProblem] at hv ⊢
    exact bijectivePigeon_of_lonely_sol_pat x hv

/-- **`BijectivePigeon ∈ PPA` (`bijectivePigeon_in_ppa`):**
`bijectivePigeonProblem` belongs to black-box `PPA` (and hence `PPA_2`). -/
theorem bijectivePigeon_in_ppa : InPPA bijectivePigeonProblem :=
  constDepthLinear_implies_polylog (D := 1) (a := 1) (b := 0) fun n =>
    ⟨by simpa [Nat.one_mul, Nat.add_zero] using
      (bijectivePigeon_reduces_to_lonely n).mono (by decide : 1 ≤ 1) (by decide : 0 ≤ 1)⟩

/-- `BijectivePigeon n` reduces in depth `(1, 3)` to `Pigeon n` (`PPP`) whenever `1 ≤ n`. -/
def bijectivePigeon_reduces_to_pigeon_pos {n : Nat} (hn : 1 ≤ n) :
    QueryReduces 1 3 (bijectivePigeonProblem n) (pigeonProblem n) where
  queryMap i := .branch ⟨i.val, by omega⟩ fun a =>
    .leaf (if h : n + 1 ≤ a.val then ⟨a.val - (n + 1), by omega⟩ else ⟨0, hn⟩)
  solMap p :=
    let q₁ : Fin (2 * n + 1) := ⟨p.1.val, by omega⟩
    let q₂ : Fin (2 * n + 1) := ⟨p.2.val, by omega⟩
    .branch q₁ fun a₁ =>
      if a₁.val < n + 1 then .leaf q₁
      else .branch q₂ fun a₂ =>
        if a₂.val < n + 1 then .leaf q₂
        else .branch a₁ fun (back : Fin (2 * n + 1)) =>
          if back = q₁ then .leaf q₂ else .leaf q₁
  queryDepth _ _ := trivial
  solDepth p a₁ := by
    dsimp only
    split_ifs
    · trivial
    · intro a₂; dsimp only; split_ifs
      · trivial
      · intro (back : Fin (2 * n + 1)); dsimp only; split_ifs <;> trivial
  sound x p hp := by
    dsimp only [bijectivePigeonProblem, pigeonProblem] at x hp ⊢
    rcases hp with ⟨hpne, hpeq⟩
    dsimp only [QueryDT.eval] at hpeq
    let q₁ : Fin (2 * n + 1) := ⟨p.1.val, by omega⟩
    let q₂ : Fin (2 * n + 1) := ⟨p.2.val, by omega⟩
    have hq_ne : q₁ ≠ q₂ := fun h => hpne (Fin.ext (by simpa [q₁, q₂] using congrArg Fin.val h))
    have hq₁_lt : q₁.val < n + 1 := p.1.isLt
    have hq₂_lt : q₂.val < n + 1 := p.2.isLt
    by_cases h₁ : (x q₁).val < n + 1
    · have hev :
          (QueryDT.branch q₁ fun a₁ =>
            if a₁.val < n + 1 then QueryDT.leaf q₁
            else QueryDT.branch q₂ fun a₂ =>
              if a₂.val < n + 1 then QueryDT.leaf q₂
              else QueryDT.branch a₁ fun (back : Fin (2 * n + 1)) =>
                if back = q₁ then QueryDT.leaf q₂ else QueryDT.leaf q₁).eval x = q₁ := by
        simp only [QueryDT.eval, h₁, ↓reduceIte]
      change bijectivePigeonVerify x _ = true
      rw [hev]
      simp only [bijectivePigeonVerify, hq₁_lt, ↓reduceIte, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact fun ⟨hbad, _⟩ => by omega
    · have h₁' : n + 1 ≤ (x q₁).val := Nat.le_of_not_lt h₁
      by_cases h₂ : (x q₂).val < n + 1
      · have hev :
            (QueryDT.branch q₁ fun a₁ =>
              if a₁.val < n + 1 then QueryDT.leaf q₁
              else QueryDT.branch q₂ fun a₂ =>
                if a₂.val < n + 1 then QueryDT.leaf q₂
                else QueryDT.branch a₁ fun (back : Fin (2 * n + 1)) =>
                  if back = q₁ then QueryDT.leaf q₂ else QueryDT.leaf q₁).eval x = q₂ := by
          simp only [QueryDT.eval, h₁, h₂, ↓reduceIte]
        change bijectivePigeonVerify x _ = true
        rw [hev]
        simp only [bijectivePigeonVerify, hq₂_lt, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact fun ⟨hbad, _⟩ => by omega
      · have h₂' : n + 1 ≤ (x q₂).val := Nat.le_of_not_lt h₂
        have hL :
            (if h : n + 1 ≤ (x ⟨p.1.val, by omega⟩).val then
              (⟨(x ⟨p.1.val, by omega⟩).val - (n + 1), by omega⟩ : Fin n) else ⟨0, hn⟩) =
            ⟨(x q₁).val - (n + 1), by omega⟩ := by
          split_ifs with ha
          · rfl
          · exact absurd h₁' ha
        have hR :
            (if h : n + 1 ≤ (x ⟨p.2.val, by omega⟩).val then
              (⟨(x ⟨p.2.val, by omega⟩).val - (n + 1), by omega⟩ : Fin n) else ⟨0, hn⟩) =
            ⟨(x q₂).val - (n + 1), by omega⟩ := by
          split_ifs with hb
          · rfl
          · exact absurd h₂' hb
        rw [hL, hR] at hpeq
        have hval : (x q₁).val - (n + 1) = (x q₂).val - (n + 1) := congrArg Fin.val hpeq
        have hx_eq : x q₁ = x q₂ := Fin.ext (by omega)
        by_cases hback : x (x q₁) = q₁
        · have hev :
              (QueryDT.branch q₁ fun a₁ =>
                if a₁.val < n + 1 then QueryDT.leaf q₁
                else QueryDT.branch q₂ fun a₂ =>
                  if a₂.val < n + 1 then QueryDT.leaf q₂
                  else QueryDT.branch a₁ fun (back : Fin (2 * n + 1)) =>
                    if back = q₁ then QueryDT.leaf q₂ else QueryDT.leaf q₁).eval x = q₂ := by
            simp only [QueryDT.eval, h₁, h₂, hback, ↓reduceIte]
          change bijectivePigeonVerify x _ = true
          rw [hev]
          simp only [bijectivePigeonVerify, hq₂_lt, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not]
          intro ⟨_, hbad⟩
          rw [← hx_eq, hback] at hbad
          exact hq_ne hbad
        · have hev :
              (QueryDT.branch q₁ fun a₁ =>
                if a₁.val < n + 1 then QueryDT.leaf q₁
                else QueryDT.branch q₂ fun a₂ =>
                  if a₂.val < n + 1 then QueryDT.leaf q₂
                  else QueryDT.branch a₁ fun (back : Fin (2 * n + 1)) =>
                    if back = q₁ then QueryDT.leaf q₂ else QueryDT.leaf q₁).eval x = q₁ := by
            simp only [QueryDT.eval, h₁, h₂, hback, ↓reduceIte]
          change bijectivePigeonVerify x _ = true
          rw [hev]
          simp only [bijectivePigeonVerify, hq₁_lt, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact fun ⟨_, hbad⟩ => hback hbad

/-- **`BijectivePigeon ∈ PPP` (`bijectivePigeon_in_ppp`):**
`bijectivePigeonProblem` belongs to black-box `PPP`. -/
theorem bijectivePigeon_in_ppp : InPPP bijectivePigeonProblem := by
  refine ⟨4, 1, fun n => ?_⟩
  dsimp only
  cases n with
  | zero =>
      refine ⟨1, Nat.one_le_two_pow, ⟨?_⟩⟩
      refine QueryReduces.mono (Nat.zero_le _) (Nat.zero_le _) ?_
      exact
        { queryMap := fun _ => .leaf ⟨0, Nat.zero_lt_one⟩
          solMap := fun _ => .leaf ⟨0, Nat.zero_lt_one⟩
          queryDepth := fun _ => trivial
          solDepth := fun _ => trivial
          sound := fun x _ _ => by
            dsimp only [bijectivePigeonProblem, QueryDT.eval, bijectivePigeonVerify] at x ⊢
            have h0 : (x ⟨0, Nat.zero_lt_one⟩).val < 1 := (x ⟨0, Nat.zero_lt_one⟩).isLt
            split_ifs with hlt
            · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
              intro ⟨h1, _⟩
              omega
            · exfalso; exact hlt Nat.zero_lt_one }
  | succ m =>
      have hlog : 1 ≤ Nat.log 2 (m + 1 + 2) := Nat.log_pos (by decide) (by omega)
      have hb3 : 3 ≤ 4 * (Nat.log 2 (m + 1 + 2) + 1) ^ 1 := by
        rw [Nat.pow_one]; omega
      have hb_n : m + 1 ≤ 2 ^ (4 * (Nat.log 2 (m + 1 + 2) + 1) ^ 1) := by
        have hlt : m + 1 + 2 < 2 ^ (Nat.log 2 (m + 1 + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 1 + 2)
        have hle : Nat.log 2 (m + 1 + 2) + 1 ≤ 4 * (Nat.log 2 (m + 1 + 2) + 1) ^ 1 := by
          rw [Nat.pow_one]; omega
        have hpow : 2 ^ (Nat.log 2 (m + 1 + 2) + 1) ≤
            2 ^ (4 * (Nat.log 2 (m + 1 + 2) + 1) ^ 1) :=
          Nat.pow_le_pow_right Nat.two_pos hle
        omega
      exact ⟨m + 1, hb_n,
        ⟨(bijectivePigeon_reduces_to_pigeon_pos (n := m + 1) (Nat.succ_pos m)).mono
          (le_trans (by decide : 1 ≤ 3) hb3) hb3⟩⟩

/-- **`Pigeon` vs. `BijectivePigeon` Black-Box `TFNP` Separation:**
Whereas relational `Pigeon` lies in `PPP \ (PPA ∪ PPADS ∪ PPAD)` and outside `PPA_p` for every
prime `p`, `BijectivePigeon` constructively drops into `PPA ∩ PPP` (and hence `PPA_2 ∩ PPP`). -/
theorem pigeon_vs_bijectivePigeon_separation :
    (InPPA bijectivePigeonProblem ∧ InPPAP 2 (by decide) bijectivePigeonProblem ∧
      InPPP bijectivePigeonProblem) ∧
    (InPPP pigeonProblem ∧ ¬ InPPA pigeonProblem ∧ ¬ InPPADS pigeonProblem ∧
      ¬ InPPAD pigeonProblem ∧
      ∀ {p : Nat} (hp : Nat.Prime p), ¬ InPPAP p hp.two_le pigeonProblem) := by
  exact ⟨⟨bijectivePigeon_in_ppa, (ppa_eq_ppa2 bijectivePigeonProblem).mp bijectivePigeon_in_ppa,
      bijectivePigeon_in_ppp⟩,
    ⟨pigeon_in_ppp, pigeon_not_in_ppa, pigeon_not_in_ppads, pigeon_not_in_ppad,
      fun hp => pigeon_not_in_ppap hp⟩⟩

/-- **BCEIP Nullstellensatz Degree & Pigeonhole-Variant Dichotomy:**
Pairs the `> n / 2` `ZMod p` Nullstellensatz degree lower bound driving `PPP ⊈ PPA_p`
(`pigeon_queryRed_to_modPCount_yields_ns_deg`) against the sharp collapse of `ontoFPHPAxioms`
to degree `1` and bounded-degree expander `graphBijectivePHPCNF G` to constant `NS_{ZMod p}`
degree `≤ Δ` (plus full `TFNP` black-box pentagram separations). -/
theorem pigeonhole_ns_degree_tfnp_dichotomy :
    (∀ {p m n qd sd : Nat} (hp : 2 ≤ p), 1 ≤ n →
      QueryReduces qd sd (pigeonProblem n) (modPCountProblem p m hp) →
      ∃ π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n), π.degree ≤ (p + 1) * qd + sd + 2) ∧
    (∀ {p n : Nat}, Nat.Prime p → 1 ≤ n →
      ∀ (π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n)), n / 2 < π.degree) ∧
    (∀ {p n : Nat}, 2 ≤ p →
      ∃ π : NSProof (ZMod p) (ontoFPHPAxioms (ZMod p) (n + 1) n), π.degree ≤ 1) ∧
    (∀ {p R_holes Δ : Nat}, 2 ≤ p → ∀ (G : BipartitePHPGraph (R_holes + 1) R_holes),
      G.MaxDegree Δ →
      ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) (graphBijectivePHPCNF G)),
        π.degree ≤ Δ) ∧
    (QueryClassStrictSubset InPPAD InPPADS ∧ QueryClassStrictSubset InPPADS InPPP ∧
      QueryClassStrictSubset InPPAD InPPA ∧ QueryClassIncomparable InPPA InPPP ∧
      (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPPP (InPPAP p hp.two_le)) ∧
      (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
        QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le))) :=
  ⟨fun hp hn r => pigeon_queryRed_to_modPCount_yields_ns_deg hp hn r,
   fun {p n} hp hn π => by
     let _ : Fact p.Prime := ⟨hp⟩
     exact ns_fphp_degree_lower_bound (ZMod p) hn π,
   fun {p n} _ => ⟨(ontoFPHPAxioms_ns_linear (ZMod p) n).1,
     (ontoFPHPAxioms_ns_linear (ZMod p) n).2.1⟩,
   fun {p R_holes _} _ G hdeg => ⟨nsProof_graphBijectivePHP (ZMod p) R_holes G,
     nsProof_graphBijectivePHP_degree_le (ZMod p) hdeg⟩,
   ⟨tfnp_blackbox_pentagram_separations.1.1, tfnp_blackbox_pentagram_separations.1.2.1,
    tfnp_blackbox_pentagram_separations.2.1.1, tfnp_blackbox_pentagram_separations.2.2.1.1,
    fun hp => tfnp_blackbox_pentagram_separations.2.2.1.2.2 hp,
    fun hp hq hne => ppap_incomparable_of_ne_prime hp hq hne⟩⟩

/-- **Grand Atlas of Pigeonhole Variants, Proof Complexity, and `QueryTFNP`:**
Master synthesis across all four modules (`pigeonhole_variants_proof_and_tfnp_grand_atlas`):
1. All-ring polynomial-size refutations of dense `bijectivePHPCNF n` in `PCR_R`, `CP`, and
   `LinearIPS_R`, plus degree-`1` `NS_R` on `ontoFPHPAxioms` and constant-degree `NS_R`/`PC_R`
   on bounded-degree `graphBijectivePHPCNF G`;
2. Exponential lower bounds across the entire 4-tier hierarchy: `2^n` `TreeRes` on `phpCNF`,
   `2^{n^{Ω(1)}}` `AC⁰_d-Frege` on all four tiers (`phpCNF`, `fphpCNF`, `ontoPHPCNF`,
   `bijectivePHPCNF`) plus `bijPrefixExtCNF`, and BSW `2^{Ω(n)}` `DAGRes` on the explicit
   degree-`≤ 10` boundary expander `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)`;
3. Unconditional all-field separations `DAGRes ⋈_p {NS_F, AlgNS_F, PC_F}`,
   `AC⁰_d-Frege ⋈_p {NS_F, AlgNS_F, PC_F}` (`1 ≤ d`), `AC⁰_d-Frege ⊊_p PK-Frege ≤_p Frege`,
   and `NS_F, PC_F ⊊_p LinearIPS_F`;
4. `QueryTFNP` placement `BijectivePigeon ∈ PPA ∩ PPP` vs. `Pigeon ∈ PPP \ (PPA ∪ PPA_p)` and
   the full black-box pentagram separations. -/
theorem pigeonhole_variants_proof_and_tfnp_grand_atlas :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (n : Nat),
      (∃ π : (pcrCNFSystem R).Proof (bijectivePHPCNF n),
        (pcrCNFSystem R).size π ≤ 32 * (n + 2) ^ 4) ∧
      (∃ π : CPProof (bijectivePHPCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∃ π : NSProof R (ontoFPHPAxioms R (n + 1) n), π.degree ≤ 1)) ∧
    (∀ (F : Type) [Field F],
      (∀ d n m : Nat, 4 ≤ m → m ^ (5 ^ (d + 2)) ≤ n →
        (∀ π : AC0FregeRefutation (bijectivePHPCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
        (∀ π : AC0FregeRefutation (fphpCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
        (∀ π : AC0FregeRefutation (ontoPHPCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
        (∀ π : AC0FregeRefutation (phpCNF n) d, 2 ^ m ≤ π.symbolSize)) ∧
      (∀ n : Nat, 6400000 ≤ n →
        ∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
          2 ^ (n / expGraphResConst) ≤ π.size) ∧
      (∀ d : Nat, 1 ≤ d →
        PIncomparable (ac0PKFregeSystem d) (nsCNFSystem F) ∧
        PIncomparable (ac0PKFregeSystem d) (algNSCNFSystem F) ∧
        PIncomparable (ac0PKFregeSystem d) (pcCNFSystem F)) ∧
      (PIncomparable (nsCNFSystem F) dagResSystem ∧
       PIncomparable (algNSCNFSystem F) dagResSystem ∧
       PIncomparable (pcCNFSystem F) dagResSystem) ∧
      (∀ d : Nat, StrictPSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
        PSimulates fregeSystem pkFregeSystem ∧
        ¬ PSimulates (ac0PKFregeSystem d) fregeSystem) ∧
      (PSimulates (linearIPSCNFSystem F) (nsCNFSystem F) ∧
       ¬ PSimulates (nsCNFSystem F) (linearIPSCNFSystem F) ∧
       PSimulates (linearIPSCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F) ∧
       ¬ PSimulates (PNP.PolynomialCalculusPHP.pcCNFSystem F) (linearIPSCNFSystem F))) ∧
    ((InPPA bijectivePigeonProblem ∧ InPPP bijectivePigeonProblem) ∧
     (InPPP pigeonProblem ∧ ¬ InPPA pigeonProblem) ∧
     (∀ {p : Nat} (hp : Nat.Prime p), ¬ InPPAP p hp.two_le pigeonProblem) ∧
     QueryClassStrictSubset InPPAD InPPADS ∧ QueryClassStrictSubset InPPADS InPPP ∧
     QueryClassIncomparable InPPA InPPP ∧
     (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
       QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le))) := by
  refine ⟨fun R _ _ n => ⟨pcr_refutes_bijectivePHPCNF_poly R n,
      cp_refutes_bijectivePHPCNF_cubic n,
      ⟨(ontoFPHPAxioms_ns_linear R n).1, (ontoFPHPAxioms_ns_linear R n).2.1⟩⟩,
    fun F _ => ?_, ?_⟩
  · have h4 := fourTierPigeonholeLattice.2.2.2.2.2 F
    have hips := ips_lin_exponentially_beats_ns_and_pc_on_php.1 F
    exact ⟨fun d n m hm hn => ⟨bijectivePHP_ac0Frege_exp_lb d n m hm hn,
        fphpCNF_ac0Frege_exp_lb d n m hm hn,
        ontoPHPCNF_ac0Frege_exp_lb d n m hm hn,
        phpCNF_ac0Frege_exp_lb d n m hm hn⟩,
      fun _ hn => (explicitExpanderGraphPHP_dagRes_exp_lb hn).2,
      h4.2.2.2.2.2.2,
      ⟨h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1⟩,
      bijectivePHP_ac0PKFrege_strict_hierarchy_bounds,
      ⟨hips.1.1, hips.1.2, hips.2.1.1, hips.2.1.2⟩⟩
  · exact ⟨⟨bijectivePigeon_in_ppa, bijectivePigeon_in_ppp⟩,
      ⟨pigeon_in_ppp, pigeon_not_in_ppa⟩,
      fun hp => pigeon_not_in_ppap hp,
      tfnp_blackbox_pentagram_separations.1.1,
      tfnp_blackbox_pentagram_separations.1.2.1,
      tfnp_blackbox_pentagram_separations.2.2.1.1,
      fun hp hq hne => ppap_incomparable_of_ne_prime hp hq hne⟩

end PNP.PigeonholeVariantsAndTFNPAtlas

