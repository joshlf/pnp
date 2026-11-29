import PNP.AlgebraicF2PolyWordCore

/-!
# Clocked `BinaryMachine` Verifier for `PCR` over `𝔽₂` (`pcrF2System`, `pcrF2Verifier`)

This module constructs the multilinear `PCR` derivation compiler over `𝔽₂` (`algVerif_emitML`) and
the concrete, bit-level computable Cook–Reckhow system `pcrF2System` and clocked `BinaryMachine`
verifier `pcrF2Verifier` (`CorePolyTimeFn`), together with bidirectional polynomial-size soundness
(`pcrF2Verifier_accepts_cnf_sound`) and completeness (`pcrF2Verifier_complete_cnf`) on canonical
CNF encodings following Susanna F. de Rezende, Mika Göös, Jakob Nordström, Toniann Pitassi,
Robert Robere, and Dmitry Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2).

Historical scope note: Revision 1 of `ECCC TR20-064` initially claimed `NP`-hardness of automating
Sherali–Adams (`SA`), which was formally retracted in Revision 2 and the published *STOC 2021*
paper; this formalization strictly targets **Nullstellensatz (`NS`)** and **Polynomial Calculus
with Resolution (`PC` / `PCR`)**.
-/

namespace PNP.AlgebraicProofVerifiers

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.AlgebraicF2PolyWordCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Multilinear `PCR` Derivation Compiler over `𝔽₂` -/

/-- Any nonzero scalar in `ZMod 2` equals `1`. -/
theorem zmod2_coeff_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

/-- Every polynomial over `ZMod 2` has characteristic `2` (`p + p = 0`). -/
theorem zmod2_mvPoly_add_self {σ : Type*}
    (p : MvPolynomial σ (ZMod 2)) : p + p = 0 := by
  have h11 : (1 : MvPolynomial σ (ZMod 2)) + 1 = 0 := by
    change MvPolynomial.C (1 : ZMod 2) + MvPolynomial.C 1 = 0
    rw [← MvPolynomial.C_add]
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, map_zero]
  calc
    p + p = (1 + 1) * p := by ring
    _ = 0 * p := by rw [h11]
    _ = 0 := zero_mul p

/-- Over `ZMod 2`, polynomial negation `-p` equals `p`. -/
theorem zmod2_mvPoly_neg_eq_self {σ : Type*}
    (p : MvPolynomial σ (ZMod 2)) : -p = p :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_mvPoly_add_self p)

/-- Over `ZMod 2`, polynomial subtraction `p - q` coincides with `p + q`. -/
theorem zmod2_mvPoly_sub_eq_add {σ : Type*}
    (p q : MvPolynomial σ (ZMod 2)) : p - q = p + q := by
  rw [sub_eq_add_neg, zmod2_mvPoly_neg_eq_self]

/-- For every exponent vector `d : Fin m →₀ Nat`, `setExp d.support` equals `clampMono d`. -/
theorem setExp_support_eq_clampMono {m : Nat} (d : Fin m →₀ Nat) :
    setExp d.support = clampMono d := by
  ext i
  by_cases hd : d i = 0 <;> simp [hd, Finsupp.mem_support_iff]

/-- Over `ZMod 2`, `mlRep p` coincides identically with `mlPoly p`. -/
theorem mlRep_eq_mlPoly {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep p = mlPoly p := by
  dsimp only [mlRep, mlPoly]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [setExp_support_eq_clampMono]

/-- Every single monomial has `polySize` at most `1`. -/
theorem polySize_monomial_le_one {R : Type} [CommRing R] {m : Nat}
    (μ : Fin m →₀ Nat) (a : R) :
    polySize (MvPolynomial.monomial μ a) ≤ 1 := by
  classical
  exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)

private theorem algVerif_polySize_two_monos_le {R : Type} [CommRing R] {m : Nat}
    (μ ν : Fin m →₀ Nat) (a b : R) :
    polySize (MvPolynomial.monomial μ a + MvPolynomial.monomial ν b) ≤ 2 :=
  le_trans (polySize_add_le _ _)
    (Nat.add_le_add (polySize_monomial_le_one μ a) (polySize_monomial_le_one ν b))

private noncomputable def algVerif_reduceMonoLoop {m : Nat} :
    Nat → (Fin m →₀ Nat) → Nat → Nat → List (PCStep (ZMod 2) m) × Nat
  | 0, _, diffIdx, _ => ([], diffIdx)
  | K + 1, μ, diffIdx, nextIdx =>
      match (List.finRange m).find? (fun v => decide (2 ≤ μ v)) with
      | none => ([], diffIdx)
      | some v =>
          let ν := μ - Finsupp.single v 2
          let vs := algCore_monoVars ν
          let stBool : List (PCStep (ZMod 2) m) :=
            .boolStep v :: algCore_pcEmitScaledMul 1 nextIdx (nextIdx + 1) vs
          let mulIdx := nextIdx + 1 + vs.length
          let newDiffIdx := mulIdx + 1
          let stStep := stBool ++ [.lincomb 1 diffIdx 1 mulIdx]
          let recRes := algVerif_reduceMonoLoop K (μ - Finsupp.single v 1)
            newDiffIdx (newDiffIdx + 1)
          (stStep ++ recRes.1, recRes.2)

private theorem algVerif_reduceMonoLoop_spec {m : Nat}
    (axioms : List (MvPolynomial (Fin m) (ZMod 2))) (τ : Fin m →₀ Nat) :
    ∀ (K : Nat) (μ : Fin m →₀ Nat) (D : Nat),
      (algCore_monoVars μ).length ≤ K →
      K ≤ D →
      setExp μ.support = setExp τ.support →
      ∀ (acc : List (MvPolynomial (Fin m) (ZMod 2))) (diffIdx : Nat),
        diffIdx < acc.length →
        acc.getD diffIdx 0 = MvPolynomial.monomial τ 1 + MvPolynomial.monomial μ 1 →
        let res := algVerif_reduceMonoLoop K μ diffIdx acc.length
        let out := pcLinesAux axioms acc res.1
        out.length = acc.length + res.1.length ∧
        out.length ≤ acc.length + K * (D + 3) ∧
        (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 2) ∧
        res.2 < out.length ∧
        out.getD res.2 0 =
          MvPolynomial.monomial τ 1 + MvPolynomial.monomial (setExp τ.support) 1 := by
  intro K
  induction K with
  | zero =>
      intro μ D hlen _ hsupp acc diffIdx hdiff heq
      have hμ0 : μ = 0 := by
        ext v
        rw [algCore_monoVars_length, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hlen
        have hv : μ v ≤ ∑ i : Fin m, μ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        simp only [Finsupp.zero_apply]
        omega
      have hset0 : setExp τ.support = 0 := by
        rw [← hsupp, hμ0, Finsupp.support_zero, setExp_empty]
      simp only [algVerif_reduceMonoLoop, pcLinesAux, List.length_nil, Nat.add_zero, Nat.zero_mul]
      refine ⟨trivial, Nat.le_refl _, fun q hq => Or.inl hq, hdiff, ?_⟩
      rw [heq, hμ0, hset0]
  | succ K ih =>
      intro μ D hlen hKD hsupp acc diffIdx hdiff heq
      dsimp only [algVerif_reduceMonoLoop]
      rcases hfind : (List.finRange m).find? (fun v => decide (2 ≤ μ v)) with _ | v
      · have hall : ∀ u : Fin m, μ u ≤ 1 := by
          intro u
          have hnone := List.find?_eq_none.mp hfind u (List.mem_finRange u)
          simpa using hnone
        have hμ_eq : μ = setExp μ.support := by
          ext u
          have hu := hall u
          simp only [setExp_apply, Finsupp.mem_support_iff]
          split_ifs with h <;> omega
        simp only [pcLinesAux, List.length_nil, Nat.add_zero]
        refine ⟨trivial, Nat.le_add_right _ _, fun q hq => Or.inl hq, hdiff, ?_⟩
        rw [heq, ← hsupp, ← hμ_eq]
      · have hv2 : 2 ≤ μ v :=
          of_decide_eq_true (List.find?_some (p := fun v => decide (2 ≤ μ v)) hfind)
        let ν := μ - Finsupp.single v 2
        let μ' := μ - Finsupp.single v 1
        have hν_add : ν + Finsupp.single v 2 = μ := by
          ext i
          simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : i = v
          · subst h; simp; omega
          · have hvi : v ≠ i := Ne.symm h; simp [hvi]
        have hμ'_add : ν + Finsupp.single v 1 = μ' := by
          ext i
          simp only [ν, μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : i = v
          · subst h; simp; omega
          · have hvi : v ≠ i := Ne.symm h; simp [hvi]
        have hμ'_one : μ' + Finsupp.single v 1 = μ := by
          ext i
          simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : i = v
          · subst h; simp; omega
          · have hvi : v ≠ i := Ne.symm h; simp [hvi]
        have hsupp' : setExp μ'.support = setExp τ.support := by
          rw [← hsupp]
          congr 1
          ext i
          simp only [μ', Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : i = v
          · subst h; simp; omega
          · have hvi : v ≠ i := Ne.symm h; simp [hvi]
        have hlen_μ' : (algCore_monoVars μ').length ≤ K := by
          have hsum : (algCore_monoVars μ).length = (algCore_monoVars μ').length + 1 := by
            rw [algCore_monoVars_length, algCore_monoVars_length, ← hμ'_one,
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          omega
        have hlen_ν : (algCore_monoVars ν).length ≤ D := by
          have hsum : (algCore_monoVars μ).length = (algCore_monoVars ν).length + 2 := by
            rw [algCore_monoVars_length, algCore_monoVars_length, ← hν_add,
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          omega
        let vs := algCore_monoVars ν
        let bPoly : MvPolynomial (Fin m) (ZMod 2) := MvPolynomial.X v ^ 2 - MvPolynomial.X v
        let acc1 := acc ++ [bPoly]
        have hb_sz : polySize bPoly ≤ 2 := by
          dsimp only [bPoly]
          rw [zmod2_mvPoly_sub_eq_add, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            ← Finsupp.single_add, one_mul]
          exact algVerif_polySize_two_monos_le _ _ _ _
        have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
        have hacc1_get : acc1.getD acc.length 0 = bPoly := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hmul := algCore_pcEmitScaledMul_spec axioms acc1 (1 : ZMod 2) acc.length vs
        let acc2 := pcLinesAux axioms acc1 (algCore_pcEmitScaledMul 1 acc.length acc1.length vs)
        let mulIdx := acc.length + 1 + vs.length
        have hacc2_len : acc2.length = mulIdx + 1 := by
          rw [hmul.1, hacc1_len]
          dsimp only [mulIdx]
          omega
        have hmul_val : acc2.getD mulIdx 0 =
            MvPolynomial.monomial μ 1 + MvPolynomial.monomial μ' 1 := by
          have hidx_eq : acc1.length + vs.length = mulIdx := by rw [hacc1_len]
          rw [← hidx_eq, hmul.2.2, one_smul, ← algCore_mono_eq_vars_prod ν, hacc1_get]
          dsimp only [bPoly]
          rw [zmod2_mvPoly_sub_eq_add, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            ← Finsupp.single_add, one_mul, mul_add,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            one_mul, hν_add, hμ'_add]
        have hdiff_pres : acc2.getD diffIdx 0 = acc.getD diffIdx 0 := by
          have hd1 : acc1.getD diffIdx 0 = acc.getD diffIdx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hdiff,
              ← List.getD_eq_getElem?_getD]
          rw [← hd1]
          exact pcLinesAux_getD_lt axioms acc1 _ diffIdx (by omega)
        let nextDiff := MvPolynomial.monomial τ (1 : ZMod 2) + MvPolynomial.monomial μ' 1
        let acc3 := acc2 ++ [nextDiff]
        have hnext_eq : (1 : ZMod 2) • acc2.getD diffIdx 0 + (1 : ZMod 2) • acc2.getD mulIdx 0 =
            nextDiff := by
          rw [one_smul, one_smul, hdiff_pres, heq, hmul_val]
          dsimp only [nextDiff]
          calc
            (MvPolynomial.monomial τ (1 : ZMod 2) + MvPolynomial.monomial μ 1) +
                (MvPolynomial.monomial μ 1 + MvPolynomial.monomial μ' 1) =
              MvPolynomial.monomial τ 1 +
                (MvPolynomial.monomial μ 1 + MvPolynomial.monomial μ 1) +
                MvPolynomial.monomial μ' 1 := by abel
            _ = MvPolynomial.monomial τ 1 + MvPolynomial.monomial μ' 1 := by
              rw [zmod2_mvPoly_add_self, add_zero]
        let newDiffIdx := mulIdx + 1
        have hacc3_len : acc3.length = newDiffIdx + 1 := by
          dsimp only [acc3, newDiffIdx]
          rw [List.length_append, List.length_singleton, hacc2_len]
        have hnewDiff_lt : newDiffIdx < acc3.length := by omega
        have hacc3_get : acc3.getD newDiffIdx 0 = nextDiff := by
          have h2_eq : acc2.length = newDiffIdx := hacc2_len
          rw [← h2_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hih := ih μ' D hlen_μ' (by omega) hsupp' acc3 newDiffIdx hnewDiff_lt hacc3_get
        have hstep123 :
            pcLinesAux axioms acc
              ((.boolStep v :: algCore_pcEmitScaledMul 1 acc.length (acc.length + 1) vs) ++
                [.lincomb 1 diffIdx 1 mulIdx]) = acc3 := by
          rw [pcLinesAux_append]
          have hs12 : pcLinesAux axioms acc
              (.boolStep v :: algCore_pcEmitScaledMul 1 acc.length (acc.length + 1) vs) = acc2 := by
            dsimp only [pcLinesAux, pcEvalStep, acc2]
            rw [← hacc1_len]
          rw [hs12]
          change pcLinesAux axioms acc2 [.lincomb 1 diffIdx 1 mulIdx] = acc3
          simp only [pcLinesAux, pcEvalStep, hnext_eq, acc3]
        have hrec_eq : algVerif_reduceMonoLoop K (μ - Finsupp.single v 1)
            (acc.length + 1 + (algCore_monoVars (μ - Finsupp.single v 2)).length + 1)
            (acc.length + 1 + (algCore_monoVars (μ - Finsupp.single v 2)).length + 1 + 1) =
            algVerif_reduceMonoLoop K μ' newDiffIdx acc3.length := by
          rw [hacc3_len]
        dsimp only
        rw [pcLinesAux_append, hstep123, hrec_eq]
        refine ⟨?_, ?_, ?_, hih.2.2.2.1, hih.2.2.2.2⟩
        · rw [hih.1, hacc3_len, List.length_append, List.length_append, List.length_cons,
            List.length_singleton]
          have hsm_len : (algCore_pcEmitScaledMul (1 : ZMod 2) acc.length (acc.length + 1) vs).length =
              1 + vs.length := by
            rw [← Nat.add_left_cancel_iff (n := acc1.length), ← pcLinesAux_length_eq axioms acc1,
              ← hacc1_len]
            have h1 := hmul.1
            rw [hacc1_len] at h1
            omega
          dsimp only [vs, ν] at hsm_len
          rw [hsm_len]
          dsimp only [newDiffIdx, mulIdx, vs, ν]
          omega
        · have h1 := hih.2.1
          rw [hacc3_len] at h1
          dsimp only [newDiffIdx, mulIdx, vs] at h1
          -- `vs.length ≤ D` and `1 + K ≤ K + 1`
          have hvsD : vs.length ≤ D := hlen_ν
          rw [Nat.succ_mul]
          omega
        · intro q hq
          rcases hih.2.2.1 q hq with hq3 | hq_sz
          · rcases List.mem_append.mp hq3 with hq2 | hq_nd
            · rcases hmul.2.1 q hq2 with hq1 | hq_m
              · rcases List.mem_append.mp hq1 with hq0 | hq_b
                · exact Or.inl hq0
                · rw [List.mem_singleton] at hq_b; rw [hq_b]; exact Or.inr hb_sz
              · rw [hacc1_get] at hq_m; exact Or.inr (le_trans hq_m hb_sz)
            · rw [List.mem_singleton] at hq_nd; rw [hq_nd]
              exact Or.inr (algVerif_polySize_two_monos_le _ _ _ _)
          · exact Or.inr hq_sz

private noncomputable def algVerif_emitMLAux {m : Nat} (D : Nat) :
    List (Fin m →₀ Nat) → Nat → Nat → List (PCStep (ZMod 2) m) × Nat
  | [], sumIdx, _ => ([], sumIdx)
  | τ :: τs, sumIdx, nextIdx =>
      let r1 := algVerif_reduceMonoLoop D τ nextIdx (nextIdx + 1)
      let st1 : List (PCStep (ZMod 2) m) := .lincomb 0 0 0 0 :: r1.1
      let newSumIdx := nextIdx + 1 + r1.1.length
      let st2 := st1 ++ [.lincomb 1 sumIdx 1 r1.2]
      let recRes := algVerif_emitMLAux D τs newSumIdx (newSumIdx + 1)
      (st2 ++ recRes.1, recRes.2)

private theorem algVerif_emitMLAux_spec {m : Nat}
    (axioms : List (MvPolynomial (Fin m) (ZMod 2))) (D : Nat) :
    ∀ (τs : List (Fin m →₀ Nat)),
      (∀ τ ∈ τs, (algCore_monoVars τ).length ≤ D) →
      ∀ (acc : List (MvPolynomial (Fin m) (ZMod 2))) (sumIdx : Nat)
        (base : MvPolynomial (Fin m) (ZMod 2)),
        sumIdx < acc.length →
        acc.getD sumIdx 0 = base →
        let res := algVerif_emitMLAux D τs sumIdx acc.length
        let out := pcLinesAux axioms acc res.1
        out.length ≤ acc.length + τs.length * (D * (D + 3) + 2) ∧
        (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ polySize base + 2 * τs.length + 2) ∧
        res.2 < out.length ∧
        out.getD res.2 0 =
          base + (τs.map fun τ =>
            MvPolynomial.monomial τ (1 : ZMod 2) +
              MvPolynomial.monomial (setExp τ.support) 1).sum := by
  intro τs
  induction τs with
  | nil =>
      intro _ acc sumIdx base hsum hbase
      simp only [algVerif_emitMLAux, pcLinesAux, List.length_nil, Nat.zero_mul,
        List.map_nil, List.sum_nil, add_zero]
      exact ⟨Nat.le_refl _, fun q hq => Or.inl hq, hsum, hbase⟩
  | cons τ rest ih =>
      intro hdeg acc sumIdx base hsum hbase
      have hdτ : (algCore_monoVars τ).length ≤ D := hdeg τ List.mem_cons_self
      let acc0 := acc ++ [(0 : MvPolynomial (Fin m) (ZMod 2))]
      have hacc0_len : acc0.length = acc.length + 1 := by simp [acc0]
      have hacc0_get : acc0.getD acc.length 0 =
          MvPolynomial.monomial τ (1 : ZMod 2) + MvPolynomial.monomial τ 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          zmod2_mvPoly_add_self]
      have hr := algVerif_reduceMonoLoop_spec axioms τ D τ D hdτ (Nat.le_refl D) rfl
        acc0 acc.length (by simp [acc0]) hacc0_get
      let r1 := algVerif_reduceMonoLoop D τ acc.length (acc.length + 1)
      let acc1 := pcLinesAux axioms acc0 r1.1
      have hr1_eq : algVerif_reduceMonoLoop D τ acc.length acc0.length = r1 := by
        dsimp only [r1]
        rw [hacc0_len]
      have hacc1_len : acc1.length = acc.length + 1 + r1.1.length := by
        have hlen := hr.1
        rw [hr1_eq, hacc0_len] at hlen
        exact hlen
      have hsum_pres : acc1.getD sumIdx 0 = base := by
        have hs0 : acc0.getD sumIdx 0 = base := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsum,
            ← List.getD_eq_getElem?_getD, hbase]
        rw [pcLinesAux_getD_lt axioms acc0 r1.1 sumIdx (by omega), hs0]
      let termτ := MvPolynomial.monomial τ (1 : ZMod 2) + MvPolynomial.monomial (setExp τ.support) 1
      let nextBase := base + termτ
      let acc2 := acc1 ++ [nextBase]
      have hr_val : acc1.getD r1.2 0 = termτ := by
        have hv := hr.2.2.2.2
        rw [hr1_eq] at hv
        exact hv
      have hnext_eq : (1 : ZMod 2) • acc1.getD sumIdx 0 + (1 : ZMod 2) • acc1.getD r1.2 0 =
          nextBase := by
        rw [one_smul, one_smul, hsum_pres, hr_val]
      let newSumIdx := acc.length + 1 + r1.1.length
      have hacc2_len : acc2.length = newSumIdx + 1 := by
        dsimp only [acc2, newSumIdx]
        rw [List.length_append, List.length_singleton, hacc1_len]
      have hnewSum_lt : newSumIdx < acc2.length := by omega
      have hacc2_get : acc2.getD newSumIdx 0 = nextBase := by
        have hidx_eq : acc1.length = newSumIdx := hacc1_len
        rw [← hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hnext_sz : polySize nextBase ≤ polySize base + 2 :=
        le_trans (polySize_add_le base termτ)
          (Nat.add_le_add_left (algVerif_polySize_two_monos_le _ _ _ _) _)
      have hih := ih (fun x hx => hdeg x (List.mem_cons_of_mem τ hx)) acc2 newSumIdx nextBase
        hnewSum_lt hacc2_get
      have hstep12 :
          pcLinesAux axioms acc
            ((.lincomb 0 0 0 0 :: r1.1) ++ [.lincomb 1 sumIdx 1 r1.2]) = acc2 := by
        rw [pcLinesAux_append]
        have hs1 : pcLinesAux axioms acc (.lincomb 0 0 0 0 :: r1.1) = acc1 := by
          dsimp only [pcLinesAux, pcEvalStep]
          have h0 : (0 : ZMod 2) • acc.getD 0 0 + (0 : ZMod 2) • acc.getD 0 0 = 0 := by simp
          rw [h0]
        rw [hs1]
        change pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 r1.2] = acc2
        simp only [pcLinesAux, pcEvalStep, hnext_eq, acc2]
      dsimp only [algVerif_emitMLAux]
      change (pcLinesAux axioms acc (((.lincomb 0 0 0 0 :: r1.1) ++ [.lincomb 1 sumIdx 1 r1.2]) ++
        (algVerif_emitMLAux D rest newSumIdx (newSumIdx + 1)).1)).length ≤ _ ∧ _
      rw [pcLinesAux_append, hstep12, ← hacc2_len]
      refine ⟨?_, ?_, hih.2.2.1, ?_⟩
      · have hl1 := hr.2.1
        rw [hr1_eq, hacc0_len] at hl1
        have hl2 := hih.1
        rw [hacc2_len] at hl2
        dsimp only [newSumIdx] at hl2
        rw [← hacc1_len] at hl2
        change acc1.length ≤ _ at hl1
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro q hq
        have hr_sz := hr.2.2.1
        rw [hr1_eq] at hr_sz
        rcases hih.2.1 q hq with hq2 | hq_ih
        · rcases List.mem_append.mp hq2 with hq1 | hq_nb
          · rcases hr_sz q hq1 with hq0 | hq_r
            · rcases List.mem_append.mp hq0 with hq_acc | hq_z
              · exact Or.inl hq_acc
              · rw [List.mem_singleton] at hq_z; rw [hq_z]
                exact Or.inr (by simp [polySize])
            · exact Or.inr (by omega)
          · rw [List.mem_singleton] at hq_nb; rw [hq_nb]
            refine Or.inr ?_
            rw [List.length_cons]
            omega
        · refine Or.inr ?_
          rw [List.length_cons]
          omega
      · rw [hih.2.2.2]
        simp [nextBase, termτ, List.map_cons, List.sum_cons, add_assoc]

/-- Emit `PC` steps over `ZMod 2` reducing line `hIdx` (`= H`) modulo Boolean squares
`X v ^ 2 - X v` to `mlRep H`, whenever every monomial in `H.support` has total degree `≤ D`. -/
noncomputable def algVerif_emitML {m : Nat} (D : Nat)
    (H : MvPolynomial (Fin m) (ZMod 2)) (hIdx nextIdx : Nat) :
    List (PCStep (ZMod 2) m) × Nat :=
  algVerif_emitMLAux D H.support.toList hIdx nextIdx

/-- Specification of `algVerif_emitML`: emits at most `polySize H * (D * (D + 3) + 2)` lines,
each of `polySize ≤ 3 * polySize H + 2`, ending with `mlRep H`. -/
theorem algVerif_emitML_spec {m : Nat}
    (axioms : List (MvPolynomial (Fin m) (ZMod 2))) (D : Nat)
    (H : MvPolynomial (Fin m) (ZMod 2))
    (hdeg : ∀ τ ∈ H.support, (algCore_monoVars τ).length ≤ D)
    (acc : List (MvPolynomial (Fin m) (ZMod 2))) (hIdx : Nat)
    (hhIdx : hIdx < acc.length) (hhVal : acc.getD hIdx 0 = H) :
    let res := algVerif_emitML D H hIdx acc.length
    let out := pcLinesAux axioms acc res.1
    out.length ≤ acc.length + polySize H * (D * (D + 3) + 2) ∧
    (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3 * polySize H + 2) ∧
    res.2 < out.length ∧
    out.getD res.2 0 = mlRep H := by
  classical
  have hsub := algVerif_emitMLAux_spec axioms D H.support.toList
    (fun τ hτ => hdeg τ (Finset.mem_toList.mp hτ)) acc hIdx H hhIdx hhVal
  have hlen_tl : H.support.toList.length = polySize H := Finset.length_toList _
  dsimp only [algVerif_emitML]
  refine ⟨by simpa only [hlen_tl] using hsub.1, ?_, hsub.2.2.1, ?_⟩
  · intro q hq
    rcases hsub.2.1 q hq with hq0 | hq_sz
    · exact Or.inl hq0
    · rw [hlen_tl] at hq_sz
      exact Or.inr (by omega)
  · rw [hsub.2.2.2]
    have hsum_tl : (H.support.toList.map fun τ =>
          MvPolynomial.monomial τ (1 : ZMod 2) +
            MvPolynomial.monomial (setExp τ.support) 1).sum =
        ∑ τ ∈ H.support, (MvPolynomial.monomial τ (1 : ZMod 2) +
          MvPolynomial.monomial (setExp τ.support) 1) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsum_H : (∑ τ ∈ H.support, MvPolynomial.monomial τ (1 : ZMod 2)) = H := by
      conv_rhs => rw [H.as_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [zmod2_coeff_eq_one_of_ne_zero (MvPolynomial.mem_support_iff.mp hτ)]
    have hsum_ml : (∑ τ ∈ H.support, MvPolynomial.monomial (setExp τ.support) (1 : ZMod 2)) =
        mlRep H := by
      dsimp only [mlRep]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [zmod2_coeff_eq_one_of_ne_zero (MvPolynomial.mem_support_iff.mp hτ)]
    rw [hsum_tl, Finset.sum_add_distrib, hsum_H, hsum_ml, ← add_assoc,
      zmod2_mvPoly_add_self, zero_add]

private noncomputable def algVerif_clauseExp {n : Nat} (c : Clause n) : Fin (2 * n) →₀ Nat :=
  (c.map fun l => Finsupp.single (pcrVar l.var (!l.sign)) 1).sum

private theorem algVerif_pcrClausePoly_eq_monomial {n : Nat} (c : Clause n) :
    pcrClausePoly (ZMod 2) c = MvPolynomial.monomial (algVerif_clauseExp c) 1 ∧
      (algCore_monoVars (algVerif_clauseExp c)).length = c.length := by
  induction c with
  | nil =>
      refine ⟨by simp [pcrClausePoly, algVerif_clauseExp], ?_⟩
      simp [algVerif_clauseExp, algCore_monoVars_length]
  | cons l ls ih =>
      have hp : pcrClausePoly (ZMod 2) (l :: ls) =
          MvPolynomial.monomial (algVerif_clauseExp (l :: ls)) 1 := by
        have hp_c : pcrClausePoly (ZMod 2) (l :: ls) =
            MvPolynomial.X (pcrVar l.var (!l.sign)) * pcrClausePoly (ZMod 2) ls := by
          simp [pcrClausePoly]
        have he_c : algVerif_clauseExp (l :: ls) =
            Finsupp.single (pcrVar l.var (!l.sign)) 1 + algVerif_clauseExp ls := by
          simp [algVerif_clauseExp]
        rw [hp_c, he_c, ih.1, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hl : (algCore_monoVars (algVerif_clauseExp (l :: ls))).length = (l :: ls).length := by
        have he_c : algVerif_clauseExp (l :: ls) =
            Finsupp.single (pcrVar l.var (!l.sign)) 1 + algVerif_clauseExp ls := by
          simp [algVerif_clauseExp]
        rw [algCore_monoVars_length, he_c,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ← algCore_monoVars_length, ih.2, List.length_cons]
        omega
      exact ⟨hp, hl⟩

/-! ## Section 2: `CorePolyTimeFn` Verifier `pcrF2Verifier` for `PCR` over `𝔽₂` -/

private def checkPCRRuleBodyW (nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW : BWord) : Bool :=
  let ruleW := fstWord stepW
  let polyW := sndWord stepW
  let tag := fstWord ruleW
  let arg := sndWord ruleW
  if tag == [false, false] then
    (isUnaryWordBool arg && isUnaryWordBool cnfLenW &&
      decide (arg.length < cnfLenW.length)) &&
    f2PolyEqW polyW (pcrClauseMonoW (getRevWord cnfLenW cnfRevW arg))
  else if tag == [false, true] then
    (isUnaryWordBool arg && isUnaryWordBool nW &&
      decide (arg.length < nW.length)) &&
    f2PolyEqW polyW (twinBoolPolyW arg)
  else if tag == [true, false, false] then
    f2PolyEqW polyW []
  else if tag == [true, false, true] then
    let iW := fstWord arg
    let jW := sndWord arg
    (isUnaryWordBool iW && isUnaryWordBool prevLenW &&
      decide (iW.length < prevLenW.length)) &&
    (isUnaryWordBool jW && isUnaryWordBool prevLenW &&
      decide (jW.length < prevLenW.length)) &&
    f2PolyEqW polyW
      (pairListConcatW (getRevWord prevLenW prevRevW iW) (getRevWord prevLenW prevRevW jW))
  else if tag == [true, true] then
    let vW := fstWord arg
    let iW := sndWord arg
    (isUnaryWordBool vW && isUnaryWordBool m2W &&
      decide (vW.length < m2W.length)) &&
    (isUnaryWordBool iW && isUnaryWordBool prevLenW &&
      decide (iW.length < prevLenW.length)) &&
    f2PolyEqW polyW (mulVarF2PolyW vW (getRevWord prevLenW prevRevW iW))
  else
    false

/-- Validate one `PCR` derivation step `stepW = pairWord ruleW polyW` over `𝔽₂`. -/
def checkPCROneStepW (nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW : BWord) : Bool :=
  (unpairWord stepW).isSome && checkPolyW m2W (sndWord stepW) &&
    checkPCRRuleBodyW nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW

private theorem core_checkPCROneStepW :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let m2W := fstWord r1
      let r2 := sndWord r1
      let cnfLenW := fstWord r2
      let r3 := sndWord r2
      let cnfRevW := fstWord r3
      let r4 := sndWord r3
      let prevLenW := fstWord r4
      let r5 := sndWord r4
      let prevRevW := fstWord r5
      let stepW := sndWord r5
      [checkPCROneStepW nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW]) := by
  have p_n := core_fst
  have p_r1 := core_snd
  have p_m2 := core_fst_of p_r1
  have p_r2 := core_snd_of p_r1
  have p_clen := core_fst_of p_r2
  have p_r3 := core_snd_of p_r2
  have p_crev := core_fst_of p_r3
  have p_r4 := core_snd_of p_r3
  have p_plen := core_fst_of p_r4
  have p_r5 := core_snd_of p_r4
  have p_prev := core_fst_of p_r5
  have p_step := core_snd_of p_r5
  have p_rule := core_fst_of p_step
  have p_poly := core_snd_of p_step
  have p_tag := core_fst_of p_rule
  have p_arg := core_snd_of p_rule
  have p_a1 := core_fst_of p_arg
  have p_a2 := core_snd_of p_arg
  have b_clause := core_andW (core_unaryLT_of p_arg p_clen)
    (core_f2PolyEqW p_poly (core_pcrClauseMonoW_of (core_getRevWord_of p_clen p_crev p_arg)))
  have b_twin := core_andW (core_unaryLT_of p_arg p_n)
    (core_f2PolyEqW p_poly (core_twinBoolPolyW_of p_arg))
  have b_zero := core_f2PolyEqW p_poly (core_const [])
  have b_add := core_andW
    (core_andW (core_unaryLT_of p_a1 p_plen) (core_unaryLT_of p_a2 p_plen))
    (core_f2PolyEqW p_poly
      (core_pairListConcatW_of (core_getRevWord_of p_plen p_prev p_a1)
        (core_getRevWord_of p_plen p_prev p_a2)))
  have b_mul := core_andW
    (core_andW (core_unaryLT_of p_a1 p_m2) (core_unaryLT_of p_a2 p_plen))
    (core_f2PolyEqW p_poly
      (core_mulVarF2PolyW_of p_a1 (core_getRevWord_of p_plen p_prev p_a2)))
  have hdisp : CorePolyTimeFn (fun u =>
      let nW := fstWord u
      let r1 := sndWord u
      let m2W := fstWord r1
      let r2 := sndWord r1
      let cnfLenW := fstWord r2
      let r3 := sndWord r2
      let cnfRevW := fstWord r3
      let r4 := sndWord r3
      let prevLenW := fstWord r4
      let r5 := sndWord r4
      let prevRevW := fstWord r5
      let stepW := sndWord r5
      [checkPCRRuleBodyW nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW]) :=
    (core_ite (core_eq p_tag (core_const [false, false])) b_clause
      (core_ite (core_eq p_tag (core_const [false, true])) b_twin
        (core_ite (core_eq p_tag (core_const [true, false, false])) b_zero
          (core_ite (core_eq p_tag (core_const [true, false, true])) b_add
            (core_ite (core_eq p_tag (core_const [true, true])) b_mul
              (core_const [false])))))).of_eq fun u => by
      dsimp only [checkPCRRuleBodyW]
      set t := fstWord (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord u)))))))
      cases (t == [false, false]) <;>
      cases (t == [false, true]) <;>
      cases (t == [true, false, false]) <;>
      cases (t == [true, false, true]) <;>
      cases (t == [true, true]) <;>
      rfl
  exact (core_andW (core_andW (core_unpair_isSome_of p_step) (core_checkPolyW p_m2 p_poly))
    hdisp).of_eq fun _ => rfl

private def pcrStepsFoldStep (stepW st ctx : BWord) : BWord :=
  let ok := fstWord st
  let prevs := sndWord st
  let prevLenW := fstWord prevs
  let prevRevW := sndWord prevs
  let nW := fstWord ctx
  let r1 := sndWord ctx
  let m2W := fstWord r1
  let r2 := sndWord r1
  let cnfLenW := fstWord r2
  let cnfRevW := sndWord r2
  let ok' := (ok == [true]) &&
    checkPCROneStepW nW m2W cnfLenW cnfRevW prevLenW prevRevW stepW
  pairWord [ok'] (pairWord (true :: prevLenW) (pairWord (sndWord stepW) prevRevW))

/-- Computable `CorePolyTimeFn` step-list verifier for multilinear `PCR` refutations over `𝔽₂`. -/
def checkPCRStepsW (nW cnfW stepsW : BWord) : Bool :=
  !stepsW.isEmpty && decide (decodePairList stepsW |>.isSome) &&
    let m2W := unaryAddW nW nW
    let cnfLenW := pairListLenW cnfW
    let cnfRevW := pairListReverseW cnfW
    let ctxW := pairWord nW (pairWord m2W (pairWord cnfLenW cnfRevW))
    let outSt := pairListStateFoldl pcrStepsFoldStep stepsW
      (pairWord [true] (pairWord [false] [])) ctxW
    (fstWord outSt == [true]) &&
      f2PolyEqW (fstWord (sndWord (sndWord outSt))) (encodePairList [[]])

/-- `checkPCRStepsW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkPCRStepsW {fn fcnf fsteps : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hsteps : CorePolyTimeFn fsteps) :
    CorePolyTimeFn (fun u => [checkPCRStepsW (fn u) (fcnf u) (fsteps u)]) := by
  have p_m2 := core_unaryAdd_of hn hn
  have p_clen := core_pairListLenW_of hcnf
  have p_crev := core_pairListReverseW_of hcnf
  have p_ctx := core_pair hn (core_pair p_m2 (core_pair p_clen p_crev))
  have hstep : CorePolyTimeFn
      (fun q => pcrStepsFoldStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have p_item := core_fst
    have p_st := core_fst_of core_snd
    have p_c := core_snd_of core_snd
    have p_ok := core_fst_of p_st
    have p_prevs := core_snd_of p_st
    have p_plen := core_fst_of p_prevs
    have p_prev := core_snd_of p_prevs
    have p_n0 := core_fst_of p_c
    have p_r1 := core_snd_of p_c
    have p_m20 := core_fst_of p_r1
    have p_r2 := core_snd_of p_r1
    have p_cl0 := core_fst_of p_r2
    have p_cr0 := core_snd_of p_r2
    have hone : CorePolyTimeFn (fun q =>
        [checkPCROneStepW
          (fstWord (sndWord (sndWord q)))
          (fstWord (sndWord (sndWord (sndWord q))))
          (fstWord (sndWord (sndWord (sndWord (sndWord q)))))
          (sndWord (sndWord (sndWord (sndWord (sndWord q)))))
          (fstWord (sndWord (fstWord (sndWord q))))
          (sndWord (sndWord (fstWord (sndWord q))))
          (fstWord q)]) :=
      (core_comp core_checkPCROneStepW
        (core_pair p_n0 (core_pair p_m20 (core_pair p_cl0
          (core_pair p_cr0 (core_pair p_plen (core_pair p_prev p_item))))))).of_eq fun q => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have p_ok' := core_andW (core_eq p_ok (core_const [true])) hone
    exact (core_pair p_ok'
      (core_pair (core_consBit_of p_plen true)
        (core_pair (core_snd_of p_item) p_prev))).of_eq fun _ => rfl
  obtain ⟨Cs, Ds, hCs⟩ := core_out_len_bound hsteps
  have hfold := core_pairListStateFoldl hsteps
    (core_const (pairWord [true] (pairWord [false] [])))
    (itemStep := fun item st u => pcrStepsFoldStep item st
      (pairWord (fn u) (pairWord (unaryAddW (fn u) (fn u))
        (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u))))))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp p_ctx (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st remLen => ∃ (ok : Bool) (prevLenW prevRevW : BWord),
      st = pairWord [ok] (pairWord prevLenW prevRevW) ∧
      2 * prevLenW.length + prevRevW.length + 4 * remLen ≤ 2 + 4 * (fsteps u).length)
    (4 * Cs + 10) Ds
    (fun _ => ⟨true, [false], [], rfl, by simp⟩)
    (fun u st remLen _ ⟨ok, prevLenW, prevRevW, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, pairWord_length, List.length_singleton]
      have h1 : 1 ≤ (u.length + 1) ^ Ds := Nat.pow_pos (Nat.succ_pos _)
      have hcs := hCs u
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
    (fun _ item st remLen remNext hlt _ ⟨ok, prevLenW, prevRevW, hst, hle⟩ => by
      subst hst
      dsimp only [pcrStepsFoldStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨_, true :: prevLenW, pairWord (sndWord item) prevRevW, rfl, ?_⟩
      rw [List.length_cons, pairWord_length]
      have hsnd : (sndWord item).length ≤ item.length := sndWord_length_le item
      omega)
  have hfold' : CorePolyTimeFn (fun u =>
      pairListStateFoldl pcrStepsFoldStep (fsteps u)
        (pairWord [true] (pairWord [false] []))
        (pairWord (fn u) (pairWord (unaryAddW (fn u) (fn u))
          (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)))))) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  have hne : CorePolyTimeFn (fun u => [!(fsteps u).isEmpty]) :=
    (core_ite (core_isNil_of hsteps) (core_const [false]) (core_const [true])).of_eq fun u => by
      cases (fsteps u).isEmpty <;> rfl
  have p_pl := core_isPairList_of hsteps
  have p_ok := core_eq (core_fst_of hfold') (core_const [true])
  have p_last := core_f2PolyEqW (core_fst_of (core_snd_of (core_snd_of hfold')))
    (core_const (encodePairList [[]]))
  exact (core_andW (core_andW hne p_pl) (core_andW p_ok p_last)).of_eq fun u => by
    dsimp only [checkPCRStepsW]

/-- Computable `CorePolyTimeFn` proof verifier for `PCR` over `𝔽₂`. On canonical CNF words
(`isAlgCanonCNFW x = true`), requires tag `[false]` and `checkPCRStepsW`; on non-canonical
well-formed formulas, requires tag `[true]` and `checkDAGProofWord`. -/
def checkPCRProofWord (x pf : BWord) : Bool :=
  if isAlgCanonCNFW x then
    let nc := parseCanonCNFW x
    (fstWord pf == [false]) && checkPCRStepsW (fstWord nc) (sndWord nc) (sndWord pf)
  else
    (fstWord pf == [true]) && isWellFormedFormulaW x && checkDAGProofWord x (sndWord pf)

/-- `checkPCRProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkPCRProofWord :
    CorePolyTimeFn (fun u => [checkPCRProofWord (fstWord u) (sndWord u)]) := by
  have p_x := core_fst
  have p_pf := core_snd
  have p_nc := core_comp core_parseCanonCNFW p_x
  have hcan : CorePolyTimeFn (fun u => [isAlgCanonCNFW (fstWord u)]) :=
    core_comp core_isAlgCanonCNFW p_x
  have hbranchC := core_andW (core_eq (core_fst_of p_pf) (core_const [false]))
    (core_checkPCRStepsW (core_fst_of p_nc) (core_snd_of p_nc) (core_snd_of p_pf))
  have hwf : CorePolyTimeFn (fun u => [isWellFormedFormulaW (fstWord u)]) :=
    core_comp core_isWellFormedFormulaW p_x
  have hdag : CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    (core_comp core_checkDAGProofWord (core_pair p_x (core_snd_of p_pf))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hbranchF := core_andW
    (core_andW (core_eq (core_fst_of p_pf) (core_const [true])) hwf)
    hdag
  exact (core_ite hcan hbranchC hbranchF).of_eq fun u => by
    unfold checkPCRProofWord
    cases isAlgCanonCNFW (fstWord u) <;> rfl

/-- Canonical polynomial word `encodePairList [[]]` represents `1` over `Fin m`. -/
theorem algVerif_checkPolyW_one (m : Nat) :
    checkPolyW (unary m) (encodePairList [[]]) = true ∧
      decodeF2Poly m (encodePairList [[]]) = 1 := by
  have hm0 : ([] : BWord) = encodeF2Mono (∅ : Finset (Fin m)) := by
    simp [encodeF2Mono, encodePairList]
  refine ⟨(checkPolyW_iff m _).mpr ⟨[[]], rfl, fun mw hmw => ?_⟩, ?_⟩
  · rcases List.mem_singleton.mp hmw with rfl
    rw [hm0]
    exact checkMonoW_encodeF2Mono _
  · rw [decodeF2Poly_encodePairList, List.map_singleton, List.sum_singleton, hm0,
      decodeF2MonoSet_encodeF2Mono, setExp_empty]
    rfl

/-- Empty polynomial word `[]` represents `0` over `Fin m`. -/
theorem algVerif_checkPolyW_nil (m : Nat) :
    checkPolyW (unary m) [] = true ∧ decodeF2Poly m [] = 0 :=
  ⟨(checkPolyW_iff m []).mpr ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩,
   decodeF2Poly_nil m⟩

/-- Concatenating valid `𝔽₂` polynomial words computes their sum over `Fin m`. -/
theorem algVerif_checkPolyW_concat {m : Nat} {pW qW : BWord}
    (hp : checkPolyW (unary m) pW = true) (hq : checkPolyW (unary m) qW = true) :
    checkPolyW (unary m) (pairListConcatW pW qW) = true ∧
      decodeF2Poly m (pairListConcatW pW qW) =
        decodeF2Poly m pW + decodeF2Poly m qW := by
  obtain ⟨xs, rfl, hxs⟩ := (checkPolyW_iff m pW).mp hp
  obtain ⟨ys, rfl, hys⟩ := (checkPolyW_iff m qW).mp hq
  refine ⟨?_, decodeF2Poly_concat m xs ys⟩
  rw [pairListConcatW_encode]
  refine (checkPolyW_iff m _).mpr ⟨xs ++ ys, rfl, fun mw hmw => ?_⟩
  rcases List.mem_append.mp hmw with hx | hy
  · exact hxs mw hx
  · exact hys mw hy

private theorem algVerif_ml_monoVars_le {m : Nat} {p : MvPolynomial (Fin m) (ZMod 2)}
    (hml : mlRep p = p) :
    (∀ μ ∈ p.support, (algCore_monoVars μ).length ≤ m) ∧
      ∀ (v : Fin m), ∀ τ ∈ (MvPolynomial.X v * p).support,
        (algCore_monoVars τ).length ≤ m + 1 := by
  have h1 : ∀ μ ∈ p.support, (algCore_monoVars μ).length ≤ m := by
    classical
    intro μ hμ
    have hμ' : μ ∈ (mlRep p).support := by rwa [hml]
    have heq := (mem_support_mlRep hμ').1
    rw [algCore_monoVars_length, heq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc
      (∑ i : Fin m, setExp μ.support i) = ∑ i : Fin m, if i ∈ μ.support then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => setExp_apply μ.support i
      _ = μ.support.card := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  refine ⟨h1, fun v τ hτ => ?_⟩
  classical
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτ) with ⟨mX, hmX, μ, hμ, rfl⟩
  have hmXs := mem_support_X_eq_single hmX
  subst hmXs
  rw [algCore_monoVars_length,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, ← algCore_monoVars_length]
  have hμ_le := h1 μ hμ
  omega

/-- Every member `w ∈ ws` has bit-length at most `(encodePairList ws).length`. -/
theorem algVerif_mem_encodePairList_len_le {w : BWord} {ws : List BWord}
    (hw : w ∈ ws) : w.length ≤ (encodePairList ws).length := by
  induction ws with
  | nil => cases hw
  | cons x rest ih =>
      simp only [encodePairList, pairWord_length]
      rcases List.mem_cons.mp hw with rfl | hrest
      · omega
      · have hr := ih hrest
        omega

private theorem algVerif_clause_len_le_encodeCNFW {n : Nat} {cnf : CNF n} {j : Nat}
    (hj : j < cnf.length) : cnf[j].length ≤ (encodeCNFW cnf).length := by
  have h1 : cnf[j].length ≤ (encodeClauseW cnf[j]).length := by
    simpa [encodeClauseW] using length_le_encodePairList (cnf[j].map encodeLitW)
  have hmem : encodeClauseW cnf[j] ∈ cnf.map encodeClauseW :=
    List.mem_map_of_mem (List.getElem_mem hj)
  exact le_trans h1 (algVerif_mem_encodePairList_len_le hmem)

private theorem algVerif_pcrAxioms_twin_getD {n : Nat} (cnf : CNF n) (v : Fin n) :
    (pcrAxioms (ZMod 2) cnf).getD (cnf.length + v.val) 0 = twinBoolAx (ZMod 2) v := by
  dsimp only [pcrAxioms]
  have hlt : cnf.length + v.val <
      (cnf.map (pcrClausePoly (ZMod 2)) ++ (List.finRange n).map (twinBoolAx (ZMod 2))).length := by
    simp [v.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_append_right (by simp)]
  simp

private theorem algVerif_checkPCROneStepW_compile {n : Nat} (cnf : CNF n)
    (S : Nat) (prevW : List BWord)
    (hprev : ∀ w ∈ prevW, checkPolyW (unary (2 * n)) w = true ∧ w.length ≤ S)
    (acc : List (MvPolynomial (Fin (2 * n)) (ZMod 2))) (idxMap : List Nat)
    (_hmapLen : idxMap.length = prevW.length)
    (hmapSpec : ∀ i, i < prevW.length →
      idxMap.getD i 0 < acc.length ∧
        acc.getD (idxMap.getD i 0) 0 = decodeF2Poly (2 * n) (prevW.getD i []))
    (stepW : BWord) (hstepLen : stepW.length ≤ S)
    (hok : checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse)
      (unary prevW.length) (encodePairList prevW.reverse) stepW = true) :
    let D := 2 * n + (encodeCNFW cnf).length + 1
    checkPolyW (unary (2 * n)) (sndWord stepW) = true ∧
    (sndWord stepW).length ≤ S ∧
    ∃ (chunk : List (PCStep (ZMod 2) (2 * n))) (resIdx : Nat),
      let out := pcLinesAux (pcrAxioms (ZMod 2) cnf) acc chunk
      out.length ≤ acc.length + 1 + (S + 1) * (D * (D + 3) + 2) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3 * S + 5) ∧
      resIdx < out.length ∧
      out.getD resIdx 0 = decodeF2Poly (2 * n) (sndWord stepW) := by
  dsimp only [checkPCROneStepW] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨_, hpoly⟩, hbody⟩
  have hsnd_le : (sndWord stepW).length ≤ S := le_trans (sndWord_length_le stepW) hstepLen
  refine ⟨hpoly, hsnd_le, ?_⟩
  let axioms := pcrAxioms (ZMod 2) cnf
  let polyW := sndWord stepW
  let L := decodeF2Poly (2 * n) polyW
  have hL_sz : polySize L ≤ S := le_trans (polySize_decodeF2Poly_le (2 * n) polyW) hsnd_le
  let D := 2 * n + (encodeCNFW cnf).length + 1
  dsimp only [checkPCRRuleBodyW] at hbody
  set tag := fstWord (fstWord stepW)
  set arg := sndWord (fstWord stepW)
  split_ifs at hbody with h1 h2 h3 h4 h5
  · -- Clause axiom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨hargU, _⟩, hargLt⟩, heqW⟩
    obtain ⟨j, hj_eq⟩ := (isUnaryWordBool_iff arg).mp hargU
    have hj : j < cnf.length := by rw [hj_eq, unary_length, unary_length] at hargLt; omega
    have hget : getRevWord (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) arg = encodeClauseW cnf[j] := by
      rw [hj_eq]
      have hlen_m : cnf.length = (cnf.map encodeClauseW).length := (List.length_map _).symm
      rw [hlen_m, getRevWord_eq (by simp [hj]), List.getElem_map]
    rw [hget] at heqW
    have hc_spec := pcrClauseMonoW_spec cnf[j]
    have hL_eq : L = mlRep (pcrClausePoly (ZMod 2) cnf[j]) :=
      ((f2PolyEqW_iff hpoly hc_spec.1).mp heqW).trans hc_spec.2
    let H := pcrClausePoly (ZMod 2) cnf[j]
    have hH_ax : axioms.getD j 0 = H := by
      dsimp only [axioms, pcrAxioms, H]
      have hj' : j < (cnf.map (pcrClausePoly (ZMod 2))).length := by simp [hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
        List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
    obtain ⟨hH_mon, hH_deg0⟩ := algVerif_pcrClausePoly_eq_monomial cnf[j]
    have hH_sz : polySize H ≤ 1 := by
      dsimp only [H]; rw [hH_mon]; exact polySize_monomial_le_one _ _
    have hH_deg : ∀ τ ∈ H.support, (algCore_monoVars τ).length ≤ D := by
      classical
      intro τ hτ
      dsimp only [H] at hτ
      rw [hH_mon] at hτ
      have hτ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ)
      subst hτ_eq
      have hcl_le := algVerif_clause_len_le_encodeCNFW hj
      dsimp only [D]
      omega
    let acc1 := acc ++ [H]
    have hacc1_get : acc1.getD acc.length 0 = H := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hml := algVerif_emitML_spec axioms D H hH_deg acc1 acc.length (by simp [acc1]) hacc1_get
    let r := algVerif_emitML D H acc.length acc1.length
    refine ⟨.axiomStep j :: r.1, r.2, ?_, ?_, ?_, ?_⟩
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hH_ax]
      have hl := hml.1
      have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
      have hm1 : polySize H * (D * (D + 3) + 2) ≤ (S + 1) * (D * (D + 3) + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans hl (by rw [hacc1_len]; exact Nat.add_le_add_left hm1 _)
    · intro q hq
      dsimp only [pcLinesAux, pcEvalStep] at hq
      rw [hH_ax] at hq
      rcases hml.2.1 q hq with hq1 | hq_sz
      · rcases List.mem_append.mp hq1 with hq0 | hqH
        · exact Or.inl hq0
        · rw [List.mem_singleton] at hqH; rw [hqH]; exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hH_ax]
      exact hml.2.2.1
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hH_ax, hml.2.2.2, ← hL_eq]
  · -- Twin Boolean axiom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨hargU, _⟩, hargLt⟩, heqW⟩
    obtain ⟨kv, hkv_eq⟩ := (isUnaryWordBool_iff arg).mp hargU
    have hkv : kv < n := by rw [hkv_eq, unary_length, unary_length] at hargLt; omega
    let v : Fin n := ⟨kv, hkv⟩
    rw [hkv_eq] at heqW
    have ht_spec := twinBoolPolyW_spec v
    have hL_eq : L = twinBoolAx (ZMod 2) v :=
      ((f2PolyEqW_iff hpoly ht_spec.1).mp heqW).trans ht_spec.2
    have hax_get := algVerif_pcrAxioms_twin_getD cnf v
    refine ⟨[.axiomStep (cnf.length + v.val)], acc.length, ?_, ?_, ?_, ?_⟩
    · simp only [pcLinesAux, pcEvalStep, List.length_append, List.length_singleton]
      omega
    · intro q hq
      simp only [pcLinesAux, pcEvalStep, hax_get, ← hL_eq] at hq
      rcases List.mem_append.mp hq with hq0 | hq1
      · exact Or.inl hq0
      · rw [List.mem_singleton] at hq1; rw [hq1]; exact Or.inr (by omega)
    · simp [pcLinesAux]
    · simp only [pcLinesAux, pcEvalStep, hax_get, ← hL_eq,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rfl
  · -- Zero polynomial
    have hz_spec := algVerif_checkPolyW_nil (2 * n)
    have hL_eq : L = 0 := ((f2PolyEqW_iff hpoly hz_spec.1).mp hbody).trans hz_spec.2
    refine ⟨[.lincomb 0 0 0 0], acc.length, ?_, ?_, ?_, ?_⟩
    · simp only [pcLinesAux, pcEvalStep, List.length_append, List.length_singleton]
      omega
    · intro q hq
      simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero] at hq
      rcases List.mem_append.mp hq with hq0 | hq1
      · exact Or.inl hq0
      · rw [List.mem_singleton] at hq1; rw [hq1]; exact Or.inr (by simp [polySize])
    · simp [pcLinesAux]
    · simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hL_eq.symm
  · -- Addition
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨hiU, _⟩, hiLt⟩, ⟨⟨hjU, _⟩, hjLt⟩⟩, heqW⟩
    obtain ⟨i, hi_eq⟩ := (isUnaryWordBool_iff (fstWord arg)).mp hiU
    obtain ⟨j, hj_eq⟩ := (isUnaryWordBool_iff (sndWord arg)).mp hjU
    have hi : i < prevW.length := by rw [hi_eq, unary_length, unary_length] at hiLt; omega
    have hj : j < prevW.length := by rw [hj_eq, unary_length, unary_length] at hjLt; omega
    have hprev_i : prevW.getD i [] = prevW[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hprev_j : prevW.getD j [] = prevW[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hgeti : getRevWord (unary prevW.length) (encodePairList prevW.reverse) (fstWord arg) =
        prevW[i] := by rw [hi_eq, getRevWord_eq hi]
    have hgetj : getRevWord (unary prevW.length) (encodePairList prevW.reverse) (sndWord arg) =
        prevW[j] := by rw [hj_eq, getRevWord_eq hj]
    rw [hgeti, hgetj] at heqW
    have hpi := (hprev prevW[i] (List.getElem_mem hi)).1
    have hpj := (hprev prevW[j] (List.getElem_mem hj)).1
    have hcat := algVerif_checkPolyW_concat hpi hpj
    have hL_eq : L = decodeF2Poly (2 * n) prevW[i] + decodeF2Poly (2 * n) prevW[j] :=
      ((f2PolyEqW_iff hpoly hcat.1).mp heqW).trans hcat.2
    let idxI := idxMap.getD i 0
    let idxJ := idxMap.getD j 0
    have hmi := hmapSpec i hi
    have hmj := hmapSpec j hj
    rw [hprev_i] at hmi
    rw [hprev_j] at hmj
    have hev : (1 : ZMod 2) • acc.getD idxI 0 + (1 : ZMod 2) • acc.getD idxJ 0 = L := by
      rw [one_smul, one_smul, hmi.2, hmj.2, hL_eq]
    refine ⟨[.lincomb 1 idxI 1 idxJ], acc.length, ?_, ?_, ?_, ?_⟩
    · simp only [pcLinesAux, pcEvalStep, List.length_append, List.length_singleton]
      omega
    · intro q hq
      simp only [pcLinesAux, pcEvalStep, hev] at hq
      rcases List.mem_append.mp hq with hq0 | hq1
      · exact Or.inl hq0
      · rw [List.mem_singleton] at hq1; rw [hq1]; exact Or.inr (by omega)
    · simp [pcLinesAux]
    · simp only [pcLinesAux, pcEvalStep, hev]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · -- Variable multiplication (`mulVar`)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨hvU, _⟩, hvLt⟩, ⟨⟨hiU, _⟩, hiLt⟩⟩, heqW⟩
    obtain ⟨kv, hkv_eq⟩ := (isUnaryWordBool_iff (fstWord arg)).mp hvU
    obtain ⟨i, hi_eq⟩ := (isUnaryWordBool_iff (sndWord arg)).mp hiU
    have hkv : kv < 2 * n := by rw [hkv_eq, unary_length, unary_length] at hvLt; omega
    have hi : i < prevW.length := by rw [hi_eq, unary_length, unary_length] at hiLt; omega
    let v : Fin (2 * n) := ⟨kv, hkv⟩
    have hprev_i : prevW.getD i [] = prevW[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hgeti : getRevWord (unary prevW.length) (encodePairList prevW.reverse) (sndWord arg) =
        prevW[i] := by rw [hi_eq, getRevWord_eq hi]
    rw [hkv_eq, hgeti] at heqW
    have hpi := hprev prevW[i] (List.getElem_mem hi)
    have hmv_chk := checkPolyW_mulVarF2PolyW v hpi.1
    have hmv_dec := decodeF2Poly_mulVarF2PolyW v hpi.1
    have hL_eq : L = mlRep (MvPolynomial.X v * decodeF2Poly (2 * n) prevW[i]) :=
      ((f2PolyEqW_iff hpoly hmv_chk).mp heqW).trans hmv_dec
    let idxI := idxMap.getD i 0
    have hmi := hmapSpec i hi
    rw [hprev_i] at hmi
    let Li := decodeF2Poly (2 * n) prevW[i]
    let H := MvPolynomial.X v * Li
    have hLi_sz : polySize Li ≤ S := le_trans (polySize_decodeF2Poly_le (2 * n) prevW[i]) hpi.2
    have hH_sz : polySize H ≤ S := by
      have hm := polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) (ZMod 2)) Li
      have hx1 : polySize (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) (ZMod 2)) ≤ 1 :=
        polySize_X_le v
      calc
        polySize H ≤ polySize (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) (ZMod 2)) * polySize Li := hm
        _ ≤ 1 * polySize Li := Nat.mul_le_mul_right _ hx1
        _ = polySize Li := Nat.one_mul _
        _ ≤ S := hLi_sz
    have hH_deg : ∀ τ ∈ H.support, (algCore_monoVars τ).length ≤ D := by
      intro τ hτ
      have hd := (algVerif_ml_monoVars_le (mlRep_decodeF2Poly (2 * n) prevW[i])).2 v τ hτ
      dsimp only [D]
      omega
    let acc1 := acc ++ [H]
    have hacc1_get : acc1.getD acc.length 0 = H := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hml := algVerif_emitML_spec axioms D H hH_deg acc1 acc.length (by simp [acc1]) hacc1_get
    let r := algVerif_emitML D H acc.length acc1.length
    have hev_mv : MvPolynomial.X v * acc.getD idxI 0 = H := by rw [hmi.2]
    refine ⟨.mulVar idxI v :: r.1, r.2, ?_, ?_, ?_, ?_⟩
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hev_mv]
      have hl := hml.1
      have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
      have hm1 : polySize H * (D * (D + 3) + 2) ≤ (S + 1) * (D * (D + 3) + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans hl (by rw [hacc1_len]; exact Nat.add_le_add_left hm1 _)
    · intro q hq
      dsimp only [pcLinesAux, pcEvalStep] at hq
      rw [hev_mv] at hq
      rcases hml.2.1 q hq with hq1 | hq_sz
      · rcases List.mem_append.mp hq1 with hq0 | hqH
        · exact Or.inl hq0
        · rw [List.mem_singleton] at hqH; rw [hqH]; exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hev_mv]
      exact hml.2.2.1
    · dsimp only [pcLinesAux, pcEvalStep]
      rw [hev_mv, hml.2.2.2, ← hL_eq]

private theorem checkPCRStepsW_sound {n : Nat} (cnf : CNF n) {stepsW : BWord}
    (h : checkPCRStepsW (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ π : PCRProof (ZMod 2) cnf,
      π.size ≤ 64 * (stepsW.length + (encodeCNFW cnf).length + n + 2) ^ 5 := by
  dsimp only [checkPCRStepsW] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hneW, hpl⟩, hok_out, hlast_eq⟩
  rcases hd : decodePairList stepsW with _ | steps
  · rw [hd] at hpl; simp at hpl
  · have hsteps_eq := decodePairList_sound hd
    have hsteps_ne : steps ≠ [] := by
      intro hnil
      rw [hnil] at hsteps_eq
      simp [encodePairList] at hsteps_eq
      rw [hsteps_eq] at hneW
      simp at hneW
    let S := stepsW.length
    let D := 2 * n + (encodeCNFW cnf).length + 1
    let ctx := pairWord (unary n)
      (pairWord (unaryAddW (unary n) (unary n))
        (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf))))
    have hctx_m2 : unaryAddW (unary n) (unary n) = unary (2 * n) := by
      rw [unaryAddW_eq]
      exact congrArg unary (by omega)
    have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
      simp [encodeCNFW, pairListLenW_encode]
    have hctx_rev : pairListReverseW (encodeCNFW cnf) =
        encodePairList (cnf.map encodeClauseW).reverse := by
      simp [encodeCNFW, pairListReverseW_encode]
    have hfold_stay : ∀ (rest : List BWord) (pl pr : BWord),
        fstWord (rest.foldl (fun st item => pcrStepsFoldStep item st ctx)
          (pairWord [false] (pairWord pl pr))) = [false] := by
      intro rest
      induction rest with
      | nil => intro _ _; simp [fstWord_pairWord]
      | cons r rs ihr =>
          intro pl pr
          simp only [List.foldl_cons, pcrStepsFoldStep, fstWord_pairWord, sndWord_pairWord]
          have hf : ([false] == [true]) = false := rfl
          rw [hf, Bool.false_and]
          exact ihr _ _
    have hloop : ∀ (rem : List BWord) (prevW : List BWord)
        (_hremS : ∀ w ∈ rem, w.length ≤ S)
        (_hprev : ∀ w ∈ prevW, checkPolyW (unary (2 * n)) w = true ∧ w.length ≤ S)
        (acc : List (MvPolynomial (Fin (2 * n)) (ZMod 2))) (idxMap : List Nat)
        (_hmapLen : idxMap.length = prevW.length)
        (_hmapSpec : ∀ i, i < prevW.length →
          idxMap.getD i 0 < acc.length ∧
            acc.getD (idxMap.getD i 0) 0 = decodeF2Poly (2 * n) (prevW.getD i [])),
        fstWord (rem.foldl (fun st item => pcrStepsFoldStep item st ctx)
          (pairWord [true] (pairWord (unary prevW.length) (encodePairList prevW.reverse)))) =
          [true] →
        sndWord (sndWord (rem.foldl (fun st item => pcrStepsFoldStep item st ctx)
          (pairWord [true] (pairWord (unary prevW.length) (encodePairList prevW.reverse))))) =
          encodePairList (prevW ++ rem.map sndWord).reverse ∧
        (∀ w ∈ prevW ++ rem.map sndWord, checkPolyW (unary (2 * n)) w = true ∧ w.length ≤ S) ∧
        ∃ (chunks : List (PCStep (ZMod 2) (2 * n))) (idxMap' : List Nat),
          let outAcc := pcLinesAux (pcrAxioms (ZMod 2) cnf) acc chunks
          outAcc.length ≤
            acc.length + rem.length * (1 + (S + 1) * (D * (D + 3) + 2)) ∧
          (∀ q ∈ outAcc, q ∈ acc ∨ polySize q ≤ 3 * S + 5) ∧
          idxMap'.length = (prevW ++ rem.map sndWord).length ∧
          (∀ i, i < (prevW ++ rem.map sndWord).length →
            idxMap'.getD i 0 < outAcc.length ∧
              outAcc.getD (idxMap'.getD i 0) 0 =
                decodeF2Poly (2 * n) ((prevW ++ rem.map sndWord).getD i [])) := by
      intro rem
      induction rem with
      | nil =>
          intro prevW _ hprev acc idxMap hmapLen hmapSpec _
          simp only [List.foldl_nil, sndWord_pairWord, List.map_nil, List.append_nil,
            List.length_nil, Nat.zero_mul, Nat.add_zero]
          exact ⟨trivial, hprev, [], idxMap, Nat.le_refl _, fun q hq => Or.inl hq, hmapLen,
            hmapSpec⟩
      | cons stepW rest ih =>
          intro prevW hremS hprev acc idxMap hmapLen hmapSpec hok_fold
          simp only [List.foldl_cons] at hok_fold
          have hstep_eval : pcrStepsFoldStep stepW
              (pairWord [true] (pairWord (unary prevW.length) (encodePairList prevW.reverse))) ctx =
              pairWord
                [checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
                  (encodePairList (cnf.map encodeClauseW).reverse)
                  (unary prevW.length) (encodePairList prevW.reverse) stepW]
                (pairWord (unary (prevW.length + 1))
                  (encodePairList (prevW ++ [sndWord stepW]).reverse)) := by
            dsimp only [pcrStepsFoldStep, ctx]
            simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and,
              hctx_m2, hctx_len, hctx_rev]
            have htu : true :: unary prevW.length = unary (prevW.length + 1) := by
              simp [unary, List.replicate_succ]
            rw [htu, List.reverse_append, List.reverse_singleton, List.singleton_append,
              encodePairList]
          rw [hstep_eval] at hok_fold
          cases hchk : checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse)
              (unary prevW.length) (encodePairList prevW.reverse) stepW with
          | false =>
              rw [hchk, hfold_stay] at hok_fold
              simp at hok_fold
          | true =>
              rw [hchk] at hok_fold
              have hstepS : stepW.length ≤ S := hremS stepW List.mem_cons_self
              obtain ⟨hpoly, hsnd_le, chunk1, resIdx, hlen1, hsz1, hres_lt, hres_val⟩ :=
                algVerif_checkPCROneStepW_compile cnf S prevW hprev acc idxMap hmapLen hmapSpec
                  stepW hstepS hchk
              let acc1 := pcLinesAux (pcrAxioms (ZMod 2) cnf) acc chunk1
              let prevW' := prevW ++ [sndWord stepW]
              let idxMap1 := idxMap ++ [resIdx]
              have hprev' : ∀ w ∈ prevW', checkPolyW (unary (2 * n)) w = true ∧ w.length ≤ S := by
                intro w hw
                rcases List.mem_append.mp hw with hw0 | hw1
                · exact hprev w hw0
                · rw [List.mem_singleton] at hw1; rw [hw1]; exact ⟨hpoly, hsnd_le⟩
              have hmapLen1 : idxMap1.length = prevW'.length := by
                simp [idxMap1, prevW', hmapLen]
              have hmapSpec1 : ∀ i, i < prevW'.length →
                  idxMap1.getD i 0 < acc1.length ∧
                    acc1.getD (idxMap1.getD i 0) 0 = decodeF2Poly (2 * n) (prevW'.getD i []) := by
                intro i hi
                by_cases hlt_old : i < prevW.length
                · have hidx_eq : idxMap1.getD i 0 = idxMap.getD i 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hmapLen ▸ hlt_old),
                      ← List.getD_eq_getElem?_getD]
                  have hp_eq : prevW'.getD i [] = prevW.getD i [] := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_old,
                      ← List.getD_eq_getElem?_getD]
                  have hm := hmapSpec i hlt_old
                  rw [hidx_eq, hp_eq]
                  exact ⟨lt_of_lt_of_le hm.1 (pcLinesAux_length_ge _ _ _),
                    (pcLinesAux_getD_lt _ acc chunk1 _ hm.1).trans hm.2⟩
                · have hi_eq : i = prevW.length := by simp [prevW'] at hi; omega
                  subst hi_eq
                  have hidx_eq : idxMap1.getD prevW.length 0 = resIdx := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_of_eq hmapLen),
                      hmapLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  have hp_eq : prevW'.getD prevW.length [] = sndWord stepW := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  rw [hidx_eq, hp_eq]
                  exact ⟨hres_lt, hres_val⟩
              have hprev_len_eq : unary (prevW.length + 1) = unary prevW'.length := by
                simp [prevW']
              rw [hprev_len_eq] at hok_fold
              obtain ⟨hsnd_out, hprev_all, chunks2, idxMap', hlen2, hsz2, hmLen', hmSpec'⟩ :=
                ih prevW' (fun w hw => hremS w (List.mem_cons_of_mem _ hw)) hprev'
                  acc1 idxMap1 hmapLen1 hmapSpec1 hok_fold
              have happ_assoc : prevW' ++ rest.map sndWord =
                  prevW ++ (stepW :: rest).map sndWord := by
                simp [prevW', List.append_assoc]
              rw [happ_assoc] at hsnd_out hprev_all hmLen' hmSpec'
              simp only [List.foldl_cons, hstep_eval, hchk, hprev_len_eq]
              refine ⟨hsnd_out, hprev_all, chunk1 ++ chunks2, idxMap', ?_, ?_, hmLen', ?_⟩
              · have hlen_app : (pcLinesAux (pcrAxioms (ZMod 2) cnf) acc (chunk1 ++ chunks2)).length =
                    (pcLinesAux (pcrAxioms (ZMod 2) cnf) acc1 chunks2).length := by
                  rw [pcLinesAux_append]
                have hcons_mul : (stepW :: rest).length * (1 + (S + 1) * (D * (D + 3) + 2)) =
                    1 + (S + 1) * (D * (D + 3) + 2) +
                      rest.length * (1 + (S + 1) * (D * (D + 3) + 2)) := by
                  rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
                rw [hlen_app, hcons_mul]
                dsimp only [acc1, D] at hlen2 ⊢
                omega
              · intro q hq
                rw [pcLinesAux_append] at hq
                rcases hsz2 q hq with hq1 | hq_s2
                · exact hsz1 q hq1
                · exact Or.inr hq_s2
              · intro i hi
                have hm := hmSpec' i hi
                simpa only [pcLinesAux_append] using hm
    rw [hsteps_eq, pairListStateFoldl_encode] at hok_out hlast_eq
    have hinit_eq : pairWord [true] (pairWord [false] []) =
        pairWord [true] (pairWord (unary ([] : List BWord).length)
          (encodePairList ([] : List BWord).reverse)) := rfl
    rw [hinit_eq] at hok_out hlast_eq
    obtain ⟨hsnd_out, hprev_all, chunks, idxMap, hlen_out, hsz_out, hmLen, hmSpec⟩ :=
      hloop steps [] (fun w hw => by
          have hl := algVerif_mem_encodePairList_len_le hw
          rw [← hsteps_eq] at hl
          exact hl)
        (fun _ h => False.elim (List.not_mem_nil h))
        [] [] rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)) hok_out
    simp only [List.nil_append] at hsnd_out hprev_all hmLen hmSpec
    rw [hsnd_out] at hlast_eq
    let stepPolys := steps.map sndWord
    let revPolys := stepPolys.reverse
    let lastK := steps.length - 1
    have hlastK_lt : lastK < stepPolys.length := by
      simp only [stepPolys, List.length_map, lastK]
      exact Nat.sub_lt (List.length_pos_of_ne_nil hsteps_ne) Nat.zero_lt_one
    have hrev_cons : revPolys = stepPolys[lastK] :: revPolys.tail := by
      rcases hrev : revPolys with _ | ⟨hd, tl⟩
      · exfalso
        have hnil : steps = [] := by
          simpa [revPolys, stepPolys] using hrev
        exact hsteps_ne hnil
      · have h0 : revPolys[0]'(by rw [hrev]; simp) = hd := by simp [hrev]
        have hget : revPolys[0]'(by rw [hrev]; simp) = stepPolys[lastK] := by
          dsimp only [revPolys, lastK]
          rw [List.getElem_reverse]
          simp [stepPolys]
        have hhd : stepPolys[lastK] = hd := hget.symm.trans h0
        rw [hhd]
        rfl
    have hfst_rev : fstWord (encodePairList revPolys) = stepPolys[lastK] := by
      rw [hrev_cons, encodePairList, fstWord_pairWord]
    change f2PolyEqW (fstWord (encodePairList revPolys)) (encodePairList [[]]) = true
      at hlast_eq
    rw [hfst_rev] at hlast_eq
    have hp_last := (hprev_all _ (List.getElem_mem hlastK_lt)).1
    have hp_one := algVerif_checkPolyW_one (2 * n)
    have hdec_last_one : decodeF2Poly (2 * n) (stepPolys[lastK]) = 1 :=
      ((f2PolyEqW_iff hp_last hp_one.1).mp hlast_eq).trans hp_one.2
    let outAcc := pcLinesAux (pcrAxioms (ZMod 2) cnf) [] chunks
    let finalIdx := idxMap.getD lastK 0
    have hfin := hmSpec lastK hlastK_lt
    have hgetD_last : stepPolys.getD lastK [] = stepPolys[lastK] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastK_lt, Option.getD_some]
    change finalIdx < outAcc.length ∧
      outAcc.getD finalIdx 0 = decodeF2Poly (2 * n) (stepPolys.getD lastK []) at hfin
    rw [hgetD_last] at hfin
    have hfin_val : outAcc.getD finalIdx 0 = 1 := hfin.2.trans hdec_last_one
    let allSteps := chunks ++ [.lincomb 1 finalIdx 0 0]
    have hlines_all : pcLines (pcrAxioms (ZMod 2) cnf) allSteps = outAcc ++ [1] := by
      dsimp only [pcLines, allSteps]
      rw [pcLinesAux_append]
      change pcLinesAux (pcrAxioms (ZMod 2) cnf) outAcc [.lincomb 1 finalIdx 0 0] = outAcc ++ [1]
      dsimp only [pcLinesAux, pcEvalStep]
      rw [hfin_val, one_smul, zero_smul, add_zero]
    refine ⟨⟨allSteps, ?_⟩, ?_⟩
    · rw [hlines_all, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    · dsimp only [PCProof.size]
      rw [hlines_all]
      let Z := stepsW.length + (encodeCNFW cnf).length + n + 2
      have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
      have hsteps_Z : steps.length ≤ Z := by
        have hl := length_le_encodePairList steps
        rw [← hsteps_eq] at hl; dsimp only [Z]; omega
      have hstep_factor : 1 + (S + 1) * (D * (D + 3) + 2) ≤ 10 * Z ^ 3 := by
        have hS1 : S + 1 ≤ Z := by dsimp only [S, Z]; omega
        have hDD2 : D * (D + 3) + 2 ≤ 9 * Z ^ 2 := by
          have hD_le : D ≤ 2 * Z := by dsimp only [D, Z]; omega
          have hD3 : D + 3 ≤ 4 * Z := by omega
          have hDD : D * (D + 3) ≤ 8 * Z ^ 2 := by
            calc D * (D + 3) ≤ (2 * Z) * (4 * Z) := Nat.mul_le_mul hD_le hD3
              _ = 8 * Z ^ 2 := by ring
          have h2Z2 : 2 ≤ Z ^ 2 := by
            calc 2 ≤ 2 * 2 := by decide
              _ ≤ Z * Z := Nat.mul_le_mul hZ2 hZ2
              _ = Z ^ 2 := (sq Z).symm
          omega
        have hmul : (S + 1) * (D * (D + 3) + 2) ≤ 9 * Z ^ 3 := by
          calc (S + 1) * (D * (D + 3) + 2) ≤ Z * (9 * Z ^ 2) := Nat.mul_le_mul hS1 hDD2
            _ = 9 * Z ^ 3 := by ring
        have h1Z3 : 1 ≤ Z ^ 3 := Nat.one_le_pow 3 Z (by omega)
        omega
      have hout_len : (outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).length ≤
          11 * Z ^ 4 := by
        rw [List.length_append, List.length_singleton]
        have hl : outAcc.length ≤ steps.length * (1 + (S + 1) * (D * (D + 3) + 2)) := by
          simpa using hlen_out
        have hm : steps.length * (1 + (S + 1) * (D * (D + 3) + 2)) ≤ 10 * Z ^ 4 := by
          calc steps.length * (1 + (S + 1) * (D * (D + 3) + 2)) ≤ Z * (10 * Z ^ 3) :=
              Nat.mul_le_mul hsteps_Z hstep_factor
            _ = 10 * Z ^ 4 := by ring
        have h1Z4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z (by omega)
        omega
      have hq_bd : ∀ s ∈ (outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).map polySize,
          s ≤ 5 * Z := by
        intro s hs
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        rcases List.mem_append.mp hq with hq0 | hq1
        · rcases hsz_out q hq0 with hnil | hqs
          · cases hnil
          · dsimp only [S, Z] at hqs ⊢; omega
        · rw [List.mem_singleton] at hq1; subst hq1
          have h1s : polySize (1 : MvPolynomial (Fin (2 * n)) (ZMod 2)) ≤ 1 := by
            simpa using polySize_C_le (R := ZMod 2) (n := 2 * n) (1 : ZMod 2)
          omega
      have hsum_bd : ((outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).map polySize).sum ≤
          (outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).length * (5 * Z) := by
        simpa [List.length_map] using List.sum_le_length_nsmul _ _ hq_bd
      have htot : ((outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).map polySize).sum ≤
          55 * Z ^ 5 := by
        calc ((outAcc ++ [(1 : MvPolynomial (Fin (2 * n)) (ZMod 2))]).map polySize).sum
            ≤ (11 * Z ^ 4) * (5 * Z) := le_trans hsum_bd (Nat.mul_le_mul_right (5 * Z) hout_len)
          _ = 55 * Z ^ 5 := by ring
      have h1Z5 : 1 ≤ Z ^ 5 := Nat.one_le_pow 5 Z (by omega)
      have hZ_eq : (stepsW.length + (encodeCNFW cnf).length + n + 2) ^ 5 = Z ^ 5 := rfl
      rw [hZ_eq]; omega

private def algVerif_pcrStepRuleW {n : Nat} (cnf : CNF n)
    (accLen : Nat) (idxMap : List Nat) (s : PCStep (ZMod 2) (2 * n)) : BWord :=
  match s with
  | .axiomStep j =>
      if j < cnf.length then
        pairWord [false, false] (unary j)
      else if j < cnf.length + n then
        pairWord [false, true] (unary (j - cnf.length))
      else
        pairWord [true, false, false] []
  | .boolStep _ =>
      pairWord [true, false, false] []
  | .lincomb a idx₁ b idx₂ =>
      let i' := if a == 1 && decide (idx₁ < accLen) then idxMap.getD idx₁ 0 else 0
      let j' := if b == 1 && decide (idx₂ < accLen) then idxMap.getD idx₂ 0 else 0
      pairWord [true, false, true] (pairWord (unary i') (unary j'))
  | .mulVar idx v =>
      if idx < accLen then
        pairWord [true, true] (pairWord (unary v.val) (unary (idxMap.getD idx 0)))
      else
        pairWord [true, false, false] []

open Classical in
private noncomputable def algVerif_encodeOnePCRStep {n : Nat} (cnf : CNF n)
    (acc : List (MvPolynomial (Fin (2 * n)) (ZMod 2))) (idxMap : List Nat)
    (s : PCStep (ZMod 2) (2 * n)) : Option BWord :=
  let L_raw := pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s
  if mlRep L_raw = 0 then
    none
  else
    some (pairWord (algVerif_pcrStepRuleW cnf acc.length idxMap s) (encodeF2Poly L_raw))

open Classical in
private theorem algVerif_encodeOnePCRStep_spec {n : Nat} (cnf : CNF n)
    (emitted : List BWord)
    (hem0 : 0 < emitted.length ∧ sndWord (emitted.getD 0 []) = [])
    (hemPoly : ∀ w ∈ emitted, checkPolyW (unary (2 * n)) (sndWord w) = true)
    (acc : List (MvPolynomial (Fin (2 * n)) (ZMod 2))) (idxMap : List Nat)
    (_hmapLen : idxMap.length = acc.length)
    (hmapSpec : ∀ k, k < acc.length →
      idxMap.getD k 0 < emitted.length ∧
        decodeF2Poly (2 * n) (sndWord (emitted.getD (idxMap.getD k 0) [])) =
          mlRep (acc.getD k 0))
    (s : PCStep (ZMod 2) (2 * n)) :
    match algVerif_encodeOnePCRStep cnf acc idxMap s with
    | none =>
        mlRep (pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s) = 0
    | some stepW =>
        1 ≤ polySize (pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s) ∧
        sndWord stepW = encodeF2Poly (pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s) ∧
        stepW.length ≤ 8 * emitted.length + 4 * (encodeCNFW cnf).length + 8 * n + 64 +
          16 * (polySize (pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s) + 1) * (2 * n + 1) ^ 2 ∧
        checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
          (encodePairList (cnf.map encodeClauseW).reverse)
          (unary emitted.length) (encodePairList (emitted.map sndWord).reverse)
          stepW = true := by
  dsimp only [algVerif_encodeOnePCRStep]
  generalize hL_raw : pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s = L_raw
  split_ifs with hL0
  · exact hL0
  · dsimp only
    have hraw_nz : L_raw ≠ 0 := fun hz => hL0 (by rw [hz, mlRep_zero])
    have hraw_pos : 1 ≤ polySize L_raw :=
      (MvPolynomial.support_nonempty.mpr hraw_nz).card_pos
    have hpoly_chk : checkPolyW (unary (2 * n)) (encodeF2Poly L_raw) = true :=
      checkPolyW_encodeF2Poly L_raw
    have hpoly_len : (encodeF2Poly L_raw).length ≤
        16 * (polySize L_raw + 1) * (2 * n + 1) ^ 2 :=
      encodeF2Poly_length_le L_raw
    have hget_em : ∀ idx (hidx : idx < emitted.length),
        getRevWord (unary emitted.length)
          (encodePairList (emitted.map sndWord).reverse) (unary idx) =
          sndWord (emitted.getD idx []) ∧
        checkPolyW (unary (2 * n)) (sndWord (emitted.getD idx [])) = true := by
      intro idx hidx
      have hlen_m : emitted.length = (emitted.map sndWord).length := (List.length_map _).symm
      have hget : getRevWord (unary emitted.length)
          (encodePairList (emitted.map sndWord).reverse) (unary idx) =
          sndWord emitted[idx] := by
        rw [hlen_m, getRevWord_eq (by simp [hidx]), List.getElem_map]
      have hgd : emitted.getD idx [] = emitted[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hget, hgd]
      exact ⟨rfl, hemPoly emitted[idx] (List.getElem_mem hidx)⟩
    refine ⟨hraw_pos, sndWord_pairWord _ _, ?_, ?_⟩
    · cases s <;> dsimp only [algVerif_pcrStepRuleW]
      case axiomStep j =>
        split_ifs with hj1 hj2
        · have hjl : j < (encodeCNFW cnf).length := by
            have hcl := length_le_encodePairList (cnf.map encodeClauseW)
            simp only [encodeCNFW, List.length_map] at hcl ⊢
            omega
          simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
          omega
        · simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
          omega
        · simp only [pairWord_length, List.length_cons, List.length_nil]
          omega
      case boolStep idx =>
        simp only [pairWord_length, List.length_cons, List.length_nil]
        omega
      case lincomb a idx₁ b idx₂ =>
        have hi_lt : (if a == 1 && decide (idx₁ < acc.length) then idxMap.getD idx₁ 0 else 0) <
            emitted.length := by
          split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact (hmapSpec idx₁ hc.2).1
          · exact hem0.1
        have hj_lt : (if b == 1 && decide (idx₂ < acc.length) then idxMap.getD idx₂ 0 else 0) <
            emitted.length := by
          split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact (hmapSpec idx₂ hc.2).1
          · exact hem0.1
        simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
        omega
      case mulVar idx v =>
        split_ifs with hi
        · have hi_lt := (hmapSpec idx hi).1
          have hv_lt := v.isLt
          simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
          omega
        · simp only [pairWord_length, List.length_cons, List.length_nil]
          omega
    · dsimp only [checkPCROneStepW]
      rw [unpairWord_pairWord, sndWord_pairWord]
      simp only [Option.isSome_some, hpoly_chk, Bool.and_self, Bool.true_and]
      cases s <;> dsimp only [algVerif_pcrStepRuleW]
      case axiomStep j =>
          by_cases hj1 : j < cnf.length
          · simp only [hj1, ↓reduceIte, checkPCRRuleBodyW,
              fstWord_pairWord, sndWord_pairWord, beq_self_eq_true]
            have hju : isUnaryWordBool (unary j) = true := (isUnaryWordBool_iff _).mpr ⟨j, rfl⟩
            have hcu : isUnaryWordBool (unary cnf.length) = true :=
              (isUnaryWordBool_iff _).mpr ⟨cnf.length, rfl⟩
            have hget : getRevWord (unary cnf.length)
                (encodePairList (cnf.map encodeClauseW).reverse) (unary j) =
                encodeClauseW cnf[j] := by
              have hlm : cnf.length = (cnf.map encodeClauseW).length := (List.length_map _).symm
              rw [hlm, getRevWord_eq (by simp [hj1]), List.getElem_map]
            have hax_eq : L_raw = pcrClausePoly (ZMod 2) cnf[j] := by
              rw [← hL_raw]
              dsimp only [pcEvalStep, pcrAxioms]
              have hj' : j < (cnf.map (pcrClausePoly (ZMod 2))).length := by simp [hj1]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
                List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
            have hcs := pcrClauseMonoW_spec cnf[j]
            simp only [hju, hcu, unary_length,
              Nat.add_lt_add_iff_right, decide_eq_true hj1, Bool.and_self, Bool.true_and, hget]
            exact (f2PolyEqW_iff hpoly_chk hcs.1).mpr
              ((decodeF2Poly_encodeF2Poly L_raw).trans (by rw [hax_eq, hcs.2]))
          · by_cases hj2 : j < cnf.length + n
            · simp only [hj1, hj2, ↓reduceIte, checkPCRRuleBodyW,
                fstWord_pairWord, sndWord_pairWord, beq_iff_eq,
                List.cons.injEq, and_true, beq_self_eq_true]
              let v : Fin n := ⟨j - cnf.length, by omega⟩
              have hvu : isUnaryWordBool (unary v.val) = true :=
                (isUnaryWordBool_iff _).mpr ⟨v.val, rfl⟩
              have hnu : isUnaryWordBool (unary n) = true :=
                (isUnaryWordBool_iff _).mpr ⟨n, rfl⟩
              have hj_eq : j = cnf.length + v.val := by dsimp only [v]; omega
              have hax_eq : L_raw = twinBoolAx (ZMod 2) v := by
                rw [← hL_raw]
                dsimp only [pcEvalStep]
                rw [hj_eq, algVerif_pcrAxioms_twin_getD]
              have hts := twinBoolPolyW_spec v
              have hml_tw : mlRep (twinBoolAx (ZMod 2) v) = twinBoolAx (ZMod 2) v := by
                rw [← hts.2, mlRep_decodeF2Poly]
              change ((isUnaryWordBool (unary v.val) && isUnaryWordBool (unary n) &&
                decide ((unary v.val).length < (unary n).length)) &&
                f2PolyEqW (encodeF2Poly L_raw) (twinBoolPolyW (unary v.val))) = true
              simp only [hvu, hnu, unary_length,
                Nat.add_lt_add_iff_right, decide_eq_true v.isLt, Bool.and_self, Bool.true_and]
              exact (f2PolyEqW_iff hpoly_chk hts.1).mpr
                ((decodeF2Poly_encodeF2Poly L_raw).trans (by rw [hax_eq, hml_tw, hts.2]))
            · exfalso
              apply hL0
              have h0 : L_raw = 0 := by
                rw [← hL_raw]
                dsimp only [pcEvalStep, pcrAxioms]
                have hge : (cnf.map (pcrClausePoly (ZMod 2)) ++
                    (List.finRange n).map (twinBoolAx (ZMod 2))).length ≤ j := by
                  simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
              rw [h0, mlRep_zero]
      case boolStep idx =>
        exfalso
        apply hL0
        rw [← hL_raw]
        dsimp only [pcEvalStep]
        exact mlRep_boolAx idx
      case lincomb a idx₁ b idx₂ =>
        let i' := if a == 1 && decide (idx₁ < acc.length) then idxMap.getD idx₁ 0 else 0
        let j' := if b == 1 && decide (idx₂ < acc.length) then idxMap.getD idx₂ 0 else 0
        have hi_lt : i' < emitted.length := by
          dsimp only [i']
          split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact (hmapSpec idx₁ hc.2).1
          · exact hem0.1
        have hj_lt : j' < emitted.length := by
          dsimp only [j']
          split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact (hmapSpec idx₂ hc.2).1
          · exact hem0.1
        have hgi := hget_em i' hi_lt
        have hgj := hget_em j' hj_lt
        have hval_term : ∀ (c : ZMod 2) (k : Nat),
            decodeF2Poly (2 * n)
              (sndWord (emitted.getD
                (if c == 1 && decide (k < acc.length) then idxMap.getD k 0 else 0) [])) =
            mlRep (c • acc.getD k 0) := by
          intro c k
          have hc01 : c = 0 ∨ c = 1 := by revert c; decide
          rcases hc01 with rfl | rfl
          · have hf : ((0 : ZMod 2) == 1) = false := by decide
            simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hem0.2,
              decodeF2Poly_nil, zero_smul, mlRep_zero]
          · by_cases hk : k < acc.length
            · simp only [beq_self_eq_true, decide_eq_true hk, Bool.and_self, ↓reduceIte,
                one_smul]
              exact (hmapSpec k hk).2
            · simp only [beq_self_eq_true, decide_eq_false hk, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, hem0.2, decodeF2Poly_nil, one_smul]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
                Option.getD_none, mlRep_zero]
        dsimp only [checkPCRRuleBodyW]
        simp only [fstWord_pairWord, sndWord_pairWord,
          Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, false_and, ↓reduceIte,
          beq_self_eq_true]
        have hiu : isUnaryWordBool (unary i') = true := (isUnaryWordBool_iff _).mpr ⟨i', rfl⟩
        have hju : isUnaryWordBool (unary j') = true := (isUnaryWordBool_iff _).mpr ⟨j', rfl⟩
        have heu : isUnaryWordBool (unary emitted.length) = true :=
          (isUnaryWordBool_iff _).mpr ⟨emitted.length, rfl⟩
        change ((isUnaryWordBool (unary i') && isUnaryWordBool (unary emitted.length) &&
            decide ((unary i').length < (unary emitted.length).length)) &&
          (isUnaryWordBool (unary j') && isUnaryWordBool (unary emitted.length) &&
            decide ((unary j').length < (unary emitted.length).length)) &&
          f2PolyEqW (encodeF2Poly L_raw)
            (pairListConcatW
              (getRevWord (unary emitted.length)
                (encodePairList (emitted.map sndWord).reverse) (unary i'))
              (getRevWord (unary emitted.length)
                (encodePairList (emitted.map sndWord).reverse) (unary j')))) = true
        simp (config := { zeta := false }) only [hiu, hju, heu, unary_length,
          Nat.add_lt_add_iff_right, decide_eq_true hi_lt, decide_eq_true hj_lt,
          Bool.and_self, Bool.true_and, hgi.1, hgj.1]
        have hcat := algVerif_checkPolyW_concat hgi.2 hgj.2
        refine (f2PolyEqW_iff hpoly_chk hcat.1).mpr ?_
        rw [decodeF2Poly_encodeF2Poly, hcat.2, ← hL_raw]
        dsimp only [i', j', pcEvalStep]
        rw [hval_term a idx₁, hval_term b idx₂, mlRep_add]
      case mulVar idx v =>
          by_cases hi : idx < acc.length
          · simp only [hi, ↓reduceIte, checkPCRRuleBodyW,
              fstWord_pairWord, sndWord_pairWord, beq_iff_eq,
              List.cons.injEq, and_true, beq_self_eq_true]
            let i' := idxMap.getD idx 0
            have hi_lt : i' < emitted.length := (hmapSpec idx hi).1
            have hgi := hget_em i' hi_lt
            have hvu : isUnaryWordBool (unary v.val) = true :=
              (isUnaryWordBool_iff _).mpr ⟨v.val, rfl⟩
            have hm2u : isUnaryWordBool (unary (2 * n)) = true :=
              (isUnaryWordBool_iff _).mpr ⟨2 * n, rfl⟩
            have hiu : isUnaryWordBool (unary i') = true :=
              (isUnaryWordBool_iff _).mpr ⟨i', rfl⟩
            have heu : isUnaryWordBool (unary emitted.length) = true :=
              (isUnaryWordBool_iff _).mpr ⟨emitted.length, rfl⟩
            change ((isUnaryWordBool (unary v.val) && isUnaryWordBool (unary (2 * n)) &&
                decide ((unary v.val).length < (unary (2 * n)).length)) &&
              (isUnaryWordBool (unary i') && isUnaryWordBool (unary emitted.length) &&
                decide ((unary i').length < (unary emitted.length).length)) &&
              f2PolyEqW (encodeF2Poly L_raw)
                (mulVarF2PolyW (unary v.val)
                  (getRevWord (unary emitted.length)
                    (encodePairList (emitted.map sndWord).reverse) (unary i')))) = true
            simp (config := { zeta := false }) only [hvu, hm2u, hiu, heu, unary_length,
              Nat.add_lt_add_iff_right, decide_eq_true v.isLt, decide_eq_true hi_lt,
              Bool.and_self, Bool.true_and, hgi.1]
            have hmv_chk := checkPolyW_mulVarF2PolyW v hgi.2
            have hmv_dec := decodeF2Poly_mulVarF2PolyW v hgi.2
            refine (f2PolyEqW_iff hpoly_chk hmv_chk).mpr ?_
            rw [decodeF2Poly_encodeF2Poly, hmv_dec, ← hL_raw]
            dsimp only [i', pcEvalStep]
            rw [(hmapSpec idx hi).2, ← mlRep_mul_X]
          · exfalso
            apply hL0
            rw [← hL_raw]
            dsimp only [pcEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none, mul_zero, mlRep_zero]

private theorem checkPCRStepsW_complete {n : Nat} (cnf : CNF n) (π : PCRProof (ZMod 2) cnf) :
    ∃ stepsW : BWord,
      stepsW.length ≤ 1024 * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      checkPCRStepsW (unary n) (encodeCNFW cnf) stepsW = true := by
  classical
  let zeroStepW : BWord := pairWord (pairWord [true, false, false] []) []
  have hz_poly : checkPolyW (unary (2 * n)) (sndWord zeroStepW) = true := by
    rw [sndWord_pairWord]
    exact (algVerif_checkPolyW_nil (2 * n)).1
  have hz_chk : checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse)
      (unary 0) [] zeroStepW = true := by
    dsimp only [checkPCROneStepW, zeroStepW, checkPCRRuleBodyW]
    simp only [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, fstWord_pairWord,
      (algVerif_checkPolyW_nil (2 * n)).1, Bool.and_self, Bool.true_and,
      Bool.false_eq_true, beq_iff_eq, List.cons.injEq, false_and, ↓reduceIte,
      beq_self_eq_true]
    exact (f2PolyEqW_iff (algVerif_checkPolyW_nil (2 * n)).1
      (algVerif_checkPolyW_nil (2 * n)).1).mpr rfl
  let ctx := pairWord (unary n)
    (pairWord (unaryAddW (unary n) (unary n))
      (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf))))
  have hctx_m2 : unaryAddW (unary n) (unary n) = unary (2 * n) := by
    rw [unaryAddW_eq]
    exact congrArg unary (by omega)
  have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
    simp [encodeCNFW, pairListLenW_encode]
  have hctx_rev : pairListReverseW (encodeCNFW cnf) =
      encodePairList (cnf.map encodeClauseW).reverse := by
    simp [encodeCNFW, pairListReverseW_encode]
  have hbuild : ∀ (ss : List (PCStep (ZMod 2) (2 * n)))
      (acc : List (MvPolynomial (Fin (2 * n)) (ZMod 2)))
      (emitted : List BWord) (idxMap : List Nat)
      (_hem0 : 0 < emitted.length ∧ sndWord (emitted.getD 0 []) = [])
      (_hemPoly : ∀ w ∈ emitted, checkPolyW (unary (2 * n)) (sndWord w) = true)
      (_hmapLen : idxMap.length = acc.length)
      (_hmapSpec : ∀ k, k < acc.length →
        idxMap.getD k 0 < emitted.length ∧
          decodeF2Poly (2 * n) (sndWord (emitted.getD (idxMap.getD k 0) [])) =
            mlRep (acc.getD k 0))
      (_hfoldOk : emitted.foldl (fun st item => pcrStepsFoldStep item st ctx)
        (pairWord [true] (pairWord [false] [])) =
        pairWord [true] (pairWord (unary emitted.length)
          (encodePairList (emitted.map sndWord).reverse))),
      let fullAcc := pcLinesAux (pcrAxioms (ZMod 2) cnf) acc ss
      ∃ (extra : List BWord) (idxMap' : List Nat),
        let em' := emitted ++ extra
        (∀ w ∈ em', checkPolyW (unary (2 * n)) (sndWord w) = true) ∧
        extra.length ≤ ((fullAcc.drop acc.length).map polySize).sum ∧
        (extra.map List.length).sum ≤
          extra.length *
            (8 * (emitted.length + ((fullAcc.drop acc.length).map polySize).sum) +
              4 * (encodeCNFW cnf).length + 8 * n + 64 + 16 * (2 * n + 1) ^ 2) +
          16 * ((fullAcc.drop acc.length).map polySize).sum * (2 * n + 1) ^ 2 ∧
        idxMap'.length = fullAcc.length ∧
        (∀ k, k < fullAcc.length →
          idxMap'.getD k 0 < em'.length ∧
            decodeF2Poly (2 * n) (sndWord (em'.getD (idxMap'.getD k 0) [])) =
              mlRep (fullAcc.getD k 0)) ∧
        em'.foldl (fun st item => pcrStepsFoldStep item st ctx)
          (pairWord [true] (pairWord [false] [])) =
          pairWord [true] (pairWord (unary em'.length)
            (encodePairList (em'.map sndWord).reverse)) := by
    intro ss
    induction ss with
    | nil =>
        intro acc emitted idxMap _ hemPoly hmapLen hmapSpec hfoldOk
        refine ⟨[], idxMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using hemPoly
        · simp [pcLinesAux]
        · simp [pcLinesAux]
        · simpa [pcLinesAux] using hmapLen
        · intro k hk; simpa [pcLinesAux] using hmapSpec k hk
        · simpa using hfoldOk
    | cons s rest ih =>
        intro acc emitted idxMap hem0 hemPoly hmapLen hmapSpec hfoldOk
        let L_raw := pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s
        let acc1 := acc ++ [L_raw]
        have hsp := algVerif_encodeOnePCRStep_spec cnf emitted hem0 hemPoly acc idxMap
          hmapLen hmapSpec s
        have hfull_drop :
            ((pcLinesAux (pcrAxioms (ZMod 2) cnf) acc1 rest).drop acc.length) =
            L_raw :: ((pcLinesAux (pcrAxioms (ZMod 2) cnf) acc1 rest).drop acc1.length) := by
          have hpref : ∃ tail, pcLinesAux (pcrAxioms (ZMod 2) cnf) acc1 rest = acc1 ++ tail := by
            clear ih hsp hfoldOk hmapSpec hmapLen hemPoly hem0
            generalize acc1 = a0
            induction rest generalizing a0 with
            | nil => exact ⟨[], by simp [pcLinesAux]⟩
            | cons r rs ihr =>
                obtain ⟨tl, htl⟩ := ihr (a0 ++ [pcEvalStep (pcrAxioms (ZMod 2) cnf) a0 r])
                exact ⟨pcEvalStep (pcrAxioms (ZMod 2) cnf) a0 r :: tl,
                  by simpa [pcLinesAux, List.append_assoc] using htl⟩
          obtain ⟨tail, htail⟩ := hpref
          rw [htail]
          have h1 : ((acc ++ [L_raw]) ++ tail).drop acc.length = L_raw :: tail := by
            rw [List.append_assoc, List.drop_left]
            rfl
          have h2 : (acc1 ++ tail).drop acc1.length = tail := List.drop_left
          dsimp only [acc1] at h2 ⊢
          rw [h1, h2]
        rcases henc : algVerif_encodeOnePCRStep cnf acc idxMap s with _ | stepW
        · rw [henc] at hsp
          let idxMap1 := idxMap ++ [0]
          have hmapLen1 : idxMap1.length = acc1.length := by simp [idxMap1, acc1, hmapLen]
          have hmapSpec1 : ∀ k, k < acc1.length →
              idxMap1.getD k 0 < emitted.length ∧
                decodeF2Poly (2 * n) (sndWord (emitted.getD (idxMap1.getD k 0) [])) =
                  mlRep (acc1.getD k 0) := by
            intro k hk
            by_cases hk_old : k < acc.length
            · have hi_eq : idxMap1.getD k 0 = idxMap.getD k 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hmapLen ▸ hk_old),
                  ← List.getD_eq_getElem?_getD]
              have ha_eq : acc1.getD k 0 = acc.getD k 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_old,
                  ← List.getD_eq_getElem?_getD]
              rw [hi_eq, ha_eq]
              exact hmapSpec k hk_old
            · have hk_eq : k = acc.length := by simp [acc1] at hk; omega
              subst hk_eq
              have hi_eq : idxMap1.getD acc.length 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hmapLen),
                  hmapLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have ha_eq : acc1.getD acc.length 0 = L_raw := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hi_eq, ha_eq, hem0.2, decodeF2Poly_nil, hsp]
              exact ⟨hem0.1, rfl⟩
          obtain ⟨extra, idxMap', hem', hex_len, hex_sum, hmLen', hmSpec', hfold'⟩ :=
            ih acc1 emitted idxMap1 hem0 hemPoly hmapLen1 hmapSpec1 hfoldOk
          refine ⟨extra, idxMap', hem', ?_, ?_, hmLen', hmSpec', hfold'⟩
          · dsimp only [pcLinesAux]
            rw [show acc ++ [pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s] = acc1 from rfl,
              hfull_drop, List.map_cons, List.sum_cons]
            omega
          · dsimp only [pcLinesAux]
            rw [show acc ++ [pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s] = acc1 from rfl,
              hfull_drop, List.map_cons, List.sum_cons]
            refine le_trans hex_sum ?_
            apply Nat.add_le_add
            · apply Nat.mul_le_mul_left
              omega
            · apply Nat.mul_le_mul_right
              omega
        · rw [henc] at hsp
          rcases hsp with ⟨hpos_L, hsnd_w, hlen_w, hchk_w⟩
          let emitted1 := emitted ++ [stepW]
          let idxMap1 := idxMap ++ [emitted.length]
          have hem0_1 : 0 < emitted1.length ∧ sndWord (emitted1.getD 0 []) = [] := by
            refine ⟨by simp [emitted1], ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hem0.1,
              ← List.getD_eq_getElem?_getD, hem0.2]
          have hemPoly1 : ∀ w ∈ emitted1, checkPolyW (unary (2 * n)) (sndWord w) = true := by
            intro w hw
            rcases List.mem_append.mp hw with hw0 | hw1
            · exact hemPoly w hw0
            · rw [List.mem_singleton] at hw1; rw [hw1, hsnd_w]
              exact checkPolyW_encodeF2Poly L_raw
          have hmapLen1 : idxMap1.length = acc1.length := by simp [idxMap1, acc1, hmapLen]
          have hmapSpec1 : ∀ k, k < acc1.length →
              idxMap1.getD k 0 < emitted1.length ∧
                decodeF2Poly (2 * n) (sndWord (emitted1.getD (idxMap1.getD k 0) [])) =
                  mlRep (acc1.getD k 0) := by
            intro k hk
            by_cases hk_old : k < acc.length
            · have hi_eq : idxMap1.getD k 0 = idxMap.getD k 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hmapLen ▸ hk_old),
                  ← List.getD_eq_getElem?_getD]
              have ha_eq : acc1.getD k 0 = acc.getD k 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_old,
                  ← List.getD_eq_getElem?_getD]
              rcases hmapSpec k hk_old with ⟨hm1_old, hm2_old⟩
              have hem_eq : emitted1.getD (idxMap.getD k 0) [] =
                  emitted.getD (idxMap.getD k 0) [] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm1_old,
                  ← List.getD_eq_getElem?_getD]
              rw [hi_eq, ha_eq, hem_eq]
              exact ⟨lt_of_lt_of_le hm1_old (by simp [emitted1]), hm2_old⟩
            · have hk_eq : k = acc.length := by simp [acc1] at hk; omega
              subst hk_eq
              have hi_eq : idxMap1.getD acc.length 0 = emitted.length := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hmapLen),
                  hmapLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have ha_eq : acc1.getD acc.length 0 = L_raw := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have hem_eq : emitted1.getD emitted.length [] = stepW := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hi_eq, ha_eq, hem_eq, hsnd_w, decodeF2Poly_encodeF2Poly]
              exact ⟨by simp [emitted1], rfl⟩
          have hfold1 : emitted1.foldl (fun st item => pcrStepsFoldStep item st ctx)
              (pairWord [true] (pairWord [false] [])) =
              pairWord [true] (pairWord (unary emitted1.length)
                (encodePairList (emitted1.map sndWord).reverse)) := by
            dsimp only [emitted1]
            rw [List.foldl_append, hfoldOk, List.foldl_cons, List.foldl_nil]
            dsimp only [pcrStepsFoldStep, ctx]
            simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and,
              hctx_m2, hctx_len, hctx_rev, hchk_w]
            have htu : true :: unary emitted.length = unary (emitted.length + 1) := by
              simp [unary, List.replicate_succ]
            rw [htu, List.length_append, List.length_singleton, List.map_append,
              List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append, encodePairList]
          obtain ⟨extra2, idxMap', hem', hex_len, hex_sum, hmLen', hmSpec', hfold'⟩ :=
            ih acc1 emitted1 idxMap1 hem0_1 hemPoly1 hmapLen1 hmapSpec1 hfold1
          have hem_assoc : emitted1 ++ extra2 = emitted ++ (stepW :: extra2) := by
            simp [emitted1, List.append_assoc]
          rw [hem_assoc] at hem' hmSpec' hfold'
          refine ⟨stepW :: extra2, idxMap', hem', ?_, ?_, hmLen', hmSpec', hfold'⟩
          · dsimp only [pcLinesAux]
            rw [show acc ++ [pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s] = acc1 from rfl,
              hfull_drop, List.map_cons, List.sum_cons, List.length_cons]
            dsimp only [L_raw] at hpos_L ⊢
            omega
          · dsimp only [pcLinesAux]
            rw [show acc ++ [pcEvalStep (pcrAxioms (ZMod 2) cnf) acc s] = acc1 from rfl,
              hfull_drop, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.length_cons, Nat.succ_mul]
            let remSum := ((pcLinesAux (pcrAxioms (ZMod 2) cnf) acc1 rest).drop acc1.length |>.map
              polySize).sum
            let M := 8 * (emitted.length + (polySize L_raw + remSum)) +
              4 * (encodeCNFW cnf).length + 8 * n + 64 + 16 * (2 * n + 1) ^ 2
            have hem1_len : emitted1.length = emitted.length + 1 := by simp [emitted1]
            have hM_ge : 8 * (emitted1.length + remSum) + 4 * (encodeCNFW cnf).length +
                8 * n + 64 + 16 * (2 * n + 1) ^ 2 ≤ M := by
              dsimp only [M, L_raw] at hpos_L ⊢
              rw [hem1_len]
              omega
            have hex_sum' : (extra2.map List.length).sum ≤
                extra2.length * M + 16 * remSum * (2 * n + 1) ^ 2 :=
              le_trans hex_sum (Nat.add_le_add_right (Nat.mul_le_mul_left _ hM_ge) _)
            have hw_le : stepW.length ≤ M + 16 * polySize L_raw * (2 * n + 1) ^ 2 := by
              dsimp only [M]
              have hexp : 16 * (polySize L_raw + 1) * (2 * n + 1) ^ 2 =
                  16 * polySize L_raw * (2 * n + 1) ^ 2 + 16 * (2 * n + 1) ^ 2 := by ring
              have h8 : 8 * emitted.length ≤ 8 * (emitted.length + (polySize L_raw + remSum)) :=
                Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)
              dsimp only [L_raw] at hlen_w hexp h8 ⊢
              omega
            have hadd_p : 16 * (polySize L_raw + remSum) * (2 * n + 1) ^ 2 =
                16 * polySize L_raw * (2 * n + 1) ^ 2 + 16 * remSum * (2 * n + 1) ^ 2 := by ring
            dsimp only [M, remSum, L_raw] at hex_sum' hw_le hadd_p ⊢
            omega
  have hfold0' : [zeroStepW].foldl (fun st item => pcrStepsFoldStep item st ctx)
      (pairWord [true] (pairWord [false] [])) =
      pairWord [true] (pairWord (unary [zeroStepW].length)
        (encodePairList ([zeroStepW].map sndWord).reverse)) := by
    rw [List.foldl_cons, List.foldl_nil]
    dsimp only [pcrStepsFoldStep, ctx]
    simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and,
      hctx_m2, hctx_len, hctx_rev]
    have hchk0 : checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) [false] [] zeroStepW = true := hz_chk
    rw [hchk0]
    rfl
  obtain ⟨extra, idxMap, hem', hex_len, hex_sum, hmLen, hmSpec, hfold_em⟩ :=
    hbuild π.steps [] [zeroStepW] [] ⟨by simp, sndWord_pairWord _ _⟩
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hz_poly)
      rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)) hfold0'
  let emitted := [zeroStepW] ++ extra
  have hfold_em' : emitted.foldl (fun st item => pcrStepsFoldStep item st ctx)
      (pairWord [true] (pairWord [false] [])) =
      pairWord [true] (pairWord (unary emitted.length)
        (encodePairList (emitted.map sndWord).reverse)) := hfold_em
  let lines := pcLines (pcrAxioms (ZMod 2) cnf) π.steps
  have hlines_ne : lines ≠ [] := by
    intro hnil
    have hl : lines.getLast? = some 1 := π.last_one
    rw [hnil] at hl
    simp at hl
  let lastK := lines.length - 1
  have hlastK_lt : lastK < lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hlines_ne) Nat.zero_lt_one
  have hlast_val : lines.getD lastK 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastK_lt, Option.getD_some]
    have hgl : lines.getLast? = some 1 := π.last_one
    rw [List.getLast?_eq_getElem?] at hgl
    dsimp only [lastK]
    exact Option.some.inj (by rwa [List.getElem?_eq_getElem hlastK_lt] at hgl)
  let idx1 := idxMap.getD lastK 0
  have hm1_raw := hmSpec lastK hlastK_lt
  have hm1_lt : idx1 < emitted.length := hm1_raw.1
  have hm1_val : decodeF2Poly (2 * n) (sndWord (emitted.getD idx1 [])) = 1 := by
    have hval : decodeF2Poly (2 * n) (sndWord (emitted.getD idx1 [])) =
        mlRep (lines.getD lastK 0) := hm1_raw.2
    rw [hval, hlast_val, mlRep_one]
  let oneW := encodeF2Poly (1 : MvPolynomial (Fin (2 * n)) (ZMod 2))
  let finalStepW := pairWord
    (pairWord [true, false, true] (pairWord (unary idx1) (unary 0))) oneW
  let fullSteps := emitted ++ [finalStepW]
  have hem0_f : 0 < emitted.length ∧ sndWord (emitted.getD 0 []) = [] := by
    dsimp only [emitted]
    exact ⟨by simp, sndWord_pairWord _ _⟩
  have hchk_final : checkPCROneStepW (unary n) (unary (2 * n)) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse)
      (unary emitted.length) (encodePairList (emitted.map sndWord).reverse)
      finalStepW = true := by
    dsimp only [checkPCROneStepW, finalStepW, checkPCRRuleBodyW]
    rw [unpairWord_pairWord, sndWord_pairWord, fstWord_pairWord, fstWord_pairWord,
      sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have hp1 : checkPolyW (unary (2 * n)) oneW = true := checkPolyW_encodeF2Poly 1
    have hiu : isUnaryWordBool (unary idx1) = true := (isUnaryWordBool_iff _).mpr ⟨idx1, rfl⟩
    have h0u : isUnaryWordBool (unary 0) = true := (isUnaryWordBool_iff _).mpr ⟨0, rfl⟩
    have heu : isUnaryWordBool (unary emitted.length) = true :=
      (isUnaryWordBool_iff _).mpr ⟨emitted.length, rfl⟩
    have hget1 : getRevWord (unary emitted.length)
        (encodePairList (emitted.map sndWord).reverse) (unary idx1) =
        sndWord (emitted.getD idx1 []) := by
      have hlm : emitted.length = (emitted.map sndWord).length := (List.length_map _).symm
      have h1 : getRevWord (unary emitted.length)
          (encodePairList (emitted.map sndWord).reverse) (unary idx1) =
          sndWord (emitted[idx1]'hm1_lt) := by
        rw [hlm, getRevWord_eq (by simp [hm1_lt]), List.getElem_map]
      have h2 : emitted.getD idx1 [] = emitted[idx1]'hm1_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1_lt, Option.getD_some]
      rw [h1, h2]
    have hget0 : getRevWord (unary emitted.length)
        (encodePairList (emitted.map sndWord).reverse) (unary 0) = [] := by
      have hlm : emitted.length = (emitted.map sndWord).length := (List.length_map _).symm
      rw [hlm, getRevWord_eq (by simp [hem0_f.1]), List.getElem_map]
      dsimp only [emitted]
      exact sndWord_pairWord _ _
    have hp_idx1 : checkPolyW (unary (2 * n)) (sndWord (emitted.getD idx1 [])) = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1_lt, Option.getD_some]
      exact hem' (emitted[idx1]'hm1_lt) (List.getElem_mem hm1_lt)
    have hcat := algVerif_checkPolyW_concat hp_idx1 (algVerif_checkPolyW_nil (2 * n)).1
    simp (config := { zeta := false }) only [Option.isSome_some, hp1, Bool.and_self,
      Bool.true_and, Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, false_and,
      ↓reduceIte, beq_self_eq_true, hiu, h0u, heu, unary_length, Nat.add_lt_add_iff_right,
      decide_eq_true hm1_lt, decide_eq_true hem0_f.1, hget1, hget0]
    refine (f2PolyEqW_iff hp1 hcat.1).mpr ?_
    rw [hcat.2, hm1_val, decodeF2Poly_nil, add_zero]
    dsimp only [oneW]
    rw [decodeF2Poly_encodeF2Poly, mlRep_one]
  have hfold_full : fullSteps.foldl (fun st item => pcrStepsFoldStep item st ctx)
      (pairWord [true] (pairWord [false] [])) =
      pairWord [true] (pairWord (unary fullSteps.length)
        (encodePairList (fullSteps.map sndWord).reverse)) := by
    dsimp only [fullSteps]
    rw [List.foldl_append, hfold_em', List.foldl_cons, List.foldl_nil]
    dsimp only [pcrStepsFoldStep, ctx]
    simp (config := { zeta := false }) only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
      Bool.true_and, hctx_m2, hctx_len, hctx_rev, hchk_final]
    have htu : true :: unary emitted.length = unary (emitted.length + 1) := by
      simp [unary, List.replicate_succ]
    have hrhs_len : (emitted ++ [finalStepW]).length = emitted.length + 1 := by
      simp
    have hrhs_rev : encodePairList ((emitted ++ [finalStepW]).map sndWord).reverse =
        pairWord (sndWord finalStepW) (encodePairList (emitted.map sndWord).reverse) := by
      rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, encodePairList]
    rw [htu, hrhs_len, hrhs_rev]
  refine ⟨encodePairList fullSteps, ?_, ?_⟩
  · let Z := π.size + (encodeCNFW cnf).length + n + 2
    have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
    simp only [List.length_nil, List.drop_zero] at hex_len hex_sum
    have hex_len' : extra.length ≤ (lines.map polySize).sum := hex_len
    have hex_sum' : (extra.map List.length).sum ≤
        extra.length *
          (8 * ([zeroStepW].length + (lines.map polySize).sum) +
            4 * (encodeCNFW cnf).length + 8 * n + 64 + 16 * (2 * n + 1) ^ 2) +
          16 * (lines.map polySize).sum * (2 * n + 1) ^ 2 := hex_sum
    have hsum_le_sz : (lines.map polySize).sum + 1 = π.size := rfl
    have hex_le : extra.length ≤ π.size := by omega
    have hem_le : emitted.length ≤ π.size + 1 := by
      dsimp only [emitted]; simp; omega
    have hidx1_le : idx1 ≤ π.size + 1 := by omega
    have honeW_len : oneW.length ≤ 32 * (2 * n + 1) ^ 2 := by
      have hl := encodeF2Poly_length_le (1 : MvPolynomial (Fin (2 * n)) (ZMod 2))
      have h1s : polySize (1 : MvPolynomial (Fin (2 * n)) (ZMod 2)) + 1 ≤ 2 := by
        have hc : polySize (1 : MvPolynomial (Fin (2 * n)) (ZMod 2)) ≤ 1 := by
          simpa using polySize_C_le (R := ZMod 2) (n := 2 * n) (1 : ZMod 2)
        omega
      exact le_trans hl ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1s)).trans_eq (by ring))
    have h2n1_sq : (2 * n + 1) ^ 2 ≤ 4 * Z ^ 2 := by
      have h2n1 : 2 * n + 1 ≤ 2 * Z := by dsimp only [Z]; omega
      exact (Nat.pow_le_pow_left h2n1 2).trans_eq (by ring)
    have hZ_sq : Z ≤ Z ^ 2 := (Nat.pow_one Z).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide))
    have h1_sq : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by omega)
    have hfinal_len : finalStepW.length ≤ 140 * Z ^ 2 := by
      dsimp only [finalStepW]
      simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
      have ho_Z : oneW.length ≤ 128 * Z ^ 2 :=
        le_trans honeW_len ((Nat.mul_le_mul_left 32 h2n1_sq).trans_eq (by ring))
      have hi_Z : idx1 ≤ Z := by dsimp only [Z]; omega
      omega
    have hzero_len : zeroStepW.length ≤ 20 := by dsimp only [zeroStepW]; simp [pairWord_length]
    have hex_sum_Z : (extra.map List.length).sum ≤ 160 * Z ^ 3 := by
      have hfac : 8 * ([zeroStepW].length + (lines.map polySize).sum) +
          4 * (encodeCNFW cnf).length + 8 * n + 64 + 16 * (2 * n + 1) ^ 2 ≤ 96 * Z ^ 2 := by
        have hlin : 8 * ([zeroStepW].length + (lines.map polySize).sum) +
            4 * (encodeCNFW cnf).length + 8 * n + 64 ≤ 32 * Z := by
          simp only [List.length_singleton]; dsimp only [Z]; omega
        have hlin_sq := Nat.mul_le_mul_left 32 hZ_sq
        have h16 : 16 * (2 * n + 1) ^ 2 ≤ 64 * Z ^ 2 :=
          (Nat.mul_le_mul_left 16 h2n1_sq).trans_eq (by ring)
        omega
      have hexZ : extra.length ≤ Z := by dsimp only [Z]; omega
      have hlsZ : (lines.map polySize).sum ≤ Z := by dsimp only [Z]; omega
      have hp1 := (Nat.mul_le_mul hexZ hfac).trans_eq (by ring : Z * (96 * Z ^ 2) = 96 * Z ^ 3)
      have hp2 := (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hlsZ) h2n1_sq).trans_eq
        (by ring : 16 * Z * (4 * Z ^ 2) = 64 * Z ^ 3)
      have hsum12 := le_trans hex_sum' (Nat.add_le_add hp1 hp2)
      omega
    have henc_bd := encodePairList_length_le fullSteps
    have hfull_sum : (fullSteps.map List.length).sum =
        zeroStepW.length + (extra.map List.length).sum + finalStepW.length := by
      dsimp only [fullSteps, emitted]; simp [List.map_append, List.sum_append, Nat.add_assoc]
    have hfull_len : fullSteps.length ≤ Z := by
      dsimp only [fullSteps, emitted, Z]; simp only [List.length_append, List.length_singleton]; omega
    have h1_cu : 1 ≤ Z ^ 3 := Nat.one_le_pow 3 Z (by omega)
    have hZ_cu : Z ≤ Z ^ 3 := (Nat.pow_one Z).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide))
    have hfinal_cu : finalStepW.length ≤ 140 * Z ^ 3 :=
      le_trans hfinal_len (Nat.mul_le_mul_left 140 (Nat.pow_le_pow_right (by omega) (by decide)))
    have hZ_eq : (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 = Z ^ 3 := rfl
    rw [hZ_eq]; rw [hfull_sum] at henc_bd; omega
  · dsimp only [checkPCRStepsW]
    have hne : (encodePairList fullSteps).isEmpty = false := by
      dsimp only [fullSteps, emitted]
      simp [encodePairList, pairWord, unary]
    rw [hne, decodePairList_encode, pairListStateFoldl_encode, hfold_full]
    simp only [Bool.not_false, Option.isSome_some, decide_true, Bool.true_and,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true]
    have hrev_last : (fullSteps.map sndWord).reverse =
        oneW :: (emitted.map sndWord).reverse := by
      dsimp only [fullSteps, finalStepW]
      rw [List.map_append, List.map_singleton, sndWord_pairWord, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    rw [hrev_last, encodePairList, fstWord_pairWord]
    have hp1 : checkPolyW (unary (2 * n)) oneW = true := checkPolyW_encodeF2Poly 1
    have hp_one := algVerif_checkPolyW_one (2 * n)
    refine (f2PolyEqW_iff hp1 hp_one.1).mpr ?_
    dsimp only [oneW]
    rw [decodeF2Poly_encodeF2Poly, mlRep_one, hp_one.2]

private theorem checkPCRProofWord_sound {x pf : BWord}
    (h : checkPCRProofWord x pf = true) : unSatWord x = true := by
  dsimp only [checkPCRProofWord] at h
  split_ifs at h with hcan
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hnW, hcnfW] at h
    obtain ⟨π, _⟩ := checkPCRStepsW_sound cnf h.2
    have hunsat := pcr_cnf_sound π
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hc := (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).symm.trans hα
      rw [hunsat α] at hc
      contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hwf⟩, hdag⟩
    rw [isWellFormedFormulaW_eq] at hwf
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [hdec] at hwf; simp at hwf
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      rw [hx_eq] at hdag ⊢
      have hacc := (dagResVerifier_accepts_formula_iff φ (sndWord pf)).mpr hdag
      have hco := dagResVerifier.accepts_sound hacc
      rwa [OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula]

private theorem checkPCRProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkPCRProofWord x pf = true := by
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula] at hx
    have hunsat : cnf.Unsatisfiable := fun α =>
      Bool.eq_false_iff.mpr fun hα => by
        have hs : FiniteSearch.sat cnf.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr
            ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
        rw [hs] at hx
        simp at hx
    obtain ⟨π_ns⟩ := algNS_cnf_complete (R := ZMod 2) hunsat
    obtain ⟨_, _, hsim⟩ := pcr_p_simulates_algNS (ZMod 2)
    obtain ⟨π_pcr, _⟩ := hsim π_ns
    obtain ⟨stepsW, _, hsteps⟩ := checkPCRStepsW_complete cnf π_pcr
    refine ⟨pairWord [false] stepsW, ?_⟩
    dsimp only [checkPCRProofWord]
    simp [hcan, fstWord_pairWord, sndWord_pairWord, hnW, hcnfW, hsteps]
  · have hcan_f : isAlgCanonCNFW x = false := Bool.eq_false_iff.mpr hcan
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx
      simp at hx
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      have hco : coSatWord (encodeFormula φ) = true := by
        rw [← OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula, ← hx_eq]
        exact hx
      obtain ⟨dagPf, hdag_ev⟩ := dagResVerifier.complete (encodeFormula φ) hco
      have hdag_acc : dagResVerifier.accepts (encodeFormula φ) dagPf = true :=
        (ClockedVerifierFor.accepts_eq_true_iff dagResVerifier _ _).mpr hdag_ev
      have hdag_chk := (dagResVerifier_accepts_formula_iff φ dagPf).mp hdag_acc
      refine ⟨pairWord [true] dagPf, ?_⟩
      dsimp only [checkPCRProofWord]
      simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, Bool.true_and, isWellFormedFormulaW_eq, hdec, Option.isSome_some]
      rwa [hx_eq]

private theorem core_packCheckPCRProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkPCRProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkPCRProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for Polynomial Calculus with Resolution (`PCR`) over `𝔽₂`. -/
noncomputable def pcrF2System : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckPCRProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      exact checkPCRProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkPCRProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      dsimp only at hev
      rw [hpf] at hev
      exact hev }

private theorem pcrF2System_accepts_iff (x pf : BWord) :
    pcrF2System.accepts x pf = true ↔ checkPCRProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [pcrF2System]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckPCRProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Clocked `BinaryMachine` `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for `PCR`
over `𝔽₂`. -/
noncomputable def pcrF2Verifier : CookReckhowVerifier :=
  systemToVerifier pcrF2System

/-- On any well-formed formula `encodeFormula φ`, `pcrF2Verifier.accepts` agrees identically
with `checkPCRProofWord`. -/
theorem pcrF2Verifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    pcrF2Verifier.accepts (encodeFormula φ) pf = true ↔
      checkPCRProofWord (encodeFormula φ) pf = true := by
  rw [pcrF2Verifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact pcrF2System_accepts_iff (encodeFormula φ) pf

/-- Canonical CNF soundness of `pcrF2Verifier`: any proof word `pf` accepted on
`encodeFormula cnf.toFormula` compiles to a genuine `PCRProof (ZMod 2) cnf` of polynomial
monomial size `≤ 64 * (pf.length + (encodeCNFW cnf).length + n + 2) ^ 5`. -/
theorem pcrF2Verifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : pcrF2Verifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : PCRProof (ZMod 2) cnf,
      π.size ≤ 64 * (pf.length + (encodeCNFW cnf).length + n + 2) ^ 5 := by
  rw [pcrF2Verifier_accepts_formula_iff] at h
  dsimp only [checkPCRProofWord] at h
  simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
  obtain ⟨π, hsz⟩ := checkPCRStepsW_sound cnf h.2
  refine ⟨π, le_trans hsz ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hsnd := sndWord_length_le pf
  omega

/-- Canonical CNF completeness of `pcrF2Verifier`: any `π : PCRProof (ZMod 2) cnf` encodes into
an accepted proof word `pf` of bit-length `≤ 2048 * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`. -/
theorem pcrF2Verifier_complete_cnf {n : Nat} (cnf : CNF n) (π : PCRProof (ZMod 2) cnf) :
    ∃ pf : BWord,
      pf.length ≤ 2048 * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      pcrF2Verifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨stepsW, hlen, hchk⟩ := checkPCRStepsW_complete cnf π
  refine ⟨pairWord [false] stepsW, ?_, ?_⟩
  · rw [pairWord_length, List.length_singleton]
    have h1 : 1 ≤ (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 :=
      Nat.one_le_pow 3 _ (by omega)
    omega
  · rw [pcrF2Verifier_accepts_formula_iff]
    dsimp only [checkPCRProofWord]
    simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
    exact hchk

end PNP.AlgebraicProofVerifiers
