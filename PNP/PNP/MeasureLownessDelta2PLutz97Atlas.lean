/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.NaturalProofsBarrier
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Atlas of Measure and Lowness for `Δ_2^P` (Lutz 1997)

This capstone module packages the complete formalization of Jack H. Lutz (1997),
*"Observations on Measure and Lowness for `Δ_2^P`"*, *Theory of Computing Systems*
30(4):429–442 (`doi:10.1007/s002240000060`; preliminary version in *13th STACS '96*,
LNCS 1046, pp. 87–97, `doi:10.1007/3-540-60922-9_8`), together with five live bridges to
existing repository modules and a unified atlas theorem:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** connects `P/poly ⊆ EL_3`, `μ_E(P/poly) = 0`,
   and `μ_E(NP) ≠ 0 → NP ⊈ P/poly` with constructive Karp–Lipton `Π_2 = Σ_2` collapse under
   `SAT ∈ P/poly` and the constructive non-uniform circuit lower bound `diagonalHardLang ∉ P/poly`.
2. **Bridge 2 (`PNP.NaturalProofsBarrier`):** connects `p`-randomness, `μ_p(E) ≠ 0`, and
   `μ_p(NP) ≠ 0` separation consequences with the Razborov–Rudich natural proofs barrier and
   the anti-large useful truth-table witness `firstHardTable_useful_yet_anti_large`.
3. **Bridge 3 (`PNP.FiniteAutomata`):** proves constructively that every compiled finite-list
   DFA language `PNP.FiniteAutomata.decideWord words` lies in clocked `P`, hence in
   `Low(NP) ⊆ Low(Δ_2^P) ⊆ EL_2^Δ ⊆ EL_2` and `SPARSE`, and that the family of finite-list
   compiled DFA languages has both `p`-measure zero and `Δ_2^P`-measure zero.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** connects the `Δ_2^P` / `Σ_k^P` lowness
   chain, `IsCensusSparse ⊆ EL_2`, `P/poly ⊆ EL_3`, Allender–Hemachandra sharpness
   `SPARSE ⊈ EL_2`, and `E^{SAT}` `Δ_2^P`-martingale diagonalization with CKS alternating
   time-space simulations (`Σ_k ⊆ APTIME ⊆ PSPACE`, `ALOGSPACE = P`, `APSPACE = EXPTIME`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites the Lutz (1997) lowness, measure,
   diagonalization, and sharpness suite with the choice-free active-variable SAT and Shannon
   circuit separations and the four-barrier synthesis (isolating `Consistent Peano` strictly
   to this bridge and the unified atlas).
-/

namespace PNP.Lutz97

/-! ## Bridge 1: Constructive Karp–Lipton Collapse and `P/poly ⊆ EL_3` -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):** links Lutz (1997) nonuniform extended
lowness (`P/poly ⊆ EL_3`), `E`-measure zero of `P/poly` (`μ_E(P/poly) = 0`), and the
measure-theoretic circuit separation (`μ_E(NP) ≠ 0 → NP ⊈ P/poly`) with constructive
Karp–Lipton `Π_2`-to-`Σ_2` collapse under `SAT ∈ P/poly` and the unconditional Shannon
lower bound `diagonalHardLang ∉ P/poly`. -/
theorem lutz97_bridge_constructive_karp_lipton :
    (∀ A : Lang, InPPoly A → InEL 3 A) ∧
    HasEMeasureZero {L : Lang | InPPoly L} ∧
    (¬ HasEMeasureZero {L : Lang | InNP emptyOracle L} →
      ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPPoly L) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.SATCertificate.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun _ h => lutz97_ppoly_subset_el3 h,
    lutz97_ppoly_has_e_measure_zero,
    lutz97_e_measure_np_nonzero_not_ppoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Bridge 2: Resource-Bounded Measure and the Natural Proofs Barrier -/

/-- **Bridge 2 (`PNP.NaturalProofsBarrier`):** links Lutz (1997) `p`-randomness avoidance
of `P`, `SPARSE`, `TALLY`, `P/log`, and `P/linear(c)`, non-vanishing `μ_p(E) ≠ 0`, and
`μ_p(NP) ≠ 0` separation consequences with the choice-free Razborov–Rudich natural proofs
barrier and the anti-large useful truth-table witness `firstHardTable_useful_yet_anti_large`. -/
theorem lutz97_bridge_natural_proofs_barrier :
    (∀ A : Lang, IsPRandom A →
      ¬ InP emptyOracle A ∧ ¬ IsSparse A ∧ ¬ IsTally A ∧ ¬ InPLog A ∧
        ∀ c : ℕ, ¬ InPLinear c A) ∧
    ¬ HasPMeasureZero {L : Lang | InE emptyOracle L} ∧
    (¬ HasPMeasureZero {L : Lang | InNP emptyOracle L} →
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ InP emptyOracle L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsSparse L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsTally L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLog L) ∧
      (∀ c : ℕ, ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLinear c L)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
        (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
      (∀ D : PNP.NaturalProofsBarrier.TruthTableProperty, IsEasy D →
        ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
          PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat,
        (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ PNP.NaturalProofsBarrier.LargeDensity
          (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) :=
  ⟨fun _ hR => lutz97_prandom_consequences hR,
    lutz97_e_not_p_measure_zero,
    lutz97_p_measure_np_nonzero_consequences,
    fun F IsEasy hSec P => PNP.NaturalProofsBarrier.razborov_rudich_barrier F IsEasy hSec P,
    PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large⟩

/-! ## Bridge 3: Compiled Finite Automata Inside `P ⊆ Low(Δ_2^P) ⊆ EL_2` -/

private def finiteWordListProg (words : List Word) : LutzProg :=
  .comp (.mkPair .id (.constVal (.list (words.map LutzVal.word)))) (.prim .listMem)

/-- Every compiled finite-list DFA language `PNP.FiniteAutomata.decideWord words` is
decided in clocked polynomial time `InP emptyOracle`. -/
theorem lutz97_finiteAutomata_decideWord_inP (words : List Word) :
    InP emptyOracle (PNP.FiniteAutomata.decideWord words) := by
  let Lval : LutzVal := .list (words.map LutzVal.word)
  refine ⟨finiteWordListProg words, ⟨2 * valSize Lval + 20, 1⟩, fun x => ?_⟩
  let O := totalOracle emptyOracle
  have hid := evalProg_id_spec O (.word x)
  have hlst := evalProg_constVal_spec O Lval (.word x)
  obtain ⟨r, hr⟩ := evalProg_binPrim_spec (op := .listMem) hid hlst
  simp only [evalPrim, Lval] at hr
  have hmem_eq : decide (LutzVal.word x ∈ words.map LutzVal.word) =
      PNP.FiniteAutomata.decideWord words x := by
    have h1 : (LutzVal.word x ∈ words.map LutzVal.word) ↔ x ∈ words := by
      constructor
      · intro hm
        rw [List.mem_map] at hm
        obtain ⟨u, hu, heq⟩ := hm
        cases heq; exact hu
      · intro hx; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    cases hdw : PNP.FiniteAutomata.decideWord words x with
    | true =>
      have hx : x ∈ words := (PNP.FiniteAutomata.decideWord_iff words x).mp hdw
      exact decide_eq_true (h1.mpr hx)
    | false =>
      have hnx : x ∉ words := fun hx => by
        have ht := (PNP.FiniteAutomata.decideWord_iff words x).mpr hx
        rw [hdw] at ht; cases ht
      exact decide_eq_false (fun hm => hnx (h1.mp hm))
  rw [hmem_eq] at hr
  have hLval : valSize Lval = valSize.valSizeList (words.map LutzVal.word) := by
    simp only [Lval, valSize]
  have hfin := evalProg_mono (g₂ := (⟨2 * valSize Lval + 20, 1⟩ : PolyBound).eval x.length) (by
    simp only [PolyBound.eval, pow_one, valSize]
    have hmul : (2 * valSize Lval + 20) * (x.length + 1) =
        2 * valSize Lval * x.length + 2 * valSize Lval + 20 * x.length + 20 := by ring
    omega) hr
  unfold runBool runVal finiteWordListProg; dsimp only [Lval] at hfin ⊢
  change (match match evalProg O _ _ (.word x) with
    | some (.done out, _) => some out | _ => none with
    | some (.bool b) => some b | _ => none) = _
  rw [hfin]

/-- Every compiled finite-list DFA language `PNP.FiniteAutomata.decideWord words` is sparse
with constant census bound `words.length`. -/
theorem lutz97_finiteAutomata_decideWord_isSparse (words : List Word) :
    IsSparse (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨⟨words.length, 0⟩, fun n => ?_⟩
  simp only [PolyBound.eval, pow_zero, mul_one]
  have hnd : ((wordsOfLen n).filter (PNP.FiniteAutomata.decideWord words)).Nodup :=
    (wordsOfLen_nodup n).filter _
  have hsub : ∀ x ∈ (wordsOfLen n).filter (PNP.FiniteAutomata.decideWord words), x ∈ words := by
    intro x hx
    rw [List.mem_filter] at hx
    exact (PNP.FiniteAutomata.decideWord_iff words x).mp hx.2
  exact nodup_length_le_of_subset hnd hsub

private theorem inP_emptyOracle_subset_inNP_inter_inCoNP {L : Lang} (hL : InP emptyOracle L) :
    InNP emptyOracle L ∧ InCoNP emptyOracle L := by
  obtain ⟨P, tB, hP⟩ := hL
  have h1 : ∀ (f : Lang) (Q : LutzProg) (qB : PolyBound),
      (∀ x, runBool emptyOracle (qB.eval x.length) Q x = some (f x)) → InNP emptyOracle f := by
    intro f Q qB hQ
    let V : LutzProg := .comp (.prim .fstWordOp) Q
    let tV : PolyBound := qB.add ⟨10, 1⟩
    refine ⟨V, tV, ⟨0, 0⟩, fun z => ?_, fun x => ?_⟩
    · let O := totalOracle emptyOracle
      have hf := evalProg_prim_spec O .fstWordOp (.word z)
      simp only [evalPrim] at hf
      have hQz := hQ (fstWord z)
      unfold runBool runVal at hQz
      cases hev : evalProg O (qB.eval (fstWord z).length) Q (.word (fstWord z)) with
      | none => rw [hev] at hQz; simp at hQz
      | some p =>
        rcases p with ⟨res, rem⟩
        cases res with
        | need _ => rw [hev] at hQz; simp at hQz
        | done v =>
          cases v with
          | bool b =>
            rw [hev] at hQz; simp only [Option.some.injEq] at hQz; subst hQz
            obtain ⟨rc, hc⟩ := evalProg_comp_spec hf hev
            have hfl : (fstWord z).length ≤ z.length := fstWord_length_le z
            have hqmono : qB.eval (fstWord z).length ≤ qB.eval z.length :=
              Nat.mul_le_mul_left qB.c (Nat.pow_le_pow_left (by omega) qB.k)
            have hle1 : qB.eval z.length + (⟨10, 1⟩ : PolyBound).eval z.length ≤ tV.eval z.length := by
              dsimp only [tV, PolyBound.add, PolyBound.eval]
              have hz1 : 1 ≤ z.length + 1 := by omega
              have hp1 := Nat.pow_le_pow_right hz1 (le_max_left qB.k 1)
              have hp2 := Nat.pow_le_pow_right hz1 (le_max_right qB.k 1)
              have ha := Nat.mul_le_mul_left qB.c hp1
              have hb := Nat.mul_le_mul_left 10 hp2
              have hdist : (qB.c + 10) * (z.length + 1) ^ max qB.k 1 =
                  qB.c * (z.length + 1) ^ max qB.k 1 + 10 * (z.length + 1) ^ max qB.k 1 := by ring
              omega
            have hfin := evalProg_mono (g₂ := tV.eval z.length) (by
              simp only [PolyBound.eval, pow_one, valSize] at hqmono hle1 ⊢; omega) hc
            refine ⟨f (fstWord z), ?_⟩
            unfold runBool runVal V
            change (match match evalProg O _ _ (.word z) with
              | some (.done out, _) => some out | _ => none with
              | some (.bool bb) => some bb | _ => none) = _
            rw [hfin]
          | _ => rw [hev] at hQz; simp at hQz
    · have hrun : ∀ w : Word,
          runBool emptyOracle (tV.eval (pairWord x w).length) V (pairWord x w) = some (f x) := by
        intro w
        let O := totalOracle emptyOracle
        have hf := evalProg_prim_spec O .fstWordOp (.word (pairWord x w))
        simp only [evalPrim, fstWord_pairWord] at hf
        have hQx := hQ x
        unfold runBool runVal at hQx
        cases hev : evalProg O (qB.eval x.length) Q (.word x) with
        | none => rw [hev] at hQx; simp at hQx
        | some p =>
          rcases p with ⟨res, rem⟩
          cases res with
          | need _ => rw [hev] at hQx; simp at hQx
          | done v =>
            cases v with
            | bool b =>
              rw [hev] at hQx; simp only [Option.some.injEq] at hQx; subst hQx
              obtain ⟨rc, hc⟩ := evalProg_comp_spec hf hev
              have hxle : x.length ≤ (pairWord x w).length := by simp [pairWord_length]; omega
              have hqmono : qB.eval x.length ≤ qB.eval (pairWord x w).length :=
                Nat.mul_le_mul_left qB.c (Nat.pow_le_pow_left (by omega) qB.k)
              have hle1 : qB.eval (pairWord x w).length +
                  (⟨10, 1⟩ : PolyBound).eval (pairWord x w).length ≤
                  tV.eval (pairWord x w).length := by
                dsimp only [tV, PolyBound.add, PolyBound.eval]
                have hz1 : 1 ≤ (pairWord x w).length + 1 := by omega
                have hp1 := Nat.pow_le_pow_right hz1 (le_max_left qB.k 1)
                have hp2 := Nat.pow_le_pow_right hz1 (le_max_right qB.k 1)
                have ha := Nat.mul_le_mul_left qB.c hp1
                have hb := Nat.mul_le_mul_left 10 hp2
                have hdist : (qB.c + 10) * ((pairWord x w).length + 1) ^ max qB.k 1 =
                    qB.c * ((pairWord x w).length + 1) ^ max qB.k 1 +
                    10 * ((pairWord x w).length + 1) ^ max qB.k 1 := by ring
                omega
              have hfin := evalProg_mono (g₂ := tV.eval (pairWord x w).length) (by
                simp only [PolyBound.eval, pow_one, valSize] at hqmono hle1 ⊢; omega) hc
              unfold runBool runVal V
              change (match match evalProg O _ _ (.word (pairWord x w)) with
                | some (.done out, _) => some out | _ => none with
                | some (.bool bb) => some bb | _ => none) = _
              rw [hfin]
            | _ => rw [hev] at hQx; simp at hQx
      constructor
      · intro hfx; exact ⟨[], by simp [PolyBound.eval], by rw [hrun [], hfx]⟩
      · rintro ⟨w, _, hw⟩; rw [hrun w] at hw; exact Option.some.inj hw
  refine ⟨h1 L P tB hP, h1 (fun x => !L x) (.comp P (.prim .boolNot)) (tB.add ⟨6, 1⟩) fun x => ?_⟩
  let O := totalOracle emptyOracle
  have hPx := hP x
  unfold runBool runVal at hPx
  cases hev : evalProg O (tB.eval x.length) P (.word x) with
  | none => rw [hev] at hPx; simp at hPx
  | some p =>
    rcases p with ⟨res, rem⟩
    cases res with
    | need _ => rw [hev] at hPx; simp at hPx
    | done v =>
      cases v with
      | bool b =>
        rw [hev] at hPx; simp only [Option.some.injEq] at hPx; subst hPx
        obtain ⟨rn, hn⟩ := evalProg_unPrim_spec (op := .boolNot) hev
        simp only [evalPrim] at hn
        have hle1 : tB.eval x.length + (⟨6, 1⟩ : PolyBound).eval x.length ≤
            (tB.add ⟨6, 1⟩).eval x.length := by
          dsimp only [PolyBound.add, PolyBound.eval]
          have hz1 : 1 ≤ x.length + 1 := by omega
          have hp1 := Nat.pow_le_pow_right hz1 (le_max_left tB.k 1)
          have hp2 := Nat.pow_le_pow_right hz1 (le_max_right tB.k 1)
          have ha := Nat.mul_le_mul_left tB.c hp1
          have hb := Nat.mul_le_mul_left 6 hp2
          have hdist : (tB.c + 6) * (x.length + 1) ^ max tB.k 1 =
              tB.c * (x.length + 1) ^ max tB.k 1 + 6 * (x.length + 1) ^ max tB.k 1 := by ring
          omega
        have hfin := evalProg_mono (g₂ := (tB.add ⟨6, 1⟩).eval x.length) (by
          simp only [PolyBound.eval, pow_one, valSize] at hle1 ⊢; omega) hn
        unfold runBool runVal
        change (match match evalProg O _ _ (.word x) with
          | some (.done out, _) => some out | _ => none with
          | some (.bool bb) => some bb | _ => none) = _
        rw [hfin]
      | _ => rw [hev] at hPx; simp at hPx

/-- **Bridge 3 (`PNP.FiniteAutomata`):** every compiled finite-list DFA language is regular
(`list_language_regular`), sits in `P ⊆ NP ∩ co-NP = Low(NP) ⊆ Low(Δ_2^P) ⊆ EL_2^Δ ⊆ EL_2`
and `SPARSE`, and the class of all compiled finite-list DFA languages has `p`-measure zero
and `Δ_2^P`-measure zero. -/
theorem lutz97_bridge_finite_automata :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP emptyOracle (PNP.FiniteAutomata.decideWord words) ∧
      LowNP (PNP.FiniteAutomata.decideWord words) ∧
      LowDelta2P (PNP.FiniteAutomata.decideWord words) ∧
      InEL2Delta (PNP.FiniteAutomata.decideWord words) ∧
      InEL 2 (PNP.FiniteAutomata.decideWord words) ∧
      IsSparse (PNP.FiniteAutomata.decideWord words)) ∧
    HasPMeasureZero {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words} ∧
    HasDelta2PMeasureZero
      {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words} := by
  have hPsub : {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words} ⊆
      {L : Lang | InP emptyOracle L} := by
    rintro L ⟨words, rfl⟩
    exact lutz97_finiteAutomata_decideWord_inP words
  have hpz : HasPMeasureZero
      {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words} :=
    hasPMeasureZero_mono hPsub lutz97_p_has_p_measure_zero
  refine ⟨fun words => ?_, hpz, hasPMeasureZero_imp_hasDelta2PMeasureZero hpz⟩
  have hinP := lutz97_finiteAutomata_decideWord_inP words
  have hlow := lutz97_low_chain (PNP.FiniteAutomata.decideWord words)
  have hlowNP : LowNP (PNP.FiniteAutomata.decideWord words) :=
    hlow.1.mpr (inP_emptyOracle_subset_inNP_inter_inCoNP hinP)
  have hlowD2 : LowDelta2P (PNP.FiniteAutomata.decideWord words) := hlow.2.1 hlowNP
  have hel2d : InEL2Delta (PNP.FiniteAutomata.decideWord words) := (hlow.2.2.1 hlowD2).2
  have hel2 : InEL 2 (PNP.FiniteAutomata.decideWord words) := hlow.2.2.2.1 hel2d
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hinP, hlowNP, hlowD2, hel2d, hel2,
    lutz97_finiteAutomata_decideWord_isSparse words⟩

/-! ## Bridge 4: Alternation, `Σ_k ⊆ APTIME ⊆ PSPACE`, and `Δ_2^P` Lowness -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** connects the Lutz (1997) lowness chain
(`Low(NP) = NP ∩ co-NP ⊆ Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`),
`IsCensusSparse ⊆ EL_2`, `P/poly ⊆ EL_3`, Allender–Hemachandra sharpness (`SPARSE ⊈ EL_2`),
and `E^{SAT}` `Δ_2^P`-martingale diagonalization with CKS `Σ_k ⊆ APTIME ⊆ PSPACE`
(`sigma_in_dspace`). -/
theorem lutz97_bridge_cks_aptime_pspace :
    (∀ A : Lang,
      (LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A) ∧
      (LowNP A → LowDelta2P A) ∧
      (LowDelta2P A → LowSigmaP 2 A ∧ InEL2Delta A) ∧
      (InEL2Delta A → InEL 2 A) ∧
      (InEL 2 A → InEL 3 A)) ∧
    (∀ A : Lang, IsCensusSparse A → InEL 2 A) ∧
    (∀ A : Lang, InPPoly A → InEL 3 A) ∧
    (∃ S : Lang, IsSparse S ∧ InEL 3 S ∧ ¬ InEL 2 S) ∧
    ¬ HasDelta2PMeasureZero {L : Lang | InE satOracle L} ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨lutz97_low_chain,
    fun _ h => lutz97_census_sparse_subset_el2 h,
    fun _ h => lutz97_ppoly_subset_el3 h,
    lutz97_sparse_not_subset_el2,
    lutz97_esat_not_delta2_measure_zero,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5: Grand Barrier Synthesis (Peano Consistency Strictly Isolated Here) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites the Lutz (1997) lowness hierarchy,
resource-bounded measure, `Δ_2^P`-martingale diagonalization, and sharpness contrasts with
the active-variable SAT and Shannon circuit separations (conjuncts `.1` and `.2` of
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). The `Consistent Peano` hypothesis is strictly
isolated to this bridge and the unified atlas below. -/
theorem lutz97_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Lutz (1997) lowness & extended-lowness chain:
    ((∀ A : Lang,
        (LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A) ∧
        (LowNP A → LowDelta2P A) ∧
        (LowDelta2P A → LowSigmaP 2 A ∧ InEL2Delta A) ∧
        (InEL2Delta A → InEL 2 A) ∧
        (InEL 2 A → InEL 3 A)) ∧
      (∀ A : Lang, IsCensusSparse A → InEL 2 A) ∧
      (∀ A : Lang, IsSparse A → InNP emptyOracle A → InLowHier 2 A) ∧
      (∀ A : Lang, InPPoly A → InEL 3 A)) ∧
    -- (2) Lutz (1997) sharpness & `Δ_2^P`-measure diagonalization:
    ((∃ T : Lang, IsTally T ∧ InEL 2 T ∧ InPPoly T ∧ InEL 3 T ∧
        ¬ InNP emptyOracle T ∧ ∀ k : ℕ, ¬ InLowHier k T) ∧
      (∃ S : Lang, IsSparse S ∧ InEL 3 S ∧ ¬ InEL 2 S) ∧
      ¬ HasDelta2PMeasureZero {L : Lang | InE satOracle L} ∧
      HasDelta2PMeasureZero {L : Lang | InDelta2P emptyOracle L}) ∧
    -- (3) Choice-free active-variable SAT & Shannon lower bound (`GrandBarrierSynthesis` .1, .2):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hchoice := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨lutz97_low_chain,
      fun _ h => lutz97_census_sparse_subset_el2 h,
      fun _ h1 h2 => lutz97_sparse_inter_inNP_subset_L2 h1 h2,
      fun _ h => lutz97_ppoly_subset_el3 h⟩,
    ⟨lutz97_non_np_tally_in_el2_not_in_low,
      lutz97_sparse_not_subset_el2,
      lutz97_esat_not_delta2_measure_zero,
      lutz97_delta2p_has_delta2p_measure_zero⟩,
    ⟨hchoice.1, hchoice.2.1⟩,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1, hfour.1.1.2.2.2.2.1⟩,
      hfour.2.1.1⟩⟩

/-! ## Unified Lutz (1997) Atlas Structure and Capstone Theorem -/

/-- Unified atlas bundling all core pillars, sharpness contrasts, executable `decide`
witnesses, and all five live repository bridges for Lutz (1997), *"Observations on Measure
and Lowness for `Δ_2^P`"*. -/
structure MeasureLownessDelta2PLutz97Atlas : Prop where
  -- Core lowness chain `Low(NP) = NP ∩ co-NP ⊆ Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`.
  lowChain : ∀ A : Lang,
    (LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A) ∧
    (LowNP A → LowDelta2P A) ∧
    (LowDelta2P A → LowSigmaP 2 A ∧ InEL2Delta A) ∧
    (InEL2Delta A → InEL 2 A) ∧
    (InEL 2 A → InEL 3 A)
  -- Sparse, tally, census-sparse, and `P/poly` extended-lowness inclusions.
  extendedLowInclusions :
    (∀ A : Lang, IsCensusSparse A → InEL 2 A) ∧
    (∀ A : Lang, IsTally A → InEL 2 A) ∧
    (∀ A : Lang, IsSparse A → InNP emptyOracle A → InLowHier 2 A) ∧
    (∀ A : Lang, InPPoly A → InEL 3 A) ∧
    (∀ A : Lang, IsSparse A → InEL 3 A)
  -- Resource-bounded measure-zero theorems (`p`, `Δ_2^P`, `p_2`, `E`).
  measureZeroSuite :
    HasPMeasureZero {L : Lang | InP emptyOracle L} ∧
    HasPMeasureZero {L : Lang | IsSparse L} ∧
    HasPMeasureZero {L : Lang | IsTally L} ∧
    HasPMeasureZero {L : Lang | InPLog L} ∧
    (∀ c : ℕ, HasPMeasureZero {L : Lang | InPLinear c L}) ∧
    HasDelta2PMeasureZero {L : Lang | InDelta2P emptyOracle L} ∧
    (∀ aB : PolyBound, HasP2MeasureZero {L : Lang | InPPolyBound aB L}) ∧
    HasEMeasureZero {L : Lang | InPPoly L}
  -- Greedy martingale diagonalization (`μ_p(E) ≠ 0`, `μ_{Δ_2^P}(E^{SAT}) ≠ 0`, `μ_{p_2}(EXP) ≠ 0`).
  measureDiagonalization :
    ¬ HasPMeasureZero {L : Lang | InE emptyOracle L} ∧
    ¬ HasDelta2PMeasureZero {L : Lang | InE satOracle L} ∧
    ¬ HasP2MeasureZero {L : Lang | InEXP emptyOracle L}
  -- `p`-randomness and non-zero `NP` measure separation consequences.
  randomnessConsequences :
    (∀ A : Lang, IsPRandom A →
      ¬ InP emptyOracle A ∧ ¬ IsSparse A ∧ ¬ IsTally A ∧ ¬ InPLog A ∧
        ∀ c : ℕ, ¬ InPLinear c A) ∧
    (¬ HasPMeasureZero {L : Lang | InNP emptyOracle L} →
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ InP emptyOracle L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsSparse L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsTally L) ∧
      (∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLog L) ∧
      (∀ c : ℕ, ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLinear c L)) ∧
    (¬ HasP2MeasureZero {L : Lang | InNP emptyOracle L} →
      ∀ aB : PolyBound, ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPPolyBound aB L) ∧
    (¬ HasEMeasureZero {L : Lang | InNP emptyOracle L} →
      ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPPoly L)
  -- Four sharpness contrasts (`L_k ⊊ EL_k`, `μ_p` vs `μ_{Δ_2^P}`, sparse avoidance, `SPARSE ⊈ EL_2`).
  sharpnessContrasts :
    (∃ T : Lang, IsTally T ∧ InEL 2 T ∧ InPPoly T ∧ InEL 3 T ∧
      ¬ InNP emptyOracle T ∧ ∀ k : ℕ, ¬ InLowHier k T) ∧
    (∃ S : Lang, IsSparse S ∧ InEL 3 S ∧ ¬ InEL 2 S) ∧
    (∀ A : Lang, IsPRandom A →
      ¬ sparsePTimeMartingale.toMartingale.Succeeds A ∧ ¬ IsSparse A ∧ ¬ InPLog A)
  -- Live Bridge 1 (`PNP.ConstructiveKarpLipton`).
  bridgeKarpLipton :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang
  -- Live Bridge 2 (`PNP.NaturalProofsBarrier`).
  bridgeNaturalProofs :
    ∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)
  -- Live Bridge 3 (`PNP.FiniteAutomata`).
  bridgeFiniteAutomata :
    HasPMeasureZero {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words} ∧
    HasDelta2PMeasureZero
      {L : Lang | ∃ words : List Word, L = PNP.FiniteAutomata.decideWord words}
  -- Live Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`).
  bridgeCKS :
    ∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []
  -- Live Bridge 5 (`PNP.GrandBarrierSynthesis`).
  bridgeGrandBarrier :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4)

/-- **Unified Lutz (1997) Capstone Theorem:** constructs the full
`MeasureLownessDelta2PLutz97Atlas` under `[Consistent Peano]` (needed solely for the
relativized `GrandBarrierSynthesis` conjunct). -/
theorem measure_lowness_delta2p_lutz97_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    MeasureLownessDelta2PLutz97Atlas where
  lowChain := lutz97_low_chain
  extendedLowInclusions :=
    ⟨fun _ h => lutz97_census_sparse_subset_el2 h,
      fun _ h => lutz97_tally_subset_el2 h,
      fun _ h1 h2 => lutz97_sparse_inter_inNP_subset_L2 h1 h2,
      fun _ h => lutz97_ppoly_subset_el3 h,
      fun _ h => lutz97_sparse_subset_el3 h⟩
  measureZeroSuite :=
    ⟨lutz97_p_has_p_measure_zero,
      lutz97_sparse_has_p_measure_zero,
      lutz97_tally_has_p_measure_zero,
      lutz97_plog_has_p_measure_zero,
      lutz97_plinear_has_p_measure_zero,
      lutz97_delta2p_has_delta2p_measure_zero,
      lutz97_ppoly_bound_has_p2_measure_zero,
      lutz97_ppoly_has_e_measure_zero⟩
  measureDiagonalization :=
    ⟨lutz97_e_not_p_measure_zero,
      lutz97_esat_not_delta2_measure_zero,
      lutz97_exp_not_p2_measure_zero⟩
  randomnessConsequences :=
    ⟨fun _ hR => lutz97_prandom_consequences hR,
      lutz97_p_measure_np_nonzero_consequences,
      fun h aB => lutz97_p2_measure_np_nonzero_not_ppoly_bound h aB,
      lutz97_e_measure_np_nonzero_not_ppoly⟩
  sharpnessContrasts :=
    ⟨lutz97_non_np_tally_in_el2_not_in_low,
      lutz97_sparse_not_subset_el2,
      fun _ hR => lutz97_dense_random_resists_sparse_martingale hR⟩
  bridgeKarpLipton := lutz97_bridge_constructive_karp_lipton.2.2.2.1
  bridgeNaturalProofs := fun S hS =>
    let h := lutz97_bridge_natural_proofs_barrier.2.2.2.2 S hS
    ⟨h.1, h.2.1⟩
  bridgeFiniteAutomata :=
    ⟨lutz97_bridge_finite_automata.2.1, lutz97_bridge_finite_automata.2.2⟩
  bridgeCKS := fun m V k ex => (lutz97_bridge_cks_aptime_pspace.2.2.2.2.2 m V k ex).1
  bridgeGrandBarrier :=
    ⟨lutz97_bridge_grand_barrier_synthesis.2.2.1.1,
      lutz97_bridge_grand_barrier_synthesis.2.2.2.1⟩

end PNP.Lutz97
