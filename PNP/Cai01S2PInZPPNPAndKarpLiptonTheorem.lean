/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cai01IterativeGameLearningCore
import PNP.ConstructiveKarpLipton
import PNP.ClockedAlternationSigma3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Cai (2001): `S_2^P ⊆ ZPP^{NP}`, Sharp Karp–Lipton Collapse, and Sharpness Witnesses

This module proves the flagship structural-complexity theorems of Jin-Yi Cai, *"`S_2^P ⊆ ZPP^{NP}`"*,
*Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS '01)*,
pp. 620–628 (2001), `doi:10.1109/sfcs.2001.959938`:

1. **Flagship Theorem 1 (`cai2001_s2p_subset_zpp_np`, `cai2001_s2p_subset_zpp_np_amplified`):**
   Every concrete symmetric-alternation language `L ∈ InSym2P` belongs to concrete zero-error
   probabilistic polynomial time with an `NP` oracle (`InZPPNP L`), with zero-error soundness on
   every coin string and abstention probability `≤ 1 / 2` (amplifiable to `≤ 2^{-t}` for any
   `t : Nat`). As an immediate corollary, `InMA ⊆ InSym2P ⊆ InZPPNP`.
2. **Flagship Theorem 2 (`cai2001_karp_lipton_to_s2p_and_zppnp`,
   `inPPoly_satWord_implies_ph_eq_s2p_subset_zppnp`):**
   If `SATCertificate.satWord ∈ ConstructiveKarpLipton.InPPoly` (in particular, if every
   `L ∈ InNP` has polynomial-size circuits), then `InSigma2 ⊆ InSym2P` via downward
   self-reduction (`ClockedAlternationSigma3.bmSelfReduceEval`), collapsing the concrete
   polynomial hierarchy all the way to symmetric alternation and zero-error `NP`-oracle
   computation: `InPH = InSym2P ⊆ InZPPNP`.
3. **Flagship Theorem 3 (Sharpness & Kernel-Checked Finite Witnesses):**
   - *Promise-symmetry sharpness (`promise_symmetry_sharpness_2x2`):* the `2 × 2` identity matrix
     has neither an all-`1` row nor an all-`0` column, showing why `Sym2GamePromise` is essential
     for zero-error certification.
   - *Deterministic-vs-randomized sharpness (`deterministic_vs_random_sharpness`):* on the `N × N`
     strictly upper-triangular matrix `M(y, z) = decide (y < z)`, adversarial single-row column
     elimination takes `N = 2^m` rounds while `caiLearnGame` halts in `6m + 2` rounds with
     probability at least `1 / 2`.
   - *Kernel-checked `decide` witnesses (`cai01_kernel_checked_witnesses`):* concrete `4 × 4`
     (`m = 2`) Yes- and No-matrices demonstrating `Surv` halving and zero-error certification,
     together with exact `m = 2, k = 2` (`Fin 64`) `GF(2)` affine hash uniformity (`16 / 64`),
     pairwise independence (`4 / 64`), and two-sided isolation counts (`8 ≤ 12 ≤ 16`, total
     isolation `24 / 64 = 3 / 8 ≥ 1 / 8`).
-/

set_option autoImplicit false

namespace PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord
  sndWord_pairWord fstWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_fst core_snd core_comp
  core_fst_of core_snd_of core_pair)
open PNP.OgiwaraWatanabePeqNPTheorem (core_takeUnaryW takeUnaryW_eq unaryWord_length)
open PNP.Cai01SymAltAndZPPNPCore
open PNP.Cai01IterativeGameLearningCore

/-! ## Section 1: Flagship Theorem 1 — Unconditional `S_2^P ⊆ ZPP^{NP}` -/

/-- **Flagship Theorem 1 (Cai 2001, `S_2^P ⊆ ZPP^{NP}`):** Every language `L` in concrete
symmetric alternation `InSym2P` belongs to concrete zero-error probabilistic polynomial time
with an `NP` oracle (`InZPPNP`). -/
theorem cai2001_s2p_subset_zpp_np {L : Lang} (hL : InSym2P L) : InZPPNP L := by
  rcases (inSym2P_iff_matrixGame L).mp hL with ⟨m, V, hV, hgame⟩
  refine ⟨⟨caiOracle V m, caiOracle_inNP hV m, caiCoinsPoly m, qTotalPoly m,
    caiNextQuery m, caiNextQuery_core m, caiDecideOut m, caiDecideOut_core m, ?_, ?_⟩⟩
  · intro x c _ b hb
    rw [cai_zppnp_simulates_learnGame V m x c] at hb
    rcases hgame x with ⟨hprom, h1, h0⟩
    have hnl := caiLearnGame_never_lies hprom c hb
    cases b with
    | true => exact h1.mpr (hnl.1.mp rfl)
    | false => exact h0.mpr (hnl.2.mp rfl)
  · intro x
    have hcongr :
        acceptFrac (fun u c => (evalZPPNP (caiOracle V m) (caiNextQuery m) (caiDecideOut m)
          (qTotalPoly m) u c).isNone) x ((caiCoinsPoly m).eval x.length) =
        acceptFrac (fun _ c => (caiLearnGame (m.eval x.length)
          (gameMatrix V x (m.eval x.length)) c).isNone) [] (caiCoins (m.eval x.length)) := by
      simp only [caiCoinsPoly_eval]
      unfold acceptFrac acceptCount
      congr 1; congr 1; congr 1
      refine Finset.filter_congr fun i _ => ?_
      dsimp only
      rw [cai_zppnp_simulates_learnGame V m x (wordOfFin (caiCoins (m.eval x.length)) i)]
    rw [hcongr]
    exact caiLearnGame_none_prob_le_half (m.eval x.length) (gameMatrix V x (m.eval x.length))

/-- **Amplified `S_2^P ⊆ ZPP^{NP}`:** For every `L ∈ InSym2P` and any `t ≥ 1`, there is a
concrete zero-error `ZPP^{NP}` machine for `L` whose abstention probability is at most
`(1 / 2) ^ t` on every input `x`. -/
theorem cai2001_s2p_subset_zpp_np_amplified {L : Lang} (hL : InSym2P L) (t : Nat) (ht : 1 ≤ t) :
    ∃ (O : Lang) (r Q : PolyExpr) (nextQ decO : Word → Word),
      InNP O ∧ CorePolyTimeFn nextQ ∧ CorePolyTimeFn decO ∧
      (∀ (x c : Word), c.length = r.eval x.length →
        ∀ b : Bool, evalZPPNP O nextQ decO Q x c = some b → L x = b) ∧
      (∀ x : Word,
        acceptFrac (fun u c => (evalZPPNP O nextQ decO Q u c).isNone) x (r.eval x.length) ≤
          ((1 : ℚ) / 2) ^ t) :=
  inZPPNP_amplify (cai2001_s2p_subset_zpp_np hL) t ht

/-- Combined inclusion chain `MA ⊆ S_2^P ⊆ ZPP^{NP}` uniting Russell–Sundaram with Cai (2001). -/
theorem cai2001_ma_subset_s2p_subset_zpp_np {L : Lang} (hL : InMA L) :
    InSym2P L ∧ InZPPNP L :=
  let hS := inMA_subset_inSym2P hL
  ⟨hS, cai2001_s2p_subset_zpp_np hS⟩

/-! ## Section 2: Flagship Theorem 2 — Sharp Karp–Lipton Collapse `NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}` -/

/-- **Karp–Lipton Collapse into Symmetric Alternation (`Σ_2^P ⊆ S_2^P`):** If
`SATCertificate.satWord` has polynomial-size Boolean circuits (`ConstructiveKarpLipton.InPPoly`),
then every concrete `InSigma2` language belongs to `InSym2P`. -/
theorem inPPoly_satWord_implies_sigma2_subset_s2p
    (hSat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord)
    {L : Lang} (hL : InSigma2 L) : InSym2P L := by
  rcases hL with ⟨m₁, L₁, hL₁, hspec⟩
  rcases hSat with ⟨c, k, hCirc⟩
  -- `L₁ ∈ InPiK 1`, so `BadU := fun xu => !L₁ xu` belongs directly to `InNP`!
  let BadU : Lang := fun xu => !L₁ xu
  have hBadU_inNP : InNP BadU := by
    have hSig1 : InSigmaK 1 BadU := (inSigmaK_compl_iff_inPiK 1 L₁).1.mpr hL₁
    rcases hSig1 with ⟨m₂, V₂, hV₂, hspec₂⟩
    exact ⟨m₂, V₂, hV₂, hspec₂⟩
  -- Cook–Levin reduction `red : Word → Word` from `BadU` to `SATCertificate.satWord`.
  obtain ⟨red, hred, hred_eq⟩ := inNP_cookLevin_reduction hBadU_inNP
  rcases hred with ⟨wred⟩
  -- Polynomial upper bound `M(|x|)` on `(red (pairWord x u)).length` for `|u| = m₁(|x|)`.
  let lenXU : PolyExpr := .add (.add (.mul (.const 2) .var) m₁) (.const 1)
  let M : PolyExpr := .mul (.const wred.coeff) (PolyExpr.pow (.add lenXU (.const 1)) wred.deg)
  have hred_len_le : ∀ (x u : Word), u.length = m₁.eval x.length →
      (red (pairWord x u)).length ≤ M.eval x.length := by
    intro x u hulen
    have h1 := wred.len_le (pairWord x u)
    have hpxu : (pairWord x u).length = lenXU.eval x.length := by
      rw [pairWord_length, hulen]
      simp [lenXU, PolyExpr.eval]
    simpa [M, PolyExpr.eval, hpxu] using h1
  -- Polynomial upper bound `pktP(|x|)` on `encodeCircuitPacket Cs` for `Cs.length = M(|x|) + 1`.
  let pktP : PolyExpr := .mul (.const (2 * c + 3)) (PolyExpr.pow (.add M (.const 1)) (k + 1))
  let witP : PolyExpr := .add m₁ (.add (.mul (.const 2) pktP) (.const 1))
  -- Concrete `InP` evaluator `bmSelfReduceEvalPacket` from `ClockedAlternationSigma3`.
  have hEvalP : InP PNP.ClockedAlternationSigma3.bmSelfReduceEvalPacket :=
    (inP_iff_clockedInBM_P _).mpr PNP.ClockedAlternationSigma3.bmSelfReduceEval_inBM_P
  -- Symmetric `S_2^P` verifier: Player Y gives `u = y.take m₁`, Player Z gives circuit packet `fstWord z`.
  let V_S2 : Lang := fun p =>
    let x := fstWord (fstWord p)
    let y := sndWord (fstWord p)
    let z := sndWord p
    !PNP.ClockedAlternationSigma3.bmSelfReduceEvalPacket
      (pairWord (fstWord z) (red (pairWord x (y.take (m₁.eval x.length)))))
  have hV_S2 : InP V_S2 := by
    have hx := core_fst_of core_fst
    have hy := core_snd_of core_fst
    have hz := core_snd
    have hm1U := core_comp (core_polyExpr_unary m₁) hx
    have hu := core_takeUnaryW hm1U hy
    have hredU := core_comp ⟨wred⟩ (core_pair hx hu)
    exact (core_notBool (inP_comp hEvalP (core_pair (core_fst_of hz) hredU))).of_eq fun p => by
      simp [V_S2, takeUnaryW_eq, unaryWord_length]
  have heval_unpack : ∀ cPkt f_raw : Word,
      PNP.ClockedAlternationSigma3.bmSelfReduceEvalPacket (pairWord cPkt f_raw) =
        PNP.ClockedAlternationSigma3.bmSelfReduceEval cPkt f_raw := by
    intro cPkt f_raw
    dsimp only [PNP.ClockedAlternationSigma3.bmSelfReduceEvalPacket]
    rw [PNP.PolyTimeTransducerBridge.pairWord_eq_pairProof,
      PNP.OptimalProofSystems.unpackPairProof_pairProof]
  refine ⟨witP, V_S2, hV_S2, fun x => ⟨?_, ?_⟩⟩
  · -- YES case (`L x = true`): pad the `Σ_2` witness `u*`; NO packet can certify `red (x, u*)`.
    intro hLx
    rcases (hspec x).mp hLx with ⟨uStar, huLen, huTrue⟩
    have hBadF : BadU (pairWord x uStar) = false := by simp [BadU, huTrue]
    have hSatF : PNP.SATCertificate.satWord (red (pairWord x uStar)) = false := by
      rw [← hred_eq (pairWord x uStar), hBadF]
    let yStar : Word := uStar ++ List.replicate (witP.eval x.length - m₁.eval x.length) false
    have hyStar_len : yStar.length = witP.eval x.length := by
      simp only [yStar, List.length_append, huLen, List.length_replicate, witP, PolyExpr.eval]; omega
    have hyStar_take : yStar.take (m₁.eval x.length) = uStar := by
      simp only [yStar]; exact List.take_left' huLen
    refine ⟨yStar, hyStar_len, fun z _ => ?_⟩
    simp only [V_S2, fstWord_pairWord, sndWord_pairWord, hyStar_take, heval_unpack, Bool.not_eq_true']
    cases hsr : PNP.ClockedAlternationSigma3.bmSelfReduceEval (fstWord z) (red (pairWord x uStar)) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨n, ψ, henc, hψ⟩ :=
          PNP.ClockedAlternationSigma3.bmSelfReduceEval_sound_raw _ _ hsr
        have hSatT : PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula ψ) = true :=
          (PNP.SATCertificate.satWord_encodeFormula_iff ψ).mpr hψ
        rw [henc, hSatT] at hSatF; cases hSatF
  · -- NO case (`L x = false`): pack honest circuits for lengths `0..M(|x|)` into `z*`.
    intro hLxF
    obtain ⟨Cs, hCs_len, hCs_spec⟩ :=
      PNP.ConstructiveKarpLipton.finite_choice_list (M.eval x.length + 1) fun l _ => hCirc l
    let pktStar : Word := PNP.ConstructiveKarpLipton.encodeCircuitPacket Cs
    have hpkt_le : pktStar.length ≤ pktP.eval x.length := by
      have hbd := PNP.ConstructiveKarpLipton.encodeCircuitPacket_length_le hCs_len
        (fun l hl => (hCs_spec l hl).1)
      simpa [pktStar, pktP, PolyExpr.eval] using hbd
    let padLen : Nat := witP.eval x.length - (2 * pktStar.length + 1)
    let zStar : Word := pairWord pktStar (List.replicate padLen false)
    have hzStar_len : zStar.length = witP.eval x.length := by
      have h2le : 2 * pktStar.length + 1 ≤ witP.eval x.length := by
        simp only [witP, PolyExpr.eval]; omega
      simp only [zStar, pairWord_length, List.length_replicate, padLen]; omega
    refine ⟨zStar, hzStar_len, fun y hylen => ?_⟩
    let u := y.take (m₁.eval x.length)
    have huLen : u.length = m₁.eval x.length := by
      rw [List.length_take, hylen]
      exact Nat.min_eq_left (by simp only [witP, PolyExpr.eval]; omega)
    have hBadT : BadU (pairWord x u) = true := by
      dsimp only [BadU]
      cases hL1u : L₁ (pairWord x u) with
      | false => rfl
      | true =>
          have hT := (hspec x).mpr ⟨u, huLen, hL1u⟩
          rw [hLxF] at hT; cases hT
    have hSatT : PNP.SATCertificate.satWord (red (pairWord x u)) = true := by
      rw [← hred_eq (pairWord x u), hBadT]
    unfold PNP.SATCertificate.satWord at hSatT
    cases hd : PNP.SATCertificate.decodeFormula (red (pairWord x u)) with
    | none => simp [hd] at hSatT
    | some nψ =>
        rcases nψ with ⟨n, ψ⟩
        simp only [hd] at hSatT
        have henc : red (pairWord x u) = PNP.SATCertificate.encodeFormula ψ :=
          (PNP.SATCertificate.decodeFormula_eq_some_iff (red (pairWord x u)) n ψ).mp hd
        have hψ : PNP.FiniteSearch.Satisfiable ψ :=
          (PNP.FiniteSearch.sat_iff_satisfiable ψ).mp hSatT
        have hψ_len : (PNP.SATCertificate.encodeFormula ψ).length ≤ M.eval x.length := by
          rw [← henc]; exact hred_len_le x u huLen
        have hcomp :
            PNP.ClockedAlternationSigma3.bmSelfReduceEval pktStar (PNP.SATCertificate.encodeFormula ψ) =
              true := by
          refine PNP.ClockedAlternationSigma3.bmSelfReduceEval_complete Cs ψ (fun l hl => ?_) hψ
          have hl_lt : l < Cs.length := by omega
          exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs_spec l hl_lt).2⟩
        simp only [V_S2, fstWord_pairWord, sndWord_pairWord, heval_unpack, zStar]
        change (!PNP.ClockedAlternationSigma3.bmSelfReduceEval pktStar (red (pairWord x u))) = false
        rw [henc, hcomp]; rfl

/-- Corollary: `SATCertificate.satWord ∈ InPPoly` collapses `Σ_2^P` into `Π_2^P`. -/
theorem inPPoly_satWord_implies_sigma2_subset_pi2
    (hSat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord)
    {L : Lang} (hL : InSigma2 L) : InPi2 L :=
  inSym2P_subset_inPi2 (inPPoly_satWord_implies_sigma2_subset_s2p hSat hL)

/-- **Sharp Karp–Lipton Collapse from `SAT ∈ P/poly` (`PH = S_2^P ⊆ ZPP^{NP}`):** If
`SATCertificate.satWord ∈ ConstructiveKarpLipton.InPPoly`, then the entire concrete polynomial
hierarchy collapses to symmetric alternation `InSym2P`, and hence sits inside `InZPPNP`. -/
theorem inPPoly_satWord_implies_ph_eq_s2p_subset_zppnp
    (hSat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord) :
    (∀ L : Lang, InPH L ↔ InSym2P L) ∧ (∀ L : Lang, InPH L → InZPPNP L) := by
  have hph_eq_s2 : ∀ L : Lang, InPH L ↔ InSigma2 L :=
    ph_collapse_of_sigma2_subset_pi2 fun _ h => inPPoly_satWord_implies_sigma2_subset_pi2 hSat h
  have hph_eq_sym : ∀ L : Lang, InPH L ↔ InSym2P L := fun L =>
    ⟨fun h => inPPoly_satWord_implies_sigma2_subset_s2p hSat ((hph_eq_s2 L).mp h),
     fun h => (hph_eq_s2 L).mpr (inSym2P_subset_inSigma2 h)⟩
  exact ⟨hph_eq_sym, fun L h => cai2001_s2p_subset_zpp_np ((hph_eq_sym L).mp h)⟩

/-- **Flagship Theorem 2 (Cai 2001 Sharp Karp–Lipton Collapse):** If every concrete `InNP`
language has polynomial-size circuits (`ConstructiveKarpLipton.InPPoly`), then
`Σ_2^P ⊆ S_2^P`, `PH = S_2^P`, and `PH ⊆ ZPP^{NP}`. -/
theorem cai2001_karp_lipton_to_s2p_and_zppnp
    (hNP_PPoly : ∀ L : Lang, InNP L → PNP.ConstructiveKarpLipton.InPPoly L) :
    (∀ L : Lang, InSigma2 L → InSym2P L) ∧
    (∀ L : Lang, InPH L ↔ InSym2P L) ∧
    (∀ L : Lang, InPH L → InZPPNP L) := by
  have hSat : PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord :=
    hNP_PPoly PNP.SATCertificate.satWord inNP_satWord
  have hcol := inPPoly_satWord_implies_ph_eq_s2p_subset_zppnp hSat
  exact ⟨fun _ h => inPPoly_satWord_implies_sigma2_subset_s2p hSat h, hcol.1, hcol.2⟩

/-! ## Section 3: Sharpness Results and Kernel-Checked Finite Witnesses -/

/-- The `2 × 2` identity Boolean game matrix `M(y, z) = (y == z)`. -/
def idMat2 : BoolMatrix 2 := fun y z => decide (y = z)

/-- **Promise-Symmetry Sharpness (`promise_symmetry_sharpness_2x2`):** The `2 × 2` identity
game matrix has neither an all-`1` row nor an all-`0` column, showing that `Sym2GamePromise`
is strictly necessary for zero-error `S_2^P` certification. -/
theorem promise_symmetry_sharpness_2x2 :
    ¬HasAllOneRow idMat2 ∧ ¬HasAllZeroCol idMat2 ∧ ¬Sym2GamePromise idMat2 := by
  have h1 : ¬HasAllOneRow idMat2 := by
    rintro ⟨y, hy⟩
    fin_cases y
    · have h := hy 1; simp [idMat2] at h
    · have h := hy 0; simp [idMat2] at h
  have h0 : ¬HasAllZeroCol idMat2 := by
    rintro ⟨z, hz⟩
    fin_cases z
    · have h := hz 0; simp [idMat2] at h
    · have h := hz 1; simp [idMat2] at h
  exact ⟨h1, h0, fun h => h.elim h1 h0⟩

/-- Strictly upper-triangular `N × N` Boolean game matrix `M(y, z) = decide (y < z)`. Column `0`
is all-`0`, yet columns `N - 1, N - 2, ..., 1` each refute only one new row at a time. -/
def triMat (N : Nat) : BoolMatrix N := fun y z => decide (y.val < z.val)

/-- Column list `[N - 1, N - 2, ..., N - t]` of adversarial single-row refuters for `triMat N`. -/
def advCols (N : Nat) : Nat → List (Fin N)
  | 0 => []
  | t + 1 =>
      if h : N - 1 - t < N then ⟨N - 1 - t, h⟩ :: advCols N t else advCols N t

/-- **Deterministic-vs-Randomized Sharpness (`deterministic_vs_random_sharpness`):**
On `triMat (2 ^ m)` (`m ≥ 1`):
1. The matrix satisfies `Sym2GamePromise` via all-`0` column `0` (which is `1`-heavy and empties
   `Surv` in `1` step).
2. Yet adversarial deterministic column selection `advCols (2 ^ m) t` leaves `2 ^ m - t`
   surviving rows after `t < 2 ^ m` rounds (exponentially slow `Ω(2^m)` elimination!),
3. Whereas Cai's randomized learner `caiLearnGame` certifies `some false` with zero error and
   abstention probability `≤ 1 / 2` in `6 * m + 2` rounds. -/
theorem deterministic_vs_random_sharpness (m : Nat) (_hm : 1 ≤ m) :
    HasAllZeroCol (triMat (2 ^ m)) ∧
    Sym2GamePromise (triMat (2 ^ m)) ∧
    (∀ t < 2 ^ m, (Surv (triMat (2 ^ m)) (advCols (2 ^ m) t)).card = 2 ^ m - t) ∧
    (∀ coins : Word, ∀ b : Bool,
      caiLearnGame m (triMat (2 ^ m)) coins = some b → b = false) ∧
    acceptFrac (fun _ coins => (caiLearnGame m (triMat (2 ^ m)) coins).isNone) [] (caiCoins m) ≤
      (1 : ℚ) / 2 := by
  have hNpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hAll0 : HasAllZeroCol (triMat (2 ^ m)) :=
    ⟨⟨0, hNpos⟩, fun y => by simp [triMat]⟩
  have hProm : Sym2GamePromise (triMat (2 ^ m)) := Or.inr hAll0
  have hSurvEq : ∀ t ≤ 2 ^ m,
      Surv (triMat (2 ^ m)) (advCols (2 ^ m) t) =
        Finset.univ.filter fun y : Fin (2 ^ m) => y.val < 2 ^ m - t := by
    intro t
    induction t with
    | zero =>
        intro _
        ext y
        simp [Surv, advCols]
    | succ t ih =>
        intro ht
        have hlt : 2 ^ m - 1 - t < 2 ^ m := by omega
        ext y
        have hprev := Finset.ext_iff.mp (ih (by omega)) y
        simp only [Surv, advCols, hlt, ↓reduceDIte, List.mem_cons, Finset.mem_filter,
          Finset.mem_univ, true_and] at hprev ⊢
        constructor
        · intro hall
          have hcur := hall ⟨2 ^ m - 1 - t, hlt⟩ (Or.inl rfl)
          simp only [triMat, decide_eq_true_eq] at hcur
          omega
        · intro hylt z hz
          rcases hz with rfl | hz'
          · simp only [triMat, decide_eq_true_eq]; omega
          · exact (hprev.mpr (by omega)) z hz'
  have hcard : ∀ t < 2 ^ m, (Surv (triMat (2 ^ m)) (advCols (2 ^ m) t)).card = 2 ^ m - t := by
    intro t ht
    rw [hSurvEq t (Nat.le_of_lt ht)]
    have hbij : (Finset.univ.filter fun y : Fin (2 ^ m) => y.val < 2 ^ m - t).card =
        (Finset.univ : Finset (Fin (2 ^ m - t))).card := by
      refine Finset.card_bij (fun y hy => ⟨y.val, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun z _ => ⟨⟨z.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.isLt⟩, rfl⟩)
    simpa using hbij
  refine ⟨hAll0, hProm, hcard, fun coins b hb => ?_, caiLearnGame_none_prob_le_half m _⟩
  exact (caiLearnGame_never_lies hProm coins hb).2.mpr hAll0

/-- Concrete `4 × 4` (`m = 2`) Yes-matrix whose row `2` is all-`1` while columns `0`, `1`, `3`
progressively eliminate rows `0, 1, 3`. -/
def yesMat4 : BoolMatrix (2 ^ 2) := fun y z =>
  if y.val == 2 then true
  else if y.val == 0 then decide (z.val ≠ 0)
  else if y.val == 1 then decide (z.val ≠ 0 ∧ z.val ≠ 1)
  else decide (z.val ≠ 3)

/-- Concrete `4 × 4` (`m = 2`) No-matrix whose column `3` is all-`0`. -/
def noMat4 : BoolMatrix (2 ^ 2) := fun y z => decide (z.val ≠ 3 ∧ y.val ≤ z.val)

/-- **Kernel-Checked Finite Witnesses (`cai01_kernel_checked_witnesses`):**
Concrete `decide`-checked verification of:
1. `yesMat4` (`4 × 4` Yes-instance): `HasAllOneRow yesMat4`, `Surv` shrinks `4 → 2 → 1` under
   columns `[0]` and `[3, 0]`, and `row 2` beats every column.
2. `noMat4` (`4 × 4` No-instance): `HasAllZeroCol noMat4`, `Surv` empties `4 → 0` upon learning
   column `3`, certifying No with zero error.
3. Exact `m = 2, k = 2` (`Fin 64`) `GF(2)` affine hash table over `S = {0, 1} ⊆ Fin 4`:
   - single-point uniformity `16 / 64 = 1 / 4`,
   - pairwise independence `4 / 64 = 1 / 16`,
   - exact two-sided isolation `12 / 64` (`8 ≤ 12 ≤ 16`, matching `2^{-k}/2 ≤ p_y ≤ 2^{-k}`),
   - total isolation count `24 / 64 = 3 / 8 ≥ 1 / 8`. -/
theorem cai01_kernel_checked_witnesses :
    -- (1) `4 × 4` Yes-matrix `Surv` halving and all-`1` row certificate:
    (HasAllOneRow yesMat4 ∧
      (Surv yesMat4 []).card = 4 ∧
      (Surv yesMat4 [0]).card = 2 ∧
      (Surv yesMat4 [3, 0]).card = 1 ∧
      ¬∃ z : Fin 4, ∀ y ∈ ([2] : List (Fin 4)), yesMat4 y z = false) ∧
    -- (2) `4 × 4` No-matrix all-`0` column and empty `Surv` certificate:
    (HasAllZeroCol noMat4 ∧
      (Surv noMat4 []).card = 4 ∧
      (Surv noMat4 [3]).card = 0) ∧
    -- (3) Exact `m = 2, k = 2` (`Fin 64`) `GF(2)` affine hash uniformity, pairwise independence,
    --     and two-sided isolation bounds on `S = {0, 1}`:
    (acceptCount (fun _ h => affineHashIsZero 2 2 h (wordOfFin 2 0)) [] 6 = 16 ∧
      acceptCount (fun _ h =>
        affineHashIsZero 2 2 h (wordOfFin 2 0) && affineHashIsZero 2 2 h (wordOfFin 2 1)) [] 6 = 4 ∧
      acceptCount (fun _ h => isolatesAt 2 2 ({0, 1} : Finset (Fin 4)) 0 h) [] 6 = 12 ∧
      acceptCount (fun _ h => isolatesSome 2 2 ({0, 1} : Finset (Fin 4)) h) [] 6 = 24) := by
  refine ⟨⟨⟨2, by decide⟩, by decide, by decide, by decide, by decide⟩,
    ⟨⟨3, by decide⟩, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

end PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem
