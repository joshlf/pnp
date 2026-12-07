/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STV01ReedSolomonListDecodingCore
import PNP.STV01ReedMullerLocalListDecCore
import PNP.STV01HardnessAmpAndPRGTheorem
import PNP.HardnessVsRandomnessNW
import PNP.SchwartzZippelAndPITCore
import PNP.BFNWLowDegreeExtensionCore
import PNP.EasyWitnessWilliamsBridge
import PNP.NaturalProofsBarrier
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# STV01 List-Decoding Pseudorandom Generators Atlas

This capstone module unites the three core formalization modules for
Madhu Sudan, Luca Trevisan, and Salil Vadhan, *Pseudorandom Generators without the XOR Lemma*
(Journal of Computer and System Sciences 62(2):236–266, 2001; preliminary STOC 1999) and bridges
them directly to the published complexity-theoretic foundations in `PNP`:

1. **`PNP.STV01ReedSolomonListDecodingCore`:** Sudan (1997) bivariate `(1, d)`-weighted
   interpolation, root-divisibility, Sudan and Johnson list-size bounds, constructive
   Gauss–Jordan kernel solving, Hensel root lifting, and straight-line field programs (`FGate`).
2. **`PNP.STV01ReedMullerLocalListDecCore`:** STV01 local list decoding of Reed–Muller codes
   over finite fields via random lines, Chebyshev concentration, single-point advice
   disambiguation, Lagrange self-correction, majority boosting, straight-line `FGate`
   compilation, and subcube low-degree extension (`ldeH`).
3. **`PNP.STV01HardnessAmpAndPRGTheorem`:** Goldreich–Levin Hadamard local list decoding,
   quotient-fixing bias elimination, exact `B2Circuit` synthesis (`stv01_circuit_reconstruction`),
   worst-case to `(1/2 + ε)`-average-case hardness amplification without Yao's XOR Lemma
   (`stv01_worst_to_avg_hardness_amp`), Bertrand prime construction (`stv01_exists_valid_prime`),
   and linear-seed `O(log s)` Nisan–Wigderson PRGs (`stv01_exp_circuit_lb_implies_prg`).
4. **Live `PNP` Bridges and Capstone Atlas (`list_decoding_prg_stv01_atlas`):**
   - `PNP.SchwartzZippelAndPITCore`: Reed–Muller list-decoding distance via `schwartz_zippel_zero_count_le`.
   - `PNP.BFNWLowDegreeExtensionCore`: exact algebraic identity showing `ldeH` at `r = 1`
     recovers `BFNWLowDegreeExtensionCore.lde` everywhere on `(ZMod p)^m`.
   - `PNP.HardnessVsRandomnessNW`: worst-case hardness directly solves Korten's `b2TruthTableGen`
     range avoidance (`stv01_nw_prg_solves_b2_avoid_from_worst_case`) and derandomizes promise-`BPP`.
   - `PNP.EasyWitnessWilliamsBridge`: connects STV01 worst-case-to-PRG derandomization with
     the Impagliazzo–Kabanets–Wigderson easy-witness dichotomy and `hardTableVerifier`.
   - `PNP.NaturalProofsBarrier`: connects STV01 worst-case-to-average-case amplification with
     the Razborov–Rudich natural-proofs barrier and `firstHardTable` anti-largeness.
-/

set_option autoImplicit false

namespace PNP.ListDecodingPRGSTV01Atlas

open Finset
open PNP.STV01ReedSolomonListDecodingCore
open PNP.STV01ReedMullerLocalListDecCore
open PNP.STV01HardnessAmpAndPRGTheorem
open PNP.NearMaxCircuitAndLinearBounds
open PNP.HardnessVsRandomnessNW
open PNP.SchwartzZippelPIT
open PNP.BFNWLowDegreeExtensionCore
open PNP.EasyWitnessWilliamsBridge
open PNP.NaturalProofsBarrier

/-! ## Section 1: Bridges to `SchwartzZippelAndPITCore` and `BFNWLowDegreeExtensionCore` -/

section AlgebraicBridges

/-- **Schwartz–Zippel Bridge (`stv01_reed_muller_distance_via_schwartz_zippel`):**
The agreement set between two distinct `m`-variate degree-`≤ d` polynomials over `ZMod p`
coincides with `SchwartzZippelAndPITCore.gridZeros (p₁ - p₂) (zmodGrid p)` and has size
at most `d * p ^ (m - 1)` by `schwartz_zippel_zero_count_le` and `rm_distinct_agree_le`. -/
theorem stv01_reed_muller_distance_via_schwartz_zippel {p m d : ℕ} [Fact p.Prime]
    {p₁ p₂ : MvPolynomial (Fin m) (ZMod p)} (hne : p₁ ≠ p₂)
    (hd₁ : p₁.totalDegree ≤ d) (hd₂ : p₂.totalDegree ≤ d) :
    (Finset.univ.filter fun z : Fin m → ZMod p => MvPolynomial.eval z p₁ = MvPolynomial.eval z p₂) =
      gridZeros (p₁ - p₂) (zmodGrid p) ∧
    (gridZeros (p₁ - p₂) (zmodGrid p)).card ≤ d * p ^ (m - 1) := by
  have heq : (Finset.univ.filter fun z : Fin m → ZMod p =>
        MvPolynomial.eval z p₁ = MvPolynomial.eval z p₂) =
      gridZeros (p₁ - p₂) (zmodGrid p) := by
    ext z
    simp [gridZeros, gridPoints, zmodGrid, map_sub, sub_eq_zero]
  refine ⟨heq, ?_⟩
  rw [← heq]
  simpa [ZMod.card] using rm_distinct_agree_le hd₁ hd₂ hne

/-- **BFNW Low-Degree Extension Bridge (`stv01_subcube_lde_generalizes_bfnw_lde`):**
At subcube side `r = 1` (`H = {0, 1} ⊆ ZMod p`), the STV01 subcube low-degree extension
`ldeH (r := 1)` evaluates identically to `BFNWLowDegreeExtensionCore.lde` at EVERY point
`z : Fin m → ZMod p`, generalizing multilinear low-degree extension to `H = {0, ..., 2^r - 1}`. -/
theorem stv01_subcube_lde_generalizes_bfnw_lde {p m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) (z : Fin m → ZMod p) :
    MvPolynomial.eval z (ldeH (p := p) (r := 1)
      (fun x : Fin (m * 1) → Bool => f fun i => x ⟨i.val, by omega⟩)) =
      lde (p := p) f z := by
  let toFin2 : (Fin m → Bool) ≃ (Fin m → Fin (2 ^ 1)) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
        invFun := fun u => decide (u.val = 1)
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun u => by
          rcases u with ⟨v, hv⟩
          have hcases : v = 0 ∨ v = 1 := by omega
          rcases hcases with rfl | rfl <;> rfl }
  have hfactor : ∀ (i : Fin m) (b : Bool),
      MvPolynomial.eval z (subcubeLagrangeFactor (p := p) (r := 1) i
        (if b then (⟨1, by omega⟩ : Fin (2 ^ 1)) else ⟨0, by omega⟩)) =
      selFactor (p := p) b (z i) := by
    intro i b
    dsimp only [subcubeLagrangeFactor, selFactor]
    cases b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have herase : ((Finset.univ : Finset (Fin (2 ^ 1))).erase ⟨0, by omega⟩) = {⟨1, by omega⟩} := by
          decide
        rw [herase, Finset.prod_singleton, map_mul, MvPolynomial.eval_C, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C]
        simp only [Nat.cast_zero, Nat.cast_one, zero_sub, inv_neg, inv_one]
        ring
    | true =>
        simp only [↓reduceIte]
        have herase : ((Finset.univ : Finset (Fin (2 ^ 1))).erase ⟨1, by omega⟩) = {⟨0, by omega⟩} := by
          decide
        rw [herase, Finset.prod_singleton, map_mul, MvPolynomial.eval_C, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C]
        simp only [Nat.cast_one, Nat.cast_zero, sub_zero, inv_one, one_mul]
  have hunpack : ∀ (b : Fin m → Bool) (i : Fin m),
      unpackCubeBits (toFin2 b) ⟨i.val, by omega⟩ = b i := by
    intro b i
    dsimp only [unpackCubeBits, toFin2, Equiv.piCongrRight, Equiv.coe_fn_mk,
      STV01ReedMullerLocalListDecCore.natToBits]
    simp only [one_ne_zero, ↓reduceDIte, Nat.div_one, Nat.mod_one, Fin.eta, Pi.map_apply]
    cases b i <;> decide
  dsimp only [ldeH, lde, cubeBasis]
  rw [map_sum]
  symm
  refine Fintype.sum_equiv toFin2 _ _ fun b => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  · congr 2; funext i; exact (hunpack b i).symm
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact (hfactor i (b i)).symm

end AlgebraicBridges

/-! ## Section 2: Bridges to `HardnessVsRandomnessNW`, `EasyWitnessWilliamsBridge`, and `NaturalProofsBarrier` -/

section ComplexityBridges

/-- **STV01 Range-Avoidance Bridge (`stv01_nw_prg_solves_b2_avoid_from_worst_case`):**
Worst-case `B2Circuit` hardness of `f` on `m * r` bits amplifies via `stv01_worst_to_avg_hardness_amp`
and plugs directly into `HardnessVsRandomnessNW.nw_prg_solves_b2_avoid`, producing a `d_seed`-bit
seed whose NW generator output escapes `HasB2Size _ n G_size`. -/
theorem stv01_nw_prg_solves_b2_avoid_from_worst_case
    {n G_size p m r b b_p t_gl d_seed a s : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hG : G_size ≤ 2 ^ n / (8 * n))
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (ht_gl : 2 ≤ t_gl)
    {S_des : Fin (2 ^ n) → Finset (Fin d_seed)}
    (hDes : IsNWDesign (2 ^ n) d_seed (m * b + b_p) a S_des)
    (hwrap : 4 * m * p * (2 * 2 ^ n) ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * (2 * 2 ^ n))) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * (2 * 2 ^ n)) * 2 ^ t_gl) *
      (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * (2 * 2 ^ n)) * 2 ^ t_gl) * (p - 1) +
        p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl (s + 3 * 2 ^ n * 2 ^ a)) f)
    (D_avoid : B2Circuit) (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n)
    (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : PNP.OracleCircuit.Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : PNP.OracleCircuit.Word, seed.length = 2 ^ n - 1 →
        b2TruthTableGen n G_size seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((PNP.ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    ∃ r_seed : PNP.OracleCircuit.Word, r_seed.length = d_seed ∧
      ¬ HasB2Size (PNP.ConstructiveKarpLipton.evalTable n
        (finVecToWord (nwGen S_des (stv01Enc p m r b b_p f) (wordToFinVec d_seed r_seed))))
        n G_size :=
  nw_prg_solves_b2_avoid hn hG hDes
    (stv01_worst_to_avg_hardness_amp hm hr hb hbp hp_r (Nat.mul_pos (by omega) Nat.one_le_two_pow)
      ht_gl hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard)
    D_avoid hDwf hDvc hDsz hDsound hDdense

/-- **Easy-Witness and Williams Bridge (`stv01_worst_case_hardness_meets_ikw_and_williams`):**
Pairs the Impagliazzo–Kabanets–Wigderson easy-witness dichotomy (`ikw_easy_witness_dichotomy`)
and unconditional non-easy-witness hard-table refutation (`hard_table_verifier_forces_no_easy_witness`)
with STV01's worst-case-to-PRG derandomization (`stv01_worst_case_lb_implies_prg`). -/
theorem stv01_worst_case_hardness_meets_ikw_and_williams
    (V : SuccinctTableVerifier) (S_ew : ℕ → ℕ) (hSew : ∃ n : ℕ, S_ew n + 1 ≤ 2 ^ n)
    {p m r b b_p t_gl m_out d_seed a s invEps : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hm_out : 1 ≤ m_out) (hinvEps : 1 ≤ invEps) (ht_gl : 2 ≤ t_gl)
    {S_des : Fin m_out → Finset (Fin d_seed)} (hDes : IsNWDesign m_out d_seed (m * b + b_p) a S_des)
    (hwrap : 4 * m * p * (invEps * m_out) ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * (invEps * m_out))) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) *
      (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) * (p - 1) +
        p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl (s + 3 * m_out * 2 ^ a)) f) :
    (¬ HasEasyWitnesses (hardTableVerifier S_ew) S_ew) ∧
    ((∃ x : PNP.OracleCircuit.Word, (∃ W : PNP.OracleCircuit.Word, AcceptsTable V x W = true) ∧
      ∀ C : PNP.OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (PNP.OracleCircuit.encode C).length ≤ S_ew x.length →
          AcceptsTable V x (PNP.ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
      (∀ x : PNP.OracleCircuit.Word, (∃ W : PNP.OracleCircuit.Word, AcceptsTable V x W = true) ↔
        ∃ xs ∈ PNP.ConstructiveKarpLipton.wordsUpTo (S_ew x.length),
          ∃ C : PNP.OracleCircuit.Circuit,
            PNP.OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
            ∀ q ∈ PNP.ConstructiveKarpLipton.wordsOfLen x.length,
              V.check x q (PNP.ConstructiveKarpLipton.evalPure C) = true)) ∧
    FoolsB2Circuits d_seed m_out (nwGen S_des (stv01Enc p m r b b_p f)) s invEps :=
  ⟨hard_table_verifier_forces_no_easy_witness S_ew hSew,
   ikw_easy_witness_dichotomy V S_ew,
   stv01_worst_case_lb_implies_prg hm hr hb hbp hp_r hm_out hinvEps ht_gl hDes
     hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard⟩

/-- **Natural-Proofs Barrier Bridge (`stv01_prg_coexists_with_natural_proofs_barrier`):**
Unites the Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`)
against constructive large useful truth-table properties with STV01's worst-case-to-average-case
hardness amplification (`stv01_worst_to_avg_hardness_amp`). -/
theorem stv01_prg_coexists_with_natural_proofs_barrier
    {S_prf invDenom : ℕ → ℕ} (F : PRFEnsemble S_prf) (hSec : PRFSecure F invDenom)
    (P : TruthTableProperty)
    {p m r b b_p t_gl invEps S_avg : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hinvEps : 1 ≤ invEps) (ht_gl : 2 ≤ t_gl)
    (hwrap : 4 * m * p * invEps ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * invEps)) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * invEps) * 2 ^ t_gl) * (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * invEps) * 2 ^ t_gl) * (p - 1) + p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤
      p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl S_avg) f) :
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S_prf) ∧
    IsAvgCaseHardB2 (m * b + b_p) S_avg invEps (stv01Enc p m r b b_p f) :=
  ⟨razborov_rudich_natural_proofs_barrier F hSec P,
   stv01_worst_to_avg_hardness_amp hm hr hb hbp hp_r hinvEps ht_gl hwrap hgl_t
     hd_lt hk hD_thr hLp hfield hHard⟩

end ComplexityBridges

/-! ## Section 3: Capstone STV01 List-Decoding PRG Atlas Theorem -/

section CapstoneAtlas

/-- **Capstone Theorem (`list_decoding_prg_stv01_atlas`):**
Unites all four pillars of Sudan–Trevisan–Vadhan (2001):
1. **Pillar I (Reed–Solomon Sudan & Johnson List Decoding):** Sudan's square-root and Johnson's
   combinatorial list-size bounds over any finite field `F`.
2. **Pillar II (Reed–Muller Local List Decoding & BFNW Generalization):** STV01 local list
   decoding with single-point advice `(x₀, s, p(x₀))` and exact `r = 1` equivalence between
   `ldeH` and `BFNWLowDegreeExtensionCore.lde`.
3. **Pillar III (Worst-Case to Average-Case Amplification Without the XOR Lemma & Linear-Seed PRGs):**
   Bertrand prime existence, worst-case to `(1/2 + ε)`-average-case amplification via
   Reed–Muller ∘ Hadamard + Goldreich–Levin + `B2Circuit` compilation, promise-`BPP` circuit
   derandomization, and `O(ℓ)`-seed NW PRGs via `exists_linear_seed_nwDesign`.
4. **Pillar IV (Complexity-Theoretic Bridges):** Schwartz–Zippel distance on `zmodGrid`,
   Impagliazzo–Kabanets–Wigderson easy-witness dichotomy, and Razborov–Rudich natural-proofs
   barrier. -/
theorem list_decoding_prg_stv01_atlas :
    -- Pillar I: Sudan and Johnson Reed–Solomon list-size bounds over any field.
    (∀ {F : Type} [Field F] [DecidableEq F] (S : Finset F) (r : F → F) {d t : ℕ},
      1 ≤ d → 2 * d * S.card < t ^ 2 → ∀ L : Finset (Polynomial F),
        (∀ g ∈ L, g.natDegree ≤ d ∧ t ≤ rsAgreeCount S r g) →
          L.card ≤ Nat.sqrt (2 * d * S.card) / d ∧
          d * L.card ^ 2 ≤ 2 * S.card ∧
          L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)) ∧
    -- Pillar II: STV01 Reed–Muller local list decoding & BFNW `r = 1` identity.
    ((∀ {p m d invEps : ℕ} [Fact p.Prime],
      1 ≤ d → d + 1 < p →
      ∀ (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p)),
        p_poly.totalDegree ≤ d →
        0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card →
        p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card →
        2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p →
        Nat.sqrt (2 * d * p) / d < p →
        8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1) →
        ∃ dec : STV01OracleDecoder p m d (Nat.sqrt (2 * d * p)) (2 * (m * Nat.clog 2 p + 1)),
          dec.s ≠ 0 ∧ ∀ x : Fin m → ZMod p, dec.eval r x = MvPolynomial.eval x p_poly) ∧
     (∀ {p m : ℕ} [Fact p.Prime] (f : (Fin m → Bool) → Bool) (z : Fin m → ZMod p),
        MvPolynomial.eval z (ldeH (p := p) (r := 1)
          (fun x : Fin (m * 1) → Bool => f fun i => x ⟨i.val, by omega⟩)) = lde (p := p) f z)) ∧
    -- Pillar III: Bertrand prime construction & linear-seed STV01 PRG from worst-case hardness.
    ((∀ m r invEps t_gl : ℕ,
      let d := m * (2 ^ r - 1)
      let k := 2 * (m * r + 1)
      let E := 4 * (2 * invEps) * 2 ^ t_gl
      let B := max (2 ^ r) (max (k + 1) (512 * (d + 1) ^ 3 * (E + 1) ^ 2))
      ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ p ≤ 2 * B ∧
        2 ^ r ≤ p ∧ d + 1 < p ∧ k < p ∧
        2 * E * (Nat.sqrt (2 * d * p) + 1) ≤ p ∧
        Nat.sqrt (2 * d * p) / d < p ∧
        8 * (d + 1) * (4 * E * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1)) ∧
     (∀ {p m r b b_p t_gl m_out a C s invEps : ℕ} [Fact p.Prime],
        1 ≤ m → 1 ≤ r → 1 ≤ b → p ≤ 2 ^ b_p → 2 ^ r ≤ p → 1 ≤ m_out → 1 ≤ invEps → 2 ≤ t_gl →
        a + 1 ≤ m * b + b_p → m * b + b_p ≤ C * (a + 1) → m_out < 2 ^ (a + 1) →
        4 * m * p * (invEps * m_out) ≤ 2 ^ b →
        2 * b_p * (2 * (2 * (invEps * m_out))) ^ 2 ≤ 4 * (2 ^ t_gl - 1) →
        m * (2 ^ r - 1) + 1 < p → 2 * (m * r + 1) < p →
        2 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) *
          (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p →
        Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p →
        8 * (m * (2 ^ r - 1) + 1) *
          (4 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) * (p - 1) +
            p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1) →
        ∀ {f : (Fin (m * r) → Bool) → Bool},
          IsWorstCaseHardB2 (m * r)
            (stv01ReconstructionBound m r p (m * (2 ^ r - 1))
              (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) (2 * (m * r + 1)) b b_p t_gl
              (s + 3 * m_out * 2 ^ a)) f →
          let d_seed := (2 * 4 ^ C + 1) * (a + 1)
          d_seed ≤ (2 * 4 ^ C + 1) * (m * b + b_p) ∧
          ∃ G : (Fin d_seed → Bool) → (Fin m_out → Bool),
            FoolsB2Circuits d_seed m_out G s invEps)) ∧
    -- Pillar IV: Schwartz–Zippel, Easy-Witness, and Natural-Proofs bridges.
    ((∀ {p m d : ℕ} [Fact p.Prime] {p₁ p₂ : MvPolynomial (Fin m) (ZMod p)},
        p₁ ≠ p₂ → p₁.totalDegree ≤ d → p₂.totalDegree ≤ d →
        (gridZeros (p₁ - p₂) (zmodGrid p)).card ≤ d * p ^ (m - 1)) ∧
     (∀ (S_ew : ℕ → ℕ), (∃ n : ℕ, S_ew n + 1 ≤ 2 ^ n) →
        ¬ HasEasyWitnesses (hardTableVerifier S_ew) S_ew) ∧
     (∀ {S_prf invDenom : ℕ → ℕ} (F : PRFEnsemble S_prf), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S_prf))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro F _ _ S r d t hd ht L hL
    have hs := sudan_list_size_sqrt_bound S r hd ht L hL
    have hj := johnson_list_size_bound S r (by nlinarith : d * S.card < t ^ 2) L hL
    exact ⟨hs.1, hs.2, hj⟩
  · intro p m d invEps _ hd hlt r p_poly hdeg hpos hdens hD hLp hfield
    obtain ⟨dec, hs, _, _, hall⟩ :=
      stv01_reed_muller_local_list_decoding_theorem hd hlt r p_poly hdeg hpos hdens hD hLp hfield
    exact ⟨dec, hs, hall⟩
  · intro p m _ f z
    exact stv01_subcube_lde_generalizes_bfnw_lde f z
  · exact stv01_exists_valid_prime
  · intro p m r b b_p t_gl m_out a C s invEps _ hm hr hb hbp hp_r hm_out hinvEps ht_gl
      ha_le hC_le hm_lt hwrap hgl_t hd_lt hk hD_thr hLp hfield f hHard
    exact stv01_exp_circuit_lb_implies_prg hm hr hb hbp hp_r hm_out hinvEps ht_gl
      ha_le hC_le hm_lt hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard
  · intro p m d _ p₁ p₂ hne hd₁ hd₂
    exact (stv01_reed_muller_distance_via_schwartz_zippel hne hd₁ hd₂).2
  · exact hard_table_verifier_forces_no_easy_witness
  · intro S_prf invDenom F hSec P
    exact razborov_rudich_natural_proofs_barrier F hSec P

end CapstoneAtlas

end PNP.ListDecodingPRGSTV01Atlas
