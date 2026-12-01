/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderNWGeneratorTauCore
import PNP.AlekhnovichRazborovExpanderPC

/-!
# Algebraic Proof-Complexity Generator Lower Bounds & Phase Transitions (`PC_F`, `PCR_F`, `NS_F`)

Establishes unconditional exponential (`2^{Ω(n)}`) degree and monomial-size lower bounds in
Polynomial Calculus (`PC_F`), Polynomial Calculus Resolution (`PCR_F`), and Algebraic
Nullstellensatz (`AlgNS_F`) for explicit linear-size expander Nisan–Wigderson (`NW`) generator
tautologies `τ(G)_b`, together with the exact characteristic-`2` phase transition
(Alekhnovich–Ben-Sasson–Razborov–Wigderson, *FOCS 2000* / *SIAM J. Comput.* 34(1):67–88, 2004,
`doi:10.1137/S0097539701389944`; Impagliazzo–Pudlák–Sgall, *Comput. Complex.* 8(2):127–144,
1999; Razborov, *Ann. Math.* 181(2):415–472, 2015, `doi:10.4007/annals.2015.181.2.1`):

1. **Bounded-Weight `cosetROp` Degree Engine & Pure-Circuit Tseitin Lift (`Section 1`):**
   - Generalizes `pc_deg_lb_of_groupAlg_R` to `pc_deg_lb_of_groupAlg_R_wt` for group-algebra
     idempotent maps of column weight `≤ W₀`.
   - Defines `evalAlgPureList`, proving generic gate idempotence (`evalAlgPureList_idemp`),
     exact column-support localization (`evalAlgPureList_supportOn`), partition-of-unity collapse
     (`evalAlgPureList_partition`), and automatic annihilation of all Tseitin `gatesCNF` clauses
     (`gatesCNF_eval₂_eq_zero`).

2. **Characteristic-`2` Phase Transition on `abrwLinearPCGen` (`Section 2`):**
   - For `(2 : F) ≠ 0`, proves `Ω(n)` degree and `2^{Ω(n)}` monomial-size lower bounds and
     `HardFor` across `PC_F`, `PCR_F`, and `AlgNS_F`.
   - For `(2 : F) = 0`, constructs an explicit `O(n)`-size `PC_F` (and `PCR_F`) refutation via
     `xor2Gates` linear elimination and `f2_inconsistent_has_dual_cert`, yielding
     `PolyBoundedOn` and `abrwLinearPCGen_char_two_phase_transition`.

The characteristic-`≠ 3` (`nwMod3MaskedGen`) and universal all-field (`nwAllFieldGen`) extensions
live in the companion module `PNP.ABRWAllFieldGeneratorLowerBound`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABRWAlgebraicGeneratorLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finsetElems finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec
  wordToFinVec_finVecToWord mem_finsetElems nodup_length_le_of_subset)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.DAGResolutionWidthSize (xorList)
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore
open PNP.ExpanderNWGeneratorTauCore
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff
open PNP.AlgebraicProofSimulations
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC

/-! ## Section 1: Bounded-Weight `cosetROp` Degree Engine & Pure-Circuit Tseitin Lift -/

private theorem zmodWt_split_first {q n k : Nat} {u : Fin n → ZMod q}
    (hwt : zmodWt u = k + 1) :
    ∃ j : Fin n, u j ≠ 0 ∧ ∃ u' : Fin n → ZMod q,
      u = zmodUnitVec j (u j) + u' ∧ zmodWt u' = k := by
  have hne_s : (Finset.univ.filter fun j : Fin n => u j ≠ 0).Nonempty := by
    rw [← Finset.card_pos]
    change 0 < zmodWt u
    omega
  obtain ⟨j, hj⟩ := hne_s
  have hj_nz : u j ≠ 0 := (Finset.mem_filter.mp hj).2
  let u' : Fin n → ZMod q := fun i => if i = j then 0 else u i
  refine ⟨j, hj_nz, u', ?_, ?_⟩
  · funext i
    by_cases hij : i = j
    · subst hij; simp [u', zmodUnitVec]
    · simp [u', zmodUnitVec, hij]
  · have hfilt : (Finset.univ.filter fun i : Fin n => u' i ≠ 0) =
        (Finset.univ.filter fun i : Fin n => u i ≠ 0).erase j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
      constructor
      · intro h
        by_cases hij : i = j
        · simp [hij] at h
        · exact ⟨hij, by simpa [hij] using h⟩
      · rintro ⟨hij, hi⟩
        simpa [hij] using hi
    dsimp only [zmodWt]
    rw [hfilt, Finset.card_erase_of_mem hj]
    change zmodWt u - 1 = k
    omega

/-- **Bounded-Weight Basis Multiplication Invariance (`cosetROp_mul_basis_wt`):**
if `cosetROp M b ζPow K g = 0` with `algSupportWtLe D g` and `D + k < K`, then multiplying by
any `ZModGroupAlg.basis u` of Hamming weight `zmodWt u ≤ k` stays annihilated by `cosetROp`. -/
theorem cosetROp_mul_basis_wt {K_alg : Type} [CommRing K_alg] {q m n r K D : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) :
    ∀ (k : Nat) (u : Fin n → ZMod q) (g : ZModGroupAlg K_alg q n),
      zmodWt u ≤ k →
      ZModGroupAlg.algSupportWtLe D g →
      D + k < K →
      cosetROp M b ζPow K g = 0 →
      cosetROp M b ζPow K (ZModGroupAlg.basis u * g) = 0
  | 0, u, g, hu, _, _, hRg0 => by
      have hu0 : zmodWt u = 0 := Nat.eq_zero_of_le_zero hu
      have hz : u = 0 := by
        funext j
        by_contra hj
        have hpos : 0 < (Finset.univ.filter fun i : Fin n => u i ≠ 0).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        change 0 < zmodWt u at hpos
        omega
      subst hz
      rw [ZModGroupAlg.basis_zero, one_mul]
      exact hRg0
  | k + 1, u, g, hu, hg, hDk, hRg0 => by
      by_cases hle : zmodWt u ≤ k
      · exact cosetROp_mul_basis_wt M hexp b hζ_add hK1 h3K k u g hle hg (by omega) hRg0
      · have heq : zmodWt u = k + 1 := by omega
        obtain ⟨j, _, u', hu_eq, hu'⟩ := zmodWt_split_first heq
        have hsub0 : cosetROp M b ζPow K (ZModGroupAlg.basis u' * g) = 0 :=
          cosetROp_mul_basis_wt M hexp b hζ_add hK1 h3K k u' g (le_of_eq hu') hg (by omega) hRg0
        have hsub_wt : ZModGroupAlg.algSupportWtLe (D + k) (ZModGroupAlg.basis u' * g) := by
          rw [Nat.add_comm D k]
          exact ZModGroupAlg.algSupportWtLe_mul
            (ZModGroupAlg.algSupportWtLe_basis (le_of_eq hu')) hg
        have hstep := cosetROp_mul_gen M hexp b hζ_add hK1 h3K
          (by omega : D + k + 1 < K) j (u j) hsub_wt
        rw [hsub0, mul_zero, cosetROp_zero] at hstep
        rw [hu_eq, ← ZModGroupAlg.basis_mul_basis, mul_assoc]
        exact hstep.symm

/-- Weight scaling under `MvPolynomial.eval₂Hom` when each variable maps into `algSupportWtLe W₀`:
every polynomial `p` of `polyDeg p ≤ D` evaluates to `algSupportWtLe (W₀ * D)`. -/
theorem algSupportWtLe_eval₂_wt {N W₀ : Nat} {F K_alg : Type} [CommRing F] [CommRing K_alg]
    {q n : Nat} [NeZero q] (embF : F →+* K_alg) (gen : Fin N → ZModGroupAlg K_alg q n)
    (hgen : ∀ i : Fin N, ZModGroupAlg.algSupportWtLe W₀ (gen i))
    (p : MvPolynomial (Fin N) F) {D : Nat} (hp : polyDeg p ≤ D) :
    ZModGroupAlg.algSupportWtLe (W₀ * D)
      (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen p) := by
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
  have hsum : Φ p = ∑ μ ∈ p.support, Φ (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [hsum]
  have hfin_sum : ∀ (s : Finset (Fin N →₀ Nat)),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ D) →
      ZModGroupAlg.algSupportWtLe (W₀ * D)
        (∑ μ ∈ s, Φ (MvPolynomial.monomial μ (p.coeff μ))) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => intro _; rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero (W₀ * D)
    | @insert μ t hμ ih =>
        intro hbd
        rw [Finset.sum_insert hμ]
        refine ZModGroupAlg.algSupportWtLe_add ?_
          (ih fun ν hν => hbd ν (Finset.mem_insert_of_mem hν))
        have hμD : μ.sum (fun _ e => e) ≤ D := hbd μ (Finset.mem_insert_self μ t)
        dsimp only [Φ]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          ZModGroupAlg.ofScalar_mul_eq_smul, Finsupp.prod, map_prod]
        have hsum_mul : (∑ i ∈ μ.support, μ i * W₀) ≤ W₀ * D := by
          rw [← Finset.sum_mul, Nat.mul_comm]
          exact Nat.mul_le_mul_left W₀ hμD
        refine ZModGroupAlg.algSupportWtLe_smul (embF (p.coeff μ))
          (ZModGroupAlg.algSupportWtLe_mono hsum_mul ?_)
        change ZModGroupAlg.algSupportWtLe (∑ i ∈ μ.support, μ i * W₀)
          (∏ i ∈ μ.support, MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
            (MvPolynomial.X i ^ μ i))
        have hprod : ∀ (u : Finset (Fin N)),
            ZModGroupAlg.algSupportWtLe (∑ i ∈ u, μ i * W₀) (∏ i ∈ u, (gen i) ^ μ i) := by
          intro u
          induction u using Finset.induction with
          | empty =>
              rw [Finset.sum_empty, Finset.prod_empty]; exact ZModGroupAlg.algSupportWtLe_one 0
          | @insert i u' hi ihu =>
              rw [Finset.sum_insert hi, Finset.prod_insert hi]
              exact ZModGroupAlg.algSupportWtLe_mul (ZModGroupAlg.algSupportWtLe_pow (hgen i) (μ i))
                ihu
        simpa only [map_pow, MvPolynomial.eval₂Hom_X'] using hprod μ.support
  refine hfin_sum p.support fun μ hμ => ?_
  exact Nat.le_trans (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hμ) hp

/-- **Bounded-Weight Group-Algebra `R`-Operator `PC` Degree Lower-Bound Engine
(`pc_deg_lb_of_groupAlg_R_wt`):**
generalizes `pc_deg_lb_of_groupAlg_R` to arbitrary idempotent generators `gen v` of support
weight `≤ W₀` whenever `W₀ * D_Z + W₀ < K` and `3 * K ≤ r`. -/
theorem pc_deg_lb_of_groupAlg_R_wt {F K_alg : Type} [CommRing F] [CommRing K_alg] [Nontrivial K_alg]
    {q m n N r K W₀ D_Z : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ0 : ζPow 0 = 1) (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hWD : W₀ * D_Z + W₀ < K)
    (embF : F →+* K_alg)
    (gen : Fin N → ZModGroupAlg K_alg q n)
    (hgen_wt : ∀ v : Fin N, ZModGroupAlg.algSupportWtLe W₀ (gen v))
    (hgen_idemp : ∀ v : Fin N, gen v ^ 2 = gen v)
    {axioms : List (MvPolynomial (Fin N) F)}
    (hax_zero : ∀ ax ∈ axioms,
      cosetROp M b ζPow K
        (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen ax) = 0)
    (π : PCProof F axioms) :
    D_Z < π.deg := by
  by_contra hle_not
  have hdeg_le : π.deg ≤ D_Z := Nat.le_of_not_gt hle_not
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
  have hmul_gen_zero : ∀ (v : Fin N) (g : ZModGroupAlg K_alg q n),
      ZModGroupAlg.algSupportWtLe (W₀ * D_Z) g →
      cosetROp M b ζPow K g = 0 →
      cosetROp M b ζPow K (gen v * g) = 0 := by
    intro v g hg_wt hRg0
    conv_lhs => rw [ZModGroupAlg.as_sum_basis (gen v), Finset.sum_mul]
    have hlin_s : ∀ S_set : Finset (Fin n → ZMod q),
        cosetROp M b ζPow K
          (∑ u ∈ S_set, ((gen v).coeff u • ZModGroupAlg.basis u) * g) = 0 := by
      intro S_set
      classical
      induction S_set using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact cosetROp_zero M b ζPow K
      | @insert u S' hu ih =>
          rw [Finset.sum_insert hu, cosetROp_add, ih, add_zero,
            ZModGroupAlg.smul_mul_assoc_alg, cosetROp_smul]
          by_cases hcu : (gen v).coeff u = 0
          · rw [hcu, zero_smul]
          · rw [cosetROp_mul_basis_wt M hexp b hζ_add hK1 h3K W₀ u g (hgen_wt v u hcu)
              hg_wt hWD hRg0, smul_zero]
    exact hlin_s Finset.univ
  have hall_lines_deg : ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ D_Z := by
    intro p hp
    have hm : polyDeg p ∈ (pcLines axioms π.steps).map polyDeg := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hle_fold : ∀ (xs : List Nat) (a : Nat),
        polyDeg p ∈ xs → polyDeg p ≤ xs.foldl max a := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
          intro a hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hge : ∀ (ys : List Nat) (b : Nat), b ≤ ys.foldl max b := by
              intro ys; induction ys with
              | nil => intro b; exact le_refl b
              | cons y ys' ihy => intro b; exact le_trans (le_max_left b y) (ihy (max b y))
            exact le_trans (le_max_right a (polyDeg p)) (hge rest _)
          · exact ih (max a x) htl
    exact Nat.le_trans (hle_fold _ 0 hm) hdeg_le
  have hall_zero : ∀ (ss : List (PCStep F N)) (acc : List (MvPolynomial (Fin N) F)),
      (∀ p ∈ acc, polyDeg p ≤ D_Z ∧ cosetROp M b ζPow K (Φ p) = 0) →
      (∀ p ∈ pcLinesAux axioms acc ss, polyDeg p ≤ D_Z) →
      ∀ p ∈ pcLinesAux axioms acc ss, cosetROp M b ζPow K (Φ p) = 0 := by
    intro ss
    induction ss with
    | nil => intro acc hacc _ p hp; exact (hacc p hp).2
    | cons s rest ih =>
        intro acc hacc hall_d p hp
        let p_new := pcEvalStep axioms acc s
        have hp_mem : p_new ∈ pcLinesAux axioms acc (s :: rest) :=
          pcLinesAux_prefix_mem axioms (acc ++ [p_new]) rest p_new (by simp)
        have hp_deg : polyDeg p_new ≤ D_Z := hall_d p_new hp_mem
        have hp_R0 : cosetROp M b ζPow K (Φ p_new) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [p_new, pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hax_zero axioms[j] (List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
                exact cosetROp_zero M b ζPow K
          | boolStep v =>
              dsimp only [p_new, pcEvalStep]
              have hΦ0 : Φ (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 0 := by
                dsimp only [Φ]
                rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', hgen_idemp v, sub_self]
              rw [hΦ0]; exact cosetROp_zero M b ζPow K
          | lincomb a₁ i₁ a₂ i₂ =>
              dsimp only [p_new, pcEvalStep]
              have hsmul : ∀ (a : F) (idx : Nat),
                  cosetROp M b ζPow K (Φ (a • acc.getD idx 0)) = 0 := by
                intro a idx
                rw [MvPolynomial.smul_eq_C_mul, map_mul, show Φ (MvPolynomial.C a) =
                  ZModGroupAlg.ofScalar K_alg q n (embF a) by simp [Φ],
                  ZModGroupAlg.ofScalar_mul_eq_smul, cosetROp_smul]
                by_cases hlt : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
                    (hacc acc[idx] (List.getElem_mem hlt)).2, smul_zero]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                    Option.getD_none, map_zero, cosetROp_zero, smul_zero]
              rw [map_add, cosetROp_add, hsmul a₁ i₁, hsmul a₂ i₂, add_zero]
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep]
              by_cases hlt : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                obtain ⟨hd_idx, hR_idx⟩ := hacc acc[idx] (List.getElem_mem hlt)
                have hwt_idx : ZModGroupAlg.algSupportWtLe (W₀ * D_Z) (Φ acc[idx]) :=
                  algSupportWtLe_eval₂_wt embF gen hgen_wt acc[idx] hd_idx
                dsimp only [Φ] at hwt_idx hR_idx ⊢
                rw [map_mul, MvPolynomial.eval₂Hom_X']
                exact hmul_gen_zero v _ hwt_idx hR_idx
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                  Option.getD_none, mul_zero, map_zero]
                exact cosetROp_zero M b ζPow K
        refine ih (acc ++ [p_new]) (fun q hq => ?_) hall_d p hp
        rcases List.mem_append.mp hq with hq0 | hq1
        · exact hacc q hq0
        · rw [List.mem_singleton.mp hq1]; exact ⟨hp_deg, hp_R0⟩
  have h1_mem : (1 : MvPolynomial (Fin N) F) ∈ pcLines axioms π.steps := by
    have hgl := π.last_one
    cases hls : pcLines axioms π.steps with
    | nil => rw [hls] at hgl; simp at hgl
    | cons x xs =>
        have hlast_mem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ x :: xs :=
          List.getLast_mem (List.cons_ne_nil x xs)
        rw [hls, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hgl
        rw [Option.some.inj hgl] at hlast_mem
        exact hlast_mem
  have hR1_zero : cosetROp M b ζPow K (Φ 1) = 0 :=
    hall_zero π.steps [] (fun _ h => nomatch h) hall_lines_deg 1 h1_mem
  have hΦ1 : Φ 1 = 1 := map_one Φ
  rw [hΦ1, cosetROp_one M hexp b hζ0 hK1 (by omega)] at hR1_zero
  have h1_ne_0 : (1 : ZModGroupAlg K_alg q n) ≠ 0 := by
    intro heq
    have hc := congrArg (fun x => x.coeff 0) heq
    simp at hc
  exact h1_ne_0 hR1_zero

/-! ### Pure-Circuit Commutative-Ring Evaluator, Support Tracking, & Partition Collapse -/

/-- Ring semantics of a single gate given input reader `X` and predecessor reader `P`
(oracle gates default to `0`). -/
def gateAlgSem {R : Type} [CommRing R] (X P : Nat → R) : OracleCircuit.Gate → R
  | .falsum => 0
  | .verum => 1
  | .input i => X i
  | .neg a => 1 - P a
  | .conj a b => P a * P b
  | .oracle _ => 0

/-- Sequential commutative-ring evaluation of a list of gates extending accumulator `acc`. -/
def evalAlgPureList (R : Type) [CommRing R] (inVal : Nat → R) :
    List OracleCircuit.Gate → List R → List R
  | [], acc => acc
  | g :: gs, acc =>
      evalAlgPureList R inVal gs
        (acc ++ [gateAlgSem inVal (fun idx => acc.getD idx 0) g])

/-- `evalAlgPureList` appends one entry per gate. -/
@[simp] theorem evalAlgPureList_length (R : Type) [CommRing R] (inVal : Nat → R)
    (gs : List OracleCircuit.Gate) (acc : List R) :
    (evalAlgPureList R inVal gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalAlgPureList]
  | cons g gs ih =>
      rw [evalAlgPureList, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Composition of `evalAlgPureList` over appended gate lists. -/
theorem evalAlgPureList_append (R : Type) [CommRing R] (inVal : Nat → R)
    (gs₁ gs₂ : List OracleCircuit.Gate) (acc : List R) :
    evalAlgPureList R inVal (gs₁ ++ gs₂) acc =
      evalAlgPureList R inVal gs₂ (evalAlgPureList R inVal gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- Prefix entries of `acc` are unchanged by `evalAlgPureList`. -/
theorem evalAlgPureList_getD_lt (R : Type) [CommRing R] (inVal : Nat → R)
    (gs : List OracleCircuit.Gate) (acc : List R) {k : Nat} (hk : k < acc.length) :
    (evalAlgPureList R inVal gs acc).getD k 0 = acc.getD k 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hk1 : k < (acc ++ [gateAlgSem inVal (fun idx => acc.getD idx 0) g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalAlgPureList, ih _ hk1, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

/-- Gate-by-gate consistency of `evalAlgPureList`: entry `acc.length + q` equals `gateAlgSem`
evaluated on the full output vector (with predecessor indices `< acc.length + q`). -/
theorem evalAlgPureList_consistent (R : Type) [CommRing R] (inVal : Nat → R)
    (gs : List OracleCircuit.Gate) (acc : List R) :
    ∀ (q : Nat) (hq : q < gs.length),
      (evalAlgPureList R inVal gs acc).getD (acc.length + q) 0 =
        gateAlgSem inVal
          (fun i => if i < acc.length + q then
            (evalAlgPureList R inVal gs acc).getD i 0 else 0)
          (gs[q]'hq) := by
  induction gs generalizing acc with
  | nil => intro q hq; exact absurd hq (Nat.not_lt_zero _)
  | cons g gs ih =>
      intro q hq
      let v := gateAlgSem inVal (fun idx => acc.getD idx 0) g
      let acc' := acc ++ [v]
      have hlen' : acc'.length = acc.length + 1 := by simp [acc']
      have hpre : ∀ (v' : R) (i : Nat), i < acc.length →
          (evalAlgPureList R inVal gs (acc ++ [v'])).getD i 0 = acc.getD i 0 := fun v' i hi => by
        rw [evalAlgPureList_getD_lt R inVal gs (acc ++ [v']) (by rw [List.length_append]; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          ← List.getD_eq_getElem?_getD]
      cases q with
      | zero =>
          dsimp only [evalAlgPureList]
          rw [Nat.add_zero]
          have hget : (evalAlgPureList R inVal gs acc').getD acc.length 0 = v := by
            rw [evalAlgPureList_getD_lt R inVal gs acc' (by rw [hlen']; omega)]
            simp only [acc', List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          rw [hget]
          dsimp only [v]
          cases hg : g with
          | falsum => rfl
          | verum => rfl
          | input idx => rfl
          | oracle _ => rfl
          | neg a =>
              dsimp only [List.getElem_cons_zero, gateAlgSem]
              by_cases ha : a < acc.length
              · simp only [ha, ↓reduceIte, hpre _ a ha]
              · simp only [ha, ↓reduceIte]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
                  Option.getD_none]
          | conj a b =>
              dsimp only [List.getElem_cons_zero, gateAlgSem]
              by_cases ha : a < acc.length <;> by_cases hb : b < acc.length
              · simp only [ha, hb, ↓reduceIte]
                have ha' := hpre (acc.getD a 0 * acc.getD b 0) a ha
                have hb' := hpre (acc.getD a 0 * acc.getD b 0) b hb
                rw [ha', hb']
              · simp only [ha, hb, ↓reduceIte]
                have hzb : acc.getD b 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hb),
                    Option.getD_none]
                rw [hzb, mul_zero, mul_zero]
              · simp only [ha, hb, ↓reduceIte]
                have hza : acc.getD a 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
                    Option.getD_none]
                rw [hza, zero_mul, zero_mul]
              · simp only [ha, hb, ↓reduceIte]
                have hza : acc.getD a 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
                    Option.getD_none]
                have hzb : acc.getD b 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hb),
                    Option.getD_none]
                rw [hza, hzb, mul_zero]
      | succ q' =>
          have hq' : q' < gs.length := Nat.lt_of_succ_lt_succ hq
          have ih' := ih acc' q' hq'
          rw [hlen', show acc.length + 1 + q' = acc.length + (q' + 1) from by omega] at ih'
          exact ih'

private theorem idemp_one_sub {R : Type} [CommRing R] {x : R} (hx : x ^ 2 = x) :
    (1 - x) ^ 2 = 1 - x := by
  calc (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 := by ring
    _ = 1 - 2 * x + x := by rw [hx]
    _ = 1 - x := by ring

private theorem idemp_mul {R : Type} [CommRing R] {x y : R} (hx : x ^ 2 = x) (hy : y ^ 2 = y) :
    (x * y) ^ 2 = x * y := by
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
    _ = x * y := by rw [hx, hy]

/-- Every entry produced by `evalAlgPureList` is idempotent (`x ^ 2 = x`) whenever `acc` and
`inVal` are idempotent. -/
theorem evalAlgPureList_idemp (R : Type) [CommRing R] (inVal : Nat → R)
    (hin : ∀ i, (inVal i) ^ 2 = inVal i) (gs : List OracleCircuit.Gate) (acc : List R)
    (hacc : ∀ p ∈ acc, p ^ 2 = p) :
    ∀ p ∈ evalAlgPureList R inVal gs acc, p ^ 2 = p := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
      refine ih _ fun p hp => ?_
      rcases List.mem_append.mp hp with h1 | h2
      · exact hacc p h1
      · rw [List.mem_singleton.mp h2]
        have hget : ∀ idx, (acc.getD idx 0) ^ 2 = acc.getD idx 0 := fun idx => by
          by_cases hi : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hacc _ (List.getElem_mem hi)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none]
            ring
        cases g with
        | falsum => simp [gateAlgSem]
        | verum => simp [gateAlgSem]
        | input idx => exact hin idx
        | neg a => exact idemp_one_sub (hget a)
        | conj a b => exact idemp_mul (hget a) (hget b)
        | oracle _ => simp [gateAlgSem]

/-- Relocating a valid, pure gate list shifts accumulator indexing transparently in
`evalAlgPureList`, computing `acc ++ evalAlgPureList R (inVal ∘ w) gs []`. -/
theorem evalAlgPureList_reloc (R : Type) [CommRing R] (inVal : Nat → R)
    (w : Nat → Nat) (C_inLen base : Nat) (gs : List OracleCircuit.Gate)
    (hwf : ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid C_inLen i = true)
    (hpure : ∀ g ∈ gs, isPureGate g = true)
    (acc : List R) (hbase : acc.length = base) :
    evalAlgPureList R inVal (gs.map (relocGate w base)) acc =
      acc ++ evalAlgPureList R (inVal ∘ w) gs [] := by
  suffices hgen : ∀ (pref : List OracleCircuit.Gate) (suf : List OracleCircuit.Gate)
      (cur : List R),
      gs = pref ++ suf →
      cur = acc ++ evalAlgPureList R (inVal ∘ w) pref [] →
      evalAlgPureList R inVal (suf.map (relocGate w base)) cur =
        acc ++ evalAlgPureList R (inVal ∘ w) (pref ++ suf) [] from
    hgen [] gs acc rfl (by simp [evalAlgPureList])
  intro pref suf
  induction suf generalizing pref with
  | nil =>
      intro cur _ hcur
      rw [List.append_nil] at *
      exact hcur
  | cons g gs' ih =>
      intro cur hgs hcur
      have hk_lt : pref.length < gs.length := by rw [hgs, List.length_append, List.length_cons]; omega
      have hgk : gs[pref.length]'hk_lt = g := by
        let xs := pref ++ g :: gs'
        have h1 : xs[pref.length]'(by dsimp only [xs]; simp) = g := by dsimp only [xs]; simp
        rw [← h1]
        congr 1
      have hvalid := hwf pref.length hk_lt
      rw [hgk] at hvalid
      have hp_g := hpure g (by rw [hgs]; simp)
      have hc_eq : cur = acc ++ evalAlgPureList R (inVal ∘ w) pref [] := hcur
      let sub := evalAlgPureList R (inVal ∘ w) pref []
      have hsub_len : sub.length = pref.length := by simp [sub]
      have hstep_eq : gateAlgSem inVal (fun idx => cur.getD idx 0) (relocGate w base g) =
          gateAlgSem (inVal ∘ w) (fun idx => sub.getD idx 0) g := by
        cases g with
        | falsum => rfl
        | verum => rfl
        | input idx => rfl
        | oracle _ => cases hp_g
        | neg a =>
            have ha : a < pref.length := of_decide_eq_true hvalid
            dsimp only [relocGate, gateAlgSem]
            congr 1
            rw [hc_eq, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hbase]; omega), hbase,
              Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        | conj a b =>
            simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
            dsimp only [relocGate, gateAlgSem]
            have ha : cur.getD (base + a) 0 = sub.getD a 0 := by
              rw [hc_eq, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hbase]; omega), hbase,
                Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
            have hb : cur.getD (base + b) 0 = sub.getD b 0 := by
              rw [hc_eq, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hbase]; omega), hbase,
                Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
            rw [ha, hb]
      rw [List.map_cons, evalAlgPureList, hstep_eq]
      have happ : pref ++ g :: gs' = (pref ++ [g]) ++ gs' := by simp
      have hcur1 : cur ++ [gateAlgSem (inVal ∘ w) (fun idx => sub.getD idx 0) g] =
          acc ++ evalAlgPureList R (inVal ∘ w) (pref ++ [g]) [] := by
        rw [hc_eq, evalAlgPureList_append, List.append_assoc]; rfl
      have hres := ih (pref ++ [g]) (cur ++ [gateAlgSem (inVal ∘ w) (fun idx => sub.getD idx 0) g])
        (by rw [hgs, happ]) hcur1
      rw [← happ] at hres
      exact hres

/-- Exact coordinate support predicate in `ZModGroupAlg`: every nonzero monomial coefficient has
its `ZMod q` support contained in `S : Finset (Fin n)`. -/
def algSupportOn {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q] (S : Finset (Fin n))
    (g : ZModGroupAlg K_alg q n) : Prop :=
  ∀ u : Fin n → ZMod q, g.coeff u ≠ 0 → ∀ j : Fin n, u j ≠ 0 → j ∈ S

/-- Any element supported on `S` satisfies `algSupportWtLe S.card`. -/
theorem algSupportOn_imp_wt {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) {g : ZModGroupAlg K_alg q n} (hg : algSupportOn S g) :
    ZModGroupAlg.algSupportWtLe S.card g := by
  intro u hu
  dsimp only [zmodWt]
  refine Finset.card_le_card fun j hj => ?_
  exact hg u hu j (Finset.mem_filter.mp hj).2

/-- `0` is supported on every `S`. -/
theorem algSupportOn_zero {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) :
    algSupportOn S (0 : ZModGroupAlg K_alg q n) :=
  fun _ hw => absurd rfl hw

/-- `1` is supported on every `S`. -/
theorem algSupportOn_one {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) :
    algSupportOn S (1 : ZModGroupAlg K_alg q n) := by
  intro u hu j hj
  rw [ZModGroupAlg.coeff_one] at hu
  by_cases h0 : u = 0
  · subst h0; simp at hj
  · simp [h0] at hu

/-- `ofScalar` is supported on every `S`. -/
theorem algSupportOn_ofScalar {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) (c : K_alg) :
    algSupportOn S (ZModGroupAlg.ofScalar K_alg q n c) := by
  intro u hu j hj
  change (c • (1 : ZModGroupAlg K_alg q n)).coeff u ≠ 0 at hu
  rw [ZModGroupAlg.coeff_smul, ZModGroupAlg.coeff_one] at hu
  by_cases h0 : u = 0
  · subst h0; simp at hj
  · simp [h0] at hu

/-- `algSupportOn S` is closed under subtraction. -/
theorem algSupportOn_sub {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) {a b : ZModGroupAlg K_alg q n} (ha : algSupportOn S a)
    (hb : algSupportOn S b) :
    algSupportOn S (a - b) := by
  intro u hu j hj
  rw [ZModGroupAlg.coeff_sub] at hu
  by_cases ha0 : a.coeff u = 0
  · rw [ha0, zero_sub, neg_ne_zero] at hu; exact hb u hu j hj
  · exact ha u ha0 j hj

/-- `algSupportOn S` is closed under multiplication (`supp(u + v) ⊆ supp u ∪ supp v ⊆ S`). -/
theorem algSupportOn_mul {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) {a b : ZModGroupAlg K_alg q n} (ha : algSupportOn S a)
    (hb : algSupportOn S b) :
    algSupportOn S (a * b) := by
  intro w hw j hj
  rw [ZModGroupAlg.coeff_mul] at hw
  obtain ⟨u, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hau : a.coeff u ≠ 0 := left_ne_zero_of_mul hnz
  have hbv : b.coeff (w - u) ≠ 0 := right_ne_zero_of_mul hnz
  by_cases huj : u j = 0
  · have hvj : (w - u) j ≠ 0 := by rw [Pi.sub_apply, huj, sub_zero]; exact hj
    exact hb (w - u) hbv j hvj
  · exact ha u hau j huj

/-- `algSupportOn S` is closed under scalar multiplication. -/
theorem algSupportOn_smul {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) (c : K_alg) {a : ZModGroupAlg K_alg q n} (ha : algSupportOn S a) :
    algSupportOn S (c • a) :=
  fun u hu j hj => ha u (fun h0 => hu (by simp [h0])) j hj

/-- `algSupportOn S` is closed under addition. -/
theorem algSupportOn_add {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) {a b : ZModGroupAlg K_alg q n} (ha : algSupportOn S a)
    (hb : algSupportOn S b) :
    algSupportOn S (a + b) := by
  intro u hu j hj
  rw [ZModGroupAlg.coeff_add] at hu
  by_cases ha0 : a.coeff u = 0
  · rw [ha0, zero_add] at hu; exact hb u hu j hj
  · exact ha u ha0 j hj

/-- Single-column `basis (zmodUnitVec col t)` belongs to `algSupportOn S` whenever `col ∈ S`. -/
theorem algSupportOn_unitVec {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    {S : Finset (Fin n)} {col : Fin n} (hcol : col ∈ S) (t : ZMod q) :
    algSupportOn S (ZModGroupAlg.basis (zmodUnitVec col t) : ZModGroupAlg K_alg q n) := by
  intro u hu j hj
  rw [ZModGroupAlg.coeff_basis] at hu
  by_cases heq : u = zmodUnitVec col t
  · subst heq
    dsimp only [zmodUnitVec] at hj
    by_cases hjc : j = col
    · exact hjc ▸ hcol
    · simp [hjc] at hj
  · simp [heq] at hu

/-- Every entry computed by `evalAlgPureList` stays in `algSupportOn S` whenever inputs and
initial accumulator satisfy `algSupportOn S`. -/
theorem evalAlgPureList_supportOn {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    (S : Finset (Fin n)) (inVal : Nat → ZModGroupAlg K_alg q n)
    (hin : ∀ i, algSupportOn S (inVal i)) (gs : List OracleCircuit.Gate)
    (acc : List (ZModGroupAlg K_alg q n)) (hacc : ∀ p ∈ acc, algSupportOn S p) :
    ∀ p ∈ evalAlgPureList (ZModGroupAlg K_alg q n) inVal gs acc, algSupportOn S p := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
      refine ih _ fun p hp => ?_
      rcases List.mem_append.mp hp with h1 | h2
      · exact hacc p h1
      · rw [List.mem_singleton.mp h2]
        have hget : ∀ idx, algSupportOn S (acc.getD idx 0) := fun idx => by
          by_cases hi : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hacc _ (List.getElem_mem hi)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none]
            exact algSupportOn_zero S
        cases g with
        | falsum => exact algSupportOn_zero S
        | verum => exact algSupportOn_one S
        | input idx => exact hin idx
        | neg a => exact algSupportOn_sub S (algSupportOn_one S) (hget a)
        | conj a b => exact algSupportOn_mul S (hget a) (hget b)
        | oracle _ => exact algSupportOn_zero S

/-- **Partition-of-Unity Pure-Circuit Collapse (`evalAlgPureList_partition`):**
if `(P : Ω → R)` is an orthogonal partition of unity (`∑ ω, P ω = 1`, `P ω * P ω' = δ_{ω, ω'} P ω`)
over a finite index type `Ω` and `inVal i` acts as the indicator `{ω | bitVal ω i}` against `P`,
then every gate `o < gs.length` of `evalAlgPureList R inVal gs []` equals the sum of `P ω` over
all `ω` at which Boolean evaluation of `gs` outputs `true` at gate `o`. -/
theorem evalAlgPureList_partition {R Ω : Type} [CommRing R] [Fintype Ω] [DecidableEq Ω]
    (P : Ω → R) (hsum1 : (∑ ω : Ω, P ω) = 1)
    (inVal : Nat → R) (bitVal : Ω → Nat → Bool) (wordOf : Ω → Word)
    (hword : ∀ ω idx, lookup (wordOf ω) idx = bitVal ω idx)
    (hin : ∀ ω idx, inVal idx * P ω = if bitVal ω idx then P ω else 0)
    (gs : List OracleCircuit.Gate) (hpure : ∀ g ∈ gs, isPureGate g = true) :
    ∀ o : Nat, o < gs.length →
      (evalAlgPureList R inVal gs []).getD o 0 =
        ∑ ω : Ω, if evalPureAt gs (wordOf ω) o then P ω else 0 := by
  have hact : ∀ ω : Ω,
      ∀ (o : Nat) (ho : o < gs.length),
        (evalAlgPureList R inVal gs []).getD o 0 * P ω =
          if evalPureAt gs (wordOf ω) o then P ω else 0 := by
    intro ω
    suffices hgen : ∀ (k : Nat), ∀ (o : Nat) (ho : o < gs.length), o < k →
        (evalAlgPureList R inVal gs []).getD o 0 * P ω =
          if evalPureAt gs (wordOf ω) o then P ω else 0 from fun o ho => hgen (o + 1) o ho (by omega)
    intro k
    induction k with
    | zero => intro o _ ho; exact absurd ho (Nat.not_lt_zero _)
    | succ k ih =>
        intro o ho hok
        by_cases hlt : o < k
        · exact ih o ho hlt
        · have hoeq : o = k := by omega
          have hcons := evalAlgPureList_consistent R inVal gs [] o ho
          rw [List.length_nil, Nat.zero_add] at hcons
          have hb_cons := evalGates_consistent_acc (wordOf ω) gs [] o ho
          rw [List.length_nil, Nat.zero_add] at hb_cons
          unfold evalPureAt
          rw [hcons, hb_cons]
          have hp_g := hpure _ (List.getElem_mem ho)
          cases hg : gs[o]'ho with
          | falsum => simp [gateAlgSem, gateSem]
          | verum => simp [gateAlgSem, gateSem]
          | input idx =>
              simp only [gateAlgSem, gateSem, hword ω idx, hin ω idx]
          | oracle _ => rw [hg] at hp_g; cases hp_g
          | neg a =>
              dsimp only [gateAlgSem, gateSem]
              by_cases ha : a < o
              · have ha_len : a < gs.length := lt_trans ha ho
                have ha_k : a < k := by omega
                have hiha := ih a ha_len ha_k
                have halg : (if a < o then (evalAlgPureList R inVal gs []).getD a 0 else 0) *
                    P ω = if evalPureAt gs (wordOf ω) a then P ω else 0 := by
                  simp only [ha, ↓reduceIte, hiha]
                have hba : lookup (evalGates emptyOracle (wordOf ω) gs []) a =
                    evalPureAt gs (wordOf ω) a := rfl
                rw [sub_mul, one_mul, halg]
                simp only [ha, decide_true, Bool.true_and, hba]
                cases evalPureAt gs (wordOf ω) a <;> simp
              · simp only [ha, ↓reduceIte, sub_zero, one_mul, decide_false, Bool.false_and]
                simp
          | conj a b =>
              dsimp only [gateAlgSem, gateSem]
              have hA : (if a < o then (evalAlgPureList R inVal gs []).getD a 0 else 0) * P ω =
                  if decide (a < o) && lookup (evalGates emptyOracle (wordOf ω) gs []) a then
                    P ω else 0 := by
                by_cases ha : a < o
                · simp only [ha, ↓reduceIte, decide_true, Bool.true_and]
                  exact ih a (lt_trans ha ho) (by omega)
                · simp only [ha, ↓reduceIte, zero_mul, decide_false, Bool.false_and, Bool.false_eq_true]
              have hB : (if b < o then (evalAlgPureList R inVal gs []).getD b 0 else 0) * P ω =
                  if decide (b < o) && lookup (evalGates emptyOracle (wordOf ω) gs []) b then
                    P ω else 0 := by
                by_cases hb : b < o
                · simp only [hb, ↓reduceIte, decide_true, Bool.true_and]
                  exact ih b (lt_trans hb ho) (by omega)
                · simp only [hb, ↓reduceIte, zero_mul, decide_false, Bool.false_and, Bool.false_eq_true]
              rw [mul_assoc, hB]
              by_cases hbb :
                  (decide (b < o) && lookup (evalGates emptyOracle (wordOf ω) gs []) b) = true
              · simp only [hbb, ↓reduceIte, Bool.and_true, hA]
              · simp only [hbb, ↓reduceIte, mul_zero, Bool.and_false, Bool.false_eq_true]
  intro o ho
  calc (evalAlgPureList R inVal gs []).getD o 0
      = (evalAlgPureList R inVal gs []).getD o 0 * 1 := (mul_one _).symm
    _ = (evalAlgPureList R inVal gs []).getD o 0 * ∑ ω : Ω, P ω := by rw [hsum1]
    _ = ∑ ω : Ω, (evalAlgPureList R inVal gs []).getD o 0 * P ω := Finset.mul_sum _ _ _
    _ = ∑ ω : Ω, if evalPureAt gs (wordOf ω) o then P ω else 0 :=
        Finset.sum_congr rfl fun ω _ => hact ω o ho

/-! ### Generic Tseitin Clause Evaluation (`gatesCNF_eval₂_eq_zero`, `outClauses_eval₂_eq`) -/

/-- Ring valuation of a `TseitinTerm N` under variable vector `val : Fin N → R`:
`.const true ↦ 0`, `.const false ↦ 1`, positive `+v ↦ 1 - val v`, negative `¬v ↦ val v`. -/
def evalTseitinTermAlg {R : Type} [CommRing R] {N : Nat} (val : Fin N → R) : TseitinTerm N → R
  | .const true => 0
  | .const false => 1
  | .lit l => if l.sign then 1 - val l.var else val l.var

private def varValAlg {R : Type} [CommRing R] {N : Nat} (val : Fin N → R) (i : Nat) : R :=
  if h : i < N then val ⟨i, h⟩ else 0

private theorem evalTseitinTermAlg_varTerm {R : Type} [CommRing R] {N : Nat}
    (val : Fin N → R) (i : Nat) (sign : Bool) :
    evalTseitinTermAlg val (varTerm N i sign) =
      if sign then 1 - varValAlg val i else varValAlg val i := by
  by_cases h : i < N
  · simp only [varTerm, varValAlg, h, ↓reduceDIte, evalTseitinTermAlg]
  · simp only [varTerm, varValAlg, h, ↓reduceDIte, evalTseitinTermAlg]
    cases sign <;> simp

private theorem evalTseitinTermAlg_refTerm {R : Type} [CommRing R] {N : Nat}
    (val : Fin N → R) (gateIdx : Nat → Nat) (bound i : Nat) (sign : Bool) :
    evalTseitinTermAlg val (refTerm N gateIdx bound i sign) =
      let x := if i < bound then varValAlg val (gateIdx i) else 0
      if sign then 1 - x else x := by
  by_cases h : i < bound
  · simp only [refTerm, h, ↓reduceIte, evalTseitinTermAlg_varTerm]
  · simp only [refTerm, h, ↓reduceIte, evalTseitinTermAlg]
    cases sign <;> simp

private theorem eval₂Hom_clausePoly_termsToClauses {F R : Type} [CommRing F] [CommRing R]
    {N : Nat} (emb : F →+* R) (val : Fin N → R)
    (ts : List (TseitinTerm N)) {cl : Clause N} (hcl : cl ∈ termsToClauses ts) :
    MvPolynomial.eval₂Hom emb val (clausePoly F cl) =
      (ts.map (evalTseitinTermAlg val)).prod := by
  dsimp only [termsToClauses] at hcl
  split at hcl
  · cases hcl
  · rename_i hno
    rw [List.mem_singleton] at hcl
    subst hcl
    dsimp only [clausePoly]
    suffices hgen : ∀ (xs : List (TseitinTerm N)),
        xs.any (fun x => match x with | .const true => true | _ => false) = false →
        MvPolynomial.eval₂Hom emb val
            (List.map (litPoly F)
              (xs.filterMap fun t => match t with | .const _ => none | .lit l => some l)).prod =
          (xs.map (evalTseitinTermAlg val)).prod from
      hgen ts (Bool.eq_false_iff.mpr hno)
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons t ts' ih =>
        intro hno'
        have hnot_t : t ≠ .const true := by
          intro ht; apply Bool.eq_false_iff.mp hno'; rw [List.any_cons]; subst ht; rfl
        have hnot_ts : ts'.any (fun x => match x with | .const true => true | _ => false) =
            false := by
          by_contra h
          rw [Bool.not_eq_false] at h
          apply Bool.eq_false_iff.mp hno'
          simp only [List.any_cons, h, Bool.or_true]
        rcases t with b | l
        · cases b
          · simp only [List.filterMap_cons_none, List.map_cons, List.prod_cons,
              evalTseitinTermAlg, one_mul]
            exact ih hnot_ts
          · exact absurd rfl hnot_t
        · have hfm : (TseitinTerm.lit l :: ts').filterMap
              (fun t => match t with | .const _ => none | .lit l => some l) =
              l :: ts'.filterMap (fun t => match t with | .const _ => none | .lit l => some l) :=
            rfl
          rw [hfm, List.map_cons, List.prod_cons, map_mul, ih hnot_ts, List.map_cons,
            List.prod_cons]
          congr 1
          rcases hl : l.sign with _ | _
          · simp [litPoly, evalTseitinTermAlg, hl]
          · simp [litPoly, evalTseitinTermAlg, hl, map_sub, map_one, MvPolynomial.eval₂_X]

/-- **Universal `gatesCNF` Annihilation (`gatesCNF_eval₂_eq_zero`):**
for **any** pure, well-formed `G : MultiOutputCircuit`, **any** ring `R`, and **any** idempotent
input map `inVal`, defining gate variables by `evalAlgPureList R inVal G.gates []` kills **every**
gate clause in `gatesCNF` identically (`MvPolynomial.eval₂Hom emb gen (clausePoly F cl) = 0`). -/
theorem gatesCNF_eval₂_eq_zero {F R : Type} [CommRing F] [CommRing R]
    (emb : F →+* R) (G : MultiOutputCircuit) (b : Word) (hwf : G.WellFormed) (hpure : G.IsPure)
    (inVal : Nat → R) (hin : ∀ i < G.inLen, (inVal i) ^ 2 = inVal i) :
    let vals := evalAlgPureList R inVal G.gates []
    let N := G.inLen + G.gates.length
    let gen : Fin N → R := fun v =>
      if v.val < G.inLen then inVal v.val else vals.getD (v.val - G.inLen) 0
    (∀ v : Fin N, gen v ^ 2 = gen v) ∧
    (∀ cl ∈ gatesCNF N (genInIdx N G (constStudent b) 0)
        (genIdx G (constStudent b) 0) 0 G.gates,
      MvPolynomial.eval₂Hom emb gen (clausePoly F cl) = 0) := by
  intro vals N gen
  have hin_gen : ∀ i < G.inLen,
      varValAlg gen (genInIdx N G (constStudent b) 0 i) = inVal i := by
    intro i hi
    have hiN : i < N := by dsimp only [N]; omega
    simp only [genInIdx, hi, ↓reduceIte, Nat.zero_mul, Nat.zero_add, varValAlg, hiN,
      ↓reduceDIte, gen]
  have hgate_gen : ∀ j < G.gates.length,
      varValAlg gen (genIdx G (constStudent b) 0 j) = vals.getD j 0 := by
    intro j hj
    have hjN : G.inLen + j < N := by dsimp only [N]; omega
    have hge : ¬ G.inLen + j < G.inLen := by omega
    simp only [genIdx, constStudent, List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      varValAlg, hjN, ↓reduceDIte, gen, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  have hid_vals : ∀ p ∈ vals, p ^ 2 = p := by
    dsimp only [vals]
    have hin_all : ∀ i, (if i < G.inLen then inVal i else 0) ^ 2 =
        if i < G.inLen then inVal i else 0 := fun i => by
      split_ifs with h
      · exact hin i h
      · ring
    have hcons : evalAlgPureList R inVal G.gates [] =
        evalAlgPureList R (fun i => if i < G.inLen then inVal i else 0) G.gates [] := by
      suffices hgen : ∀ (gs : List OracleCircuit.Gate) (acc : List R),
          (∀ g ∈ gs, isPureGate g = true) →
          (∀ (q : Nat) (hq : q < gs.length), (gs[q]'hq).valid G.inLen (acc.length + q) = true) →
          evalAlgPureList R inVal gs acc =
            evalAlgPureList R (fun i => if i < G.inLen then inVal i else 0) gs acc from
        hgen G.gates [] hpure fun q hq => by rw [List.length_nil, Nat.zero_add]; exact hwf.1 q hq
      intro gs
      induction gs with
      | nil => intro _ _ _; rfl
      | cons g gs ih =>
          intro acc hpg hvg
          dsimp only [evalAlgPureList]
          have h0 : g.valid G.inLen acc.length = true := hvg 0 (by simp)
          have hstep : gateAlgSem inVal (fun idx => acc.getD idx 0) g =
              gateAlgSem (fun i => if i < G.inLen then inVal i else 0)
                (fun idx => acc.getD idx 0) g := by
            cases g with
            | falsum => rfl
            | verum => rfl
            | neg _ => rfl
            | conj _ _ => rfl
            | oracle _ => cases hpg _ List.mem_cons_self
            | input idx =>
                have hi : idx < G.inLen := of_decide_eq_true h0
                simp [gateAlgSem, hi]
          rw [hstep]
          refine ih _ (fun x hx => hpg x (List.mem_cons_of_mem g hx)) fun q hq => ?_
          have hq' : q + 1 < (g :: gs).length := by simp only [List.length_cons]; omega
          have hstep_v := hvg (q + 1) hq'
          simpa only [List.length_append, List.length_singleton,
            show acc.length + 1 + q = acc.length + (q + 1) from by omega,
            List.getElem_cons_succ] using hstep_v
    rw [hcons]
    exact evalAlgPureList_idemp R _ hin_all G.gates [] (fun _ h => nomatch h)
  have hid_vals_get : ∀ j, (vals.getD j 0) ^ 2 = vals.getD j 0 := fun j => by
    by_cases hj : j < vals.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact hid_vals _ (List.getElem_mem hj)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        Option.getD_none]
      ring
  refine ⟨fun v => ?_, fun cl hcl => ?_⟩
  · dsimp only [gen]
    split_ifs with hv
    · exact hin v.val hv
    · exact hid_vals_get (v.val - G.inLen)
  · obtain ⟨k, hk, hcl_k⟩ := gatesCNF_mem_split (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) G.gates 0 hcl
    rw [Nat.zero_add] at hcl_k
    have hcons := evalAlgPureList_consistent R inVal G.gates [] k hk
    rw [List.length_nil, Nat.zero_add] at hcons
    change vals.getD k 0 = gateAlgSem inVal (fun i => if i < k then vals.getD i 0 else 0)
      (G.gates[k]'hk) at hcons
    have hvk := hwf.1 k hk
    have hpk := hpure _ (List.getElem_mem hk)
    obtain ⟨gk, hgk⟩ : ∃ gk, G.gates[k]'hk = gk := ⟨_, rfl⟩
    rw [hgk] at hvk hpk hcl_k hcons
    cases gk with
    | falsum =>
        dsimp only [gateClauses] at hcl_k
        have hev := eval₂Hom_clausePoly_termsToClauses emb gen _ hcl_k
        rw [hev, List.map_singleton, List.prod_singleton, evalTseitinTermAlg_varTerm,
          hgate_gen k hk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcons
    | verum =>
        dsimp only [gateClauses] at hcl_k
        have hev := eval₂Hom_clausePoly_termsToClauses emb gen _ hcl_k
        rw [hev, List.map_singleton, List.prod_singleton, evalTseitinTermAlg_varTerm,
          hgate_gen k hk]
        dsimp only [gateAlgSem] at hcons
        simp only [↓reduceIte, hcons, sub_self]
    | oracle _ => cases hpk
    | input idx =>
        have hi : idx < G.inLen := of_decide_eq_true hvk
        dsimp only [gateClauses] at hcl_k
        rw [List.mem_append] at hcl_k
        dsimp only [gateAlgSem] at hcons
        have hid_x := hin idx hi
        rcases hcl_k with h1 | h2
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h1]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, hgate_gen k hk, hin_gen idx hi, hcons,
            Bool.false_eq_true, ↓reduceIte]
          calc inVal idx * (1 - inVal idx) = inVal idx - inVal idx ^ 2 := by ring
            _ = 0 := by rw [hid_x, sub_self]
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h2]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, hgate_gen k hk, hin_gen idx hi, hcons,
            Bool.false_eq_true, ↓reduceIte]
          calc (1 - inVal idx) * inVal idx = inVal idx - inVal idx ^ 2 := by ring
            _ = 0 := by rw [hid_x, sub_self]
    | neg a =>
        have ha : a < k := of_decide_eq_true hvk
        have ha_len : a < G.gates.length := lt_trans ha hk
        dsimp only [gateClauses] at hcl_k
        rw [List.mem_append] at hcl_k
        dsimp only [gateAlgSem] at hcons
        have hpa : (vals.getD a 0) ^ 2 = vals.getD a 0 := hid_vals_get a
        rcases hcl_k with h1 | h2
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h1]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, evalTseitinTermAlg_refTerm, hgate_gen k hk,
            hgate_gen a ha_len, ha, ↓reduceIte, hcons, Bool.false_eq_true]
          calc (1 - vals.getD a 0) * vals.getD a 0 = vals.getD a 0 - vals.getD a 0 ^ 2 := by ring
            _ = 0 := by rw [hpa, sub_self]
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h2]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, evalTseitinTermAlg_refTerm, hgate_gen k hk,
            hgate_gen a ha_len, ha, ↓reduceIte, hcons, Bool.false_eq_true]
          calc (1 - (1 - vals.getD a 0)) * (1 - vals.getD a 0) =
              vals.getD a 0 - vals.getD a 0 ^ 2 := by ring
            _ = 0 := by rw [hpa, sub_self]
    | conj a c =>
        simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvk
        have ha : a < k := hvk.1
        have hc : c < k := hvk.2
        have ha_len : a < G.gates.length := lt_trans ha hk
        have hc_len : c < G.gates.length := lt_trans hc hk
        dsimp only [gateClauses] at hcl_k
        rw [List.mem_append, List.mem_append] at hcl_k
        dsimp only [gateAlgSem] at hcons
        have hpa := hid_vals_get a
        have hpc := hid_vals_get c
        rcases hcl_k with h1 | (h2 | h3)
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h1]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, evalTseitinTermAlg_refTerm, hgate_gen k hk,
            hgate_gen a ha_len, ha, hc, ↓reduceIte, hcons, Bool.false_eq_true]
          calc vals.getD a 0 * vals.getD c 0 * (1 - vals.getD a 0) =
              (vals.getD a 0 - vals.getD a 0 ^ 2) * vals.getD c 0 := by ring
            _ = 0 := by rw [hpa, sub_self, zero_mul]
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h2]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, evalTseitinTermAlg_refTerm, hgate_gen k hk,
            hgate_gen c hc_len, ha, hc, ↓reduceIte, hcons, Bool.false_eq_true]
          calc vals.getD a 0 * vals.getD c 0 * (1 - vals.getD c 0) =
              vals.getD a 0 * (vals.getD c 0 - vals.getD c 0 ^ 2) := by ring
            _ = 0 := by rw [hpc, sub_self, mul_zero]
        · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h3]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            evalTseitinTermAlg_varTerm, evalTseitinTermAlg_refTerm, hgate_gen k hk,
            hgate_gen a ha_len, hgate_gen c hc_len, ha, hc, ↓reduceIte, hcons,
            Bool.false_eq_true]
          calc (1 - vals.getD a 0 * vals.getD c 0) * (vals.getD a 0 * vals.getD c 0) =
              vals.getD a 0 * vals.getD c 0 - (vals.getD a 0 ^ 2) * (vals.getD c 0 ^ 2) := by ring
            _ = 0 := by rw [hpa, hpc, sub_self]

/-- **Universal `outClauses` Evaluation (`outClauses_eval₂_eq`):**
every clause in `outClauses` at output index `t < G.outputs.length` evaluates under the same
`evalAlgPureList` valuation to `1 - out_t` (when `lookup b t = true`) or `out_t`
(when `lookup b t = false`). -/
theorem outClauses_eval₂_eq {F R : Type} [CommRing F] [CommRing R]
    (emb : F →+* R) (G : MultiOutputCircuit) (b : Word) (hwf : G.WellFormed) (inVal : Nat → R) :
    let vals := evalAlgPureList R inVal G.gates []
    let N := G.inLen + G.gates.length
    let gen : Fin N → R := fun v =>
      if v.val < G.inLen then inVal v.val else vals.getD (v.val - G.inLen) 0
    ∀ cl ∈ outClauses N G (constStudent b) 0 0 G.outputs,
      ∃ (t : Nat) (ht : t < G.outputs.length),
        MvPolynomial.eval₂Hom emb gen (clausePoly F cl) =
          if lookup b t then 1 - vals.getD (G.outputs[t]'ht) 0
          else vals.getD (G.outputs[t]'ht) 0 := by
  intro vals N gen cl hcl
  obtain ⟨t, ht, hcl_t⟩ := outClauses_mem_split G (constStudent b) 0 G.outputs 0 hcl
  rw [Nat.zero_add] at hcl_t
  refine ⟨t, ht, ?_⟩
  have hout_lt : G.outputs[t]'ht < G.gates.length := hwf.2 _ (List.getElem_mem ht)
  have hgate_out : varValAlg gen (genIdx G (constStudent b) 0 (G.outputs[t]'ht)) =
      vals.getD (G.outputs[t]'ht) 0 := by
    have hgtN : G.inLen + G.outputs[t] < N := by dsimp only [N]; omega
    have hge : ¬ G.inLen + G.outputs[t] < G.inLen := by omega
    simp only [genIdx, constStudent, List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      varValAlg, hgtN, ↓reduceDIte, gen, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  cases hbt : lookup b t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hcl_t with h1 | h2
    · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h1]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalTseitinTermAlg_refTerm, hout_lt, ↓reduceIte]
      rw [hgate_out]
      have hbf : (false == true) = false := rfl
      simp only [constStudent, Student.move, hbt, wireTerm, hbf, evalTseitinTermAlg,
        Bool.false_eq_true, ↓reduceIte, mul_one]
    · simp [constStudent, Student.move, hbt, wireTerm, termsToClauses] at h2
  · simp only [↓reduceIte]
    rcases hcl_t with h1 | h2
    · simp [constStudent, Student.move, hbt, wireTerm, termsToClauses] at h1
    · rw [eval₂Hom_clausePoly_termsToClauses emb gen _ h2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalTseitinTermAlg_refTerm, hout_lt, ↓reduceIte, Bool.false_eq_true]
      rw [hgate_out]
      have hbf : (true == false) = false := rfl
      simp only [constStudent, Student.move, hbt, wireTerm, hbf, evalTseitinTermAlg, mul_one]

/-- General `tauCNF` arithmetic transfer: if `cnf.length ≤ ...` and `∀ c ∈ cnf, c.length ≤ 3`, then
`cnfMaxLen cnf ≤ 3` so `pcr_degree_to_monomial_size_lb` simplifies directly with `cnfMaxLen ≤ 3`. -/
theorem tauCNF_cnfMaxLen_le (G : MultiOutputCircuit) (b : Word) :
    cnfMaxLen (tauCNF G b) ≤ 3 := by
  have hgen : ∀ (cs : CNF (G.inLen + G.gates.length)) (init : Nat),
      init ≤ 3 → (∀ c ∈ cs, c.length ≤ 3) → cs.foldl (fun m c => max m c.length) init ≤ 3 := by
    intro cs
    induction cs with
    | nil => intro init hi _; exact hi
    | cons c cs ih =>
        intro init hi hc
        exact ih (max init c.length) (max_le hi (hc c List.mem_cons_self))
          fun d hd => hc d (List.mem_cons_of_mem c hd)
  exact hgen (tauCNF G b) 0 (by decide) fun c hc => tauCNF_width_le G b c hc

private theorem poly_lt_two_pow_div_local (c d C_v K_0 C_exp : Nat) (hC : 1 ≤ C_exp) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → c * (C_v * n + K_0) ^ d < 2 ^ (n / C_exp) := by
  let B := (C_v + K_0 + 1) * (2 * C_exp)
  let L := max 2 (c * B ^ d)
  let s := max 4 (max (d + 3) (L + 1))
  let t := 2 ^ s
  refine ⟨C_exp * t, fun n hn => ?_⟩
  let q := n / C_exp
  have hq_ge : t ≤ q := (Nat.le_div_iff_mul_le hC).mpr (by rw [Nat.mul_comm]; exact hn)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hsd3 : d + 3 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsL : L + 1 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq_pos : 0 < q := lt_of_lt_of_le (Nat.pow_pos (by decide)) hq_ge
  let k := Nat.log 2 q
  have hsk : s ≤ k := Nat.le_log_of_pow_le (by decide) hq_ge
  have hk4 : 4 ≤ k := le_trans hs4 hsk
  have hk_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hpow_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hst : s < t := Nat.lt_two_pow_self
  have hsq : s < q := lt_of_lt_of_le hst hq_ge
  have hL_lt : L < q := lt_of_le_of_lt (le_trans (Nat.le_succ _) hsL) hsq
  have hn_ub : C_v * n + K_0 ≤ B * q := by
    have hn_le : n < C_exp * (q + 1) := by
      have hd := Nat.div_add_mod n C_exp
      have hm := Nat.mod_lt n hC
      change C_exp * q + n % C_exp = n at hd
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hq1 : q + 1 ≤ 2 * q := by omega
    have hmul_c : C_exp * (2 * q) = 2 * C_exp * q := by ring
    have hn2 : n ≤ 2 * C_exp * q := le_trans (le_of_lt hn_le)
      (by rw [← hmul_c]; exact Nat.mul_le_mul_left C_exp hq1)
    have h2C : 0 < 2 * C_exp * q := Nat.mul_pos (Nat.mul_pos (by decide) hC) hq_pos
    calc C_v * n + K_0 ≤ C_v * (2 * C_exp * q) + K_0 * (2 * C_exp * q) := by
          have hk : K_0 ≤ K_0 * (2 * C_exp * q) := Nat.le_mul_of_pos_right K_0 h2C
          exact Nat.add_le_add (Nat.mul_le_mul_left C_v hn2) hk
      _ = (C_v + K_0) * (2 * C_exp) * q := by ring
      _ ≤ B * q := by
          refine Nat.mul_le_mul_right q ?_
          dsimp only [B]; exact Nat.mul_le_mul_right _ (by omega)
  have hpoly : c * (C_v * n + K_0) ^ d < q ^ (d + 1) := by
    have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn_ub d)
    have hmul : c * (B * q) ^ d = (c * B ^ d) * q ^ d := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    have hc_lt : c * B ^ d < q := lt_of_le_of_lt (le_max_right _ _) hL_lt
    have hqd_pos : 0 < q ^ d := Nat.pow_pos hq_pos
    calc c * (C_v * n + K_0) ^ d ≤ (c * B ^ d) * q ^ d := hmul ▸ hpow
      _ < q * q ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hqd_pos
      _ = q ^ (d + 1) := (pow_succ' q d).symm
  have hsq_k : k * k ≤ 2 ^ k := by
    suffices hsq : ∀ m : Nat, 4 ≤ m → m * m ≤ 2 ^ m from hsq k hk4
    intro m hm4
    induction m with
    | zero => omega
    | succ m' ih =>
        by_cases hm : 4 ≤ m'
        · have ihm := ih hm
          have hlin : 2 * m' + 1 ≤ m' * m' := by
            have h4m : 4 * m' ≤ m' * m' := Nat.mul_le_mul_right m' hm
            omega
          have hpow : 2 * 2 ^ m' = 2 ^ (m' + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
          calc (m' + 1) * (m' + 1) = m' * m' + (2 * m' + 1) := by ring
            _ ≤ m' * m' + m' * m' := Nat.add_le_add_left hlin _
            _ = 2 * (m' * m') := by ring
            _ ≤ 2 * 2 ^ m' := Nat.mul_le_mul_left 2 ihm
            _ = 2 ^ (m' + 1) := hpow
        · have hme4 : m' + 1 = 4 := by omega
          rw [hme4]; decide
  have hq_exp : q ^ (d + 1) ≤ 2 ^ q := by
    have h1 : q ^ (d + 1) ≤ (2 ^ (k + 1)) ^ (d + 1) := Nat.pow_le_pow_left (le_of_lt hk_lt) _
    have h2 : (2 ^ (k + 1)) ^ (d + 1) = 2 ^ ((k + 1) * (d + 1)) := by rw [← Nat.pow_mul]
    have hkd : (k + 1) * (d + 1) ≤ k * k := by
      have hkd2 : d + 1 ≤ k - 2 := by omega
      have h1' : (k + 1) * (d + 1) ≤ (k + 1) * (k - 2) := Nat.mul_le_mul_left (k + 1) hkd2
      have h2' : (k + 1) * (k - 2) ≤ k * k := by
        cases k with
        | zero => omega
        | succ k1 =>
            cases k1 with
            | zero => omega
            | succ k2 =>
                change (k2 + 3) * k2 ≤ (k2 + 2) * (k2 + 2)
                nlinarith
      exact le_trans h1' h2'
    have h3 : 2 ^ ((k + 1) * (d + 1)) ≤ 2 ^ (k * k) := Nat.pow_le_pow_right (by decide) hkd
    have h4 : 2 ^ (k * k) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) hsq_k
    have h5 : 2 ^ (2 ^ k) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hpow_le
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 (le_trans h4 h5)))
  exact lt_of_lt_of_le hpoly hq_exp

/-! ## Section 2: Characteristic-`2` Phase Transition on `abrwLinearPCGen` -/

/-! ### 2A. Generic `nwGates` / `nwMultiGates` Pure Algebraic Block Localization & `Mod_2` Engine -/

/-- Exact block-local evaluation of `evalAlgPureList` over `nwGates ℓ S C`: for every block
`j < m` and gate `r₀ < C.gates.length`, the `(j * |C| + r₀)`-th value equals the local gate `r₀`
computed by `evalAlgPureList R (inVal ∘ nwInputMap ℓ S j) C.gates []`. -/
theorem evalAlgPureList_nwGates {R : Type} [CommRing R] {m d : Nat}
    (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hpure : IsPureCircuit C) (inVal : Nat → R) :
    ∀ (k : Nat), k ≤ m →
      (evalAlgPureList R inVal (nwGates ℓ S C k) []).length = k * C.gates.length ∧
      ∀ (j r₀ : Nat), j < k → r₀ < C.gates.length →
        (evalAlgPureList R inVal (nwGates ℓ S C k) []).getD (j * C.gates.length + r₀) 0 =
          (evalAlgPureList R (inVal ∘ nwInputMap ℓ S j) C.gates []).getD r₀ 0 := by
  intro k hk
  induction k with
  | zero =>
      refine ⟨by simp [nwGates, evalAlgPureList], fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      obtain ⟨ih_len, ih_get⟩ := ih (Nat.le_of_succ_le hk)
      have hrel := evalAlgPureList_reloc R inVal (nwInputMap ℓ S k) C.varCount (k * C.gates.length)
        C.gates (fun i hi => hwf.2 ⟨i, hi⟩) hpure
        (evalAlgPureList R inVal (nwGates ℓ S C k) []) ih_len
      have hstep : evalAlgPureList R inVal (nwGates ℓ S C (k + 1)) [] =
          evalAlgPureList R inVal (nwGates ℓ S C k) [] ++
            evalAlgPureList R (inVal ∘ nwInputMap ℓ S k) C.gates [] := by
        dsimp only [nwGates]
        rw [evalAlgPureList_append, hrel]
      rw [hstep]
      refine ⟨?_, ?_⟩
      · rw [List.length_append, ih_len, evalAlgPureList_length, List.length_nil, Nat.zero_add,
          Nat.succ_mul]
      · intro j r₀ hj hr₀
        have hj' : j < k ∨ j = k := by omega
        rcases hj' with hlt | rfl
        · have hbound : j * C.gates.length + r₀ < k * C.gates.length := by
            have hk_sub : j + 1 ≤ k := hlt
            calc j * C.gates.length + r₀ < j * C.gates.length + C.gates.length :=
                  Nat.add_lt_add_left hr₀ _
              _ = (j + 1) * C.gates.length := by ring
              _ ≤ k * C.gates.length := Nat.mul_le_mul_right _ hk_sub
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [ih_len]; exact hbound),
            ← List.getD_eq_getElem?_getD]
          exact ih_get j r₀ hlt hr₀
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [ih_len]; omega), ih_len,
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Exact block-local evaluation of `evalAlgPureList` over `nwMultiGates wireMap C`: for every
block `j < m` and gate `r₀ < C.gates.length`, the `(j * |C| + r₀)`-th value equals the local gate
`r₀` computed by `evalAlgPureList R (inVal ∘ wireMap ⟨j, _⟩) C.gates []`. -/
theorem evalAlgPureList_nwMultiGates {R : Type} [CommRing R] {m : Nat}
    (wireMap : Fin m → Nat → Nat) (C : MultiOutputCircuit)
    (hwf : C.WellFormed) (hpure : C.IsPure) (inVal : Nat → R) :
    ∀ (k : Nat), k ≤ m →
      (evalAlgPureList R inVal (nwMultiGates wireMap C k) []).length = k * C.gates.length ∧
      ∀ (j : Nat) (hjm : j < m) (_hj : j < k) (r₀ : Nat), r₀ < C.gates.length →
        (evalAlgPureList R inVal (nwMultiGates wireMap C k) []).getD (j * C.gates.length + r₀) 0 =
          (evalAlgPureList R (inVal ∘ wireMap ⟨j, hjm⟩) C.gates []).getD r₀ 0 := by
  intro k hk
  induction k with
  | zero =>
      refine ⟨by simp [nwMultiGates, evalAlgPureList], fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      obtain ⟨ih_len, ih_get⟩ := ih (Nat.le_of_succ_le hk)
      have hhk : k < m := hk
      have hrel := evalAlgPureList_reloc R inVal (wireMap ⟨k, hhk⟩) C.inLen (k * C.gates.length)
        C.gates hwf.1 hpure
        (evalAlgPureList R inVal (nwMultiGates wireMap C k) []) ih_len
      have hstep : evalAlgPureList R inVal (nwMultiGates wireMap C (k + 1)) [] =
          evalAlgPureList R inVal (nwMultiGates wireMap C k) [] ++
            evalAlgPureList R (inVal ∘ wireMap ⟨k, hhk⟩) C.gates [] := by
        dsimp only [nwMultiGates]
        simp only [hhk, ↓reduceDIte, evalAlgPureList_append, hrel]
      rw [hstep]
      refine ⟨?_, ?_⟩
      · rw [List.length_append, ih_len, evalAlgPureList_length, List.length_nil, Nat.zero_add,
          Nat.succ_mul]
      · intro j hjm hj r₀ hr₀
        have hj' : j < k ∨ j = k := by omega
        rcases hj' with hlt | heq
        · have hbound : j * C.gates.length + r₀ < k * C.gates.length := by
            have hk_sub : j + 1 ≤ k := hlt
            calc j * C.gates.length + r₀ < j * C.gates.length + C.gates.length :=
                  Nat.add_lt_add_left hr₀ _
              _ = (j + 1) * C.gates.length := by ring
              _ ≤ k * C.gates.length := Nat.mul_le_mul_right _ hk_sub
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [ih_len]; exact hbound),
            ← List.getD_eq_getElem?_getD]
          exact ih_get j hjm hlt r₀ hr₀
        · subst heq
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [ih_len]; omega), ih_len,
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Partition-of-unity sum over all Boolean truth assignments `σ : Fin d → Bool`:
`∑ σ, ∏ t, (if σ t then f t else 1 - f t) = 1` over any commutative ring `R`. -/
theorem sum_boolPi_one_sub {R : Type} [CommRing R] :
    ∀ (d : Nat) (f : Fin d → R),
      (∑ σ : Fin d → Bool, ∏ t : Fin d, if σ t then f t else 1 - f t) = 1
  | 0, _ => by simp
  | d + 1, f => by
      let equiv : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
        { toFun := fun σ => (σ 0, fun t => σ t.succ)
          invFun := fun ⟨b, τ⟩ => Fin.cons b τ
          left_inv := fun σ => by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          right_inv := fun ⟨b, τ⟩ => by ext <;> simp }
      have heqv : (∑ σ : Fin (d + 1) → Bool, ∏ t : Fin (d + 1), if σ t then f t else 1 - f t) =
          ∑ p : Bool × (Fin d → Bool),
            (if p.1 then f 0 else 1 - f 0) *
              ∏ t : Fin d, if p.2 t then f t.succ else 1 - f t.succ := by
        symm
        refine Fintype.sum_equiv equiv.symm _ _ fun p => ?_
        dsimp only [equiv]
        rw [Fin.prod_univ_succ]
        simp
      have hbool : (Finset.univ : Finset Bool) = {true, false} := by decide
      calc (∑ σ : Fin (d + 1) → Bool, ∏ t : Fin (d + 1), if σ t then f t else 1 - f t)
          = ∑ x : Bool, ∑ τ : Fin d → Bool,
              (if x then f 0 else 1 - f 0) *
                ∏ t : Fin d, if τ t then f t.succ else 1 - f t.succ := by
            rw [heqv, Fintype.sum_prod_type]
        _ = ∑ x : Bool, (if x then f 0 else 1 - f 0) *
              ∑ τ : Fin d → Bool, ∏ t : Fin d, if τ t then f t.succ else 1 - f t.succ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]
        _ = (f 0 + (1 - f 0)) *
              ∑ τ : Fin d → Bool, ∏ t : Fin d, if τ t then f t.succ else 1 - f t.succ := by
            rw [← Finset.sum_mul]
            congr 1
            rw [hbool, Finset.sum_pair (by decide)]
            simp
        _ = 1 := by
            rw [sum_boolPi_one_sub d (fun t => f t.succ), mul_one]
            ring

/-- Indicator action on `Fin d → Bool` partition-of-unity terms whenever each `f t` is idempotent
(`f t ^ 2 = f t`). -/
theorem idemp_mul_boolPi_atom {R : Type} [CommRing R] {d : Nat} {f : Fin d → R}
    (hid : ∀ t : Fin d, f t ^ 2 = f t) (σ : Fin d → Bool) (i : Fin d) :
    f i * (∏ t : Fin d, if σ t then f t else 1 - f t) =
      if σ i then ∏ t : Fin d, if σ t then f t else 1 - f t else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  have h1 : f i * (if σ i then f i else 1 - f i) =
      if σ i then (if σ i then f i else 1 - f i) else 0 := by
    have hi := hid i
    cases hsi : σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc f i * (1 - f i) = f i - f i ^ 2 := by ring
        _ = 0 := by rw [hi, sub_self]
    · simp only [↓reduceIte, ← sq, hi]
  rw [h1]
  cases hsi : σ i <;> simp

/-- `mod2Gen F j` stays supported strictly within `{j} : Finset (Fin k)`. -/
theorem mod2Gen_algSupportOn {F : Type} [Field F] {k : Nat} (j : Fin k) :
    algSupportOn ({j} : Finset (Fin k)) (mod2Gen F j) := by
  dsimp only [mod2Gen]
  have hfin : ∀ S_set : Finset (ZMod 2),
      algSupportOn ({j} : Finset (Fin k))
        (∑ t ∈ S_set, mod2GenCoeffs F j t •
          (ZModGroupAlg.basis (zmodUnitVec j t) : ZModGroupAlg F 2 k)) := by
    intro S_set
    classical
    induction S_set using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact algSupportOn_zero ({j} : Finset (Fin k))
    | @insert t S' ht ih =>
        rw [Finset.sum_insert ht]
        exact algSupportOn_add ({j} : Finset (Fin k))
          (algSupportOn_smul ({j} : Finset (Fin k)) (mod2GenCoeffs F j t)
            (algSupportOn_unitVec (Finset.mem_singleton_self j) t)) ih
  exact hfin Finset.univ

/-- `mod2Gen F j` is idempotent whenever `(2 : F) ≠ 0`. -/
theorem mod2Gen_idemp_pub {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {k : Nat} (j : Fin k) :
    mod2Gen F j ^ 2 = mod2Gen F j := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hexp : mod2Gen F j =
      (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) +
        (-(2 : F)⁻¹) • ZModGroupAlg.basis (zmodUnitVec j 1) := by
    dsimp only [mod2Gen]
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : mod2GenCoeffs F j 0 = (2 : F)⁻¹ := rfl
    have h1 : mod2GenCoeffs F j 1 = -(2 : F)⁻¹ := rfl
    have hz0 : zmodUnitVec j (0 : ZMod 2) = 0 := by ext t; simp [zmodUnitVec]
    rw [h0, h1, hz0, ZModGroupAlg.basis_zero]
  let Z : ZModGroupAlg F 2 k := ZModGroupAlg.basis (zmodUnitVec j 1)
  have hZ2 : Z * Z = 1 := by
    dsimp only [Z]
    rw [ZModGroupAlg.basis_mul_basis]
    have hsum : zmodUnitVec j (1 : ZMod 2) + zmodUnitVec j 1 = 0 := by
      ext t
      by_cases ht : t = j
      · subst ht; simp [zmodUnitVec]; decide
      · simp [zmodUnitVec, ht]
    rw [hsum, ZModGroupAlg.basis_zero]
  have h2i : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hsq : ((2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)) = (2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)
        = ((2 : F) * (2 : F)⁻¹) * (2 : F)⁻¹ := by ring
      _ = (2 : F)⁻¹ := by rw [h2i, one_mul]
  have hcr : ((2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹) = -(2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹
        = -(((2 : F) * (2 : F)⁻¹) * (2 : F)⁻¹) := by ring
      _ = -(2 : F)⁻¹ := by rw [h2i, one_mul]
  rw [sq, hexp]
  change ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z) *
      ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z) =
    (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z
  rw [mul_add, add_mul, add_mul]
  simp only [ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul,
    one_mul, mul_one, hZ2]
  calc ((2 : F)⁻¹ * (2 : F)⁻¹) • (1 : ZModGroupAlg F 2 k) +
        ((2 : F)⁻¹ * (-(2 : F)⁻¹)) • Z +
        (((-(2 : F)⁻¹) * (2 : F)⁻¹) • Z +
          ((-(2 : F)⁻¹) * (-(2 : F)⁻¹)) • (1 : ZModGroupAlg F 2 k))
      = (((2 : F)⁻¹ * (2 : F)⁻¹) • (1 : ZModGroupAlg F 2 k) +
          ((-(2 : F)⁻¹) * (-(2 : F)⁻¹)) • (1 : ZModGroupAlg F 2 k)) +
        (((2 : F)⁻¹ * (-(2 : F)⁻¹)) • Z +
          ((-(2 : F)⁻¹) * (2 : F)⁻¹) • Z) := by abel
    _ = (((2 : F)⁻¹ * (2 : F)⁻¹) + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)) • (1 : ZModGroupAlg F 2 k) +
          ((2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹) • Z := by
        rw [add_smul, add_smul]
    _ = (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z := by rw [hsq, hcr]

/-- Monotonicity of `algSupportOn` under finset inclusion. -/
theorem algSupportOn_mono {K_alg : Type} [CommRing K_alg] {q n : Nat} [NeZero q]
    {S T : Finset (Fin n)} (hsub : S ⊆ T) {a : ZModGroupAlg K_alg q n}
    (ha : algSupportOn S a) : algSupportOn T a :=
  fun u hu j hj => hsub (ha u hu j hj)

/-- Eigen-relation for `Z^{e_j}` against `mod2Gen F j` and `1 - mod2Gen F j` when `(2 : F) ≠ 0`:
multiplying by `basis (zmodUnitVec j 1)` scales `mod2Gen F j` by `-1 = mod2SignPow F 1` and
`1 - mod2Gen F j` by `1 = mod2SignPow F 0`. -/
theorem basis_unitVec_mul_mod2_choice {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {k : Nat}
    (j : Fin k) (s : Bool) :
    let atom := if s then mod2Gen F j else 1 - mod2Gen F j
    ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) * atom =
      mod2SignPow F (if s then 1 else 0) • atom := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hexp : mod2Gen F j =
      (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) +
        (-(2 : F)⁻¹) • ZModGroupAlg.basis (zmodUnitVec j 1) := by
    dsimp only [mod2Gen]
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : mod2GenCoeffs F j 0 = (2 : F)⁻¹ := rfl
    have h1 : mod2GenCoeffs F j 1 = -(2 : F)⁻¹ := rfl
    have hz0 : zmodUnitVec j (0 : ZMod 2) = 0 := by ext t; simp [zmodUnitVec]
    rw [h0, h1, hz0, ZModGroupAlg.basis_zero]
  let Z : ZModGroupAlg F 2 k := ZModGroupAlg.basis (zmodUnitVec j 1)
  have hZ2 : Z * Z = 1 := by
    dsimp only [Z]
    rw [ZModGroupAlg.basis_mul_basis]
    have hsum : zmodUnitVec j (1 : ZMod 2) + zmodUnitVec j 1 = 0 := by
      ext t
      by_cases ht : t = j
      · subst ht; simp [zmodUnitVec]; decide
      · simp [zmodUnitVec, ht]
    rw [hsum, ZModGroupAlg.basis_zero]
  have hhalf : (1 : F) - (2 : F)⁻¹ = (2 : F)⁻¹ := by
    calc (1 : F) - (2 : F)⁻¹ = (2 : F) * (2 : F)⁻¹ - (2 : F)⁻¹ := by rw [mul_inv_cancel₀ h2]
      _ = ((2 : F) - 1) * (2 : F)⁻¹ := by ring
      _ = (2 : F)⁻¹ := by ring
  dsimp only
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, mod2SignPow_zero, one_smul]
    have h1m : (1 : ZModGroupAlg F 2 k) - mod2Gen F j =
        (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (2 : F)⁻¹ • Z := by
      rw [hexp]
      calc (1 : ZModGroupAlg F 2 k) - ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z)
          = ((1 : F) • (1 : ZModGroupAlg F 2 k) - (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k)) -
              (-(2 : F)⁻¹) • Z := by rw [one_smul, sub_add_eq_sub_sub]
        _ = ((1 : F) - (2 : F)⁻¹) • (1 : ZModGroupAlg F 2 k) + (2 : F)⁻¹ • Z := by
            rw [← sub_smul, sub_eq_add_neg, ← neg_smul, neg_neg]
        _ = (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (2 : F)⁻¹ • Z := by rw [hhalf]
    rw [h1m]
    change Z * ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (2 : F)⁻¹ • Z) =
      (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (2 : F)⁻¹ • Z
    rw [mul_add, ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.mul_smul_comm_alg, mul_one, hZ2,
      add_comm]
  · simp only [↓reduceIte, mod2SignPow_one]
    rw [hexp]
    change Z * ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z) =
      (-1 : F) • ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 k) + (-(2 : F)⁻¹) • Z)
    rw [mul_add, ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.mul_smul_comm_alg, mul_one, hZ2,
      smul_add, smul_smul, smul_smul]
    simp only [neg_one_mul, neg_neg]
    rw [add_comm]

/-- Product-of-list identity linking `Z^{rowZModVec M i s}` to the product over `rowSupport M i`. -/
theorem rowSupport_basis_prod_pub {K_alg : Type} [CommRing K_alg] {q m k : Nat} [NeZero q]
    (M : F2Matrix m k) (i : Fin m) (s : ZMod q) :
    ((rowSupport M i).map fun v =>
        (ZModGroupAlg.basis (zmodUnitVec v s) : ZModGroupAlg K_alg q k)).prod =
      ZModGroupAlg.basis (rowZModVec M i s) := by
  have hsum : ∀ (vs : List (Fin k)), vs.Nodup →
      ((vs.map fun v =>
          (ZModGroupAlg.basis (zmodUnitVec v s) : ZModGroupAlg K_alg q k)).prod) =
        ZModGroupAlg.basis (fun j => if j ∈ vs then s else 0) := by
    intro vs
    induction vs with
    | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
        exact ZModGroupAlg.basis_zero.symm
    | cons v vs ih =>
        intro hnd
        obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.prod_cons, ih hvs_nd, ZModGroupAlg.basis_mul_basis]
        congr 1; funext j
        dsimp only [zmodUnitVec, Pi.add_apply]
        by_cases hjv : j = v
        · subst hjv; simp [hv_nin]
        · simp [hjv]
  rw [hsum (rowSupport M i) (rowSupport_nodup M i)]
  congr 1; funext j
  simp [rowSupport, List.mem_filter, List.mem_finRange, rowZModVec]

/-- `algSupportWtLe 8` and `basis`-shift eigen-equation for any `8`-coordinate Boolean Fourier
atom `∏ j : Fin 8, (if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j))` whenever
`(2 : F) ≠ 0` and each `colAt j ∈ S` with `S.card = 8`. -/
private theorem mod2_row_atom_wt_and_shift {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {k : Nat}
    (S : Finset (Fin k)) (hcard : S.card = 8) (colAt : Fin 8 → Fin k)
    (hcol : ∀ j : Fin 8, colAt j ∈ S) (σ : Fin 8 → Bool) :
    let P := ∏ j : Fin 8, if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j)
    ZModGroupAlg.algSupportWtLe 8 P ∧
      (∏ j : Fin 8, (ZModGroupAlg.basis (zmodUnitVec (colAt j) (1 : ZMod 2)) :
        ZModGroupAlg F 2 k)) * P =
        mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) • P := by
  intro P
  have hsup : algSupportOn S P := by
    dsimp only [P]
    have hprod_sup : ∀ s_set : Finset (Fin 8),
        algSupportOn S
          (∏ j ∈ s_set, if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j)) := by
      intro s_set
      classical
      induction s_set using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact algSupportOn_one S
      | @insert j s' hj ih =>
          rw [Finset.prod_insert hj]
          refine algSupportOn_mul S ?_ ih
          have hsub : ({colAt j} : Finset (Fin k)) ⊆ S := Finset.singleton_subset_iff.mpr (hcol j)
          cases σ j
          · exact algSupportOn_mono hsub
              (algSupportOn_sub _ (algSupportOn_one _) (mod2Gen_algSupportOn (F := F) (colAt j)))
          · exact algSupportOn_mono hsub (mod2Gen_algSupportOn (F := F) (colAt j))
    exact hprod_sup Finset.univ
  have hwt := algSupportOn_imp_wt S hsup
  rw [hcard] at hwt
  refine ⟨hwt, ?_⟩
  dsimp only [P]
  rw [← Finset.prod_mul_distrib]
  have heig : (∏ j : Fin 8,
        ZModGroupAlg.basis (zmodUnitVec (colAt j) (1 : ZMod 2)) *
          (if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j))) =
      ∏ j : Fin 8,
        mod2SignPow F (if σ j then 1 else 0) •
          (if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j)) := by
    refine Finset.prod_congr rfl fun j _ => basis_unitVec_mul_mod2_choice h2 (colAt j) (σ j)
  have hprod_smul : ∀ (S_set : Finset (Fin 8)) (c : Fin 8 → F) (a : Fin 8 → ZModGroupAlg F 2 k),
      (∏ j ∈ S_set, c j • a j) = (∏ j ∈ S_set, c j) • (∏ j ∈ S_set, a j) := by
    intro S_set c a
    classical
    induction S_set using Finset.induction with
    | empty => simp
    | @insert j s' hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, ih,
          ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
  rw [heig, hprod_smul]
  congr 1
  have hxor_sum : ∀ (l : List (Fin 8)),
      (l.map fun j => mod2SignPow F (if σ j then (1 : ZMod 2) else 0)).prod =
        mod2SignPow F (if xorList σ l then (1 : ZMod 2) else 0) := by
    intro l
    induction l with
    | nil => simp [xorList]
    | cons j js ih =>
        rw [List.map_cons, List.prod_cons, ih, xorList, ← mod2SignPow_add F]
        congr 1
        cases σ j <;> cases xorList σ js <;> decide
  calc (∏ j : Fin 8, mod2SignPow F (if σ j then (1 : ZMod 2) else 0))
      = ((List.finRange 8).map fun j => mod2SignPow F (if σ j then (1 : ZMod 2) else 0)).prod := by
          rw [← Fin.prod_univ_def]
    _ = mod2SignPow F (if xorList σ (List.finRange 8) then (1 : ZMod 2) else 0) :=
          hxor_sum (List.finRange 8)

/-- Column membership and wire-index lookup for the `idx`-th input of row `i` in `nwXorCircuit 8 M`. -/
theorem nwXorCircuit_col_at {m k : Nat} (M : F2Matrix m k) (hwt : HasExactRowWeight M 8)
    (i : Fin m) (idx : Nat) (hidx : idx < 8) :
    (rowSupport M i).get ⟨idx, by rw [hwt i]; exact hidx⟩ ∈ matrixSetSystem M i ∧
    nwInputMap 8 (matrixSetSystem M) i.val idx =
      ((rowSupport M i).get ⟨idx, by rw [hwt i]; exact hidx⟩).val := by
  have hilt : idx < (rowSupport M i).length := by rw [hwt i]; exact hidx
  have hfe : finsetElems (matrixSetSystem M i) = rowSupport M i := finsetElems_matrixSetSystem M i
  have hmem_fe : (rowSupport M i).get ⟨idx, hilt⟩ ∈ finsetElems (matrixSetSystem M i) := by
    rw [hfe]; exact List.getElem_mem hilt
  refine ⟨mem_finsetElems.mp hmem_fe, ?_⟩
  dsimp only [nwInputMap]
  simp only [i.isLt, ↓reduceDIte, hidx, ↓reduceIte, hfe]
  have hmlt : idx < ((rowSupport M i).map Fin.val).length := by rw [List.length_map]; exact hilt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt, Option.getD_some, List.getElem_map]
  rfl

/-- Output-clause annihilation under `cosetROp` for `nwXorCircuit 8 M` whenever `(2 : F) ≠ 0`,
`M` is an `(r, 2)`-boundary expander of exact row weight `8`, and `16 < K ≤ r / 3`. -/
theorem nwXorCircuit_out_val_kill {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m k r K : Nat} (M : F2Matrix m k) (hexp : IsBoundaryExpander M r 2)
    (hwt : HasExactRowWeight M 8) (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (h16 : 16 < K)
    (b : Word) (t : Nat) (htm : t < m) :
    let inVal : Nat → ZModGroupAlg F 2 k := fun idx => if h : idx < k then mod2Gen F ⟨idx, h⟩ else 0
    let vals := evalAlgPureList (ZModGroupAlg F 2 k) inVal (nwXorCircuit 8 M).gates []
    let outIdx := (nwXorCircuit 8 M).outputs[t]'(by rw [(nwXorCircuit_size 8 M).2.1]; exact htm)
    let bZ : Fin m → ZMod 2 := fun i => if lookup b i.val then 1 else 0
    cosetROp M bZ (mod2SignPow F) K
      (if lookup b t then 1 - vals.getD outIdx 0 else vals.getD outIdx 0) = 0 := by
  intro inVal vals outIdx bZ
  let i : Fin m := ⟨t, htm⟩
  let locIn : Nat → ZModGroupAlg F 2 k := inVal ∘ nwInputMap 8 (matrixSetSystem M) i.val
  let colAt : Fin 8 → Fin k := fun j => (rowSupport M i).get ⟨j.val, by rw [hwt i]; exact j.isLt⟩
  let P : (Fin 8 → Bool) → ZModGroupAlg F 2 k := fun σ =>
    ∏ j : Fin 8, if σ j then mod2Gen F (colAt j) else 1 - mod2Gen F (colAt j)
  have hP_sum1 : (∑ σ : Fin 8 → Bool, P σ) = 1 :=
    sum_boolPi_one_sub 8 (fun j => mod2Gen F (colAt j))
  have hin_loc : ∀ (σ : Fin 8 → Bool) (idx : Nat),
      locIn idx * P σ = if (if h : idx < 8 then σ ⟨idx, h⟩ else false) then P σ else 0 := by
    intro σ idx
    by_cases hidx : idx < 8
    · simp only [hidx, ↓reduceDIte]
      have hloc_eq : locIn idx = mod2Gen F (colAt ⟨idx, hidx⟩) := by
        dsimp only [locIn, Function.comp_apply, colAt]
        rw [(nwXorCircuit_col_at M hwt i idx hidx).2]; dsimp only [inVal]
        have hlt := ((rowSupport M i).get ⟨idx, by rw [hwt i]; exact hidx⟩).isLt
        simp only [hlt, ↓reduceDIte]
      rw [hloc_eq]
      exact idemp_mul_boolPi_atom (fun j => mod2Gen_idemp_pub h2 (colAt j)) σ ⟨idx, hidx⟩
    · simp only [hidx, ↓reduceDIte]
      have hzero : locIn idx = 0 := by
        dsimp only [locIn, Function.comp_apply, nwInputMap, inVal]
        simp only [i.isLt, ↓reduceDIte, hidx, ↓reduceIte]
        by_cases hlt : k < k
        · exact absurd hlt (Nat.lt_irrefl k)
        · simp only [hlt, ↓reduceDIte]
      rw [hzero, zero_mul]; simp
  have hpart := evalAlgPureList_partition P hP_sum1 locIn
    (fun σ idx => if h : idx < 8 then σ ⟨idx, h⟩ else false) (fun σ => finVecToWord σ)
    (fun σ idx => by
      by_cases hidx : idx < 8
      · simp only [hidx, ↓reduceDIte]; exact lookup_finVecToWord σ ⟨idx, hidx⟩
      · simp only [hidx, ↓reduceDIte]; exact lookup_of_le (by rw [finVecToWord_length]; omega))
    hin_loc (xorCircuit 8).gates (xorCircuit_pure 8) (xorCircuit 8).output (xorCircuit_wf 8).1
  have hblock_get := evalAlgPureList_nwGates (R := ZModGroupAlg F 2 k)
    8 (matrixSetSystem M) (xorCircuit 8) (xorCircuit_wf 8) (xorCircuit_pure 8) inVal m (Nat.le_refl m)
  have hout_eq_loc : vals.getD outIdx 0 =
      (evalAlgPureList (ZModGroupAlg F 2 k) locIn (xorCircuit 8).gates []).getD
        (xorCircuit 8).output 0 := by
    have hget_out : outIdx = i.val * (xorCircuit 8).gates.length + (xorCircuit 8).output := by
      change ((List.map (fun j => j * (xorCircuit 8).gates.length + (xorCircuit 8).output)
        (List.range m)).get ⟨t, by simpa [List.length_map, List.length_range] using htm⟩) = _
      simp; exact Or.inl rfl
    rw [hget_out]; exact hblock_get.2 i.val (xorCircuit 8).output htm (xorCircuit_wf 8).1
  rw [hout_eq_loc, hpart]
  have hev_xor : ∀ σ : Fin 8 → Bool,
      evalPureAt (xorCircuit 8).gates (finVecToWord σ) (xorCircuit 8).output =
        xorList σ (List.finRange 8) := fun σ => xorCircuit_eval 8 σ
  have hcard_i : (matrixSetSystem M i).card = 8 := by rw [matrixSetSystem_card]; exact hwt i
  have hP_wt : ∀ σ : Fin 8 → Bool, ZModGroupAlg.algSupportWtLe 8 (P σ) := fun σ =>
    (mod2_row_atom_wt_and_shift h2 (matrixSetSystem M i) hcard_i colAt
      (fun j => (nwXorCircuit_col_at M hwt i j.val j.isLt).1) σ).1
  have hP_shift : ∀ σ : Fin 8 → Bool,
      ZModGroupAlg.basis (rowZModVec M i (1 : ZMod 2)) * P σ =
        mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) • P σ := fun σ => by
    rw [← rowSupport_basis_prod_pub M i 1]
    have hprod_rs : ((rowSupport M i).map fun v =>
        (ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 2)) : ZModGroupAlg F 2 k)).prod =
        ∏ j : Fin 8, (ZModGroupAlg.basis (zmodUnitVec (colAt j) (1 : ZMod 2)) :
          ZModGroupAlg F 2 k) := by
      have hofn : (rowSupport M i).map (fun v =>
            (ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 2)) : ZModGroupAlg F 2 k)) =
          List.ofFn fun j : Fin (rowSupport M i).length =>
            (ZModGroupAlg.basis (zmodUnitVec ((rowSupport M i).get j) (1 : ZMod 2)) :
              ZModGroupAlg F 2 k) := List.ext_getElem (by simp) fun u _ _ => by simp
      rw [hofn, List.prod_ofFn]
      exact Fintype.prod_equiv (Fin.castOrderIso (hwt i)).toEquiv _ _ fun _ => rfl
    rw [hprod_rs]
    exact (mod2_row_atom_wt_and_shift h2 (matrixSetSystem M i) hcard_i colAt
      (fun j => (nwXorCircuit_col_at M hwt i j.val j.isLt).1) σ).2
  have hkill : ∀ σ : Fin 8 → Bool, xorList σ (List.finRange 8) ≠ lookup b t →
      cosetROp M bZ (mod2SignPow F) K (P σ) = 0 := fun σ hne => by
    have hshift := cosetROp_row_shift M hexp (fun r => Nat.le_of_eq (hwt r)) bZ
      (mod2SignPow_add F) hK1 h3K (by omega : 8 + 8 < K) i 1 (hP_wt σ)
    rw [hP_shift σ, cosetROp_smul, one_mul] at hshift
    let X := cosetROp M bZ (mod2SignPow F) K (P σ)
    have hdiff : (mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) -
        mod2SignPow F (bZ i)) • X = 0 := by
      change mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) • X =
        mod2SignPow F (bZ i) • X at hshift
      rw [sub_smul, hshift, sub_self]
    have hc_nz : mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) -
        mod2SignPow F (bZ i) ≠ 0 := by
      dsimp only [bZ]
      change mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) -
        mod2SignPow F (if lookup b t then 1 else 0) ≠ 0
      cases hx : xorList σ (List.finRange 8) <;> cases hb_val : lookup b t
      · simp [hx, hb_val] at hne
      · simp only [Bool.false_eq_true, ↓reduceIte, mod2SignPow_zero, mod2SignPow_one]
        intro heq; apply h2; calc (2 : F) = (1 : F) - -1 := by ring
          _ = 0 := heq
      · simp only [↓reduceIte, Bool.false_eq_true, mod2SignPow_one, mod2SignPow_zero]
        intro heq; apply h2; calc (2 : F) = -((-1 : F) - 1) := by ring
          _ = -0 := by rw [heq]
          _ = 0 := neg_zero
      · simp [hx, hb_val] at hne
    have hmul := congrArg ((mod2SignPow F (if xorList σ (List.finRange 8) then 1 else 0) -
        mod2SignPow F (bZ i))⁻¹ • ·) hdiff
    rwa [smul_zero, smul_smul, inv_mul_cancel₀ hc_nz, one_smul] at hmul
  have hR_sum : ∀ (S_set : Finset (Fin 8 → Bool)) (f : (Fin 8 → Bool) → ZModGroupAlg F 2 k),
      cosetROp M bZ (mod2SignPow F) K (∑ σ ∈ S_set, f σ) =
        ∑ σ ∈ S_set, cosetROp M bZ (mod2SignPow F) K (f σ) := fun S_set f => by
    classical
    induction S_set using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact cosetROp_zero _ _ _ _
    | @insert σ S' hσ ih => rw [Finset.sum_insert hσ, Finset.sum_insert hσ, cosetROp_add, ih]
  cases hb_t : lookup b t
  · simp only [Bool.false_eq_true, ↓reduceIte, hev_xor]; rw [hR_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hxt
    · exact hkill σ (by rw [hb_t, hxt]; decide)
    · exact cosetROp_zero _ _ _ _
  · simp only [↓reduceIte]
    have hcomp : (1 : ZModGroupAlg F 2 k) -
        (∑ σ : Fin 8 → Bool, if evalPureAt (xorCircuit 8).gates (finVecToWord σ) (xorCircuit 8).output
          then P σ else 0) =
        ∑ σ : Fin 8 → Bool, if !(xorList σ (List.finRange 8)) then P σ else 0 := by
      rw [← hP_sum1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hev_xor σ]; cases xorList σ (List.finRange 8) <;> simp
    rw [hcomp, hR_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hxt
    · exact hkill σ (by rw [hb_t]; cases hx : xorList σ (List.finRange 8) <;> simp_all)
    · exact cosetROp_zero _ _ _ _

/-- Shared `Mod_2` `cosetROp` engine for ANY `nwXorCircuit 8 M` over any field `F` with
`(2 : F) ≠ 0` and `(r, 2)`-boundary expander `M` (`17 ≤ r / 3`): derives `((r / 3) - 9) / 8 < π.deg`
for every `PCProof F ((tauCNF (nwXorCircuit 8 M) b).map (clausePoly F))`. -/
theorem nwXorCircuit_pc_deg_lb_ne_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m k r : Nat} (M : F2Matrix m k) (_hm_pos : 0 < m)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasExactRowWeight M 8)
    (hK17 : 17 ≤ r / 3) (b : Word) (_hb : b.length = m)
    (π : PCProof F ((tauCNF (nwXorCircuit 8 M) b).map (clausePoly F))) :
    (r / 3 - 9) / 8 < π.deg := by
  let K := r / 3
  let D_Z := (K - 9) / 8
  let G := nwXorCircuit 8 M
  have hwf : G.WellFormed := nwXorCircuit_wf 8 M hwt
  have hpure : G.IsPure := nwXorCircuit_pure 8 M
  have hG_sz := nwXorCircuit_size 8 M
  let N := G.inLen + G.gates.length
  let inVal : Nat → ZModGroupAlg F 2 k := fun idx =>
    if h : idx < k then mod2Gen F ⟨idx, h⟩ else 0
  have hin_idemp : ∀ idx, inVal idx ^ 2 = inVal idx := fun idx => by
    dsimp only [inVal]
    by_cases h : idx < k
    · simp only [h, ↓reduceDIte]; exact mod2Gen_idemp_pub h2 ⟨idx, h⟩
    · simp only [h, ↓reduceDIte]; ring
  let vals := evalAlgPureList (ZModGroupAlg F 2 k) inVal G.gates []
  have hvals_idemp : ∀ q ∈ vals, q ^ 2 = q :=
    evalAlgPureList_idemp _ inVal hin_idemp G.gates [] (fun _ h => nomatch h)
  let gen : Fin N → ZModGroupAlg F 2 k := fun v =>
    if h : v.val < G.inLen then inVal v.val else vals.getD (v.val - G.inLen) 0
  have hrow_sup : ∀ (i : Fin m) (idx : Nat),
      algSupportOn (matrixSetSystem M i)
        (inVal (nwInputMap 8 (matrixSetSystem M) i.val idx)) := fun i idx => by
    by_cases hidx : idx < 8
    · obtain ⟨hmem, hnw⟩ := nwXorCircuit_col_at M hwt i idx hidx
      let col := (rowSupport M i).get ⟨idx, by rw [hwt i]; exact hidx⟩
      rw [hnw]; dsimp only [inVal]
      split_ifs with hlt
      · exact algSupportOn_mono (Finset.singleton_subset_iff.mpr hmem) (mod2Gen_algSupportOn col)
      · exact absurd col.isLt hlt
    · dsimp only [nwInputMap, inVal]
      simp only [i.isLt, ↓reduceDIte, hidx, ↓reduceIte]
      by_cases hlt : k < k
      · exact absurd hlt (Nat.lt_irrefl k)
      · simp only [hlt, ↓reduceDIte]; exact algSupportOn_zero (matrixSetSystem M i)
  have hblock_get := evalAlgPureList_nwGates (R := ZModGroupAlg F 2 k)
    8 (matrixSetSystem M) (xorCircuit 8) (xorCircuit_wf 8) (xorCircuit_pure 8) inVal m (Nat.le_refl m)
  have hgen_wt : ∀ v : Fin N, ZModGroupAlg.algSupportWtLe 8 (gen v) := fun v => by
    dsimp only [gen]
    by_cases hv : v.val < G.inLen
    · simp only [hv, ↓reduceDIte, inVal]
      have hvk : v.val < k := by rw [← hG_sz.1]; exact hv
      simp only [hvk, ↓reduceDIte]
      have hwt1 := algSupportOn_imp_wt ({⟨v.val, hvk⟩} : Finset (Fin k))
        (mod2Gen_algSupportOn (F := F) ⟨v.val, hvk⟩)
      simp only [Finset.card_singleton] at hwt1
      exact fun u hu => Nat.le_trans (hwt1 u hu) (by decide)
    · simp only [hv, ↓reduceDIte]
      let q := v.val - G.inLen
      have hq_lt : q < G.gates.length := by have := v.isLt; dsimp only [N] at this; omega
      have hq_mul : q < m * (xorCircuit 8).gates.length := by rw [← hG_sz.2.2]; exact hq_lt
      have hcg_pos : 0 < (xorCircuit 8).gates.length := by decide
      let i_val := q / (xorCircuit 8).gates.length
      let r₀ := q % (xorCircuit 8).gates.length
      have hi_lt : i_val < m := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hq_mul)
      have hr₀_lt : r₀ < (xorCircuit 8).gates.length := Nat.mod_lt q hcg_pos
      have hqr : i_val * (xorCircuit 8).gates.length + r₀ = q := by
        dsimp only [i_val, r₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod q _
      have heq_q : vals.getD q 0 =
          (evalAlgPureList (ZModGroupAlg F 2 k) (inVal ∘ nwInputMap 8 (matrixSetSystem M) i_val)
            (xorCircuit 8).gates []).getD r₀ 0 := by
        change (evalAlgPureList (ZModGroupAlg F 2 k) inVal
            (nwGates 8 (matrixSetSystem M) (xorCircuit 8) m) []).getD q 0 = _
        rw [← hqr]; exact hblock_get.2 i_val r₀ hi_lt hr₀_lt
      let i : Fin m := ⟨i_val, hi_lt⟩
      have hsup_loc := evalAlgPureList_supportOn (matrixSetSystem M i) _ (hrow_sup i)
        (xorCircuit 8).gates [] (fun _ h => nomatch h)
      have hsup_q : algSupportOn (matrixSetSystem M i) (vals.getD q 0) := by
        rw [heq_q]
        have hr₀_len : r₀ < (evalAlgPureList (ZModGroupAlg F 2 k)
            (inVal ∘ nwInputMap 8 (matrixSetSystem M) i.val) (xorCircuit 8).gates []).length := by
          rw [evalAlgPureList_length, List.length_nil, Nat.zero_add]; exact hr₀_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₀_len, Option.getD_some]
        exact hsup_loc _ (List.getElem_mem hr₀_len)
      have hwt_i := algSupportOn_imp_wt (matrixSetSystem M i) hsup_q
      rw [matrixSetSystem_card, hwt i] at hwt_i
      exact hwt_i
  have hgen_idemp : ∀ v : Fin N, gen v ^ 2 = gen v := fun v => by
    dsimp only [gen]
    by_cases hv : v.val < G.inLen
    · simp only [hv, ↓reduceDIte]; exact hin_idemp v.val
    · simp only [hv, ↓reduceDIte]
      by_cases hq : v.val - G.inLen < vals.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact hvals_idemp _ (List.getElem_mem hq)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hq),
          Option.getD_none]; ring
  let bZ : Fin m → ZMod 2 := fun i => if lookup b i.val then 1 else 0
  have hid_hom : ((ZModGroupAlg.ofScalar F 2 k).comp (RingHom.id F)) = ZModGroupAlg.ofScalar F 2 k := by
    ext x; rfl
  refine pc_deg_lb_of_groupAlg_R_wt M hexp bZ (mod2SignPow_zero F) (mod2SignPow_add F)
    (by omega) (Nat.mul_div_le r 3) (by omega)
    (RingHom.id F) gen hgen_wt hgen_idemp ?_ π
  intro ax hax
  obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hax
  rw [hid_hom]
  dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF, List.nil_append] at hcl_mem
  rcases List.mem_append.mp hcl_mem with hgates | hout
  · have h0 := (gatesCNF_eval₂_eq_zero (ZModGroupAlg.ofScalar F 2 k) G b hwf hpure inVal
      (fun idx _ => hin_idemp idx)).2 cl hgates
    change (MvPolynomial.eval₂Hom (ZModGroupAlg.ofScalar F 2 k) gen) (clausePoly F cl) = 0 at h0
    rw [h0, cosetROp_zero]
  · obtain ⟨t, ht, hev_t⟩ := outClauses_eval₂_eq (ZModGroupAlg.ofScalar F 2 k) G b hwf inVal cl hout
    have htm : t < m := by rw [← hG_sz.2.1]; exact ht
    have hev_t' : (MvPolynomial.eval₂Hom (ZModGroupAlg.ofScalar F 2 k) gen) (clausePoly F cl) =
        if lookup b t then 1 - vals.getD (G.outputs[t]'ht) 0 else vals.getD (G.outputs[t]'ht) 0 :=
      hev_t
    rw [hev_t']
    exact nwXorCircuit_out_val_kill h2 M hexp hwt (by omega)
      (Nat.mul_div_le r 3) (by omega) b t htm

/-- Degree lower bound in `PC_F` for `abrwLinearPCGen` whenever `(2 : F) ≠ 0` and `n ≥ 40000`:
`((n + 8) / 604 / 3 - 9) / 8 < π.deg`. -/
theorem abrwLinearPCGen_pc_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 40000 ≤ n) (b : Word) (hb : IsAvoidSolution (abrwLinearPCGen.circ n) b)
    (π : PCProof F ((tauCNF (abrwLinearPCGen.circ n) b).map (clausePoly F))) :
    ((n + 8) / 604 / 3 - 9) / 8 < π.deg := by
  let M := explicitExpanderMat (n + 8)
  have hwt : HasExactRowWeight M 8 := explicitExpanderMat_exactRowWeight (n + 8) (by omega)
  have hexp : IsBoundaryExpander M ((n + 8) / 604) 2 :=
    explicitExpanderMat_boundary_expander (n + 8) (by omega)
  have hb_len : b.length = 2 * (n + 8) := by
    have h1 := hb.1
    change b.length = (nwXorCircuit 8 M).outputs.length at h1
    rw [(nwXorCircuit_size 8 M).2.1] at h1
    exact h1
  exact nwXorCircuit_pc_deg_lb_ne_two h2 M (by omega) hexp hwt (by omega) b hb_len π

/-- Degree lower bound in `PCR_F` for `abrwLinearPCGen` whenever `(2 : F) ≠ 0` and `n ≥ 40000`. -/
theorem abrwLinearPCGen_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 40000 ≤ n) (b : Word) (hb : IsAvoidSolution (abrwLinearPCGen.circ n) b)
    (π : PCRProof F (tauCNF (abrwLinearPCGen.circ n) b)) :
    ((n + 8) / 604 / 3 - 9) / 8 < π.deg := by
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun i : Fin ((abrwLinearPCGen.circ n).inLen +
    (abrwLinearPCGen.circ n).gates.length) => ⟨0, Nat.zero_lt_one⟩) π
  exact lt_of_lt_of_le (abrwLinearPCGen_pc_deg_lb h2 n hn b hb π') hdeg

/-- Field-uniform `2^{Ω(n)}` exponential monomial-size lower bound in `PCR_F` for
`abrwLinearPCGen` across **every** field `F` with `(2 : F) ≠ 0` (`n ≥ 300000000000`). -/
theorem abrwLinearPCGen_pcr_exp_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 300000000000 ≤ n) (b : Word) (hb : IsAvoidSolution (abrwLinearPCGen.circ n) b)
    (π : PCRProof F (tauCNF (abrwLinearPCGen.circ n) b)) :
    2 ^ (n / 300000000000) ≤ π.size := by
  have hmin : ∀ π' : PCRProof F (tauCNF (abrwLinearPCGen.circ n) b),
      ((n + 8) / 604 / 3 - 9) / 8 + 1 ≤ π'.deg :=
    fun π' => abrwLinearPCGen_pcr_deg_lb h2 n (by omega) b hb π'
  have hips := AlekhnovichRazborovExpanderPC.pcr_degree_to_monomial_size_lb hmin π
  have hmax3 : cnfMaxLen (tauCNF (abrwLinearPCGen.circ n) b) ≤ 3 :=
    tauCNF_cnfMaxLen_le _ _
  have hN_eq : (abrwLinearPCGen.circ n).inLen + (abrwLinearPCGen.circ n).gates.length =
      115 * (n + 8) := by
    change (nwXorCircuit 8 (explicitExpanderMat (n + 8))).inLen +
      (nwXorCircuit 8 (explicitExpanderMat (n + 8))).gates.length = 115 * (n + 8)
    have hs := nwXorCircuit_size 8 (explicitExpanderMat (n + 8))
    have hg : (xorCircuit 8).gates.length = 57 := by decide
    rw [hs.1, hs.2.2, hg]; ring
  have hw_ge : n / 15000 ≤ ((n + 8) / 604 / 3 - 9) / 8 + 1 -
      (cnfMaxLen (tauCNF (abrwLinearPCGen.circ n) b) + 1) := by
    have hdiv1 : (n + 8) / 604 / 3 = (n + 8) / 1812 := Nat.div_div_eq_div_mul (n + 8) 604 3
    rw [hdiv1]
    omega
  have hexp_ge : n / 300000000000 ≤
      (((n + 8) / 604 / 3 - 9) / 8 + 1 -
        (cnfMaxLen (tauCNF (abrwLinearPCGen.circ n) b) + 1)) ^ 2 /
        (8 * ((abrwLinearPCGen.circ n).inLen + (abrwLinearPCGen.circ n).gates.length)) := by
    have hdiv_rw : ∀ num : Nat,
        num / (8 * (115 * (n + 8))) =
          num / (8 * ((abrwLinearPCGen.circ n).inLen + (abrwLinearPCGen.circ n).gates.length)) :=
      fun num => congrArg (num / ·) (congrArg (8 * ·) hN_eq).symm
    rw [← hdiv_rw]
    have hm_pos : 0 < 8 * (115 * (n + 8)) := by omega
    refine (Nat.le_div_iff_mul_le hm_pos).mpr ?_
    have hsq : (n / 15000) * (n / 15000) ≤
        (((n + 8) / 604 / 3 - 9) / 8 + 1 -
          (cnfMaxLen (tauCNF (abrwLinearPCGen.circ n) b) + 1)) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hw_ge hw_ge
    have h1 : 15000 * (n / 15000) + 14999 ≥ n := by omega
    have h2' : 300000000000 * (n / 300000000000) ≤ n := Nat.mul_div_le n 300000000000
    have hmul : (n / 300000000000) * (8 * (115 * (n + 8))) ≤ (n / 15000) * (n / 15000) := by
      nlinarith
    exact Nat.le_trans hmul hsq
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_ge) hips

/-- Lifting `HardFor` across `BussFregePHP.PSimulates` for any generator family `g : PCGen`
whose `τ`-formula has `3`-CNF clause length `≤ 3`. -/
theorem hardFor_of_bussPSimulates {S T : CNFProofSystem} (hsim : BussFregePHP.PSimulates S T)
    {g : PCGen} (h : HardFor S g) : HardFor T g := by
  obtain ⟨c, k, hsim⟩ := hsim
  intro c₀ d₀
  let K := max k 1
  obtain ⟨n₀, hn₀⟩ := h (c * (c₀ + 15) ^ K) (K * max d₀ 1)
  refine ⟨n₀, fun n hn b hb π => ?_⟩
  by_contra hle
  have hle' : T.size π ≤ c₀ * (g.tauSize n + 1) ^ d₀ := Nat.not_lt.mp hle
  obtain ⟨π', hπ'⟩ := hsim π
  have hts1 : 1 ≤ g.tauSize n + 1 := Nat.succ_pos _
  have hd_le : (g.tauSize n + 1) ^ d₀ ≤ (g.tauSize n + 1) ^ max d₀ 1 :=
    Nat.pow_le_pow_right hts1 (le_max_left _ _)
  have h1_le : g.tauSize n + 1 ≤ (g.tauSize n + 1) ^ max d₀ 1 :=
    Nat.le_self_pow (by omega) _
  have hcnf_sz : BussFregePHP.cnfSize (tauCNF (g.circ n) b) ≤
      4 * (tauCNF (g.circ n) b).length := by
    have hgen : ∀ (cs : CNF ((g.circ n).inLen + (g.circ n).gates.length)),
        (∀ cl ∈ cs, cl.length ≤ 3) → BussFregePHP.cnfSize cs ≤ 4 * cs.length := by
      intro cs hcs
      induction cs with
      | nil => simp [BussFregePHP.cnfSize]
      | cons cl rest ih =>
          have h1 := hcs cl List.mem_cons_self
          have h2 := ih fun x hx => hcs x (List.mem_cons_of_mem cl hx)
          simp only [BussFregePHP.cnfSize, List.length_cons]
          omega
    exact hgen _ (tauCNF_width_le (g.circ n) b)
  have hlen_le := g.tauCNF_length_le n b
  have hN_le : (g.circ n).inLen + (g.circ n).gates.length ≤ g.tauSize n := by
    unfold PCGen.tauSize; omega
  have hsum : T.size π + BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
      ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤
      (c₀ + 15) * (g.tauSize n + 1) ^ max d₀ 1 := by
    have h1 : T.size π ≤ c₀ * (g.tauSize n + 1) ^ max d₀ 1 :=
      le_trans hle' (Nat.mul_le_mul_left c₀ hd_le)
    have h2 : BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
        ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ 15 * (g.tauSize n + 1) := by
      omega
    have h3 : 15 * (g.tauSize n + 1) ≤ 15 * (g.tauSize n + 1) ^ max d₀ 1 :=
      Nat.mul_le_mul_left 15 h1_le
    calc T.size π + BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
          ((g.circ n).inLen + (g.circ n).gates.length) + 2
        ≤ c₀ * (g.tauSize n + 1) ^ max d₀ 1 + 15 * (g.tauSize n + 1) ^ max d₀ 1 := by omega
      _ = (c₀ + 15) * (g.tauSize n + 1) ^ max d₀ 1 := by ring
  have hK1 : 1 ≤ T.size π + BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
      ((g.circ n).inLen + (g.circ n).gates.length) + 2 := by omega
  have hS_bd : S.size π' ≤ c * (c₀ + 15) ^ K * (g.tauSize n + 1) ^ (K * max d₀ 1) := by
    calc S.size π' ≤ c * (T.size π + BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
          ((g.circ n).inLen + (g.circ n).gates.length) + 2) ^ k := hπ'
      _ ≤ c * (T.size π + BussFregePHP.cnfSize (tauCNF (g.circ n) b) +
          ((g.circ n).inLen + (g.circ n).gates.length) + 2) ^ K :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_right hK1 (le_max_left _ _))
      _ ≤ c * ((c₀ + 15) * (g.tauSize n + 1) ^ max d₀ 1) ^ K :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum K)
      _ = c * (c₀ + 15) ^ K * (g.tauSize n + 1) ^ (K * max d₀ 1) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc, Nat.mul_comm (max d₀ 1) K]
  exact absurd (hn₀ n hn b hb π') (Nat.not_lt.mpr hS_bd)

/-- Unconditional `HardFor` for `abrwLinearPCGen` in `PCR_F`, `PC_F`, and `AlgNS_F` across **every**
field `F` with `(2 : F) ≠ 0`. -/
theorem abrwLinearPCGen_hardFor_ne_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    HardFor (pcrCNFSystem F) abrwLinearPCGen ∧
    HardFor (pcCNFSystem F) abrwLinearPCGen ∧
    HardFor (algNSCNFSystem F) abrwLinearPCGen := by
  have hpcr : HardFor (pcrCNFSystem F) abrwLinearPCGen := by
    intro c d
    obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div_local c d 117 937 300000000000 (by decide)
    refine ⟨max 300000000000 n₁, fun n hn b hb π => ?_⟩
    have hlb := abrwLinearPCGen_pcr_exp_lb h2 n (le_trans (le_max_left _ _) hn) b hb π
    have hpoly := hn₁ n (le_trans (le_max_right _ _) hn)
    have hts : abrwLinearPCGen.tauSize n + 1 = 117 * n + 937 := by
      change (nwXorCircuit 8 (explicitExpanderMat (n + 8))).inLen +
        (nwXorCircuit 8 (explicitExpanderMat (n + 8))).gates.length +
        (nwXorCircuit 8 (explicitExpanderMat (n + 8))).outputs.length + 1 = 117 * n + 937
      have hs := nwXorCircuit_size 8 (explicitExpanderMat (n + 8))
      have hg : (xorCircuit 8).gates.length = 57 := by decide
      rw [hs.1, hs.2.1, hs.2.2, hg]; ring
    rw [hts]
    exact lt_of_lt_of_le hpoly hlb
  have hpc : HardFor (pcCNFSystem F) abrwLinearPCGen :=
    hardFor_of_bussPSimulates (pcr_p_simulates_pc F) hpcr
  have hns : HardFor (algNSCNFSystem F) abrwLinearPCGen :=
    hardFor_of_bussPSimulates (pc_p_simulates_algNS F) hpc
  exact ⟨hpcr, hpc, hns⟩

/-! ### 2B. Characteristic-`2` `O(n²)` `PC_F` and `PCR_F` Refutations on `abrwLinearPCGen` -/

private theorem genInIdx_constStudent (G : MultiOutputCircuit) (b : Word) (t : Nat) :
    genInIdx (G.inLen + G.gates.length) G (constStudent b) 0 t =
      if t < G.inLen then t else G.inLen + G.gates.length := by
  simp [genInIdx, blockWidth, constStudent]

private theorem genIdx_constStudent (G : MultiOutputCircuit) (b : Word) (o : Nat) :
    genIdx G (constStudent b) 0 o = G.inLen + o := by
  simp [genIdx, blockWidth, constStudent]

private theorem gateClauses_mem_gatesCNF {N : Nat} (inIdx gateIdx : Nat → Nat) :
    ∀ (j k : Nat) (gs : List OracleCircuit.Gate) (hk : k < gs.length) (c : Clause N),
      c ∈ gateClauses N inIdx gateIdx (j + k) gs[k] → c ∈ gatesCNF N inIdx gateIdx j gs
  | _, _, [], hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | j, 0, _ :: _, _, c, hc => by
      dsimp only [gatesCNF]
      exact List.mem_append_left _ (by simpa only [Nat.add_zero, List.getElem_cons_zero] using hc)
  | j, k + 1, _ :: gs, hk, c, hc =>
      List.mem_append_right _ (gateClauses_mem_gatesCNF inIdx gateIdx (j + 1) k gs
        (Nat.lt_of_succ_lt_succ hk) c (by rwa [show j + 1 + k = j + (k + 1) by omega]))

private theorem gateClauses_mem_tauCNF (G : MultiOutputCircuit) (b : Word)
    {k : Nat} (hk : k < G.gates.length) (c : Clause (G.inLen + G.gates.length))
    (hc : c ∈ gateClauses (G.inLen + G.gates.length)
      (fun t => if t < G.inLen then t else G.inLen + G.gates.length) (fun o => G.inLen + o) k G.gates[k]) :
    c ∈ tauCNF G b := by
  dsimp only [tauCNF, gameCNF, roundCNF, List.nil_append]
  have hst : (constStudent b).gates = [] := rfl
  rw [hst]; dsimp only [gatesCNF, List.nil_append]
  have hin : genInIdx (G.inLen + G.gates.length) G (constStudent b) 0 =
      (fun t => if t < G.inLen then t else G.inLen + G.gates.length) := funext (genInIdx_constStudent G b)
  have hgn : genIdx G (constStudent b) 0 = (fun o => G.inLen + o) := funext (genIdx_constStudent G b)
  exact List.mem_append_left _ (gateClauses_mem_gatesCNF (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
    (genIdx G (constStudent b) 0) 0 k G.gates hk c (by simpa only [hin, hgn, Nat.zero_add] using hc))

private theorem outUnitClause_mem_outClauses (G : MultiOutputCircuit) (b : Word) :
    ∀ (j k : Nat) (os : List Nat) (hk : k < os.length) (ho : os[k] < G.gates.length),
      [(⟨⟨G.inLen + os[k], Nat.add_lt_add_left ho G.inLen⟩, lookup b (j + k)⟩ :
        Lit (G.inLen + G.gates.length))] ∈ outClauses (G.inLen + G.gates.length) G (constStudent b) 0 j os
  | _, _, [], hk, _ => absurd hk (Nat.not_lt_zero _)
  | j, 0, o :: os, _, ho => by
      simp only [Nat.add_zero, List.getElem_cons_zero] at ho ⊢; dsimp only [outClauses]
      have hgn : genIdx G (constStudent b) 0 o = G.inLen + o := genIdx_constStudent G b o
      have hrt : ∀ sign : Bool,
          refTerm (G.inLen + G.gates.length) (genIdx G (constStudent b) 0) G.gates.length o sign =
            .lit ⟨⟨G.inLen + o, Nat.add_lt_add_left ho G.inLen⟩, sign⟩ := fun sign => by
        dsimp only [refTerm, varTerm]; simp only [ho, ↓reduceIte, hgn, Nat.add_lt_add_left ho G.inLen, ↓reduceDIte]
      have hwt : ∀ sign' : Bool,
          wireTerm (G.inLen + G.gates.length) G (constStudent b) 0 ((constStudent b).move 0 j) sign' =
            .const (lookup b j == sign') := fun _ => rfl
      cases hbi : lookup b j
      · exact List.mem_append_left _ (by rw [hrt false, hwt true, hbi]; simp [termsToClauses])
      · exact List.mem_append_right _ (List.mem_append_left _ (by rw [hrt true, hwt false, hbi]; simp [termsToClauses]))
  | j, k + 1, o :: os, hk, ho => by
      simp only [List.getElem_cons_succ] at ho ⊢
      have hrec := outUnitClause_mem_outClauses G b (j + 1) k os (Nat.lt_of_succ_lt_succ hk) ho
      exact List.mem_append_right _ (List.mem_append_right _ (by rwa [show j + 1 + k = j + (k + 1) by omega] at hrec))

private theorem outUnitClause_mem_tauCNF (G : MultiOutputCircuit) (hwf : G.WellFormed)
    (b : Word) {i : Nat} (hi : i < G.outputs.length) :
    [(⟨⟨G.inLen + G.outputs[i], Nat.add_lt_add_left (hwf.2 G.outputs[i] (List.getElem_mem hi)) G.inLen⟩,
      lookup b i⟩ : Lit (G.inLen + G.gates.length))] ∈ tauCNF G b := by
  dsimp only [tauCNF, gameCNF, roundCNF, List.nil_append]
  have hst : (constStudent b).gates = [] := rfl
  rw [hst]; dsimp only [gatesCNF, List.nil_append]
  exact List.mem_append_right _ (by
    simpa only [Nat.zero_add] using
      outUnitClause_mem_outClauses G b 0 i G.outputs hi (hwf.2 G.outputs[i] (List.getElem_mem hi)))

private structure PCAcc (F : Type) [CommRing F] {N : Nat} (axioms : List (MvPolynomial (Fin N) F)) where
  steps : List (PCStep F N)
  sumBound : Nat
  len_eq : (pcLines axioms steps).length = steps.length
  sum_le : ((pcLines axioms steps).map polySize).sum ≤ sumBound

private def PCAcc.HasLine {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (acc : PCAcc F axioms) (idx : Nat) (p : MvPolynomial (Fin N) F) : Prop :=
  idx < acc.steps.length ∧ (pcLines axioms acc.steps).getD idx 0 = p

private def PCAcc.Extends {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (old new : PCAcc F axioms) : Prop :=
  ∀ idx p, old.HasLine idx p → new.HasLine idx p

private theorem PCAcc.Extends.refl {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (acc : PCAcc F axioms) : acc.Extends acc := fun _ _ h => h

private theorem PCAcc.Extends.trans {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {a b c : PCAcc F axioms}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c := fun idx p h => h2 idx p (h1 idx p h)

private noncomputable def PCAcc.push {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (acc : PCAcc F axioms) (s : PCStep F N)
    {B : Nat} (hB : polySize (pcEvalStep axioms (pcLines axioms acc.steps) s) ≤ B) : PCAcc F axioms where
  steps := acc.steps ++ [s]
  sumBound := acc.sumBound + B
  len_eq := by
    dsimp only [pcLines] at acc ⊢; rw [pcLinesAux_append]; dsimp only [pcLinesAux]
    rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton]
    exact congrArg (· + 1) acc.len_eq
  sum_le := by
    dsimp only [pcLines]; rw [pcLinesAux_append]; dsimp only [pcLinesAux]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; exact Nat.add_le_add acc.sum_le hB

private theorem PCAcc.push_extends {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (acc : PCAcc F axioms) (s : PCStep F N)
    {B : Nat} (hB : polySize (pcEvalStep axioms (pcLines axioms acc.steps) s) ≤ B) : acc.Extends (acc.push s hB) := by
  intro idx p ⟨hidx, hp⟩
  refine ⟨by simp [PCAcc.push]; omega, ?_⟩
  dsimp only [PCAcc.push, pcLines]; rw [pcLinesAux_append]; dsimp only [pcLinesAux]
  have hlen : idx < (pcLinesAux axioms [] acc.steps).length := by
    change idx < (pcLines axioms acc.steps).length; rw [acc.len_eq]; exact hidx
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]

private theorem PCAcc.push_hasLine {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (acc : PCAcc F axioms) (s : PCStep F N)
    {B : Nat} (hB : polySize (pcEvalStep axioms (pcLines axioms acc.steps) s) ≤ B) :
    (acc.push s hB).HasLine acc.steps.length (pcEvalStep axioms (pcLines axioms acc.steps) s) := by
  refine ⟨by simp [PCAcc.push], ?_⟩
  dsimp only [PCAcc.push, pcLines]; rw [pcLinesAux_append]; dsimp only [pcLinesAux]
  have hlen : (pcLinesAux axioms [] acc.steps).length = acc.steps.length := acc.len_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

private structure PCOut {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} (start : PCAcc F axioms) (p : MvPolynomial (Fin N) F) (cost : Nat) where
  acc : PCAcc F axioms
  idx : Nat
  has : acc.HasLine idx p
  ext : start.Extends acc
  cost_le : acc.sumBound ≤ start.sumBound + cost

private abbrev PCRecipe (F : Type) [CommRing F] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) F)) (p : MvPolynomial (Fin N) F) (cost : Nat) : Type :=
  ∀ (acc : PCAcc F axioms), PCOut acc p cost

private def findClauseIdx {N : Nat} (c : Clause N) : List (Clause N) → Nat
  | [] => 0
  | d :: ds => if c = d then 0 else findClauseIdx c ds + 1

private theorem findClauseIdx_lt {N : Nat} {c : Clause N} :
    ∀ {l : List (Clause N)}, c ∈ l → findClauseIdx c l < l.length
  | [], h => by cases h
  | d :: ds, h => by
      dsimp only [findClauseIdx, List.length_cons]
      by_cases hcd : c = d
      · simp [hcd]
      · simp only [hcd, ↓reduceIte]; have := findClauseIdx_lt ((List.mem_cons.mp h).resolve_left hcd); omega

private theorem findClauseIdx_getElem {N : Nat} {c : Clause N} :
    ∀ {l : List (Clause N)} (h : c ∈ l), l[findClauseIdx c l]'(findClauseIdx_lt h) = c
  | [], h => by cases h
  | d :: ds, h => by
      dsimp only [findClauseIdx]
      by_cases hcd : c = d
      · subst hcd; simp
      · simp only [hcd, ↓reduceIte]; exact findClauseIdx_getElem ((List.mem_cons.mp h).resolve_left hcd)

private noncomputable def pcPushAxiom {F : Type} [CommRing F] {N : Nat}
    {cnf : CNF N} {c : Clause N} (hc : c ∈ cnf) {B : Nat} (hB : polySize (clausePoly F c) ≤ B) :
    PCRecipe F (cnf.map (clausePoly F)) (clausePoly F c) B := by
  intro acc
  let j := findClauseIdx c cnf
  let polyCnf := cnf.map (clausePoly F)
  have hj : j < polyCnf.length := by rw [List.length_map]; exact findClauseIdx_lt hc
  have hj_eq : polyCnf[j]'hj = clausePoly F c := by
    dsimp only [polyCnf]; rw [List.getElem_map, findClauseIdx_getElem hc]
  have hev : pcEvalStep polyCnf (pcLines polyCnf acc.steps) (.axiomStep j) = clausePoly F c := by
    dsimp only [pcEvalStep]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hj_eq]
  have hB' : polySize (pcEvalStep polyCnf (pcLines polyCnf acc.steps) (.axiomStep j)) ≤ B := by rwa [hev]
  refine ⟨acc.push (.axiomStep j) hB', acc.steps.length,
    by have hh := acc.push_hasLine (.axiomStep j) hB'; rwa [hev] at hh, acc.push_extends _ hB', by simp [PCAcc.push]⟩

private noncomputable def pcPushBool {F : Type} [CommRing F] {N : Nat} (axioms : List (MvPolynomial (Fin N) F))
    (v : Fin N) : PCRecipe F axioms (MvPolynomial.X v ^ 2 - MvPolynomial.X v) 2 := by
  intro acc
  have hB : polySize (pcEvalStep axioms (pcLines axioms acc.steps) (.boolStep v)) ≤ 2 := by
    dsimp only [pcEvalStep]; rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_
    rw [pow_two, polySize_neg]
    have := le_trans (polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin N) F) (MvPolynomial.X v))
      (Nat.mul_le_mul (polySize_X_le v) (polySize_X_le v))
    have := polySize_X_le (R := F) v; omega
  exact ⟨acc.push (.boolStep v) hB, acc.steps.length, acc.push_hasLine (.boolStep v) hB,
    acc.push_extends _ hB, by simp [PCAcc.push]⟩

private noncomputable def pcCombineLin {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {p₁ p₂ q : MvPolynomial (Fin N) F} {c₁ c₂ B : Nat}
    (a b : F) (r₁ : PCRecipe F axioms p₁ c₁) (r₂ : PCRecipe F axioms p₂ c₂)
    (heq : a • p₁ + b • p₂ = q) (hB : polySize q ≤ B) : PCRecipe F axioms q (c₁ + c₂ + B) := by
  intro acc; let o₁ := r₁ acc; let o₂ := r₂ o₁.acc
  have hev : pcEvalStep axioms (pcLines axioms o₂.acc.steps) (.lincomb a o₁.idx b o₂.idx) = q := by
    dsimp only [pcEvalStep]; rw [(o₂.ext o₁.idx p₁ o₁.has).2, o₂.has.2, heq]
  have hB' : polySize (pcEvalStep axioms (pcLines axioms o₂.acc.steps) (.lincomb a o₁.idx b o₂.idx)) ≤ B := by rwa [hev]
  refine ⟨o₂.acc.push (.lincomb a o₁.idx b o₂.idx) hB', o₂.acc.steps.length,
    by have hh := o₂.acc.push_hasLine (.lincomb a o₁.idx b o₂.idx) hB'; rwa [hev] at hh,
    o₁.ext.trans (o₂.ext.trans (o₂.acc.push_extends _ hB')),
    by dsimp only [PCAcc.push]; have := o₁.cost_le; have := o₂.cost_le; omega⟩

private noncomputable def pcMulVarEq {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {p q : MvPolynomial (Fin N) F} {c B : Nat}
    (v : Fin N) (r : PCRecipe F axioms p c) (heq : MvPolynomial.X v * p = q) (hB : polySize q ≤ B) :
    PCRecipe F axioms q (c + B) := by
  intro acc; let o := r acc
  have hev : pcEvalStep axioms (pcLines axioms o.acc.steps) (.mulVar o.idx v) = q := by
    dsimp only [pcEvalStep]; rw [o.has.2, heq]
  have hB' : polySize (pcEvalStep axioms (pcLines axioms o.acc.steps) (.mulVar o.idx v)) ≤ B := by rwa [hev]
  refine ⟨o.acc.push (.mulVar o.idx v) hB', o.acc.steps.length,
    by have hh := o.acc.push_hasLine (.mulVar o.idx v) hB'; rwa [hev] at hh,
    o.ext.trans (o.acc.push_extends _ hB'), by dsimp only [PCAcc.push]; have := o.cost_le; omega⟩

private noncomputable def pcRecipeWeakenCost {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {p : MvPolynomial (Fin N) F} {c₁ c₂ : Nat}
    (hc : c₁ ≤ c₂) (r : PCRecipe F axioms p c₁) : PCRecipe F axioms p c₂ := fun acc =>
  let o := r acc; ⟨o.acc, o.idx, o.has, o.ext, le_trans o.cost_le (Nat.add_le_add_left hc _)⟩

private theorem polySize_X_sub_X_le (F : Type) [CommRing F] {N : Nat} (a b : Fin N) :
    polySize (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) F) ≤ 2 := by
  rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]
  have := polySize_X_le (R := F) a; have := polySize_X_le (R := F) b; omega

private theorem polySize_one_sub_X_sub_X_le (F : Type) [CommRing F] {N : Nat} (a b : Fin N) :
    polySize (1 - MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) F) ≤ 3 := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have h1 : polySize (1 : MvPolynomial (Fin N) F) ≤ 1 := by rw [← MvPolynomial.C_1]; exact polySize_C_le (1 : F)
  have ha := polySize_X_le (R := F) a; have hb := polySize_X_le (R := F) b
  have h1a := polySize_add_le (1 : MvPolynomial (Fin N) F) (-MvPolynomial.X a)
  have h1ab := polySize_add_le ((1 : MvPolynomial (Fin N) F) + -MvPolynomial.X a) (-MvPolynomial.X b)
  rw [polySize_neg] at h1a h1ab; omega

private theorem polySize_X_sub_X_mul_X_le (F : Type) [CommRing F] {N : Nat} (g a b : Fin N) :
    polySize (MvPolynomial.X g - MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≤ 2 := by
  rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]
  have := polySize_X_le (R := F) g
  have := le_trans (polySize_mul_le (MvPolynomial.X a : MvPolynomial (Fin N) F) (MvPolynomial.X b))
    (Nat.mul_le_mul (polySize_X_le a) (polySize_X_le b)); omega

private theorem varTerm_lit_eq {N i : Nat} (hi : i < N) (s : Bool) : varTerm N i s = .lit ⟨⟨i, hi⟩, s⟩ := by
  dsimp only [varTerm]; split_ifs; rfl

private theorem refTerm_lit_eq {N : Nat} (gIdx : Nat → Nat) {b a : Nat} (ha : a < b) (hg : gIdx a < N) (s : Bool) :
    refTerm N gIdx b a s = .lit ⟨⟨gIdx a, hg⟩, s⟩ := by
  dsimp only [refTerm]; split_ifs; exact varTerm_lit_eq hg s

private noncomputable def pcRecipeInput {F : Type} [CommRing F] (G : MultiOutputCircuit) (b : Word)
    {k : Nat} (hk : k < G.gates.length) {t : Nat} (ht : t < G.inLen) (hgate : G.gates[k] = .input t) :
    let vg : Fin (G.inLen + G.gates.length) := ⟨G.inLen + k, Nat.add_lt_add_left hk _⟩
    let vin : Fin (G.inLen + G.gates.length) := ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)⟩
    PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X vg - MvPolynomial.X vin) 10 := by
  intro vg vin; let N := G.inLen + G.gates.length
  let inIdx : Nat → Nat := fun u => if u < G.inLen then u else N
  let gateIdx : Nat → Nat := fun o => G.inLen + o
  have hmem : ∀ c ∈ gateClauses N inIdx gateIdx k (.input t), c ∈ tauCNF G b :=
    fun c hc => gateClauses_mem_tauCNF G b hk c (by rwa [hgate])
  have hvtg : ∀ s, varTerm N (gateIdx k) s = .lit ⟨vg, s⟩ := fun s => varTerm_lit_eq (Nat.add_lt_add_left hk G.inLen) s
  have hvti : ∀ s, varTerm N (inIdx t) s = .lit ⟨vin, s⟩ := fun s => by
    dsimp only [inIdx]; simp only [ht, ↓reduceIte]
    exact varTerm_lit_eq (Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)) s
  let c₁ : Clause N := [⟨vg, false⟩, ⟨vin, true⟩]; let c₂ : Clause N := [⟨vg, true⟩, ⟨vin, false⟩]
  have hc₁ : c₁ ∈ tauCNF G b := hmem c₁ (List.mem_append_left _ (by rw [hvtg, hvti]; simp [termsToClauses, c₁]))
  have hc₂ : c₂ ∈ tauCNF G b := hmem c₂ (List.mem_append_right _ (by rw [hvtg, hvti]; simp [termsToClauses, c₂]))
  refine pcCombineLin (1 : F) (-1 : F) (pcPushAxiom hc₁ (by simpa [c₁] using polySize_clausePoly_le F c₁))
    (pcPushAxiom hc₂ (by simpa [c₂] using polySize_clausePoly_le F c₂)) ?_ (polySize_X_sub_X_le F vg vin)
  simp only [c₁, c₂, clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]; ring

private noncomputable def pcRecipeNeg {F : Type} [CommRing F] (G : MultiOutputCircuit) (b : Word)
    {k a : Nat} (hk : k < G.gates.length) (ha : a < k) (hgate : G.gates[k] = .neg a) :
    let vg : Fin (G.inLen + G.gates.length) := ⟨G.inLen + k, Nat.add_lt_add_left hk _⟩
    let va : Fin (G.inLen + G.gates.length) := ⟨G.inLen + a, Nat.add_lt_add_left (Nat.lt_trans ha hk) _⟩
    PCRecipe F ((tauCNF G b).map (clausePoly F)) (1 - MvPolynomial.X vg - MvPolynomial.X va) 11 := by
  intro vg va; let N := G.inLen + G.gates.length
  let inIdx : Nat → Nat := fun u => if u < G.inLen then u else N; let gateIdx : Nat → Nat := fun o => G.inLen + o
  have hmem : ∀ c ∈ gateClauses N inIdx gateIdx k (.neg a), c ∈ tauCNF G b :=
    fun c hc => gateClauses_mem_tauCNF G b hk c (by rwa [hgate])
  have hvtg : ∀ s, varTerm N (gateIdx k) s = .lit ⟨vg, s⟩ := fun s => varTerm_lit_eq (Nat.add_lt_add_left hk G.inLen) s
  have hrta : ∀ s, refTerm N gateIdx k a s = .lit ⟨va, s⟩ :=
    fun s => refTerm_lit_eq gateIdx ha (Nat.add_lt_add_left (Nat.lt_trans ha hk) G.inLen) s
  let c₁ : Clause N := [⟨vg, false⟩, ⟨va, false⟩]; let c₂ : Clause N := [⟨vg, true⟩, ⟨va, true⟩]
  have hc₁ : c₁ ∈ tauCNF G b := hmem c₁ (List.mem_append_left _ (by rw [hvtg, hrta]; simp [termsToClauses, c₁]))
  have hc₂ : c₂ ∈ tauCNF G b := hmem c₂ (List.mem_append_right _ (by rw [hvtg, hrta]; simp [termsToClauses, c₂]))
  refine pcCombineLin (-1 : F) (1 : F) (pcPushAxiom hc₁ (by simpa [c₁] using polySize_clausePoly_le F c₁))
    (pcPushAxiom hc₂ (by simpa [c₂] using polySize_clausePoly_le F c₂)) ?_ (polySize_one_sub_X_sub_X_le F vg va)
  simp only [c₁, c₂, clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]; ring

private noncomputable def pcRecipeConj {F : Type} [CommRing F] (G : MultiOutputCircuit) (b : Word)
    {k a c : Nat} (hk : k < G.gates.length) (ha : a < k) (hc_lt : c < k) (hgate : G.gates[k] = .conj a c) :
    let vg : Fin (G.inLen + G.gates.length) := ⟨G.inLen + k, Nat.add_lt_add_left hk _⟩
    let va : Fin (G.inLen + G.gates.length) := ⟨G.inLen + a, Nat.add_lt_add_left (Nat.lt_trans ha hk) _⟩
    let vc : Fin (G.inLen + G.gates.length) := ⟨G.inLen + c, Nat.add_lt_add_left (Nat.lt_trans hc_lt hk) _⟩
    PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X vg - MvPolynomial.X va * MvPolynomial.X vc) 24 := by
  intro vg va vc; let N := G.inLen + G.gates.length
  let inIdx : Nat → Nat := fun u => if u < G.inLen then u else N; let gateIdx : Nat → Nat := fun o => G.inLen + o
  have hmem : ∀ cl ∈ gateClauses N inIdx gateIdx k (.conj a c), cl ∈ tauCNF G b :=
    fun cl hcl => gateClauses_mem_tauCNF G b hk cl (by rwa [hgate])
  have hvtg : ∀ s, varTerm N (gateIdx k) s = .lit ⟨vg, s⟩ := fun s => varTerm_lit_eq (Nat.add_lt_add_left hk G.inLen) s
  have hrta : ∀ s, refTerm N gateIdx k a s = .lit ⟨va, s⟩ :=
    fun s => refTerm_lit_eq gateIdx ha (Nat.add_lt_add_left (Nat.lt_trans ha hk) G.inLen) s
  have hrtc : ∀ s, refTerm N gateIdx k c s = .lit ⟨vc, s⟩ :=
    fun s => refTerm_lit_eq gateIdx hc_lt (Nat.add_lt_add_left (Nat.lt_trans hc_lt hk) G.inLen) s
  let c₁ : Clause N := [⟨vg, false⟩, ⟨va, true⟩]; let c₂ : Clause N := [⟨vg, false⟩, ⟨vc, true⟩]
  let c₃ : Clause N := [⟨vg, true⟩, ⟨va, false⟩, ⟨vc, false⟩]
  have hc₁ : c₁ ∈ tauCNF G b := hmem c₁ (List.mem_append_left _ (by rw [hvtg, hrta]; simp [termsToClauses, c₁]))
  have hc₂ : c₂ ∈ tauCNF G b :=
    hmem c₂ (List.mem_append_right _ (List.mem_append_left _ (by rw [hvtg, hrtc]; simp [termsToClauses, c₂])))
  have hc₃ : c₃ ∈ tauCNF G b :=
    hmem c₃ (List.mem_append_right _ (List.mem_append_right _ (by rw [hvtg, hrta, hrtc]; simp [termsToClauses, c₃])))
  let r₁ := pcPushAxiom hc₁ (by simpa [c₁] using polySize_clausePoly_le F c₁)
  let r₂ := pcPushAxiom hc₂ (by simpa [c₂] using polySize_clausePoly_le F c₂)
  let r₃ := pcPushAxiom hc₃ (by simpa [c₃] using polySize_clausePoly_le F c₃)
  let rm₂ := pcMulVarEq va r₂ rfl (le_trans (polySize_mul_le _ _)
    (Nat.mul_le_mul (polySize_X_le va) (by simpa [c₂] using polySize_clausePoly_le F c₂)))
  let pS : MvPolynomial (Fin N) F := MvPolynomial.X vg - MvPolynomial.X vg * MvPolynomial.X va * MvPolynomial.X vc
  have hpS_sz : polySize pS ≤ 2 := by
    dsimp only [pS]; rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]
    have := polySize_X_le (R := F) vg
    have := le_trans (polySize_mul_le (MvPolynomial.X vg * MvPolynomial.X va : MvPolynomial (Fin N) F)
      (MvPolynomial.X vc)) (Nat.mul_le_mul (le_trans (polySize_mul_le _ _)
        (Nat.mul_le_mul (polySize_X_le vg) (polySize_X_le va))) (polySize_X_le vc)); omega
  let rS := pcCombineLin (1 : F) (1 : F) r₁ rm₂ (by
    simp only [c₁, c₂, clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, one_smul, pS]; ring) hpS_sz
  exact pcCombineLin (1 : F) (-1 : F) rS r₃ (by
    simp only [c₃, clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, pS]; ring) (polySize_X_sub_X_mul_X_le F vg va vc)

private theorem mv_two_eq_zero {F : Type} [CommRing F] {N : Nat} (h2 : (2 : F) = 0) :
    (2 : MvPolynomial (Fin N) F) = 0 := by
  rw [← one_add_one_eq_two, ← MvPolynomial.C_1, ← map_add, one_add_one_eq_two, h2, map_zero]

private theorem eq_of_sub_eq_two_mul {F : Type} [CommRing F] {N : Nat} (h2 : (2 : F) = 0)
    {p q : MvPolynomial (Fin N) F} (s : MvPolynomial (Fin N) F) (h : p - q = 2 * s) : p = q := by
  have h2m : (2 : MvPolynomial (Fin N) F) = 0 := mv_two_eq_zero h2; rw [h2m, zero_mul] at h; exact sub_eq_zero.mp h

private noncomputable def pcAdd {F : Type} [CommRing F] {N : Nat} {axioms : List (MvPolynomial (Fin N) F)}
    {p₁ p₂ q : MvPolynomial (Fin N) F} {c₁ c₂ B : Nat} (r₁ : PCRecipe F axioms p₁ c₁) (r₂ : PCRecipe F axioms p₂ c₂)
    (heq : p₁ + p₂ = q) (hB : polySize q ≤ B) : PCRecipe F axioms q (c₁ + c₂ + B) :=
  pcCombineLin (1 : F) (1 : F) r₁ r₂ (by simpa only [one_smul] using heq) hB

private noncomputable def pcPushZero {F : Type} [CommRing F] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) F)) : PCRecipe F axioms 0 0 := by
  intro acc
  have hev : pcEvalStep axioms (pcLines axioms acc.steps) (.lincomb (0 : F) 0 0 0) = 0 := by simp [pcEvalStep]
  have hB : polySize (pcEvalStep axioms (pcLines axioms acc.steps) (.lincomb (0 : F) 0 0 0)) ≤ 0 := by
    rw [hev]; simp [polySize]
  refine ⟨acc.push (.lincomb (0 : F) 0 0 0) hB, acc.steps.length,
    by have hh := acc.push_hasLine (.lincomb (0 : F) 0 0 0) hB; rwa [hev] at hh,
    acc.push_extends _ hB, by simp [PCAcc.push]⟩

private theorem polySize_add2_le {F : Type} [CommRing F] {N : Nat} {p₁ p₂ : MvPolynomial (Fin N) F}
    (h₁ : polySize p₁ ≤ 1) (h₂ : polySize p₂ ≤ 1) : polySize (p₁ + p₂) ≤ 2 := le_trans (polySize_add_le _ _) (by omega)

private theorem polySize_add3_le {F : Type} [CommRing F] {N : Nat} {p₁ p₂ p₃ : MvPolynomial (Fin N) F}
    (h₁ : polySize p₁ ≤ 1) (h₂ : polySize p₂ ≤ 1) (h₃ : polySize p₃ ≤ 1) : polySize (p₁ + p₂ + p₃) ≤ 3 :=
  le_trans (polySize_add_le _ _) (by have := polySize_add2_le h₁ h₂; omega)

private theorem polySize_add4_le {F : Type} [CommRing F] {N : Nat} {p₁ p₂ p₃ p₄ : MvPolynomial (Fin N) F}
    (h₁ : polySize p₁ ≤ 1) (h₂ : polySize p₂ ≤ 1) (h₃ : polySize p₃ ≤ 1) (h₄ : polySize p₄ ≤ 1) :
    polySize (p₁ + p₂ + p₃ + p₄) ≤ 4 := le_trans (polySize_add_le _ _) (by have := polySize_add3_le h₁ h₂ h₃; omega)

private theorem polySize_add5_le {F : Type} [CommRing F] {N : Nat} {p₁ p₂ p₃ p₄ p₅ : MvPolynomial (Fin N) F}
    (h₁ : polySize p₁ ≤ 1) (h₂ : polySize p₂ ≤ 1) (h₃ : polySize p₃ ≤ 1)
    (h₄ : polySize p₄ ≤ 1) (h₅ : polySize p₅ ≤ 1) : polySize (p₁ + p₂ + p₃ + p₄ + p₅) ≤ 5 :=
  le_trans (polySize_add_le _ _) (by have := polySize_add4_le h₁ h₂ h₃ h₄; omega)

private theorem polySize_xx_le {F : Type} [CommRing F] {N : Nat} (u v : Fin N) :
    polySize (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin N) F) ≤ 1 :=
  le_trans (polySize_mul_le _ _)
    (le_trans (Nat.mul_le_mul (polySize_X_le (R := F) u) (polySize_X_le (R := F) v)) (by decide))

private theorem polySize_xxx_le {F : Type} [CommRing F] {N : Nat} (u v w : Fin N) :
    polySize (MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w : MvPolynomial (Fin N) F) ≤ 1 :=
  le_trans (polySize_mul_le _ _)
    (le_trans (Nat.mul_le_mul (polySize_xx_le (F := F) u v) (polySize_X_le (R := F) w)) (by decide))

private noncomputable def pcXorElimProd {F : Type} [CommRing F] (h2 : (2 : F) = 0) {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {g0 va vc : Fin N}
    (r0 : PCRecipe F axioms (MvPolynomial.X g0 - MvPolynomial.X va * MvPolynomial.X vc) 24) :
    PCRecipe F axioms (MvPolynomial.X g0 * MvPolynomial.X va + MvPolynomial.X va * MvPolynomial.X vc) 32 := by
  have hsub : ∀ p q : MvPolynomial (Fin N) F, polySize p ≤ 1 → polySize q ≤ 1 → polySize (p - q) ≤ 2 :=
    fun p q hp hq => by rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]; omega
  let rm0 := pcMulVarEq va r0 (show MvPolynomial.X va * (MvPolynomial.X g0 - MvPolynomial.X va * MvPolynomial.X vc) =
      MvPolynomial.X va * MvPolynomial.X g0 - MvPolynomial.X va * MvPolynomial.X va * MvPolynomial.X vc by ring)
    (hsub _ _ (polySize_xx_le va g0) (polySize_xxx_le va va vc))
  let rba := pcMulVarEq vc (pcPushBool axioms va)
    (show MvPolynomial.X vc * (MvPolynomial.X va ^ 2 - MvPolynomial.X va) =
      MvPolynomial.X vc * MvPolynomial.X va * MvPolynomial.X va - MvPolynomial.X vc * MvPolynomial.X va by ring)
    (hsub _ _ (polySize_xxx_le vc va va) (polySize_xx_le vc va))
  exact pcAdd rm0 rba (eq_of_sub_eq_two_mul h2 (-MvPolynomial.X va * MvPolynomial.X vc) (by ring))
    (polySize_add2_le (polySize_xx_le g0 va) (polySize_xx_le va vc))

private noncomputable def pcCast {F : Type} [CommRing F] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {p q : MvPolynomial (Fin N) F} {c : Nat}
    (heq : p = q) (r : PCRecipe F axioms p c) : PCRecipe F axioms q c := fun acc =>
  let o := r acc; ⟨o.acc, o.idx, heq ▸ o.has, o.ext, o.cost_le⟩

private theorem mv_neg_eq {F : Type} [CommRing F] {N : Nat} (h2 : (2 : F) = 0)
    (p : MvPolynomial (Fin N) F) : -p = p := by
  have h2m : (2 : MvPolynomial (Fin N) F) = 0 := mv_two_eq_zero h2
  have hpp : p + p = 0 := by calc p + p = (2 : MvPolynomial (Fin N) F) * p := by ring
    _ = 0 * p := by rw [h2m]
    _ = 0 := zero_mul p
  exact (eq_neg_of_add_eq_zero_left hpp).symm

private theorem mv_sub_eq_add {F : Type} [CommRing F] {N : Nat} (h2 : (2 : F) = 0)
    (p q : MvPolynomial (Fin N) F) : p - q = p + q := by rw [sub_eq_add_neg, mv_neg_eq h2 q]

private noncomputable def pcRecipeXor2 {F : Type} [CommRing F] (h2 : (2 : F) = 0) (G : MultiOutputCircuit)
    (b : Word) {a c base : Nat} (ha : a < base) (hc : c < base) (hbase : base + 6 < G.gates.length)
    (hblock : ∀ o : Nat, (ho : o < 7) →
      let xg := xor2Gates a c base; G.gates[base + o]'(by omega) = xg[o]'(by simp [xg, xor2Gates]; omega)) :
    let vg6 : Fin (G.inLen + G.gates.length) := ⟨G.inLen + (base + 6), by omega⟩
    let va : Fin (G.inLen + G.gates.length) := ⟨G.inLen + a, by omega⟩
    let vc : Fin (G.inLen + G.gates.length) := ⟨G.inLen + c, by omega⟩
    PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X vg6 + MvPolynomial.X va + MvPolynomial.X vc) 372 := by
  intro vg6 va vc; let N := G.inLen + G.gates.length; let ax := (tauCNF G b).map (clausePoly F)
  let g0 : Fin N := ⟨G.inLen + base, by omega⟩; let g1 : Fin N := ⟨G.inLen + (base + 1), by omega⟩
  let g2 : Fin N := ⟨G.inLen + (base + 2), by omega⟩; let g3 : Fin N := ⟨G.inLen + (base + 3), by omega⟩
  let g4 : Fin N := ⟨G.inLen + (base + 4), by omega⟩; let g5 : Fin N := ⟨G.inLen + (base + 5), by omega⟩
  have hn : ∀ u v : Fin N, 1 - MvPolynomial.X u - MvPolynomial.X v =
      (1 : MvPolynomial (Fin N) F) + MvPolynomial.X u + MvPolynomial.X v :=
    fun u v => by rw [mv_sub_eq_add h2, mv_sub_eq_add h2]
  let r0Raw0 := pcRecipeConj (F := F) G b (k := base) (a := a) (c := c) (by omega) ha hc
    (by simpa [xor2Gates] using hblock 0 (by decide))
  let r0Raw : PCRecipe F ax (MvPolynomial.X g0 - MvPolynomial.X va * MvPolynomial.X vc) 24 :=
    pcCast (congrArg₂ (· - ·) (congrArg MvPolynomial.X (Fin.ext rfl))
      (congrArg₂ (· * ·) (congrArg MvPolynomial.X (Fin.ext rfl)) (congrArg MvPolynomial.X (Fin.ext rfl)))) r0Raw0
  let r0 := pcCast (mv_sub_eq_add h2 _ _) r0Raw
  let r1 : PCRecipe F ax (1 + MvPolynomial.X g1 + MvPolynomial.X g0) 11 :=
    pcCast (by rw [hn g1 g0]) (pcRecipeNeg (F := F) G b (k := base + 1) (a := base) (by omega)
      (Nat.lt_succ_self base) (by simpa [xor2Gates] using hblock 1 (by decide)))
  let r2 : PCRecipe F ax (1 + MvPolynomial.X g2 + MvPolynomial.X va) 11 :=
    pcCast (by rw [hn g2 va]) (pcRecipeNeg (F := F) G b (k := base + 2) (a := a) (by omega)
      (by omega) (by simpa [xor2Gates] using hblock 2 (by decide)))
  let r3 : PCRecipe F ax (1 + MvPolynomial.X g3 + MvPolynomial.X vc) 11 :=
    pcCast (by rw [hn g3 vc]) (pcRecipeNeg (F := F) G b (k := base + 3) (a := c) (by omega)
      (by omega) (by simpa [xor2Gates] using hblock 3 (by decide)))
  let r4 : PCRecipe F ax (MvPolynomial.X g4 + MvPolynomial.X g2 * MvPolynomial.X g3) 24 :=
    pcCast (mv_sub_eq_add h2 (MvPolynomial.X g4) (MvPolynomial.X g2 * MvPolynomial.X g3))
      (pcRecipeConj (F := F) G b (k := base + 4) (a := base + 2) (c := base + 3)
        (by omega) (by omega) (by omega) (by simpa [xor2Gates] using hblock 4 (by decide)))
  let r5 : PCRecipe F ax (1 + MvPolynomial.X g5 + MvPolynomial.X g4) 11 :=
    pcCast (by rw [hn g5 g4]) (pcRecipeNeg (F := F) G b (k := base + 5) (a := base + 4) (by omega)
      (Nat.lt_succ_self (base + 4)) (by simpa [xor2Gates] using hblock 5 (by decide)))
  let r6 : PCRecipe F ax (MvPolynomial.X vg6 + MvPolynomial.X g1 * MvPolynomial.X g5) 24 :=
    pcCast (mv_sub_eq_add h2 (MvPolynomial.X vg6) (MvPolynomial.X g1 * MvPolynomial.X g5))
      (pcRecipeConj (F := F) G b (k := base + 6) (a := base + 1) (c := base + 5)
        (by omega) (by omega) (by omega) (by simpa [xor2Gates] using hblock 6 (by decide)))
  have h1 : polySize (1 : MvPolynomial (Fin N) F) ≤ 1 := by rw [← MvPolynomial.C_1]; exact polySize_C_le (1 : F)
  have hx : ∀ v : Fin N, polySize (MvPolynomial.X v : MvPolynomial (Fin N) F) ≤ 1 := fun v => polySize_X_le (R := F) v
  have hxx := polySize_xx_le (F := F) (N := N)
  let rm2 := pcMulVarEq g3 r2 (by ring) (polySize_add3_le (hx g3) (hxx g3 g2) (hxx g3 va))
  let rm3 := pcMulVarEq va r3 (by ring) (polySize_add3_le (hx va) (hxx va g3) (hxx va vc))
  let rd1a := pcAdd rm2 rm3 (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g3 * MvPolynomial.X va) (by ring))
    (polySize_add4_le (hx va) (hx g3) (hxx g2 g3) (hxx va vc))
  let rd1b := pcAdd r4 r3 (by ring) (polySize_add5_le (hx g4) (hxx g2 g3) h1 (hx g3) (hx vc))
  let rd1 := pcAdd rd1a rd1b
    (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g3 + MvPolynomial.X g2 * MvPolynomial.X g3) (by ring))
    (polySize_add5_le (hx g4) h1 (hx va) (hx vc) (hxx va vc))
  let rd2 := pcAdd rd1 r0 (eq_of_sub_eq_two_mul h2 (MvPolynomial.X va * MvPolynomial.X vc) (by ring))
    (polySize_add5_le (hx g4) h1 (hx va) (hx vc) (hx g0))
  let rd3 := pcAdd r5 rd2 (eq_of_sub_eq_two_mul h2 (1 + MvPolynomial.X g4) (by ring))
    (polySize_add4_le (hx g5) (hx va) (hx vc) (hx g0))
  let rm1 := pcMulVarEq g5 r1 (by ring) (polySize_add3_le (hx g5) (hxx g5 g1) (hxx g5 g0))
  let rd5 := pcAdd r6 rm1 (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g5 * MvPolynomial.X g1) (by ring))
    (polySize_add3_le (hx vg6) (hx g5) (hxx g0 g5))
  let rd53 := pcAdd rd5 rd3 (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g5) (by ring))
    (polySize_add5_le (hx vg6) (hx va) (hx vc) (hx g0) (hxx g0 g5))
  let rm4 := pcMulVarEq g0 rd3 (by ring) (polySize_add4_le (hxx g0 g5) (hxx g0 va) (hxx g0 vc) (hxx g0 g0))
  let rbg0 := pcCast (by rw [mv_sub_eq_add h2, pow_two]) (pcPushBool ax g0)
  let rs4 := pcAdd rm4 rbg0 (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g0 * MvPolynomial.X g0) (by ring))
    (polySize_add4_le (hxx g0 g5) (hxx g0 va) (hxx g0 vc) (hx g0))
  let rd534 := pcAdd rd53 rs4
    (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g0 * MvPolynomial.X g5 + MvPolynomial.X g0) (by ring))
    (polySize_add5_le (hx vg6) (hx va) (hx vc) (hxx g0 va) (hxx g0 vc))
  let rpA := pcXorElimProd h2 r0Raw
  let rpB := pcXorElimProd h2 (g0 := g0) (va := vc) (vc := va) (pcCast (by rw [mul_comm (MvPolynomial.X va)]) r0Raw)
  let rpAB := pcAdd rpA rpB (eq_of_sub_eq_two_mul h2 (MvPolynomial.X va * MvPolynomial.X vc) (by ring))
    (polySize_add2_le (hxx g0 va) (hxx g0 vc))
  exact pcRecipeWeakenCost (by decide) (pcAdd rd534 rpAB
    (eq_of_sub_eq_two_mul h2 (MvPolynomial.X g0 * MvPolynomial.X va + MvPolynomial.X g0 * MvPolynomial.X vc) (by ring))
    (polySize_add3_le (hx vg6) (hx va) (hx vc)))

private theorem nwGates_getElem? {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit) :
    ∀ (k : Nat), k ≤ m → (nwGates ℓ S C k).length = k * C.gates.length ∧
      ∀ (j r₀ : Nat), j < k → (hr₀ : r₀ < C.gates.length) →
        let gs := nwGates ℓ S C k
        gs[j * C.gates.length + r₀]? = some (relocGate (nwInputMap ℓ S j) (j * C.gates.length) (C.gates[r₀]'hr₀))
  | 0, _ => ⟨nwGates_length ℓ S C 0, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      obtain ⟨hlen, hget⟩ := nwGates_getElem? ℓ S C k (Nat.le_of_succ_le hk)
      refine ⟨nwGates_length ℓ S C (k + 1), fun j r₀ hj hr₀ => ?_⟩; dsimp only [nwGates]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [List.getElem?_append_left (by rw [hlen]; have : j + 1 ≤ k := hlt; nlinarith)]; exact hget j r₀ hlt hr₀
      · rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_eq_getElem hr₀]; rfl

private theorem xorGatesChain_getElem?_of_le :
    ∀ (k t : Nat), t ≤ k → ∀ r : Nat, r < 8 * t + 1 →
      let ck := xorGatesChain k; let ct := xorGatesChain t; ck[r]? = ct[r]?
  | 0, t, ht, _, _ => by have ht0 : t = 0 := (by omega); subst ht0; rfl
  | k + 1, t, ht, r, hr => by
      dsimp only
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · dsimp only [xorGatesChain]
        rw [List.getElem?_append_left (by simp [xorGatesChain_length]; omega),
          List.getElem?_append_left (by simp [xorGatesChain_length]; omega)]
        exact xorGatesChain_getElem?_of_le k t (Nat.lt_succ_iff.mp hlt) r hr
      · rfl

private theorem xorCircuit8_gate_input {t : Nat} (ht : t < 7) :
    (xorCircuit 8).gates[8 * t + 1]'(by simp [xorCircuit]; omega) = .input (t + 1) := by
  have hq : let c7 := xorGatesChain 7; c7[8 * t + 1]? = some (.input (t + 1)) := by
    dsimp only; have hs := xorGatesChain_getElem?_of_le 7 (t + 1) (by omega) (8 * t + 1) (by omega)
    dsimp only at hs; rw [hs]; dsimp only [xorGatesChain]
    rw [List.getElem?_append_left (by simp [xorGatesChain_length]),
      List.getElem?_append_right (by simp [xorGatesChain_length]), List.getElem?_singleton]
    simp [xorGatesChain_length]
  exact Option.some.inj ((List.getElem?_eq_getElem (by simp [xorCircuit]; omega)).symm.trans hq)

private theorem xorCircuit8_gate_xor2 {t o : Nat} (ht : t < 7) (ho : o < 7) :
    let xg := xor2Gates (8 * t) (8 * t + 1) (8 * t + 2)
    (xorCircuit 8).gates[8 * t + 2 + o]'(by simp [xorCircuit]; omega) = xg[o]'(by simp [xg]; omega) := by
  intro xg
  have hq : let c7 := xorGatesChain 7; c7[8 * t + 2 + o]? = xg[o]? := by
    dsimp only; have hs := xorGatesChain_getElem?_of_le 7 (t + 1) (by omega) (8 * t + 2 + o) (by omega)
    dsimp only at hs; rw [hs]; dsimp only [xorGatesChain]
    rw [List.getElem?_append_right (by simp [xorGatesChain_length])]; simp [xorGatesChain_length, xg]
  exact Option.some.inj ((List.getElem?_eq_getElem (by simp [xorCircuit]; omega)).symm.trans
    (hq.trans (List.getElem?_eq_getElem (by simp [xg]; omega))))

private theorem nwXorCircuit_gate_input0 {m k : Nat} (M : F2Matrix m k) (hwt : HasExactRowWeight M 8) (i : Fin m) :
    let rs := rowSupport M i; let col0 := rs[0]'(by simp only [rs]; rw [hwt i]; omega)
    (nwXorCircuit 8 M).gates[i.val * 57]'(by
      rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; nlinarith [i.isLt]) =
      .input col0.val := by
  intro rs col0
  have hg := (nwGates_getElem? 8 (matrixSetSystem M) (xorCircuit 8) m (le_refl _)).2 i.val 0 i.isLt (by decide)
  have hlen57 : (xorCircuit 8).gates.length = 57 := by decide
  simp only [hlen57, Nat.add_zero] at hg
  have hbody : relocGate (nwInputMap 8 (matrixSetSystem M) i.val) (i.val * 57)
      ((xorCircuit 8).gates[0]'(by decide)) = .input col0.val := by
    rw [show (xorCircuit 8).gates[0]'(by decide) = .input 0 from rfl]; dsimp only [relocGate, nwInputMap]
    simp only [i.isLt, ↓reduceDIte, show (0 : Nat) < 8 by decide, ↓reduceIte, finsetElems_matrixSetSystem]
    congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, hwt i]; decide),
      Option.getD_some, List.getElem_map]
  rw [hbody] at hg; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hg)

private theorem nwXorCircuit_gate_input_succ {m k : Nat} (M : F2Matrix m k)
    (hwt : HasExactRowWeight M 8) (i : Fin m) {t : Nat} (ht : t < 7) :
    let rs := rowSupport M i; let colt := rs[t + 1]'(by simp only [rs]; rw [hwt i]; omega)
    (nwXorCircuit 8 M).gates[i.val * 57 + (8 * t + 1)]'(by
      rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith) =
      .input colt.val := by
  intro rs colt
  have hg := (nwGates_getElem? 8 (matrixSetSystem M) (xorCircuit 8) m (le_refl _)).2
    i.val (8 * t + 1) i.isLt (by simp [xorCircuit]; omega)
  have hlen57 : (xorCircuit 8).gates.length = 57 := by decide
  simp only [hlen57] at hg
  have hbody : relocGate (nwInputMap 8 (matrixSetSystem M) i.val) (i.val * 57)
      ((xorCircuit 8).gates[8 * t + 1]'(by simp [xorCircuit]; omega)) = .input colt.val := by
    rw [xorCircuit8_gate_input ht]; dsimp only [relocGate, nwInputMap]
    simp only [i.isLt, ↓reduceDIte, show t + 1 < 8 by omega, ↓reduceIte, finsetElems_matrixSetSystem]
    congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, hwt i]; omega),
      Option.getD_some, List.getElem_map]
  rw [hbody] at hg; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hg)

private theorem nwXorCircuit_gate_xor2 {m k : Nat} (M : F2Matrix m k) (i : Fin m)
    {t o : Nat} (ht : t < 7) (ho : o < 7) :
    let xg := xor2Gates (i.val * 57 + 8 * t) (i.val * 57 + 8 * t + 1) (i.val * 57 + 8 * t + 2)
    (nwXorCircuit 8 M).gates[i.val * 57 + 8 * t + 2 + o]'(by
      rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith) =
      xg[o]'(by simp [xg, xor2Gates]; omega) := by
  intro xg
  have hg := (nwGates_getElem? 8 (matrixSetSystem M) (xorCircuit 8) m (le_refl _)).2
    i.val (8 * t + 2 + o) i.isLt (by simp [xorCircuit]; omega)
  have hlen57 : (xorCircuit 8).gates.length = 57 := by decide
  simp only [hlen57] at hg
  have hmap : (xor2Gates (8 * t) (8 * t + 1) (8 * t + 2)).map
      (relocGate (nwInputMap 8 (matrixSetSystem M) i.val) (i.val * 57)) = xg := by
    simp only [xg, xor2Gates, List.map_cons, List.map_nil, relocGate, Nat.add_assoc]
  have hbody : relocGate (nwInputMap 8 (matrixSetSystem M) i.val) (i.val * 57)
      ((xorCircuit 8).gates[8 * t + 2 + o]'(by simp [xorCircuit]; omega)) = xg[o]'(by simp [xg, xor2Gates]; omega) := by
    rw [xorCircuit8_gate_xor2 ht ho]
    have hxlen : o < (xor2Gates (8 * t) (8 * t + 1) (8 * t + 2)).length := by simp [xor2Gates]; omega
    let x2m := (xor2Gates (8 * t) (8 * t + 1) (8 * t + 2)).map
      (relocGate (nwInputMap 8 (matrixSetSystem M) i.val) (i.val * 57))
    have hq1 : x2m[o]? = xg[o]? := by dsimp only [x2m]; rw [hmap]
    dsimp only [x2m] at hq1
    rw [List.getElem?_map, List.getElem?_eq_getElem hxlen,
      List.getElem?_eq_getElem (by simp [xg, xor2Gates]; omega)] at hq1
    exact Option.some.inj hq1
  rw [show i.val * 57 + (8 * t + 2 + o) = i.val * 57 + 8 * t + 2 + o by omega, hbody] at hg
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hg)

private theorem polySize_sum_X_le {F : Type} [CommRing F] {N : Nat} (vs : List (Fin N)) :
    polySize ((vs.map fun v => (MvPolynomial.X v : MvPolynomial (Fin N) F)).sum) ≤ vs.length := by
  induction vs with
  | nil => simp [polySize]
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      exact le_trans (polySize_add_le _ _) (by have := polySize_X_le (R := F) v; omega)

private theorem polySize_sum_linear_vars {F : Type} [CommRing F] {N : Nat} (vs : List (Fin N)) (c : F) :
    polySize ((vs.map fun v => MvPolynomial.X v).sum + MvPolynomial.C c) ≤ vs.length + 1 :=
  le_trans (polySize_add_le _ _) (Nat.add_le_add (polySize_sum_X_le vs) (polySize_C_le c))

private theorem list_take_succ_eq_append {α : Type} :
    ∀ (n : Nat) {l : List α} (hn : n < l.length), l.take (n + 1) = l.take n ++ [l[n]]
  | 0, _ :: _, _ => rfl
  | n + 1, x :: xs, hn => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (list_take_succ_eq_append n (Nat.lt_of_succ_lt_succ hn))

private def nwInVar {m k : Nat} (M : F2Matrix m k) (j : Fin k) :
    Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length) :=
  ⟨j.val, by rw [(nwXorCircuit_size 8 M).1]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

private noncomputable def pcRecipeRowPrefix {F : Type} [CommRing F] (h2 : (2 : F) = 0)
    {m k : Nat} (M : F2Matrix m k) (hwt : HasExactRowWeight M 8) (b : Word) (i : Fin m) :
    ∀ (t : Nat) (ht : t < 8),
      let G := nwXorCircuit 8 M
      let vg : Fin (G.inLen + G.gates.length) := ⟨G.inLen + (i.val * 57 + 8 * t), by
        rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith⟩
      let rhs := (((rowSupport M i).take (t + 1)).map fun j => MvPolynomial.X (nwInVar M j)).sum
      PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X vg + rhs) (10 + 410 * t)
  | 0, _ => by
      intro G vg rhs; let rs := rowSupport M i; let col0 := rs[0]'(by simp only [rs]; rw [hwt i]; omega)
      have hk : i.val * 57 < G.gates.length := by
        rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; nlinarith [i.isLt]
      have hcol : col0.val < G.inLen := by rw [(nwXorCircuit_size 8 M).1]; exact col0.isLt
      have htake1 : (rowSupport M i).take 1 = [col0] := by
        simpa only [List.take_zero, List.nil_append] using list_take_succ_eq_append 0 (by rw [hwt i]; omega)
      have hrhs : rhs = MvPolynomial.X (nwInVar M col0) := by
        dsimp only [rhs]; rw [htake1, List.map_singleton, List.sum_singleton]
      exact pcCast (by rw [hrhs, mv_sub_eq_add h2]; rfl) (pcRecipeInput G b hk hcol (nwXorCircuit_gate_input0 M hwt i))
  | t + 1, ht => by
      intro G vg rhs; have ht8 : t < 8 := Nat.lt_of_succ_lt ht; have ht7 : t < 7 := Nat.lt_of_succ_lt_succ ht
      let prevR := pcRecipeRowPrefix h2 M hwt b i t ht8
      let rs := rowSupport M i; let colt := rs[t + 1]'(by simp only [rs]; rw [hwt i]; omega)
      have hkt : i.val * 57 + (8 * t + 1) < G.gates.length := by
        rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith
      have hcol : colt.val < G.inLen := by rw [(nwXorCircuit_size 8 M).1]; exact colt.isLt
      let rIn := pcCast (mv_sub_eq_add h2 _ _) (pcRecipeInput G b hkt hcol (nwXorCircuit_gate_input_succ M hwt i ht7))
      have hbase : i.val * 57 + 8 * t + 2 + 6 < G.gates.length := by
        rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith
      let rX2 := pcRecipeXor2 h2 G b (by omega) (by omega) hbase (fun o ho => nwXorCircuit_gate_xor2 M i ht7 ho)
      let vIn : Fin (G.inLen + G.gates.length) :=
        ⟨G.inLen + (i.val * 57 + (8 * t + 1)), Nat.add_lt_add_left hkt G.inLen⟩
      let va : Fin (G.inLen + G.gates.length) := ⟨G.inLen + (i.val * 57 + 8 * t), by
        rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]; have := i.isLt; nlinarith⟩
      let vCol := nwInVar M colt
      let prevRhs : MvPolynomial (Fin (G.inLen + G.gates.length)) F :=
        (((rowSupport M i).take (t + 1)).map fun j => MvPolynomial.X (nwInVar M j)).sum
      let mid := MvPolynomial.X vg + prevRhs + MvPolynomial.X vIn
      have hprev_sz : polySize prevRhs ≤ t + 1 := by
        dsimp only [prevRhs]
        have hcomp : (fun j : Fin k => (MvPolynomial.X (nwInVar M j) :
            MvPolynomial (Fin (G.inLen + G.gates.length)) F)) =
            (fun v => (MvPolynomial.X v : MvPolynomial (Fin (G.inLen + G.gates.length)) F)) ∘ nwInVar M := rfl
        rw [hcomp, ← List.map_map]; refine le_trans (polySize_sum_X_le _) ?_
        rw [List.length_map]; exact List.length_take_le (t + 1) (rowSupport M i)
      have hmid_sz : polySize mid ≤ 10 := by
        have ha1 := polySize_add_le (MvPolynomial.X vg + prevRhs) (MvPolynomial.X vIn)
        have ha2 := polySize_add_le (MvPolynomial.X vg) prevRhs
        have hxg := polySize_X_le (R := F) vg; have hxin := polySize_X_le (R := F) vIn; dsimp only [mid]; omega
      let rX2' : PCRecipe F ((tauCNF G b).map (clausePoly F))
          (MvPolynomial.X vg + MvPolynomial.X va + MvPolynomial.X vIn) 372 :=
        pcCast (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg MvPolynomial.X (Fin.ext (by dsimp only [vg]; omega)))
          (congrArg MvPolynomial.X (Fin.ext rfl))) (congrArg MvPolynomial.X (Fin.ext (by dsimp only [vIn]; omega)))) rX2
      let prevR' : PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X va + prevRhs) (10 + 410 * t) :=
        pcCast (congrArg₂ (· + ·) (congrArg MvPolynomial.X (Fin.ext rfl)) rfl) prevR
      let rMid := pcAdd rX2' prevR' (eq_of_sub_eq_two_mul h2 (MvPolynomial.X va) (by dsimp only [mid]; ring)) hmid_sz
      let rIn' : PCRecipe F ((tauCNF G b).map (clausePoly F)) (MvPolynomial.X vIn + MvPolynomial.X vCol) 10 :=
        pcCast (congrArg₂ (· + ·) (congrArg MvPolynomial.X (Fin.ext rfl)) (congrArg MvPolynomial.X (Fin.ext rfl))) rIn
      have htake : (rowSupport M i).take (t + 2) = (rowSupport M i).take (t + 1) ++ [colt] :=
        list_take_succ_eq_append (t + 1) (by rw [hwt i]; omega)
      have hrhs_eq : rhs = prevRhs + MvPolynomial.X vCol := by
        dsimp only [rhs, prevRhs]; rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hfin_sz : polySize (MvPolynomial.X vg + rhs : MvPolynomial (Fin (G.inLen + G.gates.length)) F) ≤ 10 := by
        rw [hrhs_eq]
        have ha3 := polySize_add_le (MvPolynomial.X vg) (prevRhs + MvPolynomial.X vCol)
        have ha4 := polySize_add_le prevRhs (MvPolynomial.X vCol)
        have hxcol := polySize_X_le (R := F) vCol; have hxg := polySize_X_le (R := F) vg; omega
      exact pcRecipeWeakenCost (by omega)
        (pcAdd rMid rIn' (eq_of_sub_eq_two_mul h2 (MvPolynomial.X vIn)
          (by dsimp only [mid]; rw [hrhs_eq]; ring)) hfin_sz)

private noncomputable def rowLinearPoly {F : Type} [CommRing F] {m k : Nat} (M : F2Matrix m k) (b : Word) (i : Fin m) :
    MvPolynomial (Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length)) F :=
  ((rowSupport M i).map fun j => MvPolynomial.X (nwInVar M j)).sum + MvPolynomial.C (if lookup b i.val then 1 else 0)

private noncomputable def pcRecipeRow {F : Type} [CommRing F] (h2 : (2 : F) = 0)
    {m k : Nat} (M : F2Matrix m k) (hwt : HasExactRowWeight M 8) (b : Word) (i : Fin m) :
    PCRecipe F ((tauCNF (nwXorCircuit 8 M) b).map (clausePoly F)) (rowLinearPoly M b i) 2900 := by
  let G := nwXorCircuit 8 M
  let vgPre : Fin (G.inLen + G.gates.length) := ⟨(nwXorCircuit 8 M).inLen + (i.val * 57 + 8 * 7), by
    dsimp only [G]; rw [(nwXorCircuit_size 8 M).2.2, show (xorCircuit 8).gates.length = 57 by decide]
    have := i.isLt; nlinarith⟩
  let rPre : PCRecipe F ((tauCNF G b).map (clausePoly F))
      (MvPolynomial.X vgPre + (((rowSupport M i).take 8).map fun j => MvPolynomial.X (nwInVar M j)).sum)
      (10 + 410 * 7) :=
    pcCast (congrArg₂ (· + ·) (congrArg MvPolynomial.X (Fin.ext rfl)) rfl)
      (pcRecipeRowPrefix h2 M hwt b i 7 (by decide))
  have hwf : G.WellFormed := nwXorCircuit_wf 8 M hwt
  have hi_out : i.val < G.outputs.length := by rw [(nwXorCircuit_size 8 M).2.1]; exact i.isLt
  have ho_lt : G.outputs[i.val] < G.gates.length := hwf.2 G.outputs[i.val] (List.getElem_mem hi_out)
  have hvo_lt : G.inLen + G.outputs[i.val] < G.inLen + G.gates.length := Nat.add_lt_add_left ho_lt G.inLen
  let rOutRaw := pcPushAxiom (outUnitClause_mem_tauCNF G hwf b hi_out)
    (by have := polySize_clausePoly_le F ([⟨⟨G.inLen + G.outputs[i.val], hvo_lt⟩, lookup b i.val⟩] :
      Clause (G.inLen + G.gates.length)); simpa using this)
  have hout_idx : G.outputs[i.val]'hi_out = i.val * 57 + 56 := by
    have hq : G.outputs[i.val]? = some (i.val * 57 + 56) := by
      dsimp only [G, nwXorCircuit, nwCircuit]; rw [List.getElem?_map, List.getElem?_range i.isLt]
      simp [show (xorCircuit 8).gates.length = 57 by decide, show (xorCircuit 8).output = 56 by decide]
    exact Option.some.inj ((List.getElem?_eq_getElem hi_out).symm.trans hq)
  have htake8 : (rowSupport M i).take 8 = rowSupport M i := List.take_of_length_le (by rw [hwt i])
  have hsz : polySize (rowLinearPoly M b i : MvPolynomial (Fin (G.inLen + G.gates.length)) F) ≤ 9 := by
    dsimp only [rowLinearPoly]
    have hsum := polySize_sum_linear_vars (F := F) ((rowSupport M i).map (nwInVar M)) (if lookup b i.val then 1 else 0)
    have hcomp : (fun j : Fin k => (MvPolynomial.X (nwInVar M j) : MvPolynomial (Fin (G.inLen + G.gates.length)) F)) =
        (fun v : Fin (G.inLen + G.gates.length) =>
          (MvPolynomial.X v : MvPolynomial (Fin (G.inLen + G.gates.length)) F)) ∘ nwInVar M := rfl
    rw [hcomp, ← List.map_map]; simpa [List.length_map, hwt i] using hsum
  have hv_eq : (⟨G.inLen + G.outputs[i.val], hvo_lt⟩ : Fin (G.inLen + G.gates.length)) = vgPre :=
    Fin.ext (by dsimp only [vgPre, G]; rw [hout_idx])
  let rOut : PCRecipe F ((tauCNF G b).map (clausePoly F)) (litPoly F ⟨vgPre, lookup b i.val⟩) 2 :=
    pcCast (by simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hv_eq]) rOutRaw
  refine pcRecipeWeakenCost (by decide) (pcAdd rPre rOut ?_ hsz)
  rw [htake8]; dsimp only [rowLinearPoly, litPoly]
  cases hbi : lookup b i.val <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte]
  · exact eq_of_sub_eq_two_mul h2 (MvPolynomial.X vgPre) (by simp only [map_zero, add_zero]; ring)
  · simp only [map_one]; ring

private theorem list_sum_add {α β : Type} [AddCommMonoid β] (l : List α) (u v : α → β) :
    (l.map fun x => u x + v x).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc, add_left_comm]

private theorem polySize_linearSpan_le {F : Type} [CommRing F] {N k : Nat} (hk : k ≤ N)
    (p : MvPolynomial (Fin N) F)
    (hsupp : ∀ μ ∈ p.support, μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1) :
    polySize p ≤ k + 1 := by
  classical
  let basisSet : Finset (Fin N →₀ Nat) :=
    insert 0 (Finset.univ.image fun j : Fin k => Finsupp.single ⟨j.val, by omega⟩ 1)
  have hsub : p.support ⊆ basisSet := fun μ hμ => by
    rcases hsupp μ hμ with rfl | ⟨j, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hcard : (Finset.univ.image fun j : Fin k => Finsupp.single (⟨j.val, by omega⟩ : Fin N) 1).card ≤ k :=
    le_trans Finset.card_image_le (by simp)
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hcard 1))

private theorem linearSpan_add {F : Type} [CommRing F] {N k : Nat} (_hk : k ≤ N) {p q : MvPolynomial (Fin N) F}
    (hp : ∀ μ ∈ p.support, μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1)
    (hq : ∀ μ ∈ q.support, μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1) :
    ∀ μ ∈ (p + q).support, μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1 := fun μ hμ =>
  (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim (hp μ) (hq μ)

private theorem linearSpan_rowLinearPoly {F : Type} [CommRing F] {m k : Nat} (M : F2Matrix m k) (b : Word)
    (i : Fin m) (hkN : k ≤ (nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length) :
    ∀ μ ∈ (rowLinearPoly (F := F) M b i).support,
      μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1 := by
  refine linearSpan_add (F := F) hkN ?_ (fun μ hμ => Or.inl (mem_support_C_eq_zero hμ))
  suffices hls : ∀ l : List (Fin k),
      ∀ μ ∈ ((l.map fun j => (MvPolynomial.X (nwInVar M j) :
        MvPolynomial (Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length)) F)).sum).support,
        μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1 from hls (rowSupport M i)
  intro l; induction l with
  | nil => intro μ hμ; simp at hμ
  | cons j _ ih =>
      rw [List.map_cons, List.sum_cons]
      exact linearSpan_add (F := F) hkN (fun _ hμ => Or.inr ⟨j, mem_support_X_eq_single hμ⟩) ih

private noncomputable def partialRowSum {F : Type} [CommRing F] {m k : Nat}
    (M : F2Matrix m k) (b : Word) (u : Fin m → Bool) :
    List (Fin m) → MvPolynomial (Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length)) F
  | [] => 0
  | i :: is => (if u i then rowLinearPoly M b i else 0) + partialRowSum M b u is

private theorem linearSpan_partialRowSum {F : Type} [CommRing F] {m k : Nat}
    (M : F2Matrix m k) (b : Word) (u : Fin m → Bool)
    (hkN : k ≤ (nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length) :
    ∀ (l : List (Fin m)) (μ : Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length) →₀ Nat),
      μ ∈ (partialRowSum (F := F) M b u l).support →
        μ = 0 ∨ ∃ j : Fin k, μ = Finsupp.single ⟨j.val, by omega⟩ 1
  | [], _, hμ => by simp [partialRowSum] at hμ
  | i :: is, μ, hμ => by
      dsimp only [partialRowSum] at hμ
      refine linearSpan_add hkN ?_ (linearSpan_partialRowSum M b u hkN is) μ hμ
      cases hui : u i <;> simp only [hui, Bool.false_eq_true, ↓reduceIte]
      · intro ν hν; simp at hν
      · exact linearSpan_rowLinearPoly M b i hkN

private noncomputable def pcRecipeRowFold {F : Type} [CommRing F] (h2 : (2 : F) = 0)
    {m k : Nat} (M : F2Matrix m k) (hwt : HasExactRowWeight M 8) (b : Word) (u : Fin m → Bool) :
    ∀ l : List (Fin m),
      PCRecipe F ((tauCNF (nwXorCircuit 8 M) b).map (clausePoly F))
        (partialRowSum M b u l) ((k + 2910) * l.length)
  | [] => pcPushZero _
  | i :: is => by
      have hkN : k ≤ (nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length := by
        rw [(nwXorCircuit_size 8 M).1]; exact Nat.le_add_right _ _
      let ih := pcRecipeRowFold h2 M hwt b u is
      cases hui : u i
      · exact pcRecipeWeakenCost (by rw [List.length_cons, Nat.mul_succ]; omega)
          (pcCast (by simp [partialRowSum, hui]) ih)
      · exact pcRecipeWeakenCost (by rw [List.length_cons, Nat.mul_succ]; omega)
          (pcAdd (pcRecipeRow h2 M hwt b i) ih (by simp [partialRowSum, hui])
            (polySize_linearSpan_le hkN _ (linearSpan_partialRowSum M b u hkN (i :: is))))

private theorem sum_ite_bool_eq_of_two_eq_zero {F ι : Type} [CommRing F] (h2 : (2 : F) = 0)
    (s : List ι) (f : ι → Bool) :
    (s.map fun x => if f x then (1 : F) else 0).sum = if xorList f s then 1 else 0 := by
  induction s with
  | nil => simp [xorList]
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]; dsimp only [xorList]
      by_cases hfx : f x = true <;> by_cases hxs : xorList f xs = true
      · simp only [hfx, hxs, Bool.bne_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [one_add_one_eq_two, h2]
      · simp [hfx, hxs]
      · simp [hfx, hxs]
      · simp [hfx, hxs]

private theorem list_sum_swap {α β γ : Type} [AddCommMonoid γ] (l₁ : List α) (l₂ : List β) (g : α → β → γ) :
    (l₁.map fun i => (l₂.map fun j => g i j).sum).sum = (l₂.map fun j => (l₁.map fun i => g i j).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← list_sum_add l₂ (g x)]

private theorem sum_map_filter_eq {α β : Type} [AddCommMonoid β] (p : α → Bool) (f : α → β) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum
  | [] => rfl
  | x :: xs => by dsimp only [List.filter]; cases hx : p x <;> simp [hx, sum_map_filter_eq p f xs]

private theorem sum_ite_smul {F M α : Type} [CommRing F] [AddCommMonoid M] [Module F M]
    (l : List α) (p : α → Bool) (c : M) :
    (l.map fun x => if p x then c else 0).sum = ((l.map fun x => if p x then (1 : F) else 0).sum) • c := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_smul]; cases p x <;> simp

private theorem partialRowSum_finRange_eq_one {F : Type} [CommRing F] (h2 : (2 : F) = 0)
    {m k : Nat} (M : F2Matrix m k) (b : Word) (u : Fin m → Bool)
    (hker : ∀ j : Fin k, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u (fun i => lookup b i.val) = true) :
    partialRowSum (F := F) M b u (List.finRange m) = 1 := by
  let P := MvPolynomial (Fin ((nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length)) F
  have hsum : ∀ l : List (Fin m), partialRowSum (F := F) M b u l =
      (l.map fun i => if u i then rowLinearPoly M b i else 0).sum := fun l => by
    induction l with | nil => rfl | cons i is ih => simp [partialRowSum, ih]
  have hrow : ∀ i : Fin m, (if u i then (rowLinearPoly M b i : P) else 0) =
      ((List.finRange k).map fun j => if u i && M i j then (MvPolynomial.X (nwInVar M j) : P) else 0).sum +
        (if u i && lookup b i.val then (1 : P) else 0) := fun i => by
    dsimp only [rowLinearPoly, rowSupport]
    rw [sum_map_filter_eq (fun j => M i j) (fun j => (MvPolynomial.X (nwInVar M j) : P))]
    cases hui : u i <;> simp only [hui, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
    · simp
    · congr 1; cases lookup b i.val <;> simp
  rw [hsum, show ((List.finRange m).map fun i => if u i then (rowLinearPoly M b i : P) else 0) =
      ((List.finRange m).map fun i =>
        ((List.finRange k).map fun j => if u i && M i j then (MvPolynomial.X (nwInVar M j) : P) else 0).sum +
        (if u i && lookup b i.val then (1 : P) else 0)) from List.map_congr_left fun i _ => hrow i]
  rw [list_sum_add (List.finRange m), list_sum_swap]
  have hzero : ((List.finRange k).map fun j => ((List.finRange m).map fun i =>
      if u i && M i j then (MvPolynomial.X (nwInVar M j) : P) else 0).sum).sum = 0 := by
    have ht : ∀ j : Fin k, ((List.finRange m).map fun i =>
        if u i && M i j then (MvPolynomial.X (nwInVar M j) : P) else 0).sum = 0 := fun j => by
      rw [sum_ite_smul (F := F), sum_ite_bool_eq_of_two_eq_zero h2, ← f2Dot_eq_xorList, hker j]; simp
    trans ((List.finRange k).map fun _ => (0 : P)).sum
    · congr 1; exact List.map_congr_left fun j _ => ht j
    · simp
  have hone : ((List.finRange m).map fun i => if u i && lookup b i.val then (1 : P) else 0).sum = 1 := by
    rw [sum_ite_smul (F := F), sum_ite_bool_eq_of_two_eq_zero h2, ← f2Dot_eq_xorList, hrhs]; simp
  rw [hzero, hone, zero_add]

/-- Polynomial `O(n²)` `PC_F` refutations for `abrwLinearPCGen` over any field `F` with `(2 : F) = 0`. -/
theorem abrwLinearPCGen_pc_poly_ub_char_two {F : Type} [Field F] (h2 : (2 : F) = 0)
    (n : Nat) (b : Word) (hb : IsAvoidSolution (abrwLinearPCGen.circ n) b) :
    ∃ π : PCProof F ((tauCNF (abrwLinearPCGen.circ n) b).map (clausePoly F)),
      π.size ≤ 3000 * (abrwLinearPCGen.tauSize n + 1) ^ 2 := by
  let M : F2Matrix (2 * (n + 8)) (n + 8) := explicitExpanderMat (n + 8)
  have hwt : HasExactRowWeight M 8 := explicitExpanderMat_exactRowWeight (n + 8) (by omega)
  have hb_len : b.length = 2 * (n + 8) := by simpa [abrwLinearPCGen, (nwXorCircuit_size 8 M).2.1] using hb.1
  have hunsat : ∀ z : Fin (n + 8) → Bool, f2MatVec M z ≠ fun i => lookup b i.val := fun z hz => by
    have hb_eq : finVecToWord (fun i : Fin (2 * (n + 8)) => lookup b i.val) = b :=
      finVecToWord_wordToFinVec hb_len
    apply hb.2 (finVecToWord z) (by simp [abrwLinearPCGen, (nwXorCircuit_size 8 M).1])
    change evalMulti (nwXorCircuit 8 M) (finVecToWord z) = b
    rw [nwXorCircuit_eval 8 M (fun i => Nat.le_of_eq (hwt i)) z, hz, hb_eq]
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert M (fun i => lookup b i.val) hunsat
  let axioms := (tauCNF (nwXorCircuit 8 M) b).map (clausePoly F)
  obtain ⟨acc0, idx0, hh0, _, hc0⟩ :=
    pcRecipeRowFold h2 M hwt b u (List.finRange (2 * (n + 8))) ⟨[], 0, rfl, by simp [pcLines, pcLinesAux]⟩
  have h1 : acc0.HasLine idx0 1 := (partialRowSum_finRange_eq_one h2 M b u hker hrhs) ▸ hh0
  have hev_fin : pcEvalStep axioms (pcLines axioms acc0.steps) (.lincomb (1 : F) idx0 0 idx0) = 1 := by
    dsimp only [pcEvalStep]; rw [h1.2]; simp
  have hB_fin : polySize (pcEvalStep axioms (pcLines axioms acc0.steps) (.lincomb (1 : F) idx0 0 idx0)) ≤ 1 := by
    rw [hev_fin, ← MvPolynomial.C_1]; exact polySize_C_le (1 : F)
  let accFin := acc0.push (.lincomb (1 : F) idx0 0 idx0) hB_fin
  have hlast : (pcLines axioms accFin.steps).getLast? = some 1 := by
    dsimp only [accFin, PCAcc.push, pcLines]; rw [pcLinesAux_append]; dsimp only [pcLinesAux]
    simpa [pcLines, List.getLast?_append] using hev_fin
  refine ⟨⟨accFin.steps, hlast⟩, ?_⟩
  have hsz : accFin.sumBound ≤ (2 * (n + 8)) * (n + 8 + 2910) + 1 := by
    dsimp only [PCAcc.push, accFin] at hc0 ⊢; rw [List.length_finRange, Nat.mul_comm (n + 8 + 2910)] at hc0; omega
  have hts : abrwLinearPCGen.tauSize n + 1 = 117 * n + 937 := by
    change (nwXorCircuit 8 M).inLen + (nwXorCircuit 8 M).gates.length +
      (nwXorCircuit 8 M).outputs.length + 1 = 117 * n + 937
    have hs := nwXorCircuit_size 8 M; have hg : (xorCircuit 8).gates.length = 57 := by decide
    rw [hs.1, hs.2.1, hs.2.2, hg]; ring
  have hps : (⟨accFin.steps, hlast⟩ : PCProof F axioms).size ≤ accFin.sumBound + 1 :=
    Nat.add_le_add_right accFin.sum_le 1
  dsimp only [abrwLinearPCGen] at hps ⊢; rw [hts]
  have h1_bd : 2 * (n + 8) ≤ 117 * n + 937 := by omega
  have h2_bd : n + 8 + 2910 ≤ 2999 * (117 * n + 937) := by omega
  have hsq : 2 ≤ (117 * n + 937) ^ 2 :=
    le_trans (by omega : 2 ≤ 117 * n + 937) (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  calc (⟨accFin.steps, hlast⟩ : PCProof F axioms).size ≤ accFin.sumBound + 1 := hps
    _ ≤ (2 * (n + 8)) * (n + 8 + 2910) + 2 := Nat.add_le_add_right hsz 1
    _ ≤ (117 * n + 937) * (2999 * (117 * n + 937)) + 2 := Nat.add_le_add_right (Nat.mul_le_mul h1_bd h2_bd) 2
    _ = 2999 * (117 * n + 937) ^ 2 + 2 := by rw [pow_two]; ring
    _ ≤ 2999 * (117 * n + 937) ^ 2 + (117 * n + 937) ^ 2 := Nat.add_le_add_left hsq _
    _ = 3000 * (117 * n + 937) ^ 2 := by ring

private theorem cnfSize_le_four_mul_of_len_le_three {N : Nat} :
    ∀ cnf : CNF N, (∀ c ∈ cnf, c.length ≤ 3) → BussFregePHP.cnfSize cnf ≤ 4 * cnf.length
  | [], _ => Nat.le_refl 0
  | c :: cs, h => by
      have hc := h c List.mem_cons_self
      have hcs := cnfSize_le_four_mul_of_len_le_three cs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      dsimp only [BussFregePHP.cnfSize, List.length_cons]; omega

/-- Characteristic-`2` polynomial boundedness of BOTH `PC_F` and `PCR_F` on `abrwLinearPCGen`
whenever `(2 : F) = 0`. -/
theorem abrwLinearPCGen_polyBoundedOn_char_two {F : Type} [Field F] (h2 : (2 : F) = 0) :
    PolyBoundedOn (pcCNFSystem F) abrwLinearPCGen ∧
    PolyBoundedOn (pcrCNFSystem F) abrwLinearPCGen := by
  refine ⟨⟨3000, 2, fun n b hb => abrwLinearPCGen_pc_poly_ub_char_two h2 n b hb⟩, ?_⟩
  obtain ⟨cp, dp, hsim⟩ := pcr_p_simulates_pc F
  refine ⟨cp * 3020 ^ dp, 2 * dp, fun n b hb => ?_⟩
  obtain ⟨π, hπ⟩ := abrwLinearPCGen_pc_poly_ub_char_two h2 n b hb
  obtain ⟨π', hπ'⟩ := hsim π
  let G := abrwLinearPCGen.circ n
  have hcnfSz : BussFregePHP.cnfSize (tauCNF G b) ≤ 12 * abrwLinearPCGen.tauSize n := by
    refine le_trans (cnfSize_le_four_mul_of_len_le_three _ (tauCNF_width_le G b)) ?_
    have hlen := tauCNF_length_le G b
    change 4 * (tauCNF G b).length ≤ 12 * (G.inLen + G.gates.length + G.outputs.length); omega
  have hvar : G.inLen + G.gates.length ≤ abrwLinearPCGen.tauSize n := Nat.le_add_right _ _
  have hTsq : abrwLinearPCGen.tauSize n + 1 ≤ (abrwLinearPCGen.tauSize n + 1) ^ 2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hbase : (pcCNFSystem F).size π + BussFregePHP.cnfSize (tauCNF G b) + (G.inLen + G.gates.length) + 2 ≤
      3020 * (abrwLinearPCGen.tauSize n + 1) ^ 2 := by
    dsimp only [pcCNFSystem] at hπ ⊢; omega
  refine ⟨π', le_trans hπ' ?_⟩
  have hpow := Nat.pow_le_pow_left hbase dp
  calc cp * ((pcCNFSystem F).size π + BussFregePHP.cnfSize (tauCNF G b) + (G.inLen + G.gates.length) + 2) ^ dp
      ≤ cp * (3020 * (abrwLinearPCGen.tauSize n + 1) ^ 2) ^ dp := Nat.mul_le_mul_left cp hpow
    _ = (cp * 3020 ^ dp) * (abrwLinearPCGen.tauSize n + 1) ^ (2 * dp) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 dp]; ring

/-- **Characteristic-`2` Phase Transition on `abrwLinearPCGen`:** for any field `F`, `abrwLinearPCGen`
is polynomially refutable in `PC_F` and `PCR_F` when `(2 : F) = 0`, and unconditionally
hard for `PCR_F`, `PC_F`, and `AlgNS_F` when `(2 : F) ≠ 0`. -/
theorem abrwLinearPCGen_char_two_phase_transition (F : Type) [Field F] :
    ((2 : F) = 0 →
      PolyBoundedOn (pcCNFSystem F) abrwLinearPCGen ∧
      PolyBoundedOn (pcrCNFSystem F) abrwLinearPCGen) ∧
    ((2 : F) ≠ 0 →
      HardFor (pcrCNFSystem F) abrwLinearPCGen ∧
      HardFor (pcCNFSystem F) abrwLinearPCGen ∧
      HardFor (algNSCNFSystem F) abrwLinearPCGen) :=
  ⟨fun h2 => abrwLinearPCGen_polyBoundedOn_char_two h2,
   fun h2 => abrwLinearPCGen_hardFor_ne_two h2⟩

end PNP.ABRWAlgebraicGeneratorLowerBound
