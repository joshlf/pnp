/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderCosetROperatorCore
import PNP.PCRSizeDegreeTradeoff
import PNP.AlgebraicProofSimulations

/-!
# Expander Polynomial Calculus Lower Bounds, Prime-Field Incomparability, & Universal All-Field Hardness

This module establishes the algebraic proof complexity of `(r, 2)`-boundary-expander `k`-CNFs across
all fields `[Field F]`, uniting the Impagliazzo–Pudlák–Sgall (*Comput. Complex.* 1999) algebraic
size–degree theorem with the Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* 2001) and
Alekhnovich–Razborov (*FOCS* 2001) boundary-expander coset `R`-operator lower bounds:

1. **Re-exported `IPS99` Size–Degree Theorem & Asymptotic Separation Engine (`Section 0`):**
   - Exposes `pcr_degree_to_monomial_size_lb`, `pcr_degree_to_monomial_size_lb_nodup`,
     `PIncomparable`, `not_pSimulates_of_poly_and_exp`, and `exp_lb_of_pSimulates`.
2. **`Mod_2` Boundary-Expander `PC_F` & `PCR_F` Lower Bounds for `(2 : F) ≠ 0` (`Section 1`):**
   - Instantiates `pc_deg_lb_of_groupAlg_R` over `ZModGroupAlg F 2 n` with `{0, 1} → {±1}`
     idempotents `mod2Gen F j` to prove `Ω(n)` degree and `2^{Ω(n)}` monomial-size lower bounds on
     `f2LinearSystemCNF` and `expanderMod2CNF n` over every field `F` with `(2 : F) ≠ 0`.
3. **`Mod_3` Boundary-Expander `PC_F` & `PCR_F` Lower Bounds for `(3 : F) ≠ 0` (`Section 2`):**
   - Instantiates `pc_deg_lb_of_groupAlg_R` over `ZModGroupAlg (OmegaExt F) 3 n` with cyclotomic
     idempotents `mod3Idemp F j t` (`1 + ω + ω² = 0`) to prove `Ω(n)` degree and `2^{Ω(n)}`
     monomial-size lower bounds on `mod3LinearSystemCNF` and `expanderMod3CNF n` over every field `F`
     with `(3 : F) ≠ 0` (including `char(F) = 2` and `char(F) = 0`).
4. **Polynomial-Size `ZMod 2` / `ZMod 3` Refutations & Prime-Field Incomparability (`Section 3`):**
   - Constructs explicit zero-Boolean-axiom `AlgNSRefutation`s of `expanderMod2CNF n` over `ZMod 2`
     (`O(n)` monomial size) and of `expanderMod3CNF n` over `ZMod 3` (`O(n²)` monomial size),
     lifts them via `pc_p_simulates_algNS` and `pcr_p_simulates_algNS`, and proves pairwise
     polynomial incomparability **`PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`** (`pcr_prime_field_incomparability`),
     together with `PC_{𝔽₂} ⋈_p PC_{𝔽₃}` and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}`.
5. **Universal All-Field `PCR_F` / `PC_F` / `AlgNS_F` Exponential Lower Bounds (`Section 4`):**
   - Projects refutations of `universalExpanderKCNF n` onto `expanderMod2CNF n` when `(2 : F) ≠ 0`
     and onto `expanderMod3CNF n` when `(2 : F) = 0` (where `(3 : F) = 1 ≠ 0`), proving uniform
     field-independent `Ω(n)` degree and `2^{Ω(n)}` monomial-size lower bounds over **every**
     `[Field F]` simultaneously (`universalExpanderKCNF_pcr_exp_lb_all_fields`).

## References & Attribution

- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *"Lower bounds for the polynomial
  calculus and the Gröbner basis algorithm"*, Comput. Complex. 8(2):127–144.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps between
  degrees for the polynomial calculus modulo distinct primes"*, J. Comput. Syst. Sci. 62(2):267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *"Lower bounds for polynomial calculus:
  non-binomial case"*, *FOCS* 2001, 290–299.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/PolynomialCalculus/Resolution.lean` and `TseitinExpander`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlekhnovichRazborovExpanderPC

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.BSWWidthSizeAndExpanderRes
  (litFixedTrue clauseFixedTrue projClause univToMod2VarMap univToMod3VarMap)
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff (projectPCRProof projectPCRProof_deg_and_size_le)
open PNP.ExpanderCosetROperatorCore

/-! ## Section 0: Re-Exported `IPS99` Size–Degree Theorem & Asymptotic Separation Engine -/

/-- **Impagliazzo–Pudlák–Sgall (*CC* 1999) Algebraic `PCR` Size–Degree Theorem
(`pcr_degree_to_monomial_size_lb`):**
over any nontrivial commutative ring `R`, if every `PCRProof R cnf` has degree at least `w`, then
every `π : PCRProof R cnf` has monomial size at least
`2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n))`. -/
theorem pcr_degree_to_monomial_size_lb {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} {cnf : CNF n} {w : Nat}
    (hmin : ∀ π' : PCRProof R cnf, w ≤ π'.deg) (π : PCRProof R cnf) :
    2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size :=
  PNP.PCRSizeDegreeTradeoff.pcr_degree_to_monomial_size_lb hmin π

/-- Duplicate-free specialization of `pcr_degree_to_monomial_size_lb` in terms of `cnfWidth cnf`. -/
theorem pcr_degree_to_monomial_size_lb_nodup {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} {cnf : CNF n} {w : Nat}
    (hnd : ∀ c ∈ cnf, c.Nodup)
    (hmin : ∀ π' : PCRProof R cnf, w ≤ π'.deg) (π : PCRProof R cnf) :
    2 ^ ((w - (cnfWidth cnf + 1)) ^ 2 / (8 * n)) ≤ π.size :=
  PNP.PCRSizeDegreeTradeoff.pcr_degree_to_monomial_size_lb_nodup hnd hmin π

/-- Pairwise polynomial incomparability `S ⋈_p T` between two propositional proof systems:
neither `S` `p`-simulates `T` nor `T` `p`-simulates `S`. -/
def PIncomparable (S T : CNFProofSystem) : Prop :=
  ¬ PSimulates S T ∧ ¬ PSimulates T S

private theorem sq_le_two_pow_local : ∀ {k : Nat}, 4 ≤ k → k * k ≤ 2 ^ k
  | 0, h | 1, h | 2, h | 3, h => absurd h (by decide)
  | 4, _ => by decide
  | k + 5, _ => by
      have ih := sq_le_two_pow_local (k := k + 4) (by omega)
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have h1 : 4 * (k + 4) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul_right (k + 4) (by omega)
        omega
      have hpow : 2 * 2 ^ (k + 4) = 2 ^ (k + 5) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      calc (k + 5) * (k + 5) = (k + 4) * (k + 4) + (2 * (k + 4) + 1) := by ring
        _ ≤ (k + 4) * (k + 4) + (k + 4) * (k + 4) := Nat.add_le_add_left hlin _
        _ = 2 * ((k + 4) * (k + 4)) := by ring
        _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 5) := hpow

private theorem exists_poly_lt_exp_div (M D C_lb : Nat) (hC : 1 ≤ C_lb) :
    ∃ n : Nat, C_lb ≤ n ∧ M * (n + 2) ^ D < 2 ^ (n / C_lb) := by
  let K := max 2 (M * (C_lb + 1) ^ D)
  let E := D + 1
  let m := max 4 (max K (E + 1))
  let t := 2 ^ m
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmK : K ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmE : E + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmt : m < t := Nat.lt_two_pow_self
  have hKt : K ≤ t := le_of_lt (lt_of_le_of_lt hmK hmt)
  have ht4 : 4 ≤ t := le_of_lt (lt_of_le_of_lt hm4 hmt)
  have hmE_lt : m * E < 2 ^ m := by
    have h1 : m * E < m * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_lt_of_le h1 (sq_le_two_pow_local hm4)
  have htE_lt : t ^ E < 2 ^ t := by
    dsimp only [t]
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hmE_lt
  refine ⟨C_lb * t, ?_, ?_⟩
  · calc C_lb = C_lb * 1 := (Nat.mul_one _).symm
      _ ≤ C_lb * t := Nat.mul_le_mul_left C_lb (by omega)
  · have hdiv : (C_lb * t) / C_lb = t := Nat.mul_div_right t (by omega)
    rw [hdiv]
    have hn2 : C_lb * t + 2 ≤ (C_lb + 1) * t := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : M * (C_lb * t + 2) ^ D ≤ K * t ^ D := by
      calc M * (C_lb * t + 2) ^ D
          ≤ M * ((C_lb + 1) * t) ^ D := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn2 D)
        _ = (M * (C_lb + 1) ^ D) * t ^ D := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        _ ≤ K * t ^ D := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hKtD : K * t ^ D ≤ t ^ E := by
      calc K * t ^ D ≤ t * t ^ D := Nat.mul_le_mul_right _ hKt
        _ = t ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    exact lt_of_le_of_lt (le_trans hpow hKtD) htE_lt

/-- General separation criterion: if CNF family `F_fam n : CNF (V n)` has `V n ≤ C_v * (n + 2)`,
`cnfSize (F_fam n) ≤ C_s * (n + 2)`, polynomial-size `T`-refutations `≤ C_T * (n + 2) ^ d`, and
exponential `S`-lower bounds `≥ 2 ^ (n / C_lb)` for `n ≥ C_lb`, then `¬ PSimulates S T`. -/
theorem not_pSimulates_of_poly_and_exp {S T : CNFProofSystem}
    (V : Nat → Nat) (F_fam : (n : Nat) → CNF (V n))
    {C_v C_s C_T d C_lb : Nat} (hd : 1 ≤ d) (hC_lb : 1 ≤ C_lb)
    (hV : ∀ n, V n ≤ C_v * (n + 2))
    (hcs : ∀ n, cnfSize (F_fam n) ≤ C_s * (n + 2))
    (hpoly : ∀ n, ∃ π : T.Proof (F_fam n), T.size π ≤ C_T * (n + 2) ^ d)
    (hexp : ∀ n, C_lb ≤ n → ∀ π' : S.Proof (F_fam n), 2 ^ (n / C_lb) ≤ S.size π') :
    ¬ PSimulates S T := by
  rintro ⟨c, k, hsim⟩
  let A := C_T + C_s + C_v + 1
  let M := c * A ^ k
  let D := d * k
  obtain ⟨n, hn_ge, hlt⟩ := exists_poly_lt_exp_div M D C_lb hC_lb
  obtain ⟨π_T, hπ_T⟩ := hpoly n
  obtain ⟨π_S, hπ_S⟩ := hsim π_T
  have hexp_n := hexp n hn_ge π_S
  have hZ_bd : T.size π_T + cnfSize (F_fam n) + V n + 2 ≤ A * (n + 2) ^ d := by
    have h1_pow : n + 2 ≤ (n + 2) ^ d := Nat.le_self_pow (by omega) (n + 2)
    have h2_le : 2 ≤ (n + 2) ^ d := le_trans (by omega : 2 ≤ n + 2) h1_pow
    have hcs' : cnfSize (F_fam n) ≤ C_s * (n + 2) ^ d :=
      le_trans (hcs n) (Nat.mul_le_mul_left C_s h1_pow)
    have hV' : V n ≤ C_v * (n + 2) ^ d :=
      le_trans (hV n) (Nat.mul_le_mul_left C_v h1_pow)
    calc T.size π_T + cnfSize (F_fam n) + V n + 2
        ≤ C_T * (n + 2) ^ d + C_s * (n + 2) ^ d + C_v * (n + 2) ^ d + 1 * (n + 2) ^ d := by
          rw [Nat.one_mul]; omega
      _ = A * (n + 2) ^ d := by dsimp only [A]; ring
  have hS_ub : S.size π_S ≤ M * (n + 2) ^ D := by
    calc S.size π_S ≤ c * (T.size π_T + cnfSize (F_fam n) + V n + 2) ^ k := hπ_S
      _ ≤ c * (A * (n + 2) ^ d) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ_bd k)
      _ = (c * A ^ k) * (n + 2) ^ (d * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  omega

/-- Exponential lower-bound transfer across `PSimulates`: if `PSimulates S T` and `S` requires
`≥ 2 ^ (n / C_lb)` on `F_fam n` (`V n ≤ C_v * (n + 2)`, `cnfSize (F_fam n) ≤ C_s * (n + 2)`),
then `T` also requires `≥ 2 ^ (n / C)` for a uniform constant `C ≥ 1`. -/
theorem exp_lb_of_pSimulates {S T : CNFProofSystem} (hsim : PSimulates S T)
    (V : Nat → Nat) (F_fam : (n : Nat) → CNF (V n))
    {C_v C_s C_lb : Nat} (hC_lb : 1 ≤ C_lb)
    (hV : ∀ n, V n ≤ C_v * (n + 2))
    (hcs : ∀ n, cnfSize (F_fam n) ≤ C_s * (n + 2))
    (hexp : ∀ n, C_lb ≤ n → ∀ π' : S.Proof (F_fam n), 2 ^ (n / C_lb) ≤ S.size π') :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n, C ≤ n → ∀ π : T.Proof (F_fam n), 2 ^ (n / C) ≤ T.size π := by
  obtain ⟨c, k, htr⟩ := hsim
  let K := max 1 k
  let m₀ := c + 1
  let step := m₀ + 2 * K
  let C' := C_lb * step
  have hstep_pos : 1 ≤ step := by dsimp only [step, m₀]; omega
  have hC'_pos : 1 ≤ C' := Nat.mul_pos hC_lb hstep_pos
  let B := (C_s + C_v + 2) * (2 * C' + 2) + 4
  let t₀ := 2 ^ B
  let N₀ := max C_lb (max C' (C' * t₀))
  have hC'_le_N₀ : C' ≤ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₀_pos : 1 ≤ N₀ := le_trans hC'_pos hC'_le_N₀
  refine ⟨N₀, hN₀_pos, fun n hn π => ?_⟩
  suffices hstrong : 2 ^ (n / C') ≤ T.size π from
    le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hC'_le_N₀ hC'_pos)) hstrong
  by_contra hlt_not
  have hsz_lt : T.size π < 2 ^ (n / C') := Nat.lt_of_not_ge hlt_not
  obtain ⟨π_S, hπ_S⟩ := htr π
  have hS_lb := hexp n (le_trans (le_max_left _ _) hn) π_S
  let q := n / C'
  have hn_ge_t0 : C' * t₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hq_ge_t0 : t₀ ≤ q := (Nat.le_div_iff_mul_le hC'_pos).mpr (by rw [Nat.mul_comm]; exact hn_ge_t0)
  have hB4 : 4 ≤ B := by dsimp only [B]; omega
  have hB_lt_t0 : B < t₀ := Nat.lt_two_pow_self
  have hq4 : 4 ≤ q := le_trans hB4 (le_of_lt (lt_of_lt_of_le hB_lt_t0 hq_ge_t0))
  have hB_lt_q : B < q := lt_of_lt_of_le hB_lt_t0 hq_ge_t0
  have hn_ub : n + 2 ≤ (2 * C' + 2) * q := by
    have hdm := Nat.div_add_mod n C'
    have hmod := Nat.mod_lt n hC'_pos
    have hq_def : n / C' = q := rfl
    rw [hq_def] at hdm
    have h1 : C' ≤ C' * q := Nat.le_mul_of_pos_right C' (by omega)
    have h2 : 2 ≤ 2 * q := Nat.le_mul_of_pos_right 2 (by omega)
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
    omega
  have hlin_lt : cnfSize (F_fam n) + V n + 2 < 2 ^ q := by
    have h1 : cnfSize (F_fam n) + V n + 2 ≤ (C_s + C_v + 2) * (n + 2) := by
      have hs := hcs n
      have hv := hV n
      have h2_le : 2 ≤ 2 * (n + 2) := by omega
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have h2 : (C_s + C_v + 2) * (n + 2) ≤ B * q := by
      calc (C_s + C_v + 2) * (n + 2)
          ≤ (C_s + C_v + 2) * ((2 * C' + 2) * q) := Nat.mul_le_mul_left _ hn_ub
        _ = ((C_s + C_v + 2) * (2 * C' + 2)) * q := (Nat.mul_assoc _ _ _).symm
        _ ≤ B * q := Nat.mul_le_mul_right q (by dsimp only [B]; omega)
    have h3 : B * q < q * q := Nat.mul_lt_mul_of_pos_right hB_lt_q (by omega)
    exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le h3 (sq_le_two_pow_local hq4))
  let Z := T.size π + cnfSize (F_fam n) + V n + 2
  have hZ_lt : Z < 2 ^ (q + 1) := by
    have hpow2 : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by rw [Nat.pow_succ]; ring
    have hsz_q : T.size π < 2 ^ q := hsz_lt
    rw [hpow2]; dsimp only [Z]; omega
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hc_lt : c < 2 ^ m₀ := lt_trans (by dsimp only [m₀]; omega) Nat.lt_two_pow_self
  have hS_lt1 : S.size π_S < 2 ^ (m₀ + K * (q + 1)) := by
    have hZk : Z ^ k ≤ Z ^ K := Nat.pow_le_pow_right hZ1 (le_max_right 1 k)
    have hZK_le : Z ^ K ≤ (2 ^ (q + 1)) ^ K := Nat.pow_le_pow_left (le_of_lt hZ_lt) K
    have hpos_pow : 0 < (2 ^ (q + 1)) ^ K := Nat.pow_pos (Nat.pow_pos (by decide))
    calc S.size π_S ≤ c * Z ^ k := hπ_S
      _ ≤ c * Z ^ K := Nat.mul_le_mul_left c hZk
      _ ≤ c * (2 ^ (q + 1)) ^ K := Nat.mul_le_mul_left c hZK_le
      _ < 2 ^ m₀ * (2 ^ (q + 1)) ^ K := Nat.mul_lt_mul_of_pos_right hc_lt hpos_pow
      _ = 2 ^ m₀ * 2 ^ ((q + 1) * K) := by rw [← Nat.pow_mul]
      _ = 2 ^ (m₀ + K * (q + 1)) := by rw [← Nat.pow_add, Nat.mul_comm (q + 1) K]
  have hexp_le : m₀ + K * (q + 1) ≤ n / C_lb := by
    have h1 : m₀ + K * (q + 1) ≤ step * q := by
      have hm_le : m₀ ≤ m₀ * q := Nat.le_mul_of_pos_right m₀ (by omega)
      have hq1_le : K * (q + 1) ≤ (2 * K) * q := by
        rw [Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_mul]
        have hK_le : K ≤ K * q := Nat.le_mul_of_pos_right K (by omega)
        omega
      dsimp only [step]
      rw [Nat.add_mul]
      omega
    have h2 : step * q ≤ n / C_lb := by
      have hmul : C_lb * (step * q) ≤ n := by
        calc C_lb * (step * q) = (C_lb * step) * q := (Nat.mul_assoc _ _ _).symm
          _ = q * C' := Nat.mul_comm _ _
          _ ≤ n := Nat.div_mul_le_self n C'
      exact (Nat.le_div_iff_mul_le hC_lb).mpr (by rw [Nat.mul_comm]; exact hmul)
    exact le_trans h1 h2
  have hS_lt2 : S.size π_S < 2 ^ (n / C_lb) :=
    lt_of_lt_of_le hS_lt1 (Nat.pow_le_pow_right (by decide) hexp_le)
  omega

/-! ## Section 1: `Mod_2` Boundary-Expander `PC_F` & `PCR_F` Lower Bounds (`(2 : F) ≠ 0`) -/

/-- Multiplicative character `(ZMod 2, +) → (F, *)` sending `0 ↦ 1`, `1 ↦ -1`. -/
def mod2SignPow (F : Type) [Ring F] (t : ZMod 2) : F :=
  if t = 0 then 1 else -1

/-- `mod2SignPow F 0 = 1`. -/
@[simp] theorem mod2SignPow_zero (F : Type) [Ring F] : mod2SignPow F 0 = 1 := rfl

/-- `mod2SignPow F 1 = -1`. -/
@[simp] theorem mod2SignPow_one (F : Type) [Ring F] : mod2SignPow F 1 = -1 := by
  dsimp only [mod2SignPow]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- Character law `mod2SignPow F (x + y) = mod2SignPow F x * mod2SignPow F y`. -/
theorem mod2SignPow_add (F : Type) [CommRing F] (x y : ZMod 2) :
    mod2SignPow F (x + y) = mod2SignPow F x * mod2SignPow F y := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, mod2SignPow_zero, mod2SignPow_one]; ring

/-- Fourier coefficients `(2⁻¹, -2⁻¹)` of the `{0, 1}` projector `(1 - Z_j) / 2` in
`ZModGroupAlg F 2 n`. -/
noncomputable def mod2GenCoeffs (F : Type) [Field F] {n : Nat} (_j : Fin n) (t : ZMod 2) : F :=
  if t = 0 then (2 : F)⁻¹ else -(2 : F)⁻¹

/-- Boolean-to-`{±1}` idempotent generator `mod2Gen F j = 2⁻¹ • (1 - Z^{e_j})` in
`ZModGroupAlg F 2 n`. -/
noncomputable def mod2Gen (F : Type) [Field F] {n : Nat} (j : Fin n) : ZModGroupAlg F 2 n :=
  ∑ t : ZMod 2, mod2GenCoeffs F j t • ZModGroupAlg.basis (zmodUnitVec j t)

private theorem mod2Gen_expand {F : Type} [Field F] {n : Nat} (j : Fin n) :
    mod2Gen F j =
      (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) +
        (-(2 : F)⁻¹) • ZModGroupAlg.basis (zmodUnitVec j 1) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  dsimp only [mod2Gen]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [mod2GenCoeffs, h10]

private theorem basis_unitVec_zmod2_sq {F : Type} [CommRing F] {n : Nat} (j : Fin n) :
    (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n) *
      ZModGroupAlg.basis (zmodUnitVec j 1) = 1 := by
  rw [ZModGroupAlg.basis_mul_basis, zmodUnitVec_add]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h11, zmodUnitVec_zero, ZModGroupAlg.basis_zero]

private theorem mod2Gen_idemp {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (j : Fin n) :
    mod2Gen F j ^ 2 = mod2Gen F j := by
  rw [sq, mod2Gen_expand]
  let Z := (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n)
  change ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) *
      ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z) =
    (2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z
  have hZ2 : Z * Z = 1 := basis_unitVec_zmod2_sq j
  have hprod : (((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) *
      ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)) =
      ((2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)) • (1 : ZModGroupAlg F 2 n) +
        ((2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹) • Z := by
    rw [add_mul, mul_add, mul_add, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, one_mul, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, one_mul, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, mul_one, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, hZ2, smul_smul, smul_smul, smul_smul, smul_smul]
    ext w
    simp only [ZModGroupAlg.coeff_add, ZModGroupAlg.coeff_smul]
    ring
  rw [hprod]
  have hc1 : (2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹) = (2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)
        = (2 * (2 : F)⁻¹) * (2 : F)⁻¹ := by ring
      _ = 1 * (2 : F)⁻¹ := by rw [mul_inv_cancel₀ h2]
      _ = (2 : F)⁻¹ := one_mul _
  have hc2 : (2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹ = -(2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹
        = -((2 * (2 : F)⁻¹) * (2 : F)⁻¹) := by ring
      _ = -(1 * (2 : F)⁻¹) := by rw [mul_inv_cancel₀ h2]
      _ = -(2 : F)⁻¹ := by ring
  rw [hc1, hc2]

private noncomputable def evalMod2Alg (F : Type) [Field F] (n : Nat) :
    MvPolynomial (Fin n) F →+* ZModGroupAlg F 2 n :=
  MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar F 2 n).comp (RingHom.id F)) (mod2Gen F)

private theorem clausePoly_cons_eq {R : Type} [CommRing R] {N : Nat} (l : Lit N) (c : Clause N) :
    clausePoly R (l :: c) = litPoly R l * clausePoly R c := by
  simp [clausePoly]

private theorem clausePoly_append_eq {R : Type} [CommRing R] {N : Nat} (c₁ c₂ : Clause N) :
    clausePoly R (c₁ ++ c₂) = clausePoly R c₁ * clausePoly R c₂ := by
  simp [clausePoly, List.prod_append]

private theorem basis_mul_evalMod2Alg_lit {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (v : Fin n) (s : Bool) :
    ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 2)) * evalMod2Alg F n (litPoly F ⟨v, s⟩) =
      (if s then (1 : F) else -1) • evalMod2Alg F n (litPoly F ⟨v, s⟩) := by
  let Z := (ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 2)) : ZModGroupAlg F 2 n)
  have hZ2 : Z * Z = 1 := basis_unitVec_zmod2_sq v
  dsimp only [evalMod2Alg, litPoly]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval₂Hom_X']
    rw [mod2Gen_expand]
    change Z * ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) =
      (-1 : F) • ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)
    rw [mul_add, ZModGroupAlg.mul_smul_comm_alg, mul_one, ZModGroupAlg.mul_smul_comm_alg,
      hZ2, smul_add, smul_smul, smul_smul]
    have hneg1 : (-1 : F) * (2 : F)⁻¹ = -(2 : F)⁻¹ := by ring
    have hneg2 : (-1 : F) * -(2 : F)⁻¹ = (2 : F)⁻¹ := by ring
    rw [hneg1, hneg2, add_comm]
  · simp only [↓reduceIte, one_smul, map_sub, map_one, MvPolynomial.eval₂Hom_X']
    rw [mod2Gen_expand]
    have h1_sub : (1 : ZModGroupAlg F 2 n) -
        ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) =
        (2 : F)⁻¹ • 1 + (2 : F)⁻¹ • Z := by
      have hsum : (1 : F) - (2 : F)⁻¹ = (2 : F)⁻¹ := by
        calc (1 : F) - (2 : F)⁻¹ = 2 * (2 : F)⁻¹ - (2 : F)⁻¹ := by rw [mul_inv_cancel₀ h2]
          _ = (2 : F)⁻¹ := by ring
      ext w
      simp only [ZModGroupAlg.coeff_sub, ZModGroupAlg.coeff_add, ZModGroupAlg.coeff_smul]
      calc (1 : ZModGroupAlg F 2 n).coeff w -
            ((2 : F)⁻¹ * (1 : ZModGroupAlg F 2 n).coeff w + -(2 : F)⁻¹ * Z.coeff w)
          = (1 - (2 : F)⁻¹) * (1 : ZModGroupAlg F 2 n).coeff w + (2 : F)⁻¹ * Z.coeff w := by ring
        _ = (2 : F)⁻¹ * (1 : ZModGroupAlg F 2 n).coeff w + (2 : F)⁻¹ * Z.coeff w := by rw [hsum]
    rw [h1_sub, mul_add, ZModGroupAlg.mul_smul_comm_alg, mul_one,
      ZModGroupAlg.mul_smul_comm_alg, hZ2, add_comm]

private theorem parityClausesAux_eigen {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) {c : Clause n},
      c ∈ parityClausesAux vs target →
      ((vs.map fun v => (ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 2)) : ZModGroupAlg F 2 n)).prod) *
          evalMod2Alg F n (clausePoly F c) =
        (if target then (1 : F) else -1) • evalMod2Alg F n (clausePoly F c)
  | [], target, c, hc => by
      cases target
      · simp [parityClausesAux] at hc
      · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
        subst hc
        simp [clausePoly]
  | v :: vs, target, c, hc => by
      dsimp only [parityClausesAux] at hc
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_append.mp hc with hm | hm <;>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
      · rw [clausePoly_cons_eq, map_mul]
        have heig_v := basis_mul_evalMod2Alg_lit h2 v false
        simp only [Bool.false_eq_true, ↓reduceIte] at heig_v
        have heig_tl := parityClausesAux_eigen h2 vs (!target) hc'
        calc (ZModGroupAlg.basis (zmodUnitVec v 1) *
              (vs.map fun w => ZModGroupAlg.basis (zmodUnitVec w 1)).prod) *
              (evalMod2Alg F n (litPoly F ⟨v, false⟩) * evalMod2Alg F n (clausePoly F c'))
            = (ZModGroupAlg.basis (zmodUnitVec v 1) * evalMod2Alg F n (litPoly F ⟨v, false⟩)) *
                ((vs.map fun w => ZModGroupAlg.basis (zmodUnitVec w 1)).prod *
                  evalMod2Alg F n (clausePoly F c')) := by ring
          _ = ((-1 : F) • evalMod2Alg F n (litPoly F ⟨v, false⟩)) *
                ((if !target then (1 : F) else -1) • evalMod2Alg F n (clausePoly F c')) := by
                rw [heig_v, heig_tl]
          _ = ((-1 : F) * (if !target then (1 : F) else -1)) •
                (evalMod2Alg F n (litPoly F ⟨v, false⟩) * evalMod2Alg F n (clausePoly F c')) := by
                rw [ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
          _ = (if target then (1 : F) else -1) •
                (evalMod2Alg F n (litPoly F ⟨v, false⟩) * evalMod2Alg F n (clausePoly F c')) := by
                congr 1; cases target <;> simp
      · rw [clausePoly_cons_eq, map_mul]
        have heig_v := basis_mul_evalMod2Alg_lit h2 v true
        simp only [↓reduceIte] at heig_v
        have heig_tl := parityClausesAux_eigen h2 vs target hc'
        calc (ZModGroupAlg.basis (zmodUnitVec v 1) *
              (vs.map fun w => ZModGroupAlg.basis (zmodUnitVec w 1)).prod) *
              (evalMod2Alg F n (litPoly F ⟨v, true⟩) * evalMod2Alg F n (clausePoly F c'))
            = (ZModGroupAlg.basis (zmodUnitVec v 1) * evalMod2Alg F n (litPoly F ⟨v, true⟩)) *
                ((vs.map fun w => ZModGroupAlg.basis (zmodUnitVec w 1)).prod *
                  evalMod2Alg F n (clausePoly F c')) := by ring
          _ = ((1 : F) • evalMod2Alg F n (litPoly F ⟨v, true⟩)) *
                ((if target then (1 : F) else -1) • evalMod2Alg F n (clausePoly F c')) := by
                rw [heig_v, heig_tl]
          _ = (if target then (1 : F) else -1) •
                (evalMod2Alg F n (litPoly F ⟨v, true⟩) * evalMod2Alg F n (clausePoly F c')) := by
                rw [one_smul, ZModGroupAlg.mul_smul_comm_alg]

private theorem rowSupport_basis_prod {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (i : Fin m) (s : ZMod q) :
    ((rowSupport M i).map fun v =>
        (ZModGroupAlg.basis (zmodUnitVec v s) : ZModGroupAlg K_alg q n)).prod =
      ZModGroupAlg.basis (rowZModVec M i s) := by
  have hsum : ∀ (vs : List (Fin n)), vs.Nodup →
      ((vs.map fun v =>
          (ZModGroupAlg.basis (zmodUnitVec v s) : ZModGroupAlg K_alg q n)).prod) =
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

private theorem polyDeg_clausePoly_le_len {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    polyDeg (clausePoly R c) ≤ c.length := by
  induction c with
  | nil => simp [clausePoly, polyDeg]
  | cons l ls ih =>
      rw [clausePoly_cons_eq, List.length_cons]
      have hl : polyDeg (litPoly R l) ≤ 1 := by
        dsimp only [litPoly]
        split_ifs
        · dsimp only [polyDeg]
          rw [sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add 1 _) (max_le (by simp) ?_)
          have hX := polyDeg_X_le (R := R) l.var
          have hneg : (-MvPolynomial.X l.var : MvPolynomial (Fin N) R).totalDegree =
              (MvPolynomial.X l.var : MvPolynomial (Fin N) R).totalDegree := by
            dsimp only [MvPolynomial.totalDegree]
            congr 1; ext m; simp [MvPolynomial.mem_support_iff]
          rw [hneg]; exact hX
        · exact polyDeg_X_le l.var
      exact Nat.le_trans (MvPolynomial.totalDegree_mul _ _) (by dsimp only [polyDeg] at hl ih; omega)

private theorem mod2_row_clause_cosetROp_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m n r W K : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (h2W : 2 * W < K)
    (i : Fin m) {c : Clause n} (hci : c ∈ parityClausesAux (rowSupport M i) (b i)) :
    cosetROp M (fun i' => if b i' then (1 : ZMod 2) else 0) (mod2SignPow F) K
      (evalMod2Alg F n (clausePoly F c)) = 0 := by
  let bZ : Fin m → ZMod 2 := fun i' => if b i' then 1 else 0
  have hlen_c : c.length ≤ W := by
    rw [(parityClausesAux_nodup (rowSupport_nodup M i) (b i) hci).2.2]
    exact hwt i
  have hgen_wt : ∀ j : Fin n, ZModGroupAlg.algSupportWtLe 1 (mod2Gen F j) := by
    intro j
    rw [mod2Gen_expand]
    exact ZModGroupAlg.algSupportWtLe_add
      (ZModGroupAlg.algSupportWtLe_smul _ (ZModGroupAlg.algSupportWtLe_one 1))
      (ZModGroupAlg.algSupportWtLe_smul _
        (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le j 1)))
  have hg_W : ZModGroupAlg.algSupportWtLe W (evalMod2Alg F n (clausePoly F c)) :=
    ZModGroupAlg.algSupportWtLe_eval₂ (RingHom.id F) (mod2Gen F) hgen_wt
      (clausePoly F c) (Nat.le_trans (polyDeg_clausePoly_le_len c) hlen_c)
  have hshift := cosetROp_row_shift M hexp hwt bZ (mod2SignPow_add F) hK1 h3K
    (by omega : W + W < K) i 1 hg_W
  have heig := parityClausesAux_eigen h2 (rowSupport M i) (b i) hci
  rw [rowSupport_basis_prod] at heig
  rw [heig, cosetROp_smul] at hshift
  let X := cosetROp M bZ (mod2SignPow F) K (evalMod2Alg F n (clausePoly F c))
  change (if b i then (1 : F) else -1) • X = mod2SignPow F (1 * bZ i) • X at hshift
  have hdiff : ((if b i then (1 : F) else -1) - mod2SignPow F (1 * bZ i)) • X = 0 := by
    rw [sub_smul, hshift, sub_self]
  cases hbi : b i
  · have hc_val : (if false then (1 : F) else -1) - mod2SignPow F (1 * bZ i) = -(2 : F) := by
      dsimp only [bZ]; rw [hbi]; simp; ring
    rw [hbi] at hdiff; rw [hc_val] at hdiff
    have hmul := congrArg ((-(2 : F)⁻¹) • ·) hdiff
    rw [smul_zero, smul_smul] at hmul
    have hinv : -(2 : F)⁻¹ * -(2 : F) = 1 := by
      calc -(2 : F)⁻¹ * -(2 : F) = 2 * (2 : F)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h2
    rw [hinv, one_smul] at hmul
    exact hmul
  · have hc_val : (if true then (1 : F) else -1) - mod2SignPow F (1 * bZ i) = (2 : F) := by
      dsimp only [bZ]; rw [hbi]; simp; ring
    rw [hbi] at hdiff; rw [hc_val] at hdiff
    have hmul := congrArg ((2 : F)⁻¹ • ·) hdiff
    rw [smul_zero, smul_smul, inv_mul_cancel₀ h2, one_smul] at hmul
    exact hmul

/-- **General `Mod_2` Boundary-Expander `PC_F` & `PCR_F` Degree Lower Bound
(`f2LinearSystem_pc_pcr_deg_lb`):**
over any field `F` with `(2 : F) ≠ 0`, if `M : F2Matrix m n` is an `(r, 2)`-boundary expander of row
weight `≤ W` with `1 ≤ K`, `3 * K ≤ r`, `D_Z + 1 < K`, and `2 * W < K`, then every `PCProof F` and
every `PCRProof F` of `f2LinearSystemCNF M b` has degree strictly greater than `D_Z`. -/
theorem f2LinearSystem_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m n r W K D_Z : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K) (h2W : 2 * W < K) :
    (∀ π : PCProof F ((f2LinearSystemCNF M b).map (clausePoly F)), D_Z < π.deg) ∧
    (∀ π : PCRProof F (f2LinearSystemCNF M b), D_Z < π.deg) := by
  let bZ : Fin m → ZMod 2 := fun i => if b i then 1 else 0
  have hpc : ∀ π : PCProof F ((f2LinearSystemCNF M b).map (clausePoly F)), D_Z < π.deg := by
    intro π
    refine pc_deg_lb_of_groupAlg_R M hexp bZ (mod2SignPow_zero F) (mod2SignPow_add F)
      hK1 h3K hD1 (RingHom.id F) (mod2Gen F) id (mod2GenCoeffs F)
      (fun _ => rfl) (mod2Gen_idemp h2) ?_ π
    intro ax hax
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hax
    dsimp only [f2LinearSystemCNF] at hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    exact mod2_row_clause_cosetROp_zero h2 M b hexp hwt hK1 h3K h2W i hci
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin n => (0 : Fin 1)) π
  exact Nat.lt_of_lt_of_le (hpc π') hdeg_le

/-- **`BGIP` `Mod_2` Boundary-Expander `PC_F` & `PCR_F` Degree & Size Lower Bounds
(`expanderMod2CNF_pcr_lower_bound`):**
over any field `F` with `(2 : F) ≠ 0` and any `30804 ≤ n`, every `PCProof F` and `PCRProof F` of
`expanderMod2CNF n` has degree `≥ (n / 604) / 3 - 1`, and every `π : PCRProof F (expanderMod2CNF n)`
has monomial size `≥ 2 ^ (((n / 604) / 3 - 10) ^ 2 / (8 * n))`. -/
theorem expanderMod2CNF_pcr_lower_bound {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((expanderMod2CNF n).map (clausePoly F)),
      (n / 604) / 3 - 1 ≤ π.deg) ∧
    (∀ π : PCRProof F (expanderMod2CNF n),
      (n / 604) / 3 - 1 ≤ π.deg) ∧
    (∀ π : PCRProof F (expanderMod2CNF n),
      2 ^ (((n / 604) / 3 - 10) ^ 2 / (8 * n)) ≤ π.size) := by
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod2CNF n =
      f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
    simp [expanderMod2CNF, hn0]
  let r := n / 604
  let K := r / 3
  let D_Z := K - 2
  have hK17 : 17 ≤ K := by dsimp only [K, r]; omega
  obtain ⟨hpc_lt, hpcr_lt⟩ := f2LinearSystem_pc_pcr_deg_lb h2 (D_Z := D_Z)
    (explicitExpanderMat n) (expanderMod2RHS n)
    (explicitExpanderMat_boundary_expander n (by omega))
    (explicitExpanderMat_rowWeight_le_8 n (by omega))
    (by omega : 1 ≤ K) (Nat.mul_div_le r 3) (by dsimp only [D_Z]; omega) (by omega)
  have hpc_ge : ∀ π : PCProof F ((expanderMod2CNF n).map (clausePoly F)),
      K - 1 ≤ π.deg := by
    rw [hdef]; intro π; have h := hpc_lt π; omega
  have hpcr_ge : ∀ π : PCRProof F (expanderMod2CNF n), K - 1 ≤ π.deg := by
    rw [hdef]; intro π; have h := hpcr_lt π; omega
  obtain ⟨hnd, _, hcw, _⟩ := expanderMod2CNF_props n
  have hcw8 : cnfWidth (expanderMod2CNF n) ≤ 8 := hcw (by omega)
  refine ⟨hpc_ge, hpcr_ge, fun π => ?_⟩
  have hips := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) hips
  have hsub : K - 10 ≤ (K - 1) - (cnfWidth (expanderMod2CNF n) + 1) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-! ## Section 2: `Mod_3` Boundary-Expander `PC_F` & `PCR_F` Lower Bounds (`(3 : F) ≠ 0`) -/

/-- Column projection `Fin (2 * n) → Fin n` (`w ↦ w / 2`) for `mod3LinearSystemCNF` variables. -/
def mod3ColOf {n : Nat} (w : Fin (2 * n)) : Fin n :=
  ⟨w.val / 2, by omega⟩

/-- Fourier coefficient table for `mod3Gen F w` (`t = 1` on `u_j`, `t = 2` on `v_j`). -/
noncomputable def mod3GenCoeffs (F : Type) [Field F] {n : Nat}
    (w : Fin (2 * n)) (k : ZMod 3) : OmegaExt F :=
  mod3IdempCoeff F (if w.val % 2 = 0 then 1 else 2) k

/-- Idempotent generator map `Fin (2 * n) → ZModGroupAlg (OmegaExt F) 3 n` sending
`mod3VarU j ↦ mod3Idemp F j 1` and `mod3VarV j ↦ mod3Idemp F j 2`. -/
noncomputable def mod3Gen (F : Type) [Field F] {n : Nat}
    (w : Fin (2 * n)) : ZModGroupAlg (OmegaExt F) 3 n :=
  mod3Idemp F (mod3ColOf w) (if w.val % 2 = 0 then 1 else 2)

private theorem mod3Gen_varU {F : Type} [Field F] {n : Nat} (j : Fin n) :
    mod3Gen F (mod3VarU j) = mod3Idemp F j 1 := by
  have hcol : mod3ColOf (mod3VarU j) = j := Fin.ext (by dsimp [mod3ColOf, mod3VarU]; omega)
  dsimp only [mod3Gen]
  rw [hcol]
  dsimp only [mod3VarU]
  have hmod : (2 * j.val) % 2 = 0 := by omega
  simp [hmod]

private theorem mod3Gen_varV {F : Type} [Field F] {n : Nat} (j : Fin n) :
    mod3Gen F (mod3VarV j) = mod3Idemp F j 2 := by
  have hcol : mod3ColOf (mod3VarV j) = j := Fin.ext (by dsimp [mod3ColOf, mod3VarV]; omega)
  dsimp only [mod3Gen]
  rw [hcol]
  dsimp only [mod3VarV]
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  simp [hmod]

private theorem mod3Gen_idemp {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat}
    (w : Fin (2 * n)) :
    mod3Gen F w ^ 2 = mod3Gen F w := by
  dsimp only [mod3Gen]
  rw [sq, mod3Idemp_mul h3]
  simp

private noncomputable def evalMod3Alg (F : Type) [Field F] (n : Nat) :
    MvPolynomial (Fin (2 * n)) F →+* ZModGroupAlg (OmegaExt F) 3 n :=
  MvPolynomial.eval₂Hom
    ((ZModGroupAlg.ofScalar (OmegaExt F) 3 n).comp (OmegaExt.ofF F)) (mod3Gen F)

@[simp] private theorem evalMod3Alg_X {F : Type} [Field F] {n : Nat} (w : Fin (2 * n)) :
    evalMod3Alg F n (MvPolynomial.X w) = mod3Gen F w :=
  MvPolynomial.eval₂Hom_X' _ _ w

private theorem mod3Idemp_wt_le_one {F : Type} [Field F] {n : Nat} (j : Fin n) (t : ZMod 3) :
    ZModGroupAlg.algSupportWtLe 1 (mod3Idemp F j t) := by
  dsimp only [mod3Idemp]
  have hsum : ∀ S_set : Finset (ZMod 3),
      ZModGroupAlg.algSupportWtLe 1
        (∑ k ∈ S_set, mod3IdempCoeff F t k •
          (ZModGroupAlg.basis (zmodUnitVec j k) : ZModGroupAlg (OmegaExt F) 3 n)) := by
    intro S_set
    classical
    induction S_set using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 1
    | @insert k S' hk ih =>
        rw [Finset.sum_insert hk]
        exact ZModGroupAlg.algSupportWtLe_add
          (ZModGroupAlg.algSupportWtLe_smul _
            (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le j k))) ih
  exact hsum Finset.univ

private theorem evalMod3Alg_exclClause_eq_zero {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat}
    (j : Fin n) :
    evalMod3Alg F n (clausePoly F (mod3ExclClause j)) = 0 := by
  simp only [mod3ExclClause, clausePoly, List.map_cons, List.map_nil, litPoly,
    Bool.false_eq_true, ↓reduceIte, List.prod_cons, List.prod_nil, mul_one, map_mul, evalMod3Alg_X]
  rw [mod3Gen_varU, mod3Gen_varV, mod3Idemp_mul h3]
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  simp [h12]

private theorem evalMod3Alg_forbidState_eq_idemp {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat}
    (j : Fin n) (t : ZMod 3) :
    evalMod3Alg F n (clausePoly F (forbidMod3StateLits j t)) = mod3Idemp F j t := by
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  dsimp only [forbidMod3StateLits]
  rcases hz3 t with rfl | rfl | rfl
  · simp only [↓reduceIte, clausePoly, List.map_cons, List.map_nil, litPoly, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_sub, map_one, evalMod3Alg_X]
    rw [mod3Gen_varU, mod3Gen_varV]
    have hsum1 := mod3Idemp_sum_eq_one h3 j
    have hsub1 : 1 - mod3Idemp F j 1 = mod3Idemp F j 0 + mod3Idemp F j 2 := by
      rw [← hsum1]; abel
    have hsub2 : 1 - mod3Idemp F j 2 = mod3Idemp F j 0 + mod3Idemp F j 1 := by
      rw [← hsum1]; abel
    rw [hsub1, hsub2, add_mul, mul_add, mul_add, mod3Idemp_mul h3, mod3Idemp_mul h3,
      mod3Idemp_mul h3, mod3Idemp_mul h3]
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [h01, h20, h21]
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, clausePoly, List.map_cons, List.map_nil, litPoly,
      Bool.false_eq_true, List.prod_cons, List.prod_nil, mul_one, evalMod3Alg_X]
    exact mod3Gen_varU j
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [h20, h21, ↓reduceIte, clausePoly, List.map_cons, List.map_nil, litPoly,
      Bool.false_eq_true, List.prod_cons, List.prod_nil, mul_one, evalMod3Alg_X]
    exact mod3Gen_varV j

private theorem evalMod3Alg_tuple_wt_and_eigen {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (ZMod 3)),
      τ.length = vs.length →
      ZModGroupAlg.algSupportWtLe vs.length
        (evalMod3Alg F n (clausePoly F (forbidMod3TupleClause vs τ))) ∧
      ((vs.map fun j =>
          (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 3)) :
            ZModGroupAlg (OmegaExt F) 3 n)).prod) *
        evalMod3Alg F n (clausePoly F (forbidMod3TupleClause vs τ)) =
        OmegaExt.omegaZModPow F τ.sum •
          evalMod3Alg F n (clausePoly F (forbidMod3TupleClause vs τ))
  | [], [], _ => by
      simp only [forbidMod3TupleClause, clausePoly, List.map_nil, List.prod_nil, map_one,
        List.sum_nil, OmegaExt.omegaZModPow_zero, one_smul, List.length_nil]
      exact ⟨ZModGroupAlg.algSupportWtLe_one 0, one_mul 1⟩
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | j :: js, t :: ts, hlen => by
      have hlen' : ts.length = js.length := by simpa using hlen
      obtain ⟨hwt_tl, heig_tl⟩ := evalMod3Alg_tuple_wt_and_eigen h3 js ts hlen'
      dsimp only [forbidMod3TupleClause]
      rw [clausePoly_append_eq, map_mul, evalMod3Alg_forbidState_eq_idemp h3 j t]
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, Nat.add_comm]
        exact ZModGroupAlg.algSupportWtLe_mul (mod3Idemp_wt_le_one j t) hwt_tl
      · rw [List.map_cons, List.prod_cons, List.sum_cons, OmegaExt.omegaZModPow_add]
        have heig_hd := basis_unitVec_mul_mod3Idemp (F := F) j 1 t
        rw [one_mul] at heig_hd
        calc (ZModGroupAlg.basis (zmodUnitVec j 1) *
              (js.map fun k => ZModGroupAlg.basis (zmodUnitVec k 1)).prod) *
              (mod3Idemp F j t * evalMod3Alg F n (clausePoly F (forbidMod3TupleClause js ts)))
            = (ZModGroupAlg.basis (zmodUnitVec j 1) * mod3Idemp F j t) *
                ((js.map fun k => ZModGroupAlg.basis (zmodUnitVec k 1)).prod *
                  evalMod3Alg F n (clausePoly F (forbidMod3TupleClause js ts))) := by ring
          _ = (OmegaExt.omegaZModPow F t • mod3Idemp F j t) *
                (OmegaExt.omegaZModPow F ts.sum •
                  evalMod3Alg F n (clausePoly F (forbidMod3TupleClause js ts))) := by
                rw [heig_hd, heig_tl]
          _ = (OmegaExt.omegaZModPow F t * OmegaExt.omegaZModPow F ts.sum) •
                (mod3Idemp F j t *
                  evalMod3Alg F n (clausePoly F (forbidMod3TupleClause js ts))) := by
                rw [ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]

private theorem mod3_row_clause_cosetROp_zero {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {m n r W K : Nat} (M : F2Matrix m n) (b : Fin m → ZMod 3)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (h2W : 2 * W < K)
    (i : Fin m) {d : Clause (2 * n)} (hdi : d ∈ mod3RowClauses (rowSupport M i) (b i)) :
    cosetROp M b (OmegaExt.omegaZModPow F) K (evalMod3Alg F n (clausePoly F d)) = 0 := by
  dsimp only [mod3RowClauses] at hdi
  obtain ⟨τ, hτ_filt, rfl⟩ := List.mem_map.mp hdi
  obtain ⟨hτ_mem, hτ_ne_dec⟩ := List.mem_filter.mp hτ_filt
  have hτ_len : τ.length = (rowSupport M i).length := (mem_allZMod3Tuples_iff τ).mp hτ_mem
  have hτ_ne : τ.sum ≠ b i := of_decide_eq_true hτ_ne_dec
  obtain ⟨hwt_tup, heig_tup⟩ :=
    evalMod3Alg_tuple_wt_and_eigen h3 (rowSupport M i) τ hτ_len
  have hg_W : ZModGroupAlg.algSupportWtLe W
      (evalMod3Alg F n (clausePoly F (forbidMod3TupleClause (rowSupport M i) τ))) :=
    ZModGroupAlg.algSupportWtLe_mono (hwt i) hwt_tup
  have hshift := cosetROp_row_shift M hexp hwt b (OmegaExt.omegaZModPow_add F) hK1 h3K
    (by omega : W + W < K) i 1 hg_W
  rw [rowSupport_basis_prod] at heig_tup
  rw [heig_tup, cosetROp_smul, one_mul] at hshift
  let X := cosetROp M b (OmegaExt.omegaZModPow F) K
    (evalMod3Alg F n (clausePoly F (forbidMod3TupleClause (rowSupport M i) τ)))
  change OmegaExt.omegaZModPow F τ.sum • X = OmegaExt.omegaZModPow F (b i) • X at hshift
  have hdiff : (OmegaExt.omegaZModPow F τ.sum - OmegaExt.omegaZModPow F (b i)) • X = 0 := by
    rw [sub_smul, hshift, sub_self]
  obtain ⟨inv, hinv⟩ := OmegaExt.omegaZModPow_sub_isUnit h3 hτ_ne
  have hmul := congrArg (inv • ·) hdiff
  rw [smul_zero, smul_smul, mul_comm inv, hinv, one_smul] at hmul
  exact hmul

/-- **General `Mod_3` Boundary-Expander `PC_F` & `PCR_F` Degree Lower Bound
(`mod3LinearSystem_pc_pcr_deg_lb`):**
over any field `F` with `(3 : F) ≠ 0`, if `M : F2Matrix m n` is an `(r, 2)`-boundary expander of row
weight `≤ W` with `1 ≤ K`, `3 * K ≤ r`, `D_Z + 1 < K`, and `2 * W < K`, then every `PCProof F` and
every `PCRProof F` of `mod3LinearSystemCNF M b` has degree strictly greater than `D_Z`. -/
theorem mod3LinearSystem_pc_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {m n r W K D_Z : Nat} (M : F2Matrix m n) (b : Fin m → ZMod 3)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K) (h2W : 2 * W < K) :
    (∀ π : PCProof F ((mod3LinearSystemCNF M b).map (clausePoly F)), D_Z < π.deg) ∧
    (∀ π : PCRProof F (mod3LinearSystemCNF M b), D_Z < π.deg) := by
  have hpc : ∀ π : PCProof F ((mod3LinearSystemCNF M b).map (clausePoly F)), D_Z < π.deg := by
    intro π
    refine pc_deg_lb_of_groupAlg_R M hexp b (OmegaExt.omegaZModPow_zero F)
      (OmegaExt.omegaZModPow_add F) hK1 h3K hD1 (OmegaExt.ofF F) (mod3Gen F) mod3ColOf
      (mod3GenCoeffs F) (fun _ => rfl) (mod3Gen_idemp h3) ?_ π
    intro ax hax
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hax
    dsimp only [mod3LinearSystemCNF] at hc
    rcases List.mem_append.mp hc with hexcl | hrow
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hexcl
      change cosetROp M b (OmegaExt.omegaZModPow F) K
        (evalMod3Alg F n (clausePoly F (mod3ExclClause j))) = 0
      rw [evalMod3Alg_exclClause_eq_zero h3 j, cosetROp_zero]
    · obtain ⟨i, _, hdi⟩ := List.mem_flatMap.mp hrow
      exact mod3_row_clause_cosetROp_zero h3 M b hexp hwt hK1 h3K h2W i hdi
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (2 * n) => (0 : Fin 1)) π
  exact Nat.lt_of_lt_of_le (hpc π') hdeg_le

/-- **`BGIP` / `AR01` `Mod_3` Boundary-Expander `PC_F` & `PCR_F` Degree & Size Lower Bounds
(`expanderMod3CNF_pcr_lower_bound`):**
over any field `F` with `(3 : F) ≠ 0` (including `char(F) = 2` and `char(F) = 0`) and any
`30804 ≤ n`, every `PCProof F` and `PCRProof F` of `expanderMod3CNF n` has degree
`≥ (n / 604) / 3 - 1`, and every `π : PCRProof F (expanderMod3CNF n)` has monomial size
`≥ 2 ^ (((n / 604) / 3 - 18) ^ 2 / (16 * n))`. -/
theorem expanderMod3CNF_pcr_lower_bound {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((expanderMod3CNF n).map (clausePoly F)),
      (n / 604) / 3 - 1 ≤ π.deg) ∧
    (∀ π : PCRProof F (expanderMod3CNF n),
      (n / 604) / 3 - 1 ≤ π.deg) ∧
    (∀ π : PCRProof F (expanderMod3CNF n),
      2 ^ (((n / 604) / 3 - 18) ^ 2 / (16 * n)) ≤ π.size) := by
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod3CNF n =
      mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n) := by
    simp [expanderMod3CNF, hn0]
  let r := n / 604
  let K := r / 3
  let D_Z := K - 2
  have hK17 : 17 ≤ K := by dsimp only [K, r]; omega
  obtain ⟨hpc_lt, hpcr_lt⟩ := mod3LinearSystem_pc_pcr_deg_lb h3 (D_Z := D_Z)
    (explicitExpanderMat n) (expanderMod3RHS n)
    (explicitExpanderMat_boundary_expander n (by omega))
    (explicitExpanderMat_rowWeight_le_8 n (by omega))
    (by omega : 1 ≤ K) (Nat.mul_div_le r 3) (by dsimp only [D_Z]; omega) (by omega)
  have hpc_ge : ∀ π : PCProof F ((expanderMod3CNF n).map (clausePoly F)),
      K - 1 ≤ π.deg := by
    rw [hdef]; intro π; have h := hpc_lt π; omega
  have hpcr_ge : ∀ π : PCRProof F (expanderMod3CNF n), K - 1 ≤ π.deg := by
    rw [hdef]; intro π; have h := hpcr_lt π; omega
  obtain ⟨hnd, _, hcw, _⟩ := expanderMod3CNF_props n
  have hcw16 : cnfWidth (expanderMod3CNF n) ≤ 16 := hcw (by omega)
  refine ⟨hpc_ge, hpcr_ge, fun π => ?_⟩
  have hips := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π
  rw [show 8 * (2 * n) = 16 * n by ring] at hips
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) hips
  have hsub : K - 18 ≤ (K - 1) - (cnfWidth (expanderMod3CNF n) + 1) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

private theorem exp_div_bound_common {n : Nat} (hn : 240500000 ≤ n) :
    n / 240500000 ≤ ((n / 604) / 3 - 18) ^ 2 / (16 * n) ∧
    n / 240500000 ≤ ((n / 604) / 3 - 10) ^ 2 / (8 * n) := by
  let q := n / 3700
  have hq_lb : 65000 ≤ q := by dsimp only [q]; omega
  have hw18 : q ≤ (n / 604) / 3 - 18 := by
    rw [Nat.div_div_eq_div_mul]
    dsimp only [q]; omega
  have hw10 : q ≤ (n / 604) / 3 - 10 := by omega
  have hn_ub16 : 16 * n ≤ 65000 * q := by
    have hdm := Nat.div_add_mod n 3700
    have hmod := Nat.mod_lt n (by decide : 0 < 3700)
    dsimp only [q] at hdm ⊢
    omega
  have hn_ub8 : 8 * n ≤ 65000 * q := by omega
  have hdiv_eq : n / 240500000 = q / 65000 := by
    dsimp only [q]; rw [Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_⟩
  · have hmul : (n / 240500000) * (16 * n) ≤ ((n / 604) / 3 - 18) ^ 2 := by
      calc (n / 240500000) * (16 * n)
          ≤ (q / 65000) * (65000 * q) := by
              rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub16
        _ = ((q / 65000) * 65000) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 65000)
        _ ≤ ((n / 604) / 3 - 18) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul hw18 hw18
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  · have hmul : (n / 240500000) * (8 * n) ≤ ((n / 604) / 3 - 10) ^ 2 := by
      calc (n / 240500000) * (8 * n)
          ≤ (q / 65000) * (65000 * q) := by
              rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub8
        _ = ((q / 65000) * 65000) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 65000)
        _ ≤ ((n / 604) / 3 - 10) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul hw10 hw10
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

/-- Uniform `2 ^ (n / C)` exponential `PCR_F` lower bounds on `expanderMod2CNF n` (`(2 : F) ≠ 0`)
and `expanderMod3CNF n` (`(3 : F) ≠ 0`). -/
theorem expanderMod2_and_Mod3_uniform_pcr_exp_lb :
    ∀ {n : Nat}, 240500000 ≤ n →
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ π : PCRProof F (expanderMod2CNF n),
        2 ^ (n / 240500000) ≤ π.size) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 → ∀ π : PCRProof F (expanderMod3CNF n),
        2 ^ (n / 240500000) ≤ π.size) := by
  intro n hn
  obtain ⟨hb3, hb2⟩ := exp_div_bound_common hn
  refine ⟨fun F _ h2 π => ?_, fun F _ h3 π => ?_⟩
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hb2)
      ((expanderMod2CNF_pcr_lower_bound h2 (by omega)).2.2 π)
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hb3)
      ((expanderMod3CNF_pcr_lower_bound h3 (by omega)).2.2 π)

/-! ## Section 3: Polynomial-Size `ZMod 2` / `ZMod 3` Refutations & `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}` -/

private theorem rowSupport_explicitExpander_le_8_all (n : Nat) (i : Fin (2 * n)) :
    (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
  by_cases hn8 : 8 ≤ n
  · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
  · have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
    have h1 : (rowSupport (explicitExpanderMat n) i).length ≤ n := by simpa [rowSupport] using hle
    omega

/-- Linear `cnfSize` upper bound `cnfSize (expanderMod2CNF n) ≤ 4608 * (n + 2)`. -/
theorem cnfSize_expanderMod2CNF_le (n : Nat) :
    cnfSize (expanderMod2CNF n) ≤ 4608 * (n + 2) := by
  have hlen8 : ∀ c ∈ expanderMod2CNF n, c.length + 1 ≤ 9 := by
    intro c hc
    by_cases hn0 : n = 0
    · subst hn0; simp [expanderMod2CNF] at hc; subst hc; simp
    · simp only [expanderMod2CNF, hn0, ↓reduceIte, f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      have hlen := (parityClausesAux_nodup (rowSupport_nodup _ i) _ hci).2.2
      have h8 := rowSupport_explicitExpander_le_8_all n i
      omega
  have hcs := cnfSize_le 9 (expanderMod2CNF n) hlen8
  have hcnt := (expanderMod2CNF_props n).2.2.2
  calc cnfSize (expanderMod2CNF n) ≤ (expanderMod2CNF n).length * 9 := hcs
    _ ≤ (512 * n + 1) * 9 := Nat.mul_le_mul_right 9 hcnt
    _ ≤ 4608 * (n + 2) := by omega

/-- Linear `cnfSize` upper bound `cnfSize (expanderMod3CNF n) ≤ 223100 * (n + 2)`. -/
theorem cnfSize_expanderMod3CNF_le (n : Nat) :
    cnfSize (expanderMod3CNF n) ≤ 223100 * (n + 2) := by
  have hlen17 : ∀ c ∈ expanderMod3CNF n, c.length + 1 ≤ 17 := by
    intro c hc
    by_cases hn0 : n = 0
    · subst hn0; simp [expanderMod3CNF] at hc; subst hc; simp
    · simp only [expanderMod3CNF, hn0, ↓reduceIte] at hc
      have hprops := mod3LinearSystemCNF_props (explicitExpanderMat n) (expanderMod3RHS n)
        (rowSupport_explicitExpander_le_8_all n)
      have hl := hprops.2.1 c hc
      have hmax : max 2 (2 * 8) = 16 := by decide
      omega
  have hcs := cnfSize_le 17 (expanderMod3CNF n) hlen17
  have hcnt := (expanderMod3CNF_props n).2.2.2
  calc cnfSize (expanderMod3CNF n) ≤ (expanderMod3CNF n).length * 17 := hcs
    _ ≤ (13123 * n + 1) * 17 := Nat.mul_le_mul_right 17 hcnt
    _ ≤ 223100 * (n + 2) := by omega

/-- Linear `cnfSize` upper bound `cnfSize (universalExpanderKCNF n) ≤ 245500 * (n + 2)`. -/
theorem cnfSize_universalExpanderKCNF_le (n : Nat) :
    cnfSize (universalExpanderKCNF n) ≤ 245500 * (n + 2) := by
  have hlen18 : ∀ C ∈ universalExpanderKCNF n, C.length + 1 ≤ 18 := by
    intro C hC
    dsimp only [universalExpanderKCNF] at hC
    rcases List.mem_append.mp hC with hm2 | hm3
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm2
      simp only [guardMod2Clause, List.length_cons, List.length_map]
      by_cases hn0 : n = 0
      · subst hn0; simp [expanderMod2CNF] at hc; subst hc; simp
      · simp only [expanderMod2CNF, hn0, ↓reduceIte, f2LinearSystemCNF] at hc
        obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
        have hlen := (parityClausesAux_nodup (rowSupport_nodup _ i) _ hci).2.2
        have h8 := rowSupport_explicitExpander_le_8_all n i
        omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm3
      simp only [guardMod3Clause, List.length_cons, List.length_map]
      by_cases hn0 : n = 0
      · subst hn0; simp [expanderMod3CNF] at hd; subst hd; simp
      · simp only [expanderMod3CNF, hn0, ↓reduceIte] at hd
        have hprops := mod3LinearSystemCNF_props (explicitExpanderMat n) (expanderMod3RHS n)
          (rowSupport_explicitExpander_le_8_all n)
        have hl := hprops.2.1 d hd
        have hmax : max 2 (2 * 8) = 16 := by decide
        omega
  have hcs := cnfSize_le 18 (universalExpanderKCNF n) hlen18
  have hcnt := (universalExpanderKCNF_props n).2.2.2
  calc cnfSize (universalExpanderKCNF n) ≤ (universalExpanderKCNF n).length * 18 := hcs
    _ ≤ (13635 * n + 2) * 18 := Nat.mul_le_mul_right 18 hcnt
    _ ≤ 245500 * (n + 2) := by omega

private theorem fin_sum_getElem_eq_zipWith_sum {M : Type} [AddCommMonoid M] {A B : Type}
    (op : A → B → M) :
    ∀ (xs : List A) (ys : List B) (hlen : xs.length = ys.length),
      (∑ j : Fin ys.length,
        op (xs[j.val]'(by rw [hlen]; exact j.isLt)) ys[j.val]) =
      (List.zipWith op xs ys).sum
  | [], [], _ => by simp
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | x :: xs, y :: ys, hlen => by
      have hlen' : xs.length = ys.length := by simpa using hlen
      let e : Fin (ys.length + 1) ≃ Fin (y :: ys).length := Equiv.refl _
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons]
      exact congrArg₂ (· + ·) rfl (fin_sum_getElem_eq_zipWith_sum op xs ys hlen')

private theorem map_flatMap_local {α β γ : Type} (f : α → List β) (g : β → γ) :
    ∀ l : List α, (l.flatMap f).map g = l.flatMap (fun a => (f a).map g)
  | [] => rfl
  | a :: as => by simp only [List.flatMap_cons, List.map_append, map_flatMap_local f g as]

private theorem zipWith_append_eq_len {A B C : Type} (op : A → B → C) :
    ∀ (xs₁ xs₂ : List A) (ys₁ ys₂ : List B),
      xs₁.length = ys₁.length →
      List.zipWith op (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        List.zipWith op xs₁ ys₁ ++ List.zipWith op xs₂ ys₂
  | [], xs₂, [], ys₂, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: xs₁, xs₂, y :: ys₁, ys₂, h => by
      simp only [List.cons_append, List.zipWith_cons_cons]
      rw [zipWith_append_eq_len op xs₁ xs₂ ys₁ ys₂ (by simpa using h)]

private theorem zipWith_flatMap_sum {M : Type} [AddCommMonoid M] {I A B : Type}
    (op : A → B → M) (g : I → List A) (f : I → List B) :
    ∀ (is : List I), (∀ i ∈ is, (g i).length = (f i).length) →
      (List.zipWith op (is.flatMap g) (is.flatMap f)).sum =
        (is.map fun i => (List.zipWith op (g i) (f i)).sum).sum
  | [], _ => rfl
  | i :: is, hlen => by
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [zipWith_append_eq_len op _ _ _ _ (hlen i List.mem_cons_self), List.sum_append,
        zipWith_flatMap_sum op g f is (fun k hk => hlen k (List.mem_cons_of_mem i hk))]

private theorem polySize_clausePoly_le_pow {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    polySize (clausePoly R c) ≤ 2 ^ c.length := by
  induction c with
  | nil =>
      dsimp only [clausePoly, List.map_nil, List.prod_nil, polySize]
      exact Finset.card_le_one.mpr fun a ha b hb => by
        rw [mem_support_one_eq_zero ha, mem_support_one_eq_zero hb]
  | cons l ls ih =>
      rw [clausePoly_cons_eq, List.length_cons, Nat.pow_succ']
      have hl : polySize (litPoly R l) ≤ 2 := by
        have hX : polySize (MvPolynomial.X l.var : MvPolynomial (Fin N) R) ≤ 1 := by
          dsimp only [polySize]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha hb
            split_ifs at ha with ha0
            · split_ifs at hb with hb0
              · exact ha0.symm.trans hb0
              · exact absurd rfl hb
            · exact absurd rfl ha
        have h1 : polySize (1 : MvPolynomial (Fin N) R) ≤ 1 := by
          dsimp only [polySize]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            rw [mem_support_one_eq_zero ha, mem_support_one_eq_zero hb]
        dsimp only [litPoly]
        split_ifs
        · rw [sub_eq_add_neg]
          refine le_trans (polySize_add_le _ _) ?_
          rw [polySize_neg]
          omega
        · omega
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hl ih)

private theorem polySize_C_le_one {R : Type} [CommRing R] {N : Nat} (r : R) :
    polySize (MvPolynomial.C r : MvPolynomial (Fin N) R) ≤ 1 := by
  dsimp only [polySize]
  exact Finset.card_le_one.mpr fun a ha b hb => by
    rw [mem_support_C_eq_zero ha, mem_support_C_eq_zero hb]

/-! ### `ZMod 2` Linear-Size `AlgNSRefutation` of `expanderMod2CNF n` -/

private theorem zmod2_sum_parityClausesAux {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      ((parityClausesAux vs target).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          (if target then 1 else 0)
  | [], target => by
      cases target <;> simp [parityClausesAux, clausePoly]
  | v :: vs, target => by
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hmap_mul : ∀ (s : Bool) (cs : CNF n),
          (cs.map (clausePoly (ZMod 2) ∘ fun c => ⟨v, s⟩ :: c)).sum =
            litPoly (ZMod 2) ⟨v, s⟩ * (cs.map (clausePoly (ZMod 2))).sum := by
        intro s cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            rw [List.map_cons, List.sum_cons, Function.comp_apply, clausePoly_cons_eq,
              List.map_cons, List.sum_cons, ih, mul_add]
      rw [hmap_mul false, hmap_mul true, zmod2_sum_parityClausesAux vs (!target),
        zmod2_sum_parityClausesAux vs target]
      dsimp only [litPoly]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have h2zero : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
        change ((2 : Nat) : MvPolynomial (Fin n) (ZMod 2)) = 0
        rw [← map_natCast MvPolynomial.C 2]
        have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      cases target
      · change MvPolynomial.X v *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) +
            (1 - MvPolynomial.X v) * ((vs.map MvPolynomial.X).sum + 0) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 0
        ring
      · change MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
            (1 - MvPolynomial.X v) *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1
        rw [← sub_eq_zero]
        calc (MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
                (1 - MvPolynomial.X v) *
                  ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2)))) -
              ((MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1)
            = -(2 * MvPolynomial.X v) := by ring
          _ = 0 := by rw [h2zero]; ring

private theorem zmod2_telescoping_rows {m n : Nat} (M : F2Matrix m n) (b u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u b = true) :
    ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          (((rowSupport M i).map MvPolynomial.X).sum + (if b i then 1 else 0))).sum = 1 := by
  have hsplit : ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          (((rowSupport M i).map MvPolynomial.X).sum + (if b i then 1 else 0))).sum =
      ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          ((rowSupport M i).map MvPolynomial.X).sum).sum +
      ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          (if b i then 1 else 0)).sum := by
    have hgen : ∀ l : List (Fin m),
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (((rowSupport M i).map MvPolynomial.X).sum + (if b i then 1 else 0))).sum =
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            ((rowSupport M i).map MvPolynomial.X).sum).sum +
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if b i then 1 else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons i is ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, mul_add, ih]
          abel
    exact hgen (List.finRange m)
  rw [hsplit]
  have hrow_eq_finset : ∀ i : Fin m,
      ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
        ∑ j : Fin n, if M i j then MvPolynomial.X j else 0 := by
    intro i
    dsimp only [rowSupport]
    have hfilt : ∀ (l : List (Fin n)), l.Nodup →
        ((l.filter fun j => M i j).map
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
        (l.map fun j => if M i j then MvPolynomial.X j else 0).sum := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons j js ih =>
          intro hnd
          obtain ⟨_, hjs_nd⟩ := List.nodup_cons.mp hnd
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hM : M i j <;> simp [ih hjs_nd]
    rw [hfilt (List.finRange n) (List.nodup_finRange n), Fin.sum_univ_def]
  have hbool_xor_sum : ∀ (p : Fin m → Bool),
      ((List.finRange m).map fun i => if p i then (1 : ZMod 2) else 0).sum =
        if (List.finRange m).foldl (fun acc i => xor acc (p i)) false then 1 else 0 := by
    intro p
    have hfold_init : ∀ (l : List (Fin m)) (init : Bool),
        l.foldl (fun acc i => xor acc (p i)) init =
          xor init (l.foldl (fun acc i => xor acc (p i)) false) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
          intro init; simp only [List.foldl_cons, Bool.false_xor]
          rw [ih (xor init (p a)), ih (p a), Bool.xor_assoc]
    suffices hgen : ∀ l : List (Fin m),
        (l.map fun i => if p i then (1 : ZMod 2) else 0).sum =
          if l.foldl (fun acc i => xor acc (p i)) false then 1 else 0 from hgen (List.finRange m)
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.foldl_cons, Bool.false_xor]
        rw [hfold_init as (p a), ih]
        cases p a <;> cases as.foldl (fun acc i => xor acc (p i)) false <;> decide
  have hcol_zero : ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          ((rowSupport M i).map MvPolynomial.X).sum).sum = 0 := by
    rw [← Fin.sum_univ_def]
    simp_rw [hrow_eq_finset, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfactor : (∑ i : Fin m,
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          (if M i j then MvPolynomial.X j else 0)) =
        MvPolynomial.C (∑ i : Fin m, if (u i && M i j) then (1 : ZMod 2) else 0) *
          MvPolynomial.X j := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases u i <;> cases M i j <;> simp
    rw [hfactor]
    have hsum_z : (∑ i : Fin m, if (u i && M i j) then (1 : ZMod 2) else 0) = 0 := by
      rw [Fin.sum_univ_def, hbool_xor_sum (fun i => u i && M i j)]
      have hk := hker j
      dsimp only [f2Dot] at hk
      rw [hk]; rfl
    rw [hsum_z, map_zero, zero_mul]
  have hrhs_one : ((List.finRange m).map fun i =>
        (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
          (if b i then 1 else 0)).sum = 1 := by
    have hmap_C : ((List.finRange m).map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if b i then 1 else 0)) =
        ((List.finRange m).map fun i =>
          MvPolynomial.C (if (u i && b i) then (1 : ZMod 2) else 0)) := by
      refine List.map_congr_left fun i _ => ?_
      cases u i <;> cases b i <;> simp
    have hlist_C : ∀ xs : List (ZMod 2),
        (xs.map (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin n) (ZMod 2))).sum =
          MvPolynomial.C xs.sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, map_add, ih]
    have hcomp : ((List.finRange m).map fun i =>
          MvPolynomial.C (if (u i && b i) then (1 : ZMod 2) else 0)) =
        (((List.finRange m).map fun i => if (u i && b i) then (1 : ZMod 2) else 0).map
          (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin n) (ZMod 2))) := by
      rw [List.map_map]; rfl
    rw [hmap_C, hcomp, hlist_C, hbool_xor_sum (fun i => u i && b i)]
    dsimp only [f2Dot] at hrhs
    rw [hrhs]; simp
  rw [hcol_zero, hrhs_one, zero_add]

/-- **Explicit `O(n)`-Size `ZMod 2` `AlgNSRefutation` of `expanderMod2CNF n`
(`expanderMod2CNF_zmod2_algNS_poly`):**
for every `n : Nat`, `expanderMod2CNF n` admits a scalar-multiplier, zero-Boolean-axiom
`AlgNSRefutation (ZMod 2)` of monomial size `≤ 131073 * (n + 2)`. -/
theorem expanderMod2CNF_zmod2_algNS_poly (n : Nat) :
    ∃ π : AlgNSRefutation (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))),
      π.size ≤ 131073 * (n + 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderMod2CNF 0 = [[]] := rfl
    let π₀ : AlgNSRefutation (ZMod 2) ((expanderMod2CNF 0).map (clausePoly (ZMod 2))) :=
      { axPolys := [1]
        axLen := by simp [hdef]
        boolPolys := fun i => Fin.elim0 i
        sum_eq_one := by simp [hdef, clausePoly] }
    refine ⟨π₀, ?_⟩
    dsimp only [AlgNSRefutation.size, π₀]
    rw [fin_sum_getElem_eq_zipWith_sum (fun p f => polySize p * polySize f) [1] _
      (by simp [hdef]), Fin.sum_univ_zero]
    have h1 : polySize (1 : MvPolynomial (Fin 0) (ZMod 2)) ≤ 1 := by
      have hc := polySize_C_le_one (R := ZMod 2) (N := 0) 1
      rwa [map_one] at hc
    have hcl0 : clausePoly (ZMod 2) ([] : Clause 0) = 1 := rfl
    simp only [hdef, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, hcl0, add_zero]
    have hmul : polySize (1 : MvPolynomial (Fin 0) (ZMod 2)) *
        polySize (1 : MvPolynomial (Fin 0) (ZMod 2)) ≤ 1 := Nat.mul_le_mul h1 h1
    omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let b := expanderMod2RHS n
    let u := expanderMod2Dual n
    obtain ⟨hker, hrhs⟩ := expanderMod2Dual_spec hn1
    have hdef : expanderMod2CNF n = f2LinearSystemCNF M b := by simp [expanderMod2CNF, hn0, M, b]
    let rowMults : Fin (2 * n) → List (MvPolynomial (Fin n) (ZMod 2)) := fun i =>
      (parityClausesAux (rowSupport M i) (b i)).map fun _ =>
        if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0
    let axPolys := (List.finRange (2 * n)).flatMap rowMults
    have hlen_eq : axPolys.length = ((expanderMod2CNF n).map (clausePoly (ZMod 2))).length := by
      rw [hdef, List.length_map]
      dsimp only [axPolys, f2LinearSystemCNF]
      have hgen : ∀ l : List (Fin (2 * n)),
          (l.flatMap rowMults).length =
            (l.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).length := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih => simp [rowMults, ih]
      exact hgen (List.finRange (2 * n))
    let π : AlgNSRefutation (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))) :=
      { axPolys := axPolys
        axLen := hlen_eq
        boolPolys := fun _ => 0
        sum_eq_one := by
          simp only [zero_mul, Finset.sum_const_zero, add_zero]
          rw [fin_sum_getElem_eq_zipWith_sum (· * ·) axPolys _ hlen_eq]
          have hmap_fl : (expanderMod2CNF n).map (clausePoly (ZMod 2)) =
              (List.finRange (2 * n)).flatMap (fun i =>
                (parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2))) := by
            rw [hdef]; dsimp only [f2LinearSystemCNF]; exact map_flatMap_local _ _ _
          rw [hmap_fl, zipWith_flatMap_sum (· * ·) rowMults _ _ (fun i _ => by simp [rowMults])]
          have hrow_zip : ∀ i : Fin (2 * n),
              (List.zipWith (· * ·) (rowMults i)
                ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2)))).sum =
              (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
                (((rowSupport M i).map MvPolynomial.X).sum + (if b i then 1 else 0)) := by
            intro i
            have hconst_zip : ∀ (c₀ : MvPolynomial (Fin n) (ZMod 2))
                (cs : List (MvPolynomial (Fin n) (ZMod 2))),
                (List.zipWith (· * ·) (cs.map fun _ => c₀) cs).sum = c₀ * cs.sum := by
              intro c₀ cs; induction cs with
              | nil => simp
              | cons p ps ih =>
                  rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                    List.sum_cons, ih, mul_add]
            dsimp only [rowMults]
            have hmap_len : (parityClausesAux (rowSupport M i) (b i)).map
                (fun _ => if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) =
                ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2))).map
                  (fun _ => if u i then 1 else 0) := by
              rw [List.map_map]; rfl
            rw [hmap_len, hconst_zip, zmod2_sum_parityClausesAux]
          have hcongr : ((List.finRange (2 * n)).map fun i =>
                (List.zipWith (· * ·) (rowMults i)
                  ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2)))).sum) =
              ((List.finRange (2 * n)).map fun i =>
                (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
                  (((rowSupport M i).map MvPolynomial.X).sum + (if b i then 1 else 0))) :=
            List.map_congr_left fun i _ => hrow_zip i
          rw [hcongr]
          exact zmod2_telescoping_rows M b u hker hrhs }
    refine ⟨π, ?_⟩
    dsimp only [AlgNSRefutation.size, π]
    have h0_sz : polySize (0 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by simp [polySize]
    simp only [h0_sz, Nat.zero_mul, Finset.sum_const_zero, add_zero]
    rw [fin_sum_getElem_eq_zipWith_sum (fun p f => polySize p * polySize f) axPolys _ hlen_eq]
    have hbd_each : ∀ (ps : List (MvPolynomial (Fin n) (ZMod 2))) (cs : CNF n),
        ps.length = cs.length →
        (∀ p ∈ ps, polySize p ≤ 1) →
        (∀ c ∈ cs, c.length ≤ 8) →
        (List.zipWith (fun p f => polySize p * polySize f) ps (cs.map (clausePoly (ZMod 2)))).sum ≤
          256 * cs.length := by
      intro ps cs
      induction ps generalizing cs with
      | nil => intro hlen _ _; cases cs <;> simp at hlen ⊢
      | cons p ps ih =>
          intro hlen hp hc
          cases cs with
          | nil => simp at hlen
          | cons c cs =>
              simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
              have hp1 : polySize p ≤ 1 := hp p List.mem_cons_self
              have hc8 : c.length ≤ 8 := hc c List.mem_cons_self
              have hcl_sz : polySize (clausePoly (ZMod 2) c) ≤ 256 :=
                le_trans (polySize_clausePoly_le_pow c)
                  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc8)
              have hhd : polySize p * polySize (clausePoly (ZMod 2) c) ≤ 256 :=
                le_trans (Nat.mul_le_mul hp1 hcl_sz) (by omega)
              have htl := ih cs (by simpa using hlen)
                (fun q hq => hp q (List.mem_cons_of_mem p hq))
                (fun d hd => hc d (List.mem_cons_of_mem c hd))
              omega
    have hp_le1 : ∀ p ∈ axPolys, polySize p ≤ 1 := by
      intro p hp
      dsimp only [axPolys, rowMults] at hp
      obtain ⟨i, _, hp_i⟩ := List.mem_flatMap.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_i
      cases u i
      · simp [h0_sz]
      · simpa using polySize_C_le_one (R := ZMod 2) (N := n) 1
    have hc_le8 : ∀ c ∈ expanderMod2CNF n, c.length ≤ 8 := by
      intro c hc
      rw [hdef] at hc
      dsimp only [f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      rw [(parityClausesAux_nodup (rowSupport_nodup M i) (b i) hci).2.2]
      exact rowSupport_explicitExpander_le_8_all n i
    have hsum_le := hbd_each axPolys (expanderMod2CNF n)
      (by simpa using hlen_eq) hp_le1 hc_le8
    have hcnt := (expanderMod2CNF_props n).2.2.2
    calc (List.zipWith (fun p f => polySize p * polySize f) axPolys
            ((expanderMod2CNF n).map (clausePoly (ZMod 2)))).sum + 1
        ≤ 256 * (expanderMod2CNF n).length + 1 := Nat.add_le_add_right hsum_le 1
      _ ≤ 256 * (512 * n + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 256 hcnt) 1
      _ ≤ 131073 * (n + 2) := by omega

/-! ### `ZMod 3` Quadratic-Size `AlgNSRefutation` of `expanderMod3CNF n` -/

private noncomputable def mod3StatePoly {n : Nat} (j : Fin n) (t : ZMod 3) :
    MvPolynomial (Fin (2 * n)) (ZMod 3) :=
  clausePoly (ZMod 3) (forbidMod3StateLits j t)

private noncomputable def mod3StatePolyLin {n : Nat} (j : Fin n) (t : ZMod 3) :
    MvPolynomial (Fin (2 * n)) (ZMod 3) :=
  if t = 0 then 1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j)
  else if t = 1 then MvPolynomial.X (mod3VarU j)
  else MvPolynomial.X (mod3VarV j)

private noncomputable def mod3ColLinPoly {n : Nat} (j : Fin n) :
    MvPolynomial (Fin (2 * n)) (ZMod 3) :=
  MvPolynomial.X (mod3VarU j) + MvPolynomial.C (2 : ZMod 3) * MvPolynomial.X (mod3VarV j)

private theorem mod3StatePoly_sub_lin {n : Nat} (j : Fin n) (t : ZMod 3) :
    mod3StatePoly j t - mod3StatePolyLin j t =
      if t = 0 then clausePoly (ZMod 3) (mod3ExclClause j) else 0 := by
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  dsimp only [mod3StatePoly, mod3StatePolyLin, forbidMod3StateLits, mod3ExclClause]
  rcases hz3 t with rfl | rfl | rfl
  · simp only [↓reduceIte, clausePoly, List.map_cons, List.map_nil, litPoly,
      Bool.false_eq_true, List.prod_cons, List.prod_nil, mul_one]
    ring
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [h10, clausePoly, litPoly]
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [h20, h21, clausePoly, litPoly]

private theorem mod3StatePolyLin_sums {n : Nat} (j : Fin n) :
    mod3StatePolyLin j 0 + mod3StatePolyLin j 1 + mod3StatePolyLin j 2 = 1 ∧
    MvPolynomial.C (0 : ZMod 3) * mod3StatePolyLin j 0 +
      MvPolynomial.C (1 : ZMod 3) * mod3StatePolyLin j 1 +
      MvPolynomial.C (2 : ZMod 3) * mod3StatePolyLin j 2 = mod3ColLinPoly j := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  dsimp only [mod3StatePolyLin, mod3ColLinPoly]
  simp only [↓reduceIte, h10, h20, h21, map_zero, zero_mul, zero_add, map_one, one_mul]
  exact ⟨by ring, trivial⟩

private noncomputable def mod3TupleProdLin {n : Nat} :
    List (Fin n) → List (ZMod 3) → MvPolynomial (Fin (2 * n)) (ZMod 3)
  | [], _ => 1
  | _, [] => 1
  | j :: js, t :: ts => mod3StatePolyLin j t * mod3TupleProdLin js ts

private theorem mod3TupleProdLin_moments {n : Nat} :
    ∀ (vs : List (Fin n)),
      (((allZMod3Tuples vs.length).map (mod3TupleProdLin vs)).sum = 1) ∧
      (((allZMod3Tuples vs.length).map fun τ =>
          MvPolynomial.C τ.sum * mod3TupleProdLin vs τ).sum =
        (vs.map mod3ColLinPoly).sum)
  | [] => by
      simp [allZMod3Tuples, mod3TupleProdLin]
  | j :: js => by
      obtain ⟨hsum1, hsum_lin⟩ := mod3TupleProdLin_moments js
      obtain ⟨hj_one, hj_lin⟩ := mod3StatePolyLin_sums j
      simp only [List.length_cons, allZMod3Tuples, List.map_append, List.sum_append, List.map_map]
      have hpull_one : ∀ (t : ZMod 3),
          ((allZMod3Tuples js.length).map
              (mod3TupleProdLin (j :: js) ∘ fun ts => t :: ts)).sum =
            mod3StatePolyLin j t := by
        intro t
        have hmul_sum : ∀ xs : List (List (ZMod 3)),
            (xs.map (mod3TupleProdLin (j :: js) ∘ fun ts => t :: ts)).sum =
              mod3StatePolyLin j t * (xs.map (mod3TupleProdLin js)).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons τ τs ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                Function.comp_apply, mod3TupleProdLin, ih, mul_add]
        rw [hmul_sum, hsum1, mul_one]
      have hpull_lin : ∀ (t : ZMod 3),
          ((allZMod3Tuples js.length).map
              ((fun τ => MvPolynomial.C τ.sum * mod3TupleProdLin (j :: js) τ) ∘
                fun ts => t :: ts)).sum =
            MvPolynomial.C t * mod3StatePolyLin j t +
              mod3StatePolyLin j t * (js.map mod3ColLinPoly).sum := by
        intro t
        have hmul_sum : ∀ xs : List (List (ZMod 3)),
            (xs.map ((fun τ => MvPolynomial.C τ.sum * mod3TupleProdLin (j :: js) τ) ∘
                fun ts => t :: ts)).sum =
              (MvPolynomial.C t * mod3StatePolyLin j t) * (xs.map (mod3TupleProdLin js)).sum +
                mod3StatePolyLin j t *
                  (xs.map fun ts => MvPolynomial.C ts.sum * mod3TupleProdLin js ts).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons ts τs ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, Function.comp_apply, List.sum_cons,
                mod3TupleProdLin, map_add, ih]
              ring
        rw [hmul_sum, hsum1, hsum_lin, mul_one]
      refine ⟨?_, ?_⟩
      · rw [hpull_one 0, hpull_one 1, hpull_one 2, hj_one]
      · rw [hpull_lin 0, hpull_lin 1, hpull_lin 2, List.map_cons, List.sum_cons]
        calc (MvPolynomial.C 0 * mod3StatePolyLin j 0 +
                mod3StatePolyLin j 0 * (js.map mod3ColLinPoly).sum) +
              (MvPolynomial.C 1 * mod3StatePolyLin j 1 +
                mod3StatePolyLin j 1 * (js.map mod3ColLinPoly).sum) +
              (MvPolynomial.C 2 * mod3StatePolyLin j 2 +
                mod3StatePolyLin j 2 * (js.map mod3ColLinPoly).sum)
            = (MvPolynomial.C 0 * mod3StatePolyLin j 0 +
                MvPolynomial.C 1 * mod3StatePolyLin j 1 +
                MvPolynomial.C 2 * mod3StatePolyLin j 2) +
              (mod3StatePolyLin j 0 + mod3StatePolyLin j 1 + mod3StatePolyLin j 2) *
                (js.map mod3ColLinPoly).sum := by ring
          _ = mod3ColLinPoly j + (js.map mod3ColLinPoly).sum := by
                rw [hj_lin, hj_one, one_mul]

private noncomputable def mod3TupleErrCoeff {n : Nat} :
    List (Fin n) → List (ZMod 3) → Fin n → MvPolynomial (Fin (2 * n)) (ZMod 3)
  | [], _, _ => 0
  | _, [], _ => 0
  | j₀ :: js, t₀ :: ts, j =>
      (if j = j₀ ∧ t₀ = 0 then mod3TupleProdLin js ts else 0) +
        mod3StatePoly j₀ t₀ * mod3TupleErrCoeff js ts j

private theorem mod3TupleClause_sub_lin {n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (ZMod 3)),
      clausePoly (ZMod 3) (forbidMod3TupleClause vs τ) - mod3TupleProdLin vs τ =
        ∑ j : Fin n, mod3TupleErrCoeff vs τ j * clausePoly (ZMod 3) (mod3ExclClause j)
  | [], _ => by simp [forbidMod3TupleClause, mod3TupleProdLin, mod3TupleErrCoeff, clausePoly]
  | _ :: _, [] => by simp [forbidMod3TupleClause, mod3TupleProdLin, mod3TupleErrCoeff, clausePoly]
  | j₀ :: js, t₀ :: ts => by
      have ih := mod3TupleClause_sub_lin js ts
      dsimp only [forbidMod3TupleClause, mod3TupleProdLin, mod3TupleErrCoeff]
      rw [clausePoly_append_eq]
      change mod3StatePoly j₀ t₀ * clausePoly (ZMod 3) (forbidMod3TupleClause js ts) -
          mod3StatePolyLin j₀ t₀ * mod3TupleProdLin js ts = _
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← ih]
      have hhd_sum : (∑ j : Fin n,
          (if j = j₀ ∧ t₀ = 0 then mod3TupleProdLin js ts else 0) *
            clausePoly (ZMod 3) (mod3ExclClause j)) =
          (mod3StatePoly j₀ t₀ - mod3StatePolyLin j₀ t₀) * mod3TupleProdLin js ts := by
        rw [mod3StatePoly_sub_lin j₀ t₀]
        by_cases ht : t₀ = 0
        · subst ht
          simp only [and_true, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        · simp [ht]
      rw [hhd_sum]
      ring

private theorem polySize_mod3TupleProdLin_le {n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (ZMod 3)),
      polySize (mod3TupleProdLin vs τ) ≤ 4 ^ vs.length
  | [], _ => by
      have hc := polySize_C_le_one (R := ZMod 3) (N := 2 * n) 1
      rw [map_one] at hc
      simpa [mod3TupleProdLin] using hc
  | j :: js, [] => by
      have h1 : polySize (1 : MvPolynomial (Fin (2 * n)) (ZMod 3)) ≤ 1 := by
        have hc := polySize_C_le_one (R := ZMod 3) (N := 2 * n) 1
        rwa [map_one] at hc
      have hp : 1 ≤ 4 ^ (j :: js).length := Nat.one_le_pow _ 4 (by decide)
      dsimp only [mod3TupleProdLin]; omega
  | j :: js, t :: ts => by
      dsimp only [mod3TupleProdLin]
      rw [List.length_cons, Nat.pow_succ']
      have hst : polySize (mod3StatePolyLin j t) ≤ 4 := by
        have hX : ∀ w : Fin (2 * n),
            polySize (MvPolynomial.X w : MvPolynomial (Fin (2 * n)) (ZMod 3)) ≤ 1 := by
          intro w; dsimp only [polySize]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha hb
            split_ifs at ha with ha0 <;> split_ifs at hb with hb0
            · exact ha0.symm.trans hb0
            · exact absurd rfl hb
            · exact absurd rfl ha
            · exact absurd rfl ha
        have h1 := polySize_C_le_one (R := ZMod 3) (N := 2 * n) 1
        rw [map_one] at h1
        dsimp only [mod3StatePolyLin]
        split_ifs
        · rw [sub_eq_add_neg, sub_eq_add_neg]
          have h12 := polySize_add_le (1 : MvPolynomial (Fin (2 * n)) (ZMod 3))
            (-MvPolynomial.X (mod3VarU j))
          have h123 := polySize_add_le
            ((1 : MvPolynomial (Fin (2 * n)) (ZMod 3)) + -MvPolynomial.X (mod3VarU j))
            (-MvPolynomial.X (mod3VarV j))
          have hu := hX (mod3VarU j)
          have hv := hX (mod3VarV j)
          rw [polySize_neg] at h12 h123
          omega
        · exact le_trans (hX _) (by decide)
        · exact le_trans (hX _) (by decide)
      exact le_trans (polySize_mul_le _ _)
        (Nat.mul_le_mul hst (polySize_mod3TupleProdLin_le js ts))

private theorem polySize_mod3TupleErrCoeff_le {n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (ZMod 3)) (j : Fin n),
      polySize (mod3TupleErrCoeff vs τ j) ≤ vs.length * 4 ^ vs.length
  | [], _, _ => by simp [mod3TupleErrCoeff, polySize]
  | _ :: _, [], _ => by simp [mod3TupleErrCoeff, polySize]
  | j₀ :: js, t₀ :: ts, j => by
      dsimp only [mod3TupleErrCoeff]
      refine le_trans (polySize_add_le _ _) ?_
      have h1 : polySize (if j = j₀ ∧ t₀ = 0 then mod3TupleProdLin js ts else 0) ≤
          4 ^ js.length := by
        split_ifs
        · exact polySize_mod3TupleProdLin_le js ts
        · simp [polySize]
      have hQ : polySize (mod3StatePoly j₀ t₀) ≤ 4 := by
        dsimp only [mod3StatePoly]
        have hlen : (forbidMod3StateLits j₀ t₀).length ≤ 2 := by
          dsimp only [forbidMod3StateLits]; split_ifs <;> simp
        exact le_trans (polySize_clausePoly_le_pow _)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen)
      have h2 := le_trans (polySize_mul_le _ _)
        (Nat.mul_le_mul hQ (polySize_mod3TupleErrCoeff_le js ts j))
      have hrhs_eq : (j₀ :: js).length * 4 ^ (j₀ :: js).length =
          js.length * (4 * 4 ^ js.length) + 4 * 4 ^ js.length := by
        rw [List.length_cons, Nat.pow_succ']
        ring
      have hmul_eq : 4 * (js.length * 4 ^ js.length) = js.length * (4 * 4 ^ js.length) := by ring
      rw [hrhs_eq]
      calc polySize (if j = j₀ ∧ t₀ = 0 then mod3TupleProdLin js ts else 0) +
            polySize (mod3StatePoly j₀ t₀ * mod3TupleErrCoeff js ts j)
          ≤ 4 ^ js.length + 4 * (js.length * 4 ^ js.length) := Nat.add_le_add h1 h2
        _ = 4 ^ js.length + js.length * (4 * 4 ^ js.length) := by rw [hmul_eq]
        _ ≤ js.length * (4 * 4 ^ js.length) + 4 * 4 ^ js.length := by omega

private theorem mod3_filter_sum_lin {n : Nat} (vs : List (Fin n)) (rhs : ZMod 3) :
    let filt := (allZMod3Tuples vs.length).filter (fun τ => decide (τ.sum ≠ rhs))
    (filt.map fun τ => MvPolynomial.C (τ.sum - rhs) * mod3TupleProdLin vs τ).sum =
      (vs.map mod3ColLinPoly).sum - MvPolynomial.C rhs := by
  have hfilt_eq : ∀ xs : List (List (ZMod 3)),
      ((xs.filter fun τ => decide (τ.sum ≠ rhs)).map fun τ =>
        MvPolynomial.C (τ.sum - rhs) * mod3TupleProdLin vs τ).sum =
      (xs.map fun τ => MvPolynomial.C (τ.sum - rhs) * mod3TupleProdLin vs τ).sum := by
    intro xs; induction xs with
    | nil => rfl
    | cons τ τs ih =>
        rw [List.filter_cons]
        by_cases hne : τ.sum ≠ rhs
        · have hdec : decide (τ.sum ≠ rhs) = true := decide_eq_true hne
          simp only [hdec, ↓reduceIte]
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
        · have hdec : decide (τ.sum ≠ rhs) = false := decide_eq_false hne
          have heq : τ.sum = rhs := Classical.not_not.mp hne
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          rw [List.map_cons, List.sum_cons, ih, heq, sub_self, map_zero, zero_mul, zero_add]
  dsimp only
  rw [hfilt_eq]
  have hdiff : ∀ xs : List (List (ZMod 3)),
      (xs.map fun τ => MvPolynomial.C (τ.sum - rhs) * mod3TupleProdLin vs τ).sum =
        (xs.map fun τ => MvPolynomial.C τ.sum * mod3TupleProdLin vs τ).sum -
          MvPolynomial.C rhs * (xs.map (mod3TupleProdLin vs)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons τ τs ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, map_sub, sub_mul, mul_add, ih]
        ring
  obtain ⟨hm0, hm1⟩ := mod3TupleProdLin_moments vs
  rw [hdiff, hm1, hm0, mul_one]

private theorem polySize_list_sum_le {R : Type} [CommRing R] {N : Nat} :
    ∀ (ps : List (MvPolynomial (Fin N) R)),
      polySize ps.sum ≤ (ps.map polySize).sum
  | [] => by simp [polySize]
  | p :: ps => by
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact le_trans (polySize_add_le p ps.sum)
        (Nat.add_le_add_left (polySize_list_sum_le ps) _)

/-- **Explicit `O(n²)`-Size `ZMod 3` `AlgNSRefutation` of `expanderMod3CNF n`
(`expanderMod3CNF_zmod3_algNS_poly`):**
for every `n : Nat`, `expanderMod3CNF n` admits a zero-Boolean-axiom `AlgNSRefutation (ZMod 3)`
of monomial size `≤ 30000000000 * (n + 2) ^ 2`. -/
theorem expanderMod3CNF_zmod3_algNS_poly (n : Nat) :
    ∃ π : AlgNSRefutation (ZMod 3) ((expanderMod3CNF n).map (clausePoly (ZMod 3))),
      π.size ≤ 30000000000 * (n + 2) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderMod3CNF 0 = [[]] := rfl
    let π₀ : AlgNSRefutation (ZMod 3) ((expanderMod3CNF 0).map (clausePoly (ZMod 3))) :=
      { axPolys := [1]
        axLen := by simp [hdef]
        boolPolys := fun i => Fin.elim0 i
        sum_eq_one := by simp [hdef, clausePoly] }
    refine ⟨π₀, ?_⟩
    dsimp only [AlgNSRefutation.size, π₀]
    rw [fin_sum_getElem_eq_zipWith_sum (fun p f => polySize p * polySize f) [1] _
      (by simp [hdef]), Fin.sum_univ_zero]
    have h1 : polySize (1 : MvPolynomial (Fin 0) (ZMod 3)) ≤ 1 := by
      have hc := polySize_C_le_one (R := ZMod 3) (N := 0) 1
      rwa [map_one] at hc
    have hcl0 : clausePoly (ZMod 3) ([] : Clause 0) = 1 := rfl
    simp only [hdef, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, hcl0, add_zero]
    have hmul : polySize (1 : MvPolynomial (Fin 0) (ZMod 3)) *
        polySize (1 : MvPolynomial (Fin 0) (ZMod 3)) ≤ 1 := Nat.mul_le_mul h1 h1
    omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let b := expanderMod3RHS n
    let u := expanderMod3Dual n
    obtain ⟨hker, hrhs⟩ := expanderMod3Dual_spec hn1
    have hdef : expanderMod3CNF n = mod3LinearSystemCNF M b := by simp [expanderMod3CNF, hn0, M, b]
    let filtTuples : Fin (2 * n) → List (List (ZMod 3)) := fun i =>
      (allZMod3Tuples (rowSupport M i).length).filter (fun τ => decide (τ.sum ≠ b i))
    let rowScalar : Fin (2 * n) → List (ZMod 3) → ZMod 3 := fun i τ =>
      -(u i) * (τ.sum - b i)
    let exclMult : Fin n → MvPolynomial (Fin (2 * n)) (ZMod 3) := fun j =>
      ((List.finRange (2 * n)).map fun i =>
        ((filtTuples i).map fun τ =>
          -(MvPolynomial.C (rowScalar i τ) *
            mod3TupleErrCoeff (rowSupport M i) τ j)).sum).sum
    let rowMults : Fin (2 * n) → List (MvPolynomial (Fin (2 * n)) (ZMod 3)) := fun i =>
      (filtTuples i).map fun τ => MvPolynomial.C (rowScalar i τ)
    let axPolys := ((List.finRange n).map exclMult) ++ ((List.finRange (2 * n)).flatMap rowMults)
    have hlen_excl : ((List.finRange n).map exclMult).length =
        (((List.finRange n).map mod3ExclClause).map (clausePoly (ZMod 3))).length := by simp
    have hlen_rows : ((List.finRange (2 * n)).flatMap rowMults).length =
        (((List.finRange (2 * n)).flatMap fun i =>
          mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3))).length := by
      rw [List.length_map]
      have hgen : ∀ l : List (Fin (2 * n)),
          (l.flatMap rowMults).length =
            (l.flatMap fun i => mod3RowClauses (rowSupport M i) (b i)).length := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih => simp [rowMults, mod3RowClauses, filtTuples, ih]
      exact hgen (List.finRange (2 * n))
    have hlen_eq : axPolys.length = ((expanderMod3CNF n).map (clausePoly (ZMod 3))).length := by
      rw [hdef]; dsimp only [axPolys, mod3LinearSystemCNF]
      rw [List.map_append, List.length_append, List.length_append, hlen_excl, hlen_rows]
    have hsum_one : (List.zipWith (· * ·) axPolys
        ((expanderMod3CNF n).map (clausePoly (ZMod 3)))).sum = 1 := by
      rw [hdef]; dsimp only [axPolys, mod3LinearSystemCNF]
      rw [List.map_append, zipWith_append_eq_len (· * ·) _ _ _ _ hlen_excl, List.sum_append]
      -- First rewrite the row sum via `mod3TupleClause_sub_lin`
      have hmap_fl : (((List.finRange (2 * n)).flatMap fun i =>
            mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3))) =
          (List.finRange (2 * n)).flatMap (fun i =>
            (mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3))) :=
        map_flatMap_local _ _ _
      rw [hmap_fl, zipWith_flatMap_sum (· * ·) rowMults _ _
        (fun i _ => by simp [rowMults, mod3RowClauses, filtTuples])]
      have hrow_i : ∀ i : Fin (2 * n),
          (List.zipWith (· * ·) (rowMults i)
            ((mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3)))).sum =
          MvPolynomial.C (-(u i)) *
            (((rowSupport M i).map mod3ColLinPoly).sum - MvPolynomial.C (b i)) +
          ∑ j : Fin n,
            ((filtTuples i).map fun τ =>
              MvPolynomial.C (rowScalar i τ) *
                mod3TupleErrCoeff (rowSupport M i) τ j).sum *
              clausePoly (ZMod 3) (mod3ExclClause j) := by
        intro i
        have hzip_eq : List.zipWith (· * ·) (rowMults i)
              ((mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3))) =
            (filtTuples i).map (fun τ =>
              MvPolynomial.C (rowScalar i τ) *
                clausePoly (ZMod 3) (forbidMod3TupleClause (rowSupport M i) τ)) := by
          dsimp only [rowMults, mod3RowClauses, filtTuples]
          rw [List.map_map]
          have hzw : ∀ ts : List (List (ZMod 3)),
              List.zipWith (· * ·) (ts.map fun τ => MvPolynomial.C (rowScalar i τ))
                (ts.map (clausePoly (ZMod 3) ∘ forbidMod3TupleClause (rowSupport M i))) =
              ts.map (fun τ => MvPolynomial.C (rowScalar i τ) *
                clausePoly (ZMod 3) (forbidMod3TupleClause (rowSupport M i) τ)) := by
            intro ts; induction ts with
            | nil => rfl
            | cons τ ts ih => simp [Function.comp, ih]
          exact hzw _
        rw [hzip_eq]
        have hsplit_τ : ∀ ts : List (List (ZMod 3)),
            (ts.map fun τ => MvPolynomial.C (rowScalar i τ) *
              clausePoly (ZMod 3) (forbidMod3TupleClause (rowSupport M i) τ)).sum =
            MvPolynomial.C (-(u i)) *
              (ts.map fun τ => MvPolynomial.C (τ.sum - b i) *
                mod3TupleProdLin (rowSupport M i) τ).sum +
            ∑ j : Fin n,
              (ts.map fun τ => MvPolynomial.C (rowScalar i τ) *
                mod3TupleErrCoeff (rowSupport M i) τ j).sum *
                clausePoly (ZMod 3) (mod3ExclClause j) := by
          intro ts; induction ts with
          | nil => simp
          | cons τ ts ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
              have hcl_eq : clausePoly (ZMod 3) (forbidMod3TupleClause (rowSupport M i) τ) =
                  mod3TupleProdLin (rowSupport M i) τ +
                    ∑ j : Fin n, mod3TupleErrCoeff (rowSupport M i) τ j *
                      clausePoly (ZMod 3) (mod3ExclClause j) := by
                rw [← mod3TupleClause_sub_lin]; abel
              have hsc : MvPolynomial.C (rowScalar i τ) =
                  (MvPolynomial.C (-(u i)) : MvPolynomial (Fin (2 * n)) (ZMod 3)) *
                    MvPolynomial.C (τ.sum - b i) := by
                dsimp only [rowScalar]; rw [map_mul]
              rw [hcl_eq, mul_add, Finset.mul_sum]
              simp_rw [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ← mul_assoc]
              rw [hsc]
              ring
        rw [hsplit_τ (filtTuples i), mod3_filter_sum_lin]
      have hexcl_zip : (List.zipWith (· * ·) ((List.finRange n).map exclMult)
            (((List.finRange n).map mod3ExclClause).map (clausePoly (ZMod 3)))).sum =
          ∑ j : Fin n, exclMult j * clausePoly (ZMod 3) (mod3ExclClause j) := by
        rw [Fin.sum_univ_def]
        congr 1
        have hzw : ∀ js : List (Fin n),
            List.zipWith (· * ·) (js.map exclMult)
              ((js.map mod3ExclClause).map (clausePoly (ZMod 3))) =
            js.map (fun j => exclMult j * clausePoly (ZMod 3) (mod3ExclClause j)) := by
          intro js; induction js with
          | nil => rfl
          | cons j js ih => simp [ih]
        exact hzw (List.finRange n)
      rw [hexcl_zip, ← Fin.sum_univ_def]
      simp_rw [hrow_i, Finset.sum_add_distrib]
      -- Cancel `exclMult` with the accumulated `mod3TupleErrCoeff` sums!
      have hcancel_err :
          (∑ j : Fin n, exclMult j * clausePoly (ZMod 3) (mod3ExclClause j)) +
          (∑ x : Fin (2 * n), ∑ j : Fin n,
            ((filtTuples x).map fun τ =>
              MvPolynomial.C (rowScalar x τ) *
                mod3TupleErrCoeff (rowSupport M x) τ j).sum *
              clausePoly (ZMod 3) (mod3ExclClause j)) = 0 := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, ← add_mul]
        have hcoef0 : exclMult j + (∑ x : Fin (2 * n),
            ((filtTuples x).map fun τ =>
              MvPolynomial.C (rowScalar x τ) *
                mod3TupleErrCoeff (rowSupport M x) τ j).sum) = 0 := by
          dsimp only [exclMult]
          rw [← Fin.sum_univ_def, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hneg_list : ∀ ps : List (MvPolynomial (Fin (2 * n)) (ZMod 3)),
              (ps.map (fun p => -p)).sum + ps.sum = 0 := by
            intro ps; induction ps with
            | nil => simp
            | cons p ps ih =>
                rw [List.map_cons, List.sum_cons, List.sum_cons]
                calc (-p + (ps.map fun q => -q).sum) + (p + ps.sum)
                    = (ps.map fun q => -q).sum + ps.sum := by abel
                  _ = 0 := ih
          have hmap_neg : ((filtTuples i).map fun τ =>
                -(MvPolynomial.C (rowScalar i τ) *
                  mod3TupleErrCoeff (rowSupport M i) τ j)) =
              ((filtTuples i).map fun τ =>
                MvPolynomial.C (rowScalar i τ) *
                  mod3TupleErrCoeff (rowSupport M i) τ j).map (fun p => -p) := by
            rw [List.map_map]; rfl
          rw [hmap_neg, hneg_list]
        rw [hcoef0, zero_mul]
      have hrearr :
          (∑ j : Fin n, exclMult j * clausePoly (ZMod 3) (mod3ExclClause j)) +
          ((∑ x : Fin (2 * n), MvPolynomial.C (-u x) *
              (((rowSupport M x).map mod3ColLinPoly).sum - MvPolynomial.C (b x))) +
           (∑ x : Fin (2 * n), ∑ j : Fin n,
              ((filtTuples x).map fun τ =>
                MvPolynomial.C (rowScalar x τ) *
                  mod3TupleErrCoeff (rowSupport M x) τ j).sum *
                clausePoly (ZMod 3) (mod3ExclClause j))) =
          (∑ x : Fin (2 * n), MvPolynomial.C (-u x) *
              (((rowSupport M x).map mod3ColLinPoly).sum - MvPolynomial.C (b x))) := by
        calc _ = ((∑ j : Fin n, exclMult j * clausePoly (ZMod 3) (mod3ExclClause j)) +
                  (∑ x : Fin (2 * n), ∑ j : Fin n,
                    ((filtTuples x).map fun τ =>
                      MvPolynomial.C (rowScalar x τ) *
                        mod3TupleErrCoeff (rowSupport M x) τ j).sum *
                      clausePoly (ZMod 3) (mod3ExclClause j))) +
                 (∑ x : Fin (2 * n), MvPolynomial.C (-u x) *
                    (((rowSupport M x).map mod3ColLinPoly).sum - MvPolynomial.C (b x))) := by abel
          _ = _ := by rw [hcancel_err, zero_add]
      rw [hrearr]
      -- Now evaluate `∑_i (-u_i) * (rowSum_i - b_i) = -0 + ⟨u, b⟩ = 1`!
      have hrow_fin : ∀ i : Fin (2 * n),
          ((rowSupport M i).map mod3ColLinPoly).sum =
            ∑ j : Fin n, if M i j then mod3ColLinPoly j else 0 := by
        intro i; dsimp only [rowSupport]
        have hfilt : ∀ (l : List (Fin n)), l.Nodup →
            ((l.filter fun j => M i j).map mod3ColLinPoly).sum =
              (l.map fun j => if M i j then mod3ColLinPoly j else 0).sum := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons j js ih =>
              intro hnd; obtain ⟨_, hjs⟩ := List.nodup_cons.mp hnd
              rw [List.filter_cons, List.map_cons, List.sum_cons]
              cases M i j <;> simp [ih hjs]
        rw [hfilt (List.finRange n) (List.nodup_finRange n), Fin.sum_univ_def]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hrow_fin, Finset.mul_sum]
      have hcol0 : (∑ i : Fin (2 * n), ∑ j : Fin n,
          MvPolynomial.C (-u i) * (if M i j then mod3ColLinPoly j else 0)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfac : (∑ i : Fin (2 * n),
            MvPolynomial.C (-u i) * (if M i j then mod3ColLinPoly j else 0)) =
            MvPolynomial.C (-(∑ i : Fin (2 * n), u i * (if M i j then 1 else 0))) *
              mod3ColLinPoly j := by
          rw [map_neg, map_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases M i j <;> simp [map_neg]
        rw [hfac]
        have hk := hker j
        dsimp only [zmodColEval] at hk
        rw [← Fin.sum_univ_def] at hk
        rw [hk, neg_zero, map_zero, zero_mul]
      have hrhs1 : (∑ i : Fin (2 * n),
          (MvPolynomial.C (-u i) : MvPolynomial (Fin (2 * n)) (ZMod 3)) *
            MvPolynomial.C (b i)) = -1 := by
        simp_rw [← map_mul, ← map_sum]
        have hi_eq : (∑ i : Fin (2 * n), -u i * b i) = -zmodInner u b := by
          dsimp only [zmodInner]
          rw [← Fin.sum_univ_def, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => neg_mul (u i) (b i)
        rw [hi_eq, hrhs, map_neg, map_one]
      rw [hcol0, hrhs1, zero_sub, neg_neg]
    let π : AlgNSRefutation (ZMod 3) ((expanderMod3CNF n).map (clausePoly (ZMod 3))) :=
      { axPolys := axPolys
        axLen := hlen_eq
        boolPolys := fun _ => 0
        sum_eq_one := by
          simp only [zero_mul, Finset.sum_const_zero, add_zero]
          rw [fin_sum_getElem_eq_zipWith_sum (· * ·) axPolys _ hlen_eq]
          exact hsum_one }
    refine ⟨π, ?_⟩
    dsimp only [AlgNSRefutation.size, π]
    have h0_sz : polySize (0 : MvPolynomial (Fin (2 * n)) (ZMod 3)) = 0 := by simp [polySize]
    simp only [h0_sz, Nat.zero_mul, Finset.sum_const_zero, add_zero]
    rw [fin_sum_getElem_eq_zipWith_sum (fun p f => polySize p * polySize f) axPolys _ hlen_eq]
    rw [hdef]; dsimp only [axPolys, mod3LinearSystemCNF]
    rw [List.map_append,
      zipWith_append_eq_len (fun p f => polySize p * polySize f) _ _ _ _ hlen_excl,
      List.sum_append]
    -- Bound part 1 (`n` exclusion clauses): each `exclMult j` has `polySize ≤ (2 * n) * (6561 * 524288)`.
    have hexcl_sz : ∀ j : Fin n, polySize (exclMult j) ≤ 6879707136 * n := by
      intro j
      dsimp only [exclMult]
      refine le_trans (polySize_list_sum_le _) ?_
      have hrow_err_sz : ∀ i : Fin (2 * n),
          polySize (((filtTuples i).map fun τ =>
            -(MvPolynomial.C (rowScalar i τ) *
              mod3TupleErrCoeff (rowSupport M i) τ j)).sum) ≤ 3439853568 := by
        intro i
        refine le_trans (polySize_list_sum_le _) ?_
        have hlen_f : (filtTuples i).length ≤ 6561 := by
          dsimp only [filtTuples]
          have h1 := List.length_filter_le (fun τ : List (ZMod 3) => decide (τ.sum ≠ b i))
            (allZMod3Tuples (rowSupport M i).length)
          rw [allZMod3Tuples_length] at h1
          have hw8 := rowSupport_explicitExpander_le_8_all n i
          exact le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hw8)
        have hterm_bd : ∀ (ts : List (List (ZMod 3))),
            ((ts.map fun τ =>
                -(MvPolynomial.C (rowScalar i τ) *
                  mod3TupleErrCoeff (rowSupport M i) τ j)).map polySize).sum ≤
              524288 * ts.length := by
          intro ts; induction ts with
          | nil => simp
          | cons τ ts ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, polySize_neg]
              have hc1 := polySize_C_le_one (R := ZMod 3) (N := 2 * n) (rowScalar i τ)
              have hw8 := rowSupport_explicitExpander_le_8_all n i
              have herr := le_trans (polySize_mod3TupleErrCoeff_le (rowSupport M i) τ j)
                (Nat.mul_le_mul hw8 (Nat.pow_le_pow_right (by decide : 1 ≤ 4) hw8))
              have hm := le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hc1 herr)
              omega
        exact le_trans (hterm_bd (filtTuples i))
          (le_trans (Nat.mul_le_mul_left 524288 hlen_f) (by decide))
      have hall_rows : ∀ is : List (Fin (2 * n)),
          ((is.map fun i =>
            ((filtTuples i).map fun τ =>
              -(MvPolynomial.C (rowScalar i τ) *
                mod3TupleErrCoeff (rowSupport M i) τ j)).sum).map polySize).sum ≤
            3439853568 * is.length := by
        intro is; induction is with
        | nil => simp
        | cons i is ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hi := hrow_err_sz i
            omega
      have htot := hall_rows (List.finRange (2 * n))
      rw [List.length_finRange] at htot
      omega
    have hpart1 : (List.zipWith (fun p f => polySize p * polySize f)
          ((List.finRange n).map exclMult)
          (((List.finRange n).map mod3ExclClause).map (clausePoly (ZMod 3)))).sum ≤
        27518828544 * n ^ 2 := by
      have hjs : ∀ js : List (Fin n),
          (List.zipWith (fun p f => polySize p * polySize f) (js.map exclMult)
            ((js.map mod3ExclClause).map (clausePoly (ZMod 3)))).sum ≤
          (27518828544 * n) * js.length := by
        intro js; induction js with
        | nil => simp
        | cons j js ih =>
            simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
            have hj_m := hexcl_sz j
            have hj_cl : polySize (clausePoly (ZMod 3) (mod3ExclClause j)) ≤ 4 :=
              polySize_clausePoly_le_pow (mod3ExclClause j)
            have hprod : polySize (exclMult j) *
                polySize (clausePoly (ZMod 3) (mod3ExclClause j)) ≤ 27518828544 * n :=
              le_trans (Nat.mul_le_mul hj_m hj_cl) (by omega)
            rw [Nat.mul_succ]; omega
      have htot := hjs (List.finRange n)
      rw [List.length_finRange] at htot
      calc _ ≤ (27518828544 * n) * n := htot
        _ = 27518828544 * n ^ 2 := by ring
    -- Bound part 2 (row clauses): scalar multipliers have `polySize ≤ 1`, clauses have `polySize ≤ 65536`.
    have hpart2 : (List.zipWith (fun p f => polySize p * polySize f)
          ((List.finRange (2 * n)).flatMap rowMults)
          (((List.finRange (2 * n)).flatMap fun i =>
            mod3RowClauses (rowSupport M i) (b i)).map (clausePoly (ZMod 3)))).sum ≤
        859963392 * n := by
      have hgen_sz : ∀ (ps : List (MvPolynomial (Fin (2 * n)) (ZMod 3))) (cs : CNF (2 * n)),
          ps.length = cs.length →
          (∀ p ∈ ps, polySize p ≤ 1) →
          (∀ c ∈ cs, c.length ≤ 16) →
          (List.zipWith (fun p f => polySize p * polySize f) ps
            (cs.map (clausePoly (ZMod 3)))).sum ≤ 65536 * cs.length := by
        intro ps cs
        induction ps generalizing cs with
        | nil => intro hlen _ _; cases cs <;> simp at hlen ⊢
        | cons p ps ih =>
            intro hlen hp hc
            cases cs with
            | nil => simp at hlen
            | cons c cs =>
                simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
                have hp1 := hp p List.mem_cons_self
                have hc16 := hc c List.mem_cons_self
                have hcl := le_trans (polySize_clausePoly_le_pow (R := ZMod 3) c)
                  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc16)
                have hhd : polySize p * polySize (clausePoly (ZMod 3) c) ≤ 65536 :=
                  le_trans (Nat.mul_le_mul hp1 hcl) (by omega)
                have htl := ih cs (by simpa using hlen)
                  (fun q hq => hp q (List.mem_cons_of_mem p hq))
                  (fun d hd => hc d (List.mem_cons_of_mem c hd))
                omega
      let rowCNFs := (List.finRange (2 * n)).flatMap fun i => mod3RowClauses (rowSupport M i) (b i)
      have hp1 : ∀ p ∈ (List.finRange (2 * n)).flatMap rowMults, polySize p ≤ 1 := by
        intro p hp
        obtain ⟨i, _, hpi⟩ := List.mem_flatMap.mp hp
        obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hpi
        exact polySize_C_le_one _
      have hc16 : ∀ c ∈ rowCNFs, c.length ≤ 16 := by
        intro c hc
        have hprops := mod3LinearSystemCNF_props M b (rowSupport_explicitExpander_le_8_all n)
        have hmem : c ∈ mod3LinearSystemCNF M b := List.mem_append_right _ hc
        have hl := hprops.2.1 c hmem
        have hmax : max 2 (2 * 8) = 16 := by decide
        omega
      have hcnt_r : rowCNFs.length ≤ 13122 * n := by
        have hgen_r : ∀ is : List (Fin (2 * n)),
            (is.flatMap fun i => mod3RowClauses (rowSupport M i) (b i)).length ≤ 6561 * is.length := by
          intro is; induction is with
          | nil => simp
          | cons i is ih =>
              rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
              have hi6561 : (mod3RowClauses (rowSupport M i) (b i)).length ≤ 6561 := by
                dsimp only [mod3RowClauses]
                rw [List.length_map]
                have hfl := List.length_filter_le
                  (fun τ : List (ZMod 3) => decide (τ.sum ≠ b i))
                  (allZMod3Tuples (rowSupport M i).length)
                rw [allZMod3Tuples_length] at hfl
                have hw8 := rowSupport_explicitExpander_le_8_all n i
                exact le_trans hfl (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hw8)
              omega
        have ht := hgen_r (List.finRange (2 * n))
        rw [List.length_finRange] at ht
        dsimp only [rowCNFs]; omega
      have hlen_r' : ((List.finRange (2 * n)).flatMap rowMults).length = rowCNFs.length := by
        rw [← List.length_map (f := clausePoly (ZMod 3))]
        exact hlen_rows
      have hsum_r := hgen_sz _ rowCNFs hlen_r' hp1 hc16
      calc _ ≤ 65536 * rowCNFs.length := hsum_r
        _ ≤ 65536 * (13122 * n) := Nat.mul_le_mul_left 65536 hcnt_r
        _ = 859963392 * n := by ring
    have hn_le : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hn1_le : n + 1 ≤ (n + 2) ^ 2 := by
      have h : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
      omega
    calc _ ≤ 27518828544 * n ^ 2 + 859963392 * n + 1 :=
          Nat.add_le_add_right (Nat.add_le_add hpart1 hpart2) 1
      _ ≤ 27518828544 * (n + 2) ^ 2 + 859963392 * (n + 2) ^ 2 := by omega
      _ ≤ 30000000000 * (n + 2) ^ 2 := by omega

private theorem poly_proof_of_pSimulates {S T : CNFProofSystem} (hsim : PSimulates S T)
    (V : Nat → Nat) (F_fam : (n : Nat) → CNF (V n))
    {C_v C_s C_T d : Nat} (hd : 1 ≤ d)
    (hV : ∀ n, V n ≤ C_v * (n + 2))
    (hcs : ∀ n, cnfSize (F_fam n) ≤ C_s * (n + 2))
    (hpoly : ∀ n, ∃ π : T.Proof (F_fam n), T.size π ≤ C_T * (n + 2) ^ d) :
    ∃ C_S d_S : Nat, 1 ≤ d_S ∧
      ∀ n, ∃ π' : S.Proof (F_fam n), S.size π' ≤ C_S * (n + 2) ^ d_S := by
  obtain ⟨c, k, htr⟩ := hsim
  let K := max 1 k
  let A := C_T + C_s + C_v + 1
  refine ⟨c * A ^ K, d * K, Nat.mul_pos hd (by dsimp only [K]; omega), fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hpoly n
  obtain ⟨π', hπ'⟩ := htr π
  refine ⟨π', ?_⟩
  have h1_pow : n + 2 ≤ (n + 2) ^ d := Nat.le_self_pow (by omega) (n + 2)
  have hcs' : cnfSize (F_fam n) ≤ C_s * (n + 2) ^ d :=
    le_trans (hcs n) (Nat.mul_le_mul_left C_s h1_pow)
  have hV' : V n ≤ C_v * (n + 2) ^ d :=
    le_trans (hV n) (Nat.mul_le_mul_left C_v h1_pow)
  have hZ : T.size π + cnfSize (F_fam n) + V n + 2 ≤ A * (n + 2) ^ d := by
    have h2 : 2 ≤ 1 * (n + 2) ^ d := by rw [Nat.one_mul]; omega
    calc T.size π + cnfSize (F_fam n) + V n + 2
        ≤ C_T * (n + 2) ^ d + C_s * (n + 2) ^ d + C_v * (n + 2) ^ d + 1 * (n + 2) ^ d := by omega
      _ = A * (n + 2) ^ d := by dsimp only [A]; ring
  have hZ1 : 1 ≤ T.size π + cnfSize (F_fam n) + V n + 2 := by omega
  have hZk : (T.size π + cnfSize (F_fam n) + V n + 2) ^ k ≤
      (T.size π + cnfSize (F_fam n) + V n + 2) ^ K :=
    Nat.pow_le_pow_right hZ1 (le_max_right 1 k)
  calc S.size π' ≤ c * (T.size π + cnfSize (F_fam n) + V n + 2) ^ k := hπ'
    _ ≤ c * (T.size π + cnfSize (F_fam n) + V n + 2) ^ K := Nat.mul_le_mul_left c hZk
    _ ≤ c * (A * (n + 2) ^ d) ^ K := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ K)
    _ = (c * A ^ K) * (n + 2) ^ (d * K) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Polynomial-size `PCR` and `PC` refutations of `expanderMod2CNF n` over `ZMod 2` and of
`expanderMod3CNF n` over `ZMod 3`. -/
theorem expanderMod2_Mod3_pcr_pc_poly_upper_bounds :
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCRProof (ZMod 2) (expanderMod2CNF n), π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCProof (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))),
        π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCRProof (ZMod 3) (expanderMod3CNF n), π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCProof (ZMod 3) ((expanderMod3CNF n).map (clausePoly (ZMod 3))),
        π.size ≤ C * (n + 2) ^ d) := by
  have hns2 : ∀ n, ∃ π : (algNSCNFSystem (ZMod 2)).Proof (expanderMod2CNF n),
      (algNSCNFSystem (ZMod 2)).size π ≤ 131073 * (n + 2) ^ 1 := by
    intro n; obtain ⟨π, hπ⟩ := expanderMod2CNF_zmod2_algNS_poly n
    dsimp only [algNSCNFSystem]
    exact ⟨π, by simpa only [Nat.pow_one] using hπ⟩
  have hns3 : ∀ n, ∃ π : (algNSCNFSystem (ZMod 3)).Proof (expanderMod3CNF n),
      (algNSCNFSystem (ZMod 3)).size π ≤ 30000000000 * (n + 2) ^ 2 := by
    intro n; obtain ⟨π, hπ⟩ := expanderMod3CNF_zmod3_algNS_poly n
    dsimp only [algNSCNFSystem]
    exact ⟨π, hπ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact poly_proof_of_pSimulates (pcr_p_simulates_algNS (ZMod 2))
      (fun n => n) expanderMod2CNF (C_v := 1) (C_s := 4608) (by decide) (fun n => by omega)
      cnfSize_expanderMod2CNF_le hns2
  · exact poly_proof_of_pSimulates (pc_p_simulates_algNS (ZMod 2))
      (fun n => n) expanderMod2CNF (C_v := 1) (C_s := 4608) (by decide) (fun n => by omega)
      cnfSize_expanderMod2CNF_le hns2
  · exact poly_proof_of_pSimulates (pcr_p_simulates_algNS (ZMod 3))
      (fun n => 2 * n) expanderMod3CNF (C_v := 2) (C_s := 223100) (by decide) (fun n => by omega)
      cnfSize_expanderMod3CNF_le hns3
  · exact poly_proof_of_pSimulates (pc_p_simulates_algNS (ZMod 3))
      (fun n => 2 * n) expanderMod3CNF (C_v := 2) (C_s := 223100) (by decide) (fun n => by omega)
      cnfSize_expanderMod3CNF_le hns3

private theorem two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide

private theorem three_ne_zero_zmod2 : (3 : ZMod 2) ≠ 0 := by decide

/-- **Prime-Characteristic `PCR`, `PC`, & `AlgNS` Incomparability (`pcr_prime_field_incomparability`):**
`PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`, and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}` — neither
prime characteristic `p`-simulates the other! -/
theorem pcr_prime_field_incomparability :
    PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
    PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
    PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hns2 : ∀ n, ∃ π : (algNSCNFSystem (ZMod 2)).Proof (expanderMod2CNF n),
      (algNSCNFSystem (ZMod 2)).size π ≤ 131073 * (n + 2) ^ 1 := by
    intro n; obtain ⟨π, hπ⟩ := expanderMod2CNF_zmod2_algNS_poly n
    dsimp only [algNSCNFSystem]
    exact ⟨π, by simpa only [Nat.pow_one] using hπ⟩
  have hns3 : ∀ n, ∃ π : (algNSCNFSystem (ZMod 3)).Proof (expanderMod3CNF n),
      (algNSCNFSystem (ZMod 3)).size π ≤ 30000000000 * (n + 2) ^ 2 := by
    intro n; obtain ⟨π, hπ⟩ := expanderMod3CNF_zmod3_algNS_poly n
    dsimp only [algNSCNFSystem]
    exact ⟨π, hπ⟩
  obtain ⟨⟨Cpcr2, dpcr2, hdpcr2, hpcr2⟩, ⟨Cpc2, dpc2, hdpc2, hpc2⟩,
    ⟨Cpcr3, dpcr3, hdpcr3, hpcr3⟩, ⟨Cpc3, dpc3, hdpc3, hpc3⟩⟩ :=
    expanderMod2_Mod3_pcr_pc_poly_upper_bounds
  -- Exponential `PCR` lower bounds on `expanderMod2CNF` over `ZMod 3` and `expanderMod3CNF` over `ZMod 2`:
  have hexp_pcr_F3_on_M2 : ∀ n, 240500000 ≤ n →
      ∀ π : (pcrCNFSystem (ZMod 3)).Proof (expanderMod2CNF n),
        2 ^ (n / 240500000) ≤ (pcrCNFSystem (ZMod 3)).size π :=
    fun n hn π => (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).1 (ZMod 3) two_ne_zero_zmod3 π
  have hexp_pcr_F2_on_M3 : ∀ n, 240500000 ≤ n →
      ∀ π : (pcrCNFSystem (ZMod 2)).Proof (expanderMod3CNF n),
        2 ^ (n / 240500000) ≤ (pcrCNFSystem (ZMod 2)).size π :=
    fun n hn π => (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).2 (ZMod 2) three_ne_zero_zmod2 π
  -- Transfer exponential lower bounds to `PC` and `AlgNS`:
  obtain ⟨C_pc3_M2, hC_pc3_M2, hexp_pc_F3_M2⟩ := exp_lb_of_pSimulates
    (pcr_p_simulates_pc (ZMod 3)) (fun n => n) expanderMod2CNF
    (C_v := 1) (C_s := 4608) (C_lb := 240500000) (by decide)
    (fun n => by omega) cnfSize_expanderMod2CNF_le hexp_pcr_F3_on_M2
  obtain ⟨C_pc2_M3, hC_pc2_M3, hexp_pc_F2_M3⟩ := exp_lb_of_pSimulates
    (pcr_p_simulates_pc (ZMod 2)) (fun n => 2 * n) expanderMod3CNF
    (C_v := 2) (C_s := 223100) (C_lb := 240500000) (by decide)
    (fun n => by omega) cnfSize_expanderMod3CNF_le hexp_pcr_F2_on_M3
  obtain ⟨C_ns3_M2, hC_ns3_M2, hexp_ns_F3_M2⟩ := exp_lb_of_pSimulates
    (pcr_p_simulates_algNS (ZMod 3)) (fun n => n) expanderMod2CNF
    (C_v := 1) (C_s := 4608) (C_lb := 240500000) (by decide)
    (fun n => by omega) cnfSize_expanderMod2CNF_le hexp_pcr_F3_on_M2
  obtain ⟨C_ns2_M3, hC_ns2_M3, hexp_ns_F2_M3⟩ := exp_lb_of_pSimulates
    (pcr_p_simulates_algNS (ZMod 2)) (fun n => 2 * n) expanderMod3CNF
    (C_v := 2) (C_s := 223100) (C_lb := 240500000) (by decide)
    (fun n => by omega) cnfSize_expanderMod3CNF_le hexp_pcr_F2_on_M3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `¬ PSimulates PCR_{F2} PCR_{F3}` via `expanderMod3CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => 2 * n) expanderMod3CNF
      (C_v := 2) (C_s := 223100) hdpcr3 (by decide)
      (fun n => by omega) cnfSize_expanderMod3CNF_le hpcr3 hexp_pcr_F2_on_M3
  · -- `¬ PSimulates PCR_{F3} PCR_{F2}` via `expanderMod2CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF
      (C_v := 1) (C_s := 4608) hdpcr2 (by decide)
      (fun n => by omega) cnfSize_expanderMod2CNF_le hpcr2 hexp_pcr_F3_on_M2
  · -- `¬ PSimulates PC_{F2} PC_{F3}` via `expanderMod3CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => 2 * n) expanderMod3CNF
      (C_v := 2) (C_s := 223100) hdpc3 hC_pc2_M3
      (fun n => by omega) cnfSize_expanderMod3CNF_le hpc3 hexp_pc_F2_M3
  · -- `¬ PSimulates PC_{F3} PC_{F2}` via `expanderMod2CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF
      (C_v := 1) (C_s := 4608) hdpc2 hC_pc3_M2
      (fun n => by omega) cnfSize_expanderMod2CNF_le hpc2 hexp_pc_F3_M2
  · -- `¬ PSimulates AlgNS_{F2} AlgNS_{F3}` via `expanderMod3CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => 2 * n) expanderMod3CNF
      (C_v := 2) (C_s := 223100) (by decide : 1 ≤ 2)
      hC_ns2_M3 (fun n => by omega) cnfSize_expanderMod3CNF_le
      hns3 hexp_ns_F2_M3
  · -- `¬ PSimulates AlgNS_{F3} AlgNS_{F2}` via `expanderMod2CNF`
    exact not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF
      (C_v := 1) (C_s := 4608) (by decide : 1 ≤ 1)
      hC_ns3_M2 (fun n => by omega) cnfSize_expanderMod2CNF_le
      hns2 hexp_ns_F3_M2

/-! ## Section 4: Universal All-Field `PCR_F`, `PC_F`, & `AlgNS_F` Exponential Lower Bounds -/

private theorem univToMod2_axiom_ok_local {n : Nat} :
    ∀ C ∈ universalExpanderKCNF n,
      clauseFixedTrue (univToMod2VarMap n) C = false →
      projClause (univToMod2VarMap n) C ∈ expanderMod2CNF n := by
  intro C hC hnf
  have hsel : univToMod2VarMap n (univSelVar n) = Sum.inl true := rfl
  have hmod2 : ∀ j : Fin n, univToMod2VarMap n (univMod2Var j) = Sum.inr j := by
    intro j; dsimp only [univToMod2VarMap, univMod2Var]
    have h0 : 1 + j.val ≠ 0 := by omega
    have h1 : 1 + j.val < 1 + n := by omega
    simp only [h0, ↓reduceDIte, h1]; congr 1; apply Fin.ext; dsimp; omega
  dsimp only [universalExpanderKCNF] at hC
  rcases List.mem_append.mp hC with hm2 | hm3
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm2
    have hproj : projClause (univToMod2VarMap n) (guardMod2Clause c) = c := by
      dsimp only [guardMod2Clause, projClause]
      rw [List.filterMap_cons]; simp only [hsel]
      have htl : ∀ xs : Clause n,
          projClause (univToMod2VarMap n)
            (xs.map fun l : Lit n => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1))) = xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons l ls ih =>
            dsimp only [projClause] at ih ⊢
            rw [List.map_cons, List.filterMap_cons]; simp [hmod2, ih]
      exact htl c
    rw [hproj]; exact hc
  · exfalso
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm3
    have hft : clauseFixedTrue (univToMod2VarMap n) (guardMod3Clause d) = true := by
      dsimp only [guardMod3Clause, clauseFixedTrue]; rw [List.any_cons]
      simp [litFixedTrue, hsel]
    rw [hft] at hnf; cases hnf

private theorem univToMod3_axiom_ok_local {n : Nat} :
    ∀ C ∈ universalExpanderKCNF n,
      clauseFixedTrue (univToMod3VarMap n) C = false →
      projClause (univToMod3VarMap n) C ∈ expanderMod3CNF n := by
  intro C hC hnf
  have hsel : univToMod3VarMap n (univSelVar n) = Sum.inl false := rfl
  have hmod3 : ∀ k : Fin (2 * n), univToMod3VarMap n (univMod3Var k) = Sum.inr k := by
    intro k; dsimp only [univToMod3VarMap, univMod3Var]
    have h0 : 1 + n + k.val ≠ 0 := by omega
    have h1 : ¬ (1 + n + k.val < 1 + n) := by omega
    simp only [h0, ↓reduceDIte, h1]; congr 1; apply Fin.ext; dsimp; omega
  dsimp only [universalExpanderKCNF] at hC
  rcases List.mem_append.mp hC with hm2 | hm3
  · exfalso
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm2
    have hft : clauseFixedTrue (univToMod3VarMap n) (guardMod2Clause c) = true := by
      dsimp only [guardMod2Clause, clauseFixedTrue]; rw [List.any_cons]
      simp [litFixedTrue, hsel]
    rw [hft] at hnf; cases hnf
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm3
    have hproj : projClause (univToMod3VarMap n) (guardMod3Clause d) = d := by
      dsimp only [guardMod3Clause, projClause]
      rw [List.filterMap_cons]; simp only [hsel]
      have htl : ∀ xs : Clause (2 * n),
          projClause (univToMod3VarMap n)
            (xs.map fun l : Lit (2 * n) =>
              (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1))) = xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons l ls ih =>
            dsimp only [projClause] at ih ⊢
            rw [List.map_cons, List.filterMap_cons]; simp [hmod3, ih]
      exact htl d
    rw [hproj]; exact hd

/-- **Universal All-Field `PCR_F` Degree & Monomial-Size Lower Bound
(`universalExpanderKCNF_pcr_lower_bound_exact`):**
for **EVERY `[Field F]`** (characteristic `0`, `2`, `3`, or any prime `p`) and every `30804 ≤ n`,
every `π : PCRProof F (universalExpanderKCNF n)` has degree `≥ (n / 604) / 3 - 1` and monomial size
`≥ 2 ^ (((n / 604) / 3 - 18) ^ 2 / (16 * n))`. -/
theorem universalExpanderKCNF_pcr_lower_bound_exact (F : Type) [Field F] {n : Nat}
    (hn : 30804 ≤ n) (π : PCRProof F (universalExpanderKCNF n)) :
    (n / 604) / 3 - 1 ≤ π.deg ∧
    2 ^ (((n / 604) / 3 - 18) ^ 2 / (16 * n)) ≤ π.size := by
  by_cases h2 : (2 : F) = 0
  · -- Characteristic `2`: `(3 : F) = (2 : F) + 1 = 1 ≠ 0`; project onto `expanderMod3CNF n`!
    have h3 : (3 : F) ≠ 0 := by
      have h3_eq : (3 : F) = (2 : F) + 1 := by ring
      rw [h3_eq, h2, zero_add]
      exact one_ne_zero
    let pi3 := projectPCRProof (univToMod3VarMap n) univToMod3_axiom_ok_local π
    obtain ⟨hd_le, hs_le⟩ :=
      projectPCRProof_deg_and_size_le (univToMod3VarMap n) univToMod3_axiom_ok_local π
    obtain ⟨_, hd_lb, hs_lb⟩ := expanderMod3CNF_pcr_lower_bound h3 hn
    exact ⟨Nat.le_trans (hd_lb pi3) hd_le, Nat.le_trans (hs_lb pi3) hs_le⟩
  · -- Characteristic `≠ 2`: project onto `expanderMod2CNF n`!
    let pi2 := projectPCRProof (univToMod2VarMap n) univToMod2_axiom_ok_local π
    obtain ⟨hd_le, hs_le⟩ :=
      projectPCRProof_deg_and_size_le (univToMod2VarMap n) univToMod2_axiom_ok_local π
    obtain ⟨_, hd_lb, hs_lb⟩ := expanderMod2CNF_pcr_lower_bound h2 hn
    have hexp_le : ((n / 604) / 3 - 18) ^ 2 / (16 * n) ≤
        ((n / 604) / 3 - 10) ^ 2 / (8 * n) := by
      have hnum : ((n / 604) / 3 - 18) ^ 2 ≤ ((n / 604) / 3 - 10) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      exact Nat.le_trans (Nat.div_le_div_right hnum)
        (Nat.div_le_div_left (by omega) (by omega))
    exact ⟨Nat.le_trans (hd_lb pi2) hd_le,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_le)
        (Nat.le_trans (hs_lb pi2) hs_le)⟩

/-- **Universal All-Field Exponential `PCR_F`, `PC_F`, & `AlgNS_F` Lower Bound
(`universalExpanderKCNF_pcr_exp_lb_all_fields`):**
1. There exists a single field-independent constant `C ≥ 1` such that for **EVERY `[Field F]`**
   and every `n ≥ C`, every `π : PCRProof F (universalExpanderKCNF n)` requires degree `> n / C`
   and monomial size `≥ 2 ^ (n / C)`.
2. Consequently, for **EVERY `[Field F]`**, there exists `C_F ≥ 1` such that for every `n ≥ C_F`,
   every `PCProof F` and every `AlgNSRefutation F` of `universalExpanderKCNF n` requires monomial
   size `≥ 2 ^ (n / C_F)`. -/
theorem universalExpanderKCNF_pcr_exp_lb_all_fields :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (F : Type) [Field F] (n : Nat), C ≤ n →
      ∀ π : PCRProof F (universalExpanderKCNF n),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ (n : Nat), C_F ≤ n →
      (∀ π : PCProof F ((universalExpanderKCNF n).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((universalExpanderKCNF n).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size)) := by
  let C_pcr := 240500000
  have hpcr_all : ∀ (F : Type) [Field F] (n : Nat), C_pcr ≤ n →
      ∀ π : PCRProof F (universalExpanderKCNF n),
        n / C_pcr < π.deg ∧ 2 ^ (n / C_pcr) ≤ π.size := by
    intro F _ n hn π
    obtain ⟨hd_ex, hs_ex⟩ := universalExpanderKCNF_pcr_lower_bound_exact F (by omega) π
    obtain ⟨hb3, _⟩ := exp_div_bound_common hn
    have hd_gt : n / C_pcr < (n / 604) / 3 - 1 := by
      rw [Nat.div_div_eq_div_mul]
      dsimp only [C_pcr] at hn ⊢
      omega
    exact ⟨Nat.lt_of_lt_of_le hd_gt hd_ex,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hb3) hs_ex⟩
  refine ⟨⟨C_pcr, by decide, hpcr_all⟩, fun F _ => ?_⟩
  have hexp_F : ∀ n, C_pcr ≤ n →
      ∀ π : (pcrCNFSystem F).Proof (universalExpanderKCNF n),
        2 ^ (n / C_pcr) ≤ (pcrCNFSystem F).size π :=
    fun n hn π => (hpcr_all F n hn π).2
  obtain ⟨C_pc, hC_pc, hpc_lb⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
    (fun n => 3 * n + 1) universalExpanderKCNF (C_v := 3) (C_s := 245500) (C_lb := C_pcr)
    (by decide : 1 ≤ C_pcr) (fun n => by omega) cnfSize_universalExpanderKCNF_le hexp_F
  obtain ⟨C_ns, hC_ns, hns_lb⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
    (fun n => 3 * n + 1) universalExpanderKCNF (C_v := 3) (C_s := 245500) (C_lb := C_pcr)
    (by decide : 1 ≤ C_pcr) (fun n => by omega) cnfSize_universalExpanderKCNF_le hexp_F
  let C_F := max C_pc C_ns
  refine ⟨C_F, le_trans hC_pc (le_max_left _ _), fun n hn => ⟨fun π => ?_, fun π => ?_⟩⟩
  · exact le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
      (hpc_lb n (le_trans (le_max_left _ _) hn) π)
  · exact le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
      (hns_lb n (le_trans (le_max_right _ _) hn) π)

end PNP.AlekhnovichRazborovExpanderPC
