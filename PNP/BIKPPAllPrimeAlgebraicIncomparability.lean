/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPPNullstellensatzDesignCore

/-!
# All-Prime Expander `Mod_q` CNFs & Unconditional `NS`/`PC`/`PCR` Incomparability

This module constructs explicit constant-width, linear-size boundary-expander `Mod_q` CNFs
`expanderModQCNF q n` for every prime `q` and establishes unconditional all-prime pairwise
polynomial incomparability across Nullstellensatz, Polynomial Calculus, and Polynomial Calculus
with Resolution:

- `expanderModQCNF_props`: clause width `≤ 8 * (q - 1)` and linear `cnfSize`;
- `expanderModQCNF_zmodq_algNS_poly`: explicit quadratic-size `AlgNSRefutation (ZMod q)`;
- `expanderModQCNF_pcr_exp_lb`: `Ω_q(n)` degree and `2^{Ω_q(n)}` size lower bounds in `PC_F` and
  `PCR_F` over EVERY field `F` with `(q : F) ≠ 0`;
- `all_prime_algebraic_incomparability`: for ALL distinct primes `p ≠ q`,
  `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, and `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`.

## Prior Art & Attribution

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, and Pavel Pudlák (1996),
  *"Lower bounds on Hilbert's Nullstellensatz and propositional proofs"*,
  Proc. London Math. Soc. 73(1):1–26 (*STOC* 1994).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *"Linear gaps between degrees for the polynomial calculus modulo distinct primes"*,
  J. Comput. Syst. Sci. 62(2):267–289.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/Nullstellensatz/` and `PolynomialCalculus/`),
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`), and the published modules
  `PNP.ExpanderCosetROperatorCore`, `PNP.AlekhnovichRazborovExpanderPC`,
  `PNP.ExpanderCNFProofComplexityAtlas`, and `PNP.BIKPPNullstellensatzDesignCore`.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIKPPAllPrimeAlgebraicIncomparability

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore

/-! ## Section 4: All-Prime Expander `Mod_q` CNFs & Unconditional `NS`/`PC`/`PCR` Incomparability -/

/-- Variable index `(j, k) ↦ j * (q - 1) + k` in `Fin ((q - 1) * n)` encoding `y_j = k + 1` in `ZMod q`. -/
def modQVar (q n : Nat) (j : Fin n) (k : Fin (q - 1)) : Fin ((q - 1) * n) :=
  ⟨j.val * (q - 1) + k.val, by
    have hj : j.val + 1 ≤ n := j.isLt
    have hmul : (j.val + 1) * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right (q - 1) hj
    have hcomm : n * (q - 1) = (q - 1) * n := Nat.mul_comm _ _
    have hadd : (j.val + 1) * (q - 1) = j.val * (q - 1) + (q - 1) := by ring
    have hk := k.isLt
    omega⟩

/-- Column projection `Fin ((q - 1) * n) → Fin n` (`w ↦ w / (q - 1)`) for `modQLinearSystemCNF`. -/
def modQColOf (q n : Nat) (hq : 2 ≤ q) (w : Fin ((q - 1) * n)) : Fin n :=
  ⟨w.val / (q - 1), by
    have h1 : 0 < q - 1 := by omega
    have hw : w.val < n * (q - 1) := by nlinarith [w.isLt]
    exact (Nat.div_lt_iff_lt_mul h1).mpr hw⟩

/-- Residue offset `Fin ((q - 1) * n) → ZMod q` (`w ↦ (w % (q - 1) + 1 : ZMod q)`). -/
def modQValOf (q n : Nat) (w : Fin ((q - 1) * n)) : ZMod q :=
  ((w.val % (q - 1) + 1 : Nat) : ZMod q)

/-- Pairwise exclusion clauses for column `j`: `[¬x_{j, k₁}, ¬x_{j, k₂}]` for all `k₁ < k₂`. -/
def modQExclClauses (q n : Nat) (j : Fin n) : CNF ((q - 1) * n) :=
  (List.finRange (q - 1)).flatMap fun k₁ =>
    (List.finRange (q - 1)).filterMap fun k₂ =>
      if k₁.val < k₂.val then some [⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩]
      else none

/-- Literal list forbidding `y_j = t` in `ZMod q`
(`t = 0`: all positive `x_{j, k}`; `t ≠ 0`: `[¬x_{j, t-1}]`). -/
def forbidModQStateLits (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) : Clause ((q - 1) * n) :=
  if ht : t = 0 then
    (List.finRange (q - 1)).map fun k => ⟨modQVar q n j k, true⟩
  else
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < q := ZMod.val_lt t
    [⟨modQVar q n j ⟨t.val - 1, by omega⟩, false⟩]

/-- Clause forbidding local tuple `τ` on variable list `vs`. -/
def forbidModQTupleClause (q n : Nat) [Fact q.Prime] :
    List (Fin n) → List (ZMod q) → Clause ((q - 1) * n)
  | [], _ => []
  | _, [] => []
  | j :: js, t :: ts => forbidModQStateLits q n j t ++ forbidModQTupleClause q n js ts

/-- Computable list of all length-`k` tuples over `ZMod q`. -/
def allZModQTuples (q : Nat) [Fact q.Prime] : Nat → List (List (ZMod q))
  | 0 => [[]]
  | k + 1 =>
      (List.finRange q).flatMap fun a =>
        (allZModQTuples q k).map fun ts => ((a.val : ZMod q) :: ts)

/-- All forbidding clauses for row `vs` with target sum `rhs : ZMod q`. -/
def modQRowClauses (q n : Nat) [Fact q.Prime] (vs : List (Fin n)) (rhs : ZMod q) : CNF ((q - 1) * n) :=
  ((allZModQTuples q vs.length).filter fun τ => decide (τ.sum ≠ rhs)).map
    (forbidModQTupleClause q n vs)

/-- General `Mod_q` linear-system CNF `M · y = b (mod q)` on `(q - 1) * n` Boolean variables. -/
def modQLinearSystemCNF (q : Nat) [Fact q.Prime] {m n : Nat}
    (M : F2Matrix m n) (b : Fin m → ZMod q) : CNF ((q - 1) * n) :=
  ((List.finRange n).flatMap (modQExclClauses q n)) ++
  ((List.finRange m).flatMap fun i => modQRowClauses q n (rowSupport M i) (b i))

/-- Explicit constant-width boundary-expander `Mod_q` CNF family `expanderModQCNF q n` for any prime `q`. -/
noncomputable def expanderModQCNF (q n : Nat) [Fact q.Prime] : CNF ((q - 1) * n) :=
  if n = 0 then [[]]
  else modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1)

private theorem allZModQTuples_length (q : Nat) [Fact q.Prime] :
    ∀ k : Nat, (allZModQTuples q k).length = q ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [allZModQTuples]
      rw [List.length_flatMap]
      have hmap : ((List.finRange q).map fun a => ((allZModQTuples q k).map fun ts => (a.val : ZMod q) :: ts).length) =
          (List.finRange q).map (fun _ => q ^ k) :=
        List.map_congr_left fun _ _ => by rw [List.length_map, allZModQTuples_length q k]
      rw [hmap]
      have hsum : ∀ (xs : List (Fin q)), (xs.map fun _ => q ^ k).sum = xs.length * q ^ k := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]
      rw [hsum, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

/-- Basic structural size & width bounds for `expanderModQCNF q n` (uniform constants in `q`). -/
theorem expanderModQCNF_props (q n : Nat) [Fact q.Prime] :
    (∀ c ∈ expanderModQCNF q n, c.length ≤ 8 * (q - 1)) ∧
    cnfSize (expanderModQCNF q n) ≤ (3 * q ^ 8 * (8 * q + 1) + 4) * (n + 2) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderModQCNF q 0 = [[]] := by simp [expanderModQCNF]
    rw [hdef]
    refine ⟨fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.zero_le _, ?_⟩
    have hcs : cnfSize ([[]] : CNF ((q - 1) * 0)) = 1 := by simp [cnfSize]
    rw [hcs]; exact Nat.succ_le_of_lt (by positivity)
  · have hdef : expanderModQCNF q n =
        modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1) := by
      simp [expanderModQCNF, hn0]
    rw [hdef]
    have hlen_state : ∀ (j : Fin n) (t : ZMod q), (forbidModQStateLits q n j t).length ≤ q - 1 := by
      intro j t; dsimp only [forbidModQStateLits]; split_ifs <;> (simp; try omega)
    have hlen_tup : ∀ (vs : List (Fin n)) (τ : List (ZMod q)),
        (forbidModQTupleClause q n vs τ).length ≤ vs.length * (q - 1) := by
      intro vs; induction vs with
      | nil => intro _; simp [forbidModQTupleClause]
      | cons j js ih =>
          intro τ; cases τ with
          | nil => simp [forbidModQTupleClause]
          | cons t ts =>
              dsimp only [forbidModQTupleClause]
              rw [List.length_append, List.length_cons, Nat.succ_mul]
              have h1 := hlen_state j t; have h2 := ih ts; omega
    have hrow8 : ∀ i : Fin (2 * n), (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
      intro i
      by_cases hn8 : 8 ≤ n
      · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
      · have hle : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
          dsimp only [rowSupport]
          exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_finRange))
        omega
    have hwidth : ∀ c ∈ modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1),
        c.length ≤ 8 * (q - 1) := by
      intro c hc
      dsimp only [modQLinearSystemCNF] at hc
      rcases List.mem_append.mp hc with hex | hrow
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hex
        dsimp only [modQExclClauses] at hj
        obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp hj
        obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
        by_cases hlt : k₁.val < k₂.val
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2; simp; omega
        · simp [hlt] at hk2
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hrow
        dsimp only [modQRowClauses] at hi
        obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hi
        exact Nat.le_trans (hlen_tup _ τ) (Nat.mul_le_mul_right _ (hrow8 i))
    refine ⟨hwidth, ?_⟩
    -- Bound total number of clauses and apply `cnfSize ≤ length * (maxLen + 1)`:
    have hcnf_len : (modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1)).length ≤
        n * (q - 1) ^ 2 + 2 * n * q ^ 8 := by
      dsimp only [modQLinearSystemCNF]
      rw [List.length_append, List.length_flatMap, List.length_flatMap]
      have h1 : ((List.finRange n).map fun j => (modQExclClauses q n j).length).sum ≤ n * (q - 1) ^ 2 := by
        have hper : ∀ j : Fin n, (modQExclClauses q n j).length ≤ (q - 1) ^ 2 := fun j => by
          dsimp only [modQExclClauses]; rw [List.length_flatMap]
          have hm : ∀ x ∈ (List.finRange (q - 1)).map (fun k₁ =>
              ((List.finRange (q - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                else none).length), x ≤ q - 1 := by
            intro x hx; obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hx
            exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_finRange)
          have hsum := List.sum_le_length_nsmul _ (q - 1) hm
          rw [List.length_map, List.length_finRange, smul_eq_mul, ← Nat.pow_two] at hsum
          exact hsum
        have hsum := List.sum_le_length_nsmul
          ((List.finRange n).map fun j => (modQExclClauses q n j).length) ((q - 1) ^ 2)
          (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hper j)
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
        exact hsum
      have h2 : ((List.finRange (2 * n)).map fun i =>
          (modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).length).sum ≤
          2 * n * q ^ 8 := by
        have hper : ∀ i : Fin (2 * n),
            (modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).length ≤ q ^ 8 := by
          intro i; dsimp only [modQRowClauses]
          rw [List.length_map]
          refine Nat.le_trans (List.length_filter_le _ _) ?_
          rw [allZModQTuples_length]
          exact Nat.pow_le_pow_right (by omega) (hrow8 i)
        have hsum := List.sum_le_length_nsmul
          ((List.finRange (2 * n)).map fun i =>
            (modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).length)
          (q ^ 8) (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hper i)
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
        exact hsum
      exact Nat.add_le_add h1 h2
    have hsz_le : cnfSize (modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1)) ≤
        (modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1)).length * (8 * (q - 1) + 1) := by
      have haux : ∀ (cnf : CNF ((q - 1) * n)) (W : Nat), (∀ c ∈ cnf, c.length ≤ W) →
          cnfSize cnf ≤ cnf.length * (W + 1) := by
        intro cnf W hW; induction cnf with
        | nil => simp [cnfSize]
        | cons c cs ih =>
            dsimp only [cnfSize] at ih ⊢
            rw [List.length_cons, Nat.succ_mul]
            have hc := hW c List.mem_cons_self
            have hcs := ih (fun c' hc' => hW c' (List.mem_cons_of_mem _ hc'))
            omega
      exact haux _ (8 * (q - 1)) hwidth
    have hq_sub : q - 1 ≤ q := Nat.sub_le q 1
    have h2 : (n * (q - 1) ^ 2 + 2 * n * q ^ 8) * (8 * (q - 1) + 1) ≤
        (3 * q ^ 8 * (8 * q + 1) + 4) * (n + 2) := by
      have hp28 : (q - 1) ^ 2 ≤ q ^ 8 :=
        le_trans (Nat.pow_le_pow_left hq_sub 2) (Nat.pow_le_pow_right (by omega) (by decide))
      have hmul1 : (q - 1) ^ 2 * (8 * (q - 1) + 1) ≤ q ^ 8 * (8 * q + 1) :=
        Nat.mul_le_mul hp28 (by omega)
      have hmul2 : 2 * q ^ 8 * (8 * (q - 1) + 1) ≤ 2 * q ^ 8 * (8 * q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hq_le : (q - 1) ^ 2 * (8 * (q - 1) + 1) + 2 * q ^ 8 * (8 * (q - 1) + 1) ≤
          3 * q ^ 8 * (8 * q + 1) + 4 := by linarith
      calc (n * (q - 1) ^ 2 + 2 * n * q ^ 8) * (8 * (q - 1) + 1)
          = ((q - 1) ^ 2 * (8 * (q - 1) + 1) + 2 * q ^ 8 * (8 * (q - 1) + 1)) * n := by ring
        _ ≤ (3 * q ^ 8 * (8 * q + 1) + 4) * n := Nat.mul_le_mul_right n hq_le
        _ ≤ (3 * q ^ 8 * (8 * q + 1) + 4) * (n + 2) := Nat.mul_le_mul_left _ (Nat.le_add_right n 2)
    exact le_trans hsz_le (le_trans (Nat.mul_le_mul_right _ hcnf_len) h2)

private theorem ring_pull1 {R : Type} [CommRing R] (c s p t sum1 sum2 : R) :
    (c + t) * (s * p) + (c * s * sum1 + s * sum2) =
      c * s * (p + sum1) + s * (t * p + sum2) := by ring

private theorem ring_row_scalar {R : Type} [CommRing R] (u a b p s1 s2 : R) :
    u * (a - b) * p + u * (s1 - b * s2) = u * (a * p + s1 - b * (p + s2)) := by ring

private noncomputable def bkpTupleProdLin {q n : Nat}
    (sLin : Fin n → ZMod q → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :
    List (Fin n) → List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)
  | [], _ => 1
  | _, [] => 1
  | j :: js, t :: ts => sLin j t * bkpTupleProdLin sLin js ts

private noncomputable def bkpTupleErrCoeff {q n : Nat}
    (sPoly sLin : Fin n → ZMod q → MvPolynomial (Fin ((q - 1) * n)) (ZMod q))
    (Qst : Fin n → ZMod q → Fin (q - 1) → Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :
    List (Fin n) → List (ZMod q) → Fin n → Fin (q - 1) → Fin (q - 1) →
      MvPolynomial (Fin ((q - 1) * n)) (ZMod q)
  | [], _, _, _, _ => 0
  | _, [], _, _, _ => 0
  | j₀ :: js, t₀ :: ts, j, k₁, k₂ =>
      (if j = j₀ then Qst j₀ t₀ k₁ k₂ * bkpTupleProdLin sLin js ts else 0) +
        sPoly j₀ t₀ * bkpTupleErrCoeff sPoly sLin Qst js ts j k₁ k₂

/-- **Polynomial-Size `ZMod q` `AlgNSRefutation` of `expanderModQCNF q n` (`expanderModQCNF_zmodq_algNS_poly`):**
for every prime `q`, there exists a constant `C_q` such that for every `n`, `expanderModQCNF q n`
admits a zero-Boolean-axiom `AlgNSRefutation (ZMod q)` of monomial size `≤ C_q * (n + 2) ^ 2`. -/
theorem expanderModQCNF_zmodq_algNS_poly (q : Nat) [Fact q.Prime] :
    ∃ C_q : Nat, ∀ n : Nat,
      ∃ π : AlgNSRefutation (ZMod q) ((expanderModQCNF q n).map (clausePoly (ZMod q))),
        π.size ≤ C_q * (n + 2) ^ 2 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  -- Linearized column state polynomial `modQStatePolyLin` over `ZMod q`:
  let statePoly {n : Nat} (j : Fin n) (t : ZMod q) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
    clausePoly (ZMod q) (forbidModQStateLits q n j t)
  let statePolyLin {n : Nat} (j : Fin n) (t : ZMod q) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
    if ht : t = 0 then
      1 - ((List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k)).sum
    else
      have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
      have ht_lt : t.val < q := ZMod.val_lt t
      MvPolynomial.X (modQVar q n j ⟨t.val - 1, by omega⟩)
  let colLinPoly {n : Nat} (j : Fin n) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
    ((List.finRange (q - 1)).map fun k =>
      MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * MvPolynomial.X (modQVar q n j k)).sum
  -- Using `one_sub_sum_eq_clausePoly_add_pairs` from Module 1 on `es := (List.finRange (q - 1)).map (modQVar q n j)`:
  have hstate_diff : ∀ {n : Nat} (j : Fin n) (t : ZMod q),
      ∃ Q : Fin (q - 1) → Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q),
        (∀ k₁ k₂, polySize (Q k₁ k₂) ≤ 2 ^ (q - 1)) ∧
        statePoly j t - statePolyLin j t =
          ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then
              Q k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0 := by
    intro n j t
    by_cases ht : t = 0
    · subst ht
      let es := (List.finRange (q - 1)).map (modQVar q n j)
      obtain ⟨Q₀, hQ₀_bd, hQ₀_eq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := ZMod q) es
      have hlen_es : es.length = q - 1 := by simp [es]
      let eF : Fin (q - 1) ≃ Fin es.length := (Fin.castOrderIso hlen_es.symm).toEquiv
      refine ⟨fun k₁ k₂ => -(Q₀ (eF k₁) (eF k₂)), fun k₁ k₂ => ?_, ?_⟩
      · rw [polySize_neg]; exact le_trans (hQ₀_bd (eF k₁) (eF k₂)).2 (by rw [hlen_es])
      · have hcl : statePoly j 0 = clausePoly (ZMod q) (es.map fun e => (⟨e, true⟩ : Lit _)) := by
          simp [statePoly, forbidModQStateLits, es, List.map_map]; rfl
        have hlin : statePolyLin j 0 = 1 - (es.map fun e => (MvPolynomial.X e : MvPolynomial _ (ZMod q))).sum := by
          simp [statePolyLin, es, List.map_map]; rfl
        rw [hcl, hlin]
        have hsub : clausePoly (ZMod q) (es.map fun e => (⟨e, true⟩ : Lit _)) -
            (1 - (es.map fun e => (MvPolynomial.X e : MvPolynomial _ (ZMod q))).sum) =
            -(∑ i : Fin es.length, ∑ j' : Fin es.length,
              if i.val < j'.val then Q₀ i j' * (MvPolynomial.X (es.get i) * MvPolynomial.X (es.get j'))
              else 0) := by linear_combination -hQ₀_eq
        rw [hsub, ← Finset.sum_neg_distrib]
        rw [← Fintype.sum_equiv eF (fun k₁ => ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then -(Q₀ (eF k₁) (eF k₂)) *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0)]
        intro k₁
        rw [← Finset.sum_neg_distrib]
        rw [← Fintype.sum_equiv eF (fun k₂ =>
            if k₁.val < k₂.val then -(Q₀ (eF k₁) (eF k₂)) *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0)]
        intro k₂
        have h1 : (eF k₁).val = k₁.val := rfl
        have h2 : (eF k₂).val = k₂.val := rfl
        have hg1 : es.get (eF k₁) = modQVar q n j k₁ := by simp [es, List.get_eq_getElem, h1]
        have hg2 : es.get (eF k₂) = modQVar q n j k₂ := by simp [es, List.get_eq_getElem, h2]
        rw [h1, h2, hg1, hg2]
        split_ifs <;> ring
    · refine ⟨fun _ _ => 0, fun _ _ => by simp [polySize], ?_⟩
      simp [statePoly, statePolyLin, forbidModQStateLits, clausePoly, litPoly, ht]
  -- Choose `Qerr` uniformly:
  let C_q := (q + 4) ^ 24 * 2 ^ (8 * q + 4) + 100
  refine ⟨C_q, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderModQCNF q 0 = [[]] := by simp [expanderModQCNF]
    let π₀ : AlgNSRefutation (ZMod q) ((expanderModQCNF q 0).map (clausePoly (ZMod q))) :=
      { axPolys := [1]
        axLen := by simp [hdef]
        boolPolys := fun i => False.elim (by have := i.isLt; simp at this)
        sum_eq_one := by simp [hdef, clausePoly] }
    refine ⟨π₀, ?_⟩
    dsimp only [AlgNSRefutation.size, π₀]
    have h1 : polySize (1 : MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) ≤ 1 := by
      simpa only [map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * 0) (1 : ZMod q)
    let oneL : List (MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) := [1]
    let sys0 := (expanderModQCNF q 0).map (clausePoly (ZMod q))
    have hsum1 : (∑ j : Fin sys0.length,
        polySize (oneL[j.val]'(by have := j.isLt; simp only [sys0, hdef, List.length_map,
          List.length_singleton] at this; exact this)) *
          polySize (sys0.get j)) ≤ 1 := by
      have hlen1 : sys0.length = 1 := by simp [sys0, hdef]
      rw [Fintype.sum_equiv (Fin.castOrderIso hlen1).toEquiv _
        (fun _ : Fin 1 => polySize (1 : MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) *
          polySize (1 : MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)))]
      · simp only [Fin.sum_univ_one]; exact Nat.mul_le_mul h1 h1
      · intro j; have hj0 : j.val = 0 := by have := j.isLt; omega
        simp [oneL, sys0, hdef, hj0, clausePoly]
    have hbool0 : (∑ i : Fin ((q - 1) * 0),
        polySize (False.elim (by have := i.isLt; simp at this) :
          MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) * 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; simp at this)
    simp only [List.get_eq_getElem] at hsum1
    rw [hbool0, add_zero]
    have hsum1_le : (∑ j : Fin sys0.length,
        polySize (oneL[j.val]'(by have := j.isLt; simp only [sys0, hdef, List.length_map,
          List.length_singleton] at this; exact this)) *
          polySize sys0[j.val]) + 1 ≤ C_q * (0 + 2) ^ 2 := by
      have h1' := hsum1
      dsimp only [C_q] at *
      omega
    exact hsum1_le
  · -- Main case `1 ≤ n`: construct explicit zero-Boolean-axiom `AlgNSRefutation (ZMod q)`:
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let u := expanderModQDual q n
    let b := expanderModQRHS q n 1
    obtain ⟨hker, hrhs⟩ := expanderModQDual_spec q n hn1 1
    have hdef : expanderModQCNF q n = modQLinearSystemCNF q M b := by simp [expanderModQCNF, hn0, M, b]
    -- State moments: `∑_t statePolyLin j t = 1` and `∑_t C t * statePolyLin j t = colLinPoly j`:
    have hsum_state_one : ∀ j : Fin n,
        ((List.finRange q).map fun a => statePolyLin j (a.val : ZMod q)).sum = 1 := by
      intro j
      have hsplit : (List.finRange q) = ⟨0, (Fact.out : q.Prime).pos⟩ ::
          (List.finRange (q - 1)).map (fun k => ⟨k.val + 1, by omega⟩) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _; cases i with
        | zero => apply Fin.ext; simp
        | succ i' => simp
      rw [hsplit, List.map_cons, List.sum_cons, List.map_map]
      have h0 : statePolyLin j ((0 : Nat) : ZMod q) =
          1 - ((List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k)).sum := by
        simp [statePolyLin]
      have htail : ((List.finRange (q - 1)).map fun k => statePolyLin j (((k.val + 1 : Nat) : ZMod q))) =
          (List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k) := by
        refine List.map_congr_left fun k _ => ?_
        have hlt : k.val + 1 < q := by omega
        have hnz : ((k.val + 1 : Nat) : ZMod q) ≠ 0 := by
          intro h0'; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) q).mp h0'
          have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
        have hval : ((k.val + 1 : Nat) : ZMod q).val = k.val + 1 := ZMod.val_natCast_of_lt hlt
        dsimp only [statePolyLin]
        simp only [hnz, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp only; omega
      change statePolyLin j ((0 : Nat) : ZMod q) +
        ((List.finRange (q - 1)).map fun k => statePolyLin j (((k.val + 1 : Nat) : ZMod q))).sum = 1
      rw [h0, htail]; ring
    have hsum_state_lin : ∀ j : Fin n,
        ((List.finRange q).map fun a => MvPolynomial.C (a.val : ZMod q) * statePolyLin j (a.val : ZMod q)).sum =
          colLinPoly j := by
      intro j
      have hsplit : (List.finRange q) = ⟨0, (Fact.out : q.Prime).pos⟩ ::
          (List.finRange (q - 1)).map (fun k => ⟨k.val + 1, by omega⟩) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _; cases i with
        | zero => apply Fin.ext; simp
        | succ i' => simp
      rw [hsplit, List.map_cons, List.sum_cons, List.map_map]
      have h0 : MvPolynomial.C ((0 : Nat) : ZMod q) * statePolyLin j ((0 : Nat) : ZMod q) = 0 := by simp
      have htail : ((List.finRange (q - 1)).map fun k =>
          MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * statePolyLin j (((k.val + 1 : Nat) : ZMod q))) =
          (List.finRange (q - 1)).map fun k =>
            MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * MvPolynomial.X (modQVar q n j k) := by
        refine List.map_congr_left fun k _ => ?_
        have hlt : k.val + 1 < q := by omega
        have hnz : ((k.val + 1 : Nat) : ZMod q) ≠ 0 := by
          intro h0'; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) q).mp h0'
          have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
        have hval : ((k.val + 1 : Nat) : ZMod q).val = k.val + 1 := ZMod.val_natCast_of_lt hlt
        dsimp only [statePolyLin]; simp only [hnz, ↓reduceDIte]
        congr 3; apply Fin.ext; dsimp only; omega
      change MvPolynomial.C ((0 : Nat) : ZMod q) * statePolyLin j ((0 : Nat) : ZMod q) +
        ((List.finRange (q - 1)).map fun k =>
          MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * statePolyLin j (((k.val + 1 : Nat) : ZMod q))).sum = _
      rw [h0, zero_add, htail]
    -- Linearized tuple product `tupleProdLin` and its two moments:
    let tupleProdLin : List (Fin n) → List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
      bkpTupleProdLin statePolyLin
    have htp_nil : ∀ τ, tupleProdLin [] τ = 1 := fun _ => rfl
    have htp_nil_r : ∀ vs, tupleProdLin vs [] = 1 := fun vs => by cases vs <;> rfl
    have htp_cons : ∀ j js t ts, tupleProdLin (j :: js) (t :: ts) =
        statePolyLin j t * tupleProdLin js ts := fun _ _ _ _ => rfl
    have htuple_moments : ∀ vs : List (Fin n),
        ((allZModQTuples q vs.length).map (tupleProdLin vs)).sum = 1 ∧
        ((allZModQTuples q vs.length).map fun τ => MvPolynomial.C τ.sum * tupleProdLin vs τ).sum =
          (vs.map colLinPoly).sum := by
      intro vs; induction vs with
      | nil =>
          simp only [List.length_nil, allZModQTuples, htp_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, map_zero, zero_mul, and_self]
      | cons j js ih =>
          obtain ⟨ih0, ih1⟩ := ih
          dsimp only [List.length_cons, allZModQTuples]
          have hfm_sum : ∀ {α : Type} (l : List α) (f : α → List (List (ZMod q)))
              (g : List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
              ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
            intro α l f g; induction l with
            | nil => rfl
            | cons a as ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
          rw [hfm_sum, hfm_sum]
          have hpull0 : ∀ a : Fin q,
              (((allZModQTuples q js.length).map fun ts => ((a.val : ZMod q) :: ts)).map
                (tupleProdLin (j :: js))).sum = statePolyLin j (a.val : ZMod q) := by
            intro a
            have hmul : ∀ xs : List (List (ZMod q)),
                ((xs.map fun ts => ((a.val : ZMod q) :: ts)).map (tupleProdLin (j :: js))).sum =
                  statePolyLin j (a.val : ZMod q) * (xs.map (tupleProdLin js)).sum := by
              intro xs; induction xs with
              | nil => simp
              | cons t ts iht =>
                  simp only [List.map_cons, List.sum_cons, htp_cons, iht, mul_add]
            exact (hmul _).trans (by rw [ih0, mul_one])
          have hpull1 : ∀ a : Fin q,
              (((allZModQTuples q js.length).map fun ts => ((a.val : ZMod q) :: ts)).map
                fun τ => MvPolynomial.C τ.sum * tupleProdLin (j :: js) τ).sum =
              MvPolynomial.C (a.val : ZMod q) * statePolyLin j (a.val : ZMod q) +
                statePolyLin j (a.val : ZMod q) * (js.map colLinPoly).sum := by
            intro a
            have hmul : ∀ xs : List (List (ZMod q)),
                ((xs.map fun ts => ((a.val : ZMod q) :: ts)).map
                  fun τ => MvPolynomial.C τ.sum * tupleProdLin (j :: js) τ).sum =
                (MvPolynomial.C (a.val : ZMod q) * statePolyLin j (a.val : ZMod q)) *
                  (xs.map (tupleProdLin js)).sum +
                statePolyLin j (a.val : ZMod q) *
                  (xs.map fun ts => MvPolynomial.C ts.sum * tupleProdLin js ts).sum := by
              intro xs; induction xs with
              | nil => simp
              | cons t ts iht =>
                  simp only [List.map_cons, List.sum_cons, htp_cons, map_add, iht]
                  exact ring_pull1 _ _ _ _ _ _
            exact (hmul _).trans (by rw [ih0, ih1, mul_one])
          refine ⟨?_, ?_⟩
          · rw [List.map_congr_left fun a _ => hpull0 a, hsum_state_one j]
          · rw [List.map_congr_left fun a _ => hpull1 a]
            have hadd_sum : ∀ (xs : List (Fin q)) (f g : Fin q → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
                (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
              intro xs f g; induction xs with
              | nil => simp
              | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; abel
            rw [hadd_sum, hsum_state_lin j]
            have hmul_r : ∀ (xs : List (Fin q)) (f : Fin q → MvPolynomial (Fin ((q - 1) * n)) (ZMod q))
                (B : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
                (xs.map fun a => f a * B).sum = (xs.map f).sum * B := by
              intro xs f B; induction xs with
              | nil => simp
              | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, add_mul]
            rw [hmul_r, hsum_state_one j, one_mul, List.map_cons, List.sum_cons]
    -- Error decomposition `clausePoly (forbidModQTupleClause vs τ) - tupleProdLin vs τ` onto exclusion clauses:
    choose Qst hQst_sz hQst_eq using @hstate_diff n
    let tupleErrCoeff : List (Fin n) → List (ZMod q) → Fin n → Fin (q - 1) → Fin (q - 1) →
        MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
      bkpTupleErrCoeff statePoly statePolyLin Qst
    have hte_nil : ∀ τ j k₁ k₂, tupleErrCoeff [] τ j k₁ k₂ = 0 := fun _ _ _ _ => rfl
    have hte_nil_r : ∀ vs j k₁ k₂, tupleErrCoeff vs [] j k₁ k₂ = 0 := fun vs _ _ _ => by cases vs <;> rfl
    have hte_cons : ∀ j₀ js t₀ ts j k₁ k₂,
        tupleErrCoeff (j₀ :: js) (t₀ :: ts) j k₁ k₂ =
          (if j = j₀ then Qst j₀ t₀ k₁ k₂ * tupleProdLin js ts else 0) +
            statePoly j₀ t₀ * tupleErrCoeff js ts j k₁ k₂ := fun _ _ _ _ _ _ _ => rfl
    have htuple_err : ∀ (vs : List (Fin n)) (τ : List (ZMod q)),
        clausePoly (ZMod q) (forbidModQTupleClause q n vs τ) - tupleProdLin vs τ =
          ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then
              tupleErrCoeff vs τ j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0 := by
      intro vs; induction vs with
      | nil => intro _; simp [forbidModQTupleClause, htp_nil, hte_nil, clausePoly]
      | cons j₀ js ih =>
          intro τ; cases τ with
          | nil => simp [forbidModQTupleClause, htp_nil_r, hte_nil_r, clausePoly]
          | cons t₀ ts =>
              dsimp only [forbidModQTupleClause]
              rw [htp_cons]
              have hcl_app : clausePoly (ZMod q) (forbidModQStateLits q n j₀ t₀ ++
                  forbidModQTupleClause q n js ts) =
                  statePoly j₀ t₀ * clausePoly (ZMod q) (forbidModQTupleClause q n js ts) := by
                simp [clausePoly, statePoly]
              rw [hcl_app]
              have hsplit_s : (∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                  if k₁.val < k₂.val then
                    tupleErrCoeff (j₀ :: js) (t₀ :: ts) j k₁ k₂ *
                      (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                  else 0) =
                  (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts +
                  statePoly j₀ t₀ * (clausePoly (ZMod q) (forbidModQTupleClause q n js ts) - tupleProdLin js ts) := by
                have hadd : ∀ j : Fin n, (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                    if k₁.val < k₂.val then
                      ((if j = j₀ then Qst j₀ t₀ k₁ k₂ * tupleProdLin js ts else 0) +
                        statePoly j₀ t₀ * tupleErrCoeff js ts j k₁ k₂) *
                        (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                    else 0) =
                    (if j = j₀ then (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts else 0) +
                    statePoly j₀ t₀ * (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                      if k₁.val < k₂.val then
                        tupleErrCoeff js ts j k₁ k₂ *
                          (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                      else 0) := by
                  intro j
                  have hmul2 : statePoly j₀ t₀ *
                      (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                        if k₁.val < k₂.val then
                          tupleErrCoeff js ts j k₁ k₂ *
                            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                        else 0) =
                      ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                        statePoly j₀ t₀ * (if k₁.val < k₂.val then
                          tupleErrCoeff js ts j k₁ k₂ *
                            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                        else 0) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k₁ _ => ?_
                    rw [Finset.mul_sum]
                  have h1 : (if j = j₀ then (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts else 0) =
                      ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                        if k₁.val < k₂.val then
                          (if j = j₀ then Qst j₀ t₀ k₁ k₂ * tupleProdLin js ts else 0) *
                            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                        else 0 := by
                    by_cases hj : j = j₀
                    · subst hj
                      simp only [↓reduceIte]; rw [hQst_eq j t₀, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k₁ _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k₂ _ => ?_
                      by_cases hk : k₁.val < k₂.val
                      · simp only [hk, ↓reduceIte]; exact mul_right_comm _ _ _
                      · simp only [hk, ↓reduceIte, zero_mul]
                    · simp [hj]
                  rw [hmul2, h1, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k₁ _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k₂ _ => ?_
                  by_cases hk : k₁.val < k₂.val
                  · simp only [hk, ↓reduceIte, add_mul, mul_assoc]
                  · simp only [hk, ↓reduceIte, zero_mul, mul_zero, add_zero]
                have hadd' : ∀ j : Fin n, (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                    if k₁.val < k₂.val then
                      tupleErrCoeff (j₀ :: js) (t₀ :: ts) j k₁ k₂ *
                        (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                    else 0) =
                    (if j = j₀ then (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts else 0) +
                    statePoly j₀ t₀ * (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                      if k₁.val < k₂.val then
                        tupleErrCoeff js ts j k₁ k₂ *
                          (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                      else 0) := fun j => by
                  simp only [hte_cons]; exact hadd j
                rw [Finset.sum_congr rfl fun j _ => hadd' j, Finset.sum_add_distrib]
                have hite_sum : (∑ j : Fin n,
                    if j = j₀ then (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts else 0) =
                    (statePoly j₀ t₀ - statePolyLin j₀ t₀) * tupleProdLin js ts := by
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                rw [hite_sum, ← Finset.mul_sum, ← ih ts]
              rw [hsplit_s, sub_mul, mul_sub]; abel
    -- Size bounds for `tupleProdLin` and `tupleErrCoeff`:
    have hsz_lin : ∀ (vs : List (Fin n)) (τ : List (ZMod q)),
        polySize (tupleProdLin vs τ) ≤ q ^ vs.length := by
      intro vs; induction vs with
      | nil => intro _; simpa [htp_nil, map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
      | cons j js ih =>
          intro τ; cases τ with
          | nil =>
              have h1 : polySize (1 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) ≤ 1 := by
                simpa only [map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
              rw [htp_nil_r]
              exact le_trans h1 (Nat.one_le_pow _ _ (by omega))
          | cons t ts =>
              rw [htp_cons]
              have hst : polySize (statePolyLin j t) ≤ q := by
                dsimp only [statePolyLin]
                split_ifs
                · rw [sub_eq_add_neg]
                  refine le_trans (polySize_add_le _ _) ?_
                  rw [polySize_neg]
                  have h1 : polySize (1 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) ≤ 1 := by
                    simpa only [map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
                  have h2 : polySize (((List.finRange (q - 1)).map fun k =>
                      (MvPolynomial.X (modQVar q n j k) : MvPolynomial _ (ZMod q))).sum) ≤ q - 1 := by
                    have haux : ∀ (ls : List (Fin (q - 1))),
                        polySize ((ls.map fun k => (MvPolynomial.X (modQVar q n j k) :
                          MvPolynomial _ (ZMod q))).sum) ≤ ls.length := by
                      intro ls; induction ls with
                      | nil => simp [polySize]
                      | cons a as iha =>
                          rw [List.map_cons, List.sum_cons, List.length_cons]
                          have hx := polySize_X_le (R := ZMod q) (modQVar q n j a)
                          have := polySize_add_le
                            (MvPolynomial.X (modQVar q n j a) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q))
                            ((as.map fun k => (MvPolynomial.X (modQVar q n j k) :
                              MvPolynomial (Fin ((q - 1) * n)) (ZMod q))).sum)
                          omega
                    exact le_trans (haux _) (by simp)
                  omega
                · exact le_trans (polySize_X_le _) (by omega)
              rw [List.length_cons, Nat.pow_succ']
              exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hst (ih ts))
    have hsz_err : ∀ (vs : List (Fin n)) (τ : List (ZMod q)) (j : Fin n) (k₁ k₂ : Fin (q - 1)),
        polySize (tupleErrCoeff vs τ j k₁ k₂) ≤ vs.length * (q * 2 ^ q) ^ vs.length := by
      intro vs; induction vs with
      | nil => intro _ _ _ _; simp [hte_nil, polySize]
      | cons j₀ js ih =>
          intro τ j k₁ k₂; cases τ with
          | nil => simp [hte_nil_r, polySize]
          | cons t₀ ts =>
              rw [hte_cons]
              refine le_trans (polySize_add_le _ _) ?_
              have h1 : polySize (if j = j₀ then Qst j₀ t₀ k₁ k₂ * tupleProdLin js ts else 0) ≤
                  (q * 2 ^ q) ^ (js.length + 1) := by
                split_ifs
                · calc polySize (Qst j₀ t₀ k₁ k₂ * tupleProdLin js ts)
                      ≤ polySize (Qst j₀ t₀ k₁ k₂) * polySize (tupleProdLin js ts) := polySize_mul_le _ _
                    _ ≤ 2 ^ (q - 1) * q ^ js.length := Nat.mul_le_mul (hQst_sz j₀ t₀ k₁ k₂) (hsz_lin js ts)
                    _ ≤ (q * 2 ^ q) * (q * 2 ^ q) ^ js.length := by
                        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left ?_ _)
                        · calc 2 ^ (q - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1)
                            _ ≤ q * 2 ^ q := Nat.le_mul_of_pos_left _ (by omega)
                        · exact Nat.le_mul_of_pos_right q (Nat.one_le_two_pow)
                    _ = (q * 2 ^ q) ^ (js.length + 1) := by rw [Nat.pow_succ']
                · simp [polySize]
              have hst_sz : polySize (statePoly j₀ t₀) ≤ q * 2 ^ q := by
                dsimp only [statePoly]
                have hcl := polySize_clausePoly_le (ZMod q) (forbidModQStateLits q n j₀ t₀)
                have hlen : (forbidModQStateLits q n j₀ t₀).length ≤ q := by
                  dsimp only [forbidModQStateLits]; split_ifs <;> simp; omega
                exact le_trans hcl (le_trans (Nat.pow_le_pow_right (by decide) hlen)
                  (Nat.le_mul_of_pos_left _ (by omega)))
              have h2 : polySize (statePoly j₀ t₀ * tupleErrCoeff js ts j k₁ k₂) ≤
                  js.length * (q * 2 ^ q) ^ (js.length + 1) := by
                calc polySize (statePoly j₀ t₀ * tupleErrCoeff js ts j k₁ k₂)
                    ≤ (q * 2 ^ q) * (js.length * (q * 2 ^ q) ^ js.length) :=
                      le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hst_sz (ih ts j k₁ k₂))
                  _ = js.length * (q * 2 ^ q) ^ (js.length + 1) := by rw [Nat.pow_succ']; ring
              rw [List.length_cons, Nat.succ_mul]
              omega
    -- Assemble explicit `AlgNSRefutation (ZMod q)` multipliers:
    let filtTuples (i : Fin (2 * n)) : List (List (ZMod q)) :=
      (allZModQTuples q (rowSupport M i).length).filter (fun τ => decide (τ.sum ≠ b i))
    let rowScalar (i : Fin (2 * n)) (τ : List (ZMod q)) : ZMod q := -(u i) * (τ.sum - b i)
    let exclMult (j : Fin n) (k₁ k₂ : Fin (q - 1)) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
      ((List.finRange (2 * n)).map fun i =>
        ((filtTuples i).map fun τ =>
          -(MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂)).sum).sum
    let exclBlock (j : Fin n) : List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :=
      (List.finRange (q - 1)).flatMap fun k₁ =>
        (List.finRange (q - 1)).filterMap fun k₂ =>
          if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none
    let rowBlock (i : Fin (2 * n)) : List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :=
      (filtTuples i).map fun τ => MvPolynomial.C (rowScalar i τ)
    let axPolys := ((List.finRange n).flatMap exclBlock) ++ ((List.finRange (2 * n)).flatMap rowBlock)
    let cnfPolys := (expanderModQCNF q n).map (clausePoly (ZMod q))
    -- Length alignment and zip-sum verification follow the exact pattern of `countCNF_algNS_poly_over_char_div_m`!
    have hexcl_blk_len : ∀ j : Fin n, (exclBlock j).length = (modQExclClauses q n j).length := by
      intro j; dsimp only [exclBlock, modQExclClauses]
      rw [List.length_flatMap, List.length_flatMap]
      refine congrArg List.sum (List.map_congr_left fun k₁ _ => ?_)
      have hfm : ∀ ks : List (Fin (q - 1)),
          (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none).length =
          (ks.filterMap fun k₂ => if k₁.val < k₂.val then
            some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _) else none).length := by
        intro ks; induction ks with
        | nil => rfl
        | cons k₂ r ihr =>
            simp only [List.filterMap_cons]
            by_cases h : k₁.val < k₂.val <;> simp only [h, ↓reduceIte, List.length_cons, ihr]
      exact hfm _
    have hrow_blk_len : ∀ i : Fin (2 * n),
        (rowBlock i).length = (modQRowClauses q n (rowSupport M i) (b i)).length := by
      intro i; simp [rowBlock, modQRowClauses, filtTuples]
    have hlen_excl : ((List.finRange n).flatMap exclBlock).length =
        (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q))).length := by
      rw [List.length_map, List.length_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun j _ => hexcl_blk_len j)
    have hlen_rows : ((List.finRange (2 * n)).flatMap rowBlock).length =
        (((List.finRange (2 * n)).flatMap fun i =>
          modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q))).length := by
      rw [List.length_map, List.length_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun i _ => hrow_blk_len i)
    have haxLen : axPolys.length = cnfPolys.length := by
      dsimp only [axPolys, cnfPolys]; rw [hdef]; dsimp only [modQLinearSystemCNF]
      rw [List.map_append, List.length_append, List.length_append, hlen_excl, hlen_rows]
    -- Zip-sum helper:
    have hfin_zip : ∀ {α : Type} [AddCommMonoid α]
        (f : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q) → α)
        (l₁ l₂ : List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q))) (hl : l₁.length = l₂.length),
        (∑ idx : Fin l₂.length, f (l₁[idx.val]'(by rw [hl]; exact idx.isLt)) l₂[idx.val]) =
        ((l₁.zip l₂).map fun p => f p.1 p.2).sum := by
      intro α _ f l₁ l₂ hl; induction l₁ generalizing l₂ with
      | nil => cases l₂ with | nil => simp | cons _ _ => simp at hl
      | cons a as ih =>
          cases l₂ with
          | nil => simp at hl
          | cons b bs =>
              simp only [List.length_cons] at hl ⊢
              rw [Fin.sum_univ_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
              congr 1; exact ih bs (by omega)
    have hsum_eq :
        (∑ idx : Fin cnfPolys.length,
          (axPolys[idx.val]'(by rw [haxLen]; exact idx.isLt)) * cnfPolys[idx.val]) +
        (∑ v : Fin ((q - 1) * n), (0 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) *
          (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 1 := by
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      rw [hfin_zip (· * ·) axPolys cnfPolys haxLen]
      have hzip_split :
          ((axPolys.zip cnfPolys).map fun p => p.1 * p.2).sum =
          ((((List.finRange n).flatMap exclBlock).zip
            (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
              fun p => p.1 * p.2).sum +
          ((((List.finRange (2 * n)).flatMap rowBlock).zip
            (((List.finRange (2 * n)).flatMap fun i =>
              modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
              fun p => p.1 * p.2).sum := by
        dsimp only [axPolys, cnfPolys]; rw [hdef]; dsimp only [modQLinearSystemCNF]
        rw [List.map_append, List.zip_append hlen_excl, List.map_append, List.sum_append]
      rw [hzip_split]
      -- Compute exclusion part = `∑ j, ∑ k₁, ∑ k₂, if k₁ < k₂ then exclMult j k₁ k₂ * (X_{j,k₁} * X_{j,k₂}) else 0`
      have hexcl_val :
          ((((List.finRange n).flatMap exclBlock).zip
            (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
              fun p => p.1 * p.2).sum =
          ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then
              exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0 := by
        have hfl : ∀ (js : List (Fin n)),
            (((js.flatMap exclBlock).zip
              ((js.flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
                fun p => p.1 * p.2).sum =
            (js.map fun j => ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0).sum := by
          intro js; induction js with
          | nil => rfl
          | cons j rest ih =>
              simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
              rw [List.zip_append (by rw [List.length_map]; exact hexcl_blk_len j),
                List.map_append, List.sum_append, ih]
              congr 1
              -- Evaluate single column `j`:
              dsimp only [exclBlock, modQExclClauses]
              have hk1 : ∀ (ks : List (Fin (q - 1))),
                  (((ks.flatMap fun k₁ => (List.finRange (q - 1)).filterMap fun k₂ =>
                      if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none).zip
                    ((ks.flatMap fun k₁ => (List.finRange (q - 1)).filterMap fun k₂ =>
                      if k₁.val < k₂.val then some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                      else none).map (clausePoly (ZMod q)))).map fun p => p.1 * p.2).sum =
                  (ks.map fun k₁ => ∑ k₂ : Fin (q - 1),
                    if k₁.val < k₂.val then
                      exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                    else 0).sum := by
                intro ks; induction ks with
                | nil => rfl
                | cons k₁ r ihr =>
                    have hlen_k : ((List.finRange (q - 1)).filterMap fun k₂ =>
                        if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none).length =
                      (((List.finRange (q - 1)).filterMap fun k₂ =>
                        if k₁.val < k₂.val then some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                        else none).map (clausePoly (ZMod q))).length := by
                      rw [List.length_map]
                      have hfm : ∀ ks' : List (Fin (q - 1)),
                          (ks'.filterMap fun k₂ => if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none).length =
                          (ks'.filterMap fun k₂ => if k₁.val < k₂.val then
                            some ([⟨modQVar q n j k₁, false⟩,
                              ⟨modQVar q n j k₂, false⟩] : Clause _) else none).length := by
                        intro ks'; induction ks' with
                        | nil => rfl
                        | cons k₂ r' ihr' =>
                            simp only [List.filterMap_cons]
                            by_cases h : k₁.val < k₂.val <;> simp only [h, ↓reduceIte, List.length_cons, ihr']
                      exact hfm _
                    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
                    rw [List.zip_append hlen_k, List.map_append, List.sum_append, ihr]
                    congr 1
                    have hk2 : ∀ (ks' : List (Fin (q - 1))),
                        (((ks'.filterMap fun k₂ => if k₁.val < k₂.val then some (exclMult j k₁ k₂) else none).zip
                          ((ks'.filterMap fun k₂ => if k₁.val < k₂.val then
                            some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                            else none).map (clausePoly (ZMod q)))).map fun p => p.1 * p.2).sum =
                        (ks'.map fun k₂ => if k₁.val < k₂.val then
                          exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                          else 0).sum := by
                      intro ks'; induction ks' with
                      | nil => rfl
                      | cons k₂ r' ihr' =>
                          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
                          by_cases h : k₁.val < k₂.val
                          · simp only [h, ↓reduceIte, List.map_cons, List.zip_cons_cons, List.sum_cons, ihr']
                            congr 1; simp [clausePoly, litPoly]
                          · simp only [h, ↓reduceIte, zero_add, ihr']
                    rw [hk2 (List.finRange (q - 1))]
                    have hfs : ∀ (xs : List (Fin (q - 1)))
                        (f : Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
                        xs.Nodup → (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
                      intro xs f hnd; induction xs with
                      | nil => simp
                      | cons a as iha =>
                          rw [List.nodup_cons] at hnd
                          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                            Finset.sum_insert (by simp [hnd.1]), iha hnd.2]
                    rw [hfs _ _ (List.nodup_finRange _)]
                    congr 1; ext x; simp [List.mem_finRange]
              rw [hk1 (List.finRange (q - 1))]
              have hfs : ∀ (xs : List (Fin (q - 1))) (f : Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
                  xs.Nodup → (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
                intro xs f hnd; induction xs with
                | nil => simp
                | cons a as iha =>
                    rw [List.nodup_cons] at hnd
                    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                      Finset.sum_insert (by simp [hnd.1]), iha hnd.2]
              rw [hfs _ _ (List.nodup_finRange _)]
              congr 1; ext x; simp [List.mem_finRange]
        rw [hfl (List.finRange n)]
        have hfs : ∀ (xs : List (Fin n)) (f : Fin n → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
            xs.Nodup → (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
          intro xs f hnd; induction xs with
          | nil => simp
          | cons a as iha =>
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                Finset.sum_insert (by simp [hnd.1]), iha hnd.2]
        rw [hfs _ _ (List.nodup_finRange _)]
        congr 1; ext x; simp [List.mem_finRange]
      -- Compute row part = `1 - exclPart`!
      have hrow_val :
          ((((List.finRange (2 * n)).flatMap rowBlock).zip
            (((List.finRange (2 * n)).flatMap fun i =>
              modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
              fun p => p.1 * p.2).sum =
          1 - ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then
              exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0 := by
        have hfl : ∀ (is : List (Fin (2 * n))),
            (((is.flatMap rowBlock).zip
              ((is.flatMap fun i => modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
                fun p => p.1 * p.2).sum =
            (is.map fun i => ((filtTuples i).map fun τ =>
              MvPolynomial.C (rowScalar i τ) *
                clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ)).sum).sum := by
          intro is; induction is with
          | nil => rfl
          | cons i rest ih =>
              simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
              rw [List.zip_append (by rw [hrow_blk_len i, List.length_map]),
                List.map_append, List.sum_append, ih]
              congr 1
              dsimp only [rowBlock, modQRowClauses]
              rw [List.map_map]
              have hzm : ∀ (ts : List (List (ZMod q))),
                  (((ts.map fun τ => MvPolynomial.C (rowScalar i τ)).zip
                    (ts.map (clausePoly (ZMod q) ∘ forbidModQTupleClause q n (rowSupport M i)))).map
                      fun p => p.1 * p.2) =
                  ts.map fun τ => MvPolynomial.C (rowScalar i τ) *
                    clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) := by
                intro ts; induction ts with
                | nil => rfl
                | cons t ts' iht => simp [iht]
              exact congrArg List.sum (hzm (filtTuples i))
        rw [hfl (List.finRange (2 * n))]
        -- Rewrite each row `i` using `htuple_err` and `htuple_moments`:
        have hrow_i : ∀ i : Fin (2 * n),
            ((filtTuples i).map fun τ =>
              MvPolynomial.C (rowScalar i τ) *
                clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ)).sum =
            MvPolynomial.C (-(u i)) * (((rowSupport M i).map colLinPoly).sum - MvPolynomial.C (b i)) +
            ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                ((filtTuples i).map fun τ =>
                  MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂).sum *
                  (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0 := by
          intro i
          have hterm : ∀ τ : List (ZMod q),
              MvPolynomial.C (rowScalar i τ) *
                clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) =
              MvPolynomial.C (rowScalar i τ) * tupleProdLin (rowSupport M i) τ +
              ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                if k₁.val < k₂.val then
                  (MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂) *
                    (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                else 0 := by
            intro τ
            have he := htuple_err (rowSupport M i) τ
            have hcl : clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) =
                tupleProdLin (rowSupport M i) τ +
                ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                  if k₁.val < k₂.val then
                    tupleErrCoeff (rowSupport M i) τ j k₁ k₂ *
                      (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                  else 0 := by linear_combination he
            rw [hcl, mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
            by_cases hk : k₁.val < k₂.val
            · simp only [hk, ↓reduceIte, mul_assoc]
            · simp only [hk, ↓reduceIte, mul_zero]
          rw [List.map_congr_left fun τ _ => hterm τ]
          have hadd_l : ∀ (ts : List (List (ZMod q)))
              (f g : List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
              (ts.map fun τ => f τ + g τ).sum = (ts.map f).sum + (ts.map g).sum := by
            intro ts f g; induction ts with
            | nil => simp
            | cons t ts' ih => simp only [List.map_cons, List.sum_cons, ih]; abel
          rw [hadd_l]
          congr 1
          · -- Linear part: `∑_{τ ∈ filtTuples i} C (-(u i)*(τ.sum - b i)) * tupleProdLin`
            have hfilt_drop : ∀ xs : List (List (ZMod q)),
                ((xs.filter fun τ => decide (τ.sum ≠ b i)).map fun τ =>
                  MvPolynomial.C (rowScalar i τ) * tupleProdLin (rowSupport M i) τ).sum =
                (xs.map fun τ => MvPolynomial.C (rowScalar i τ) * tupleProdLin (rowSupport M i) τ).sum := by
              intro xs; induction xs with
              | nil => rfl
              | cons τ τs ih =>
                  rw [List.filter_cons]
                  by_cases hne : τ.sum ≠ b i
                  · have hd : decide (τ.sum ≠ b i) = true := decide_eq_true hne
                    rw [hd]
                    simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
                  · have heq : τ.sum = b i := Classical.not_not.mp hne
                    have hd : decide (τ.sum ≠ b i) = false := decide_eq_false hne
                    rw [hd]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih,
                      rowScalar, heq, sub_self, mul_zero, map_zero, zero_mul, zero_add]
            dsimp only [filtTuples]
            rw [hfilt_drop]
            have hpull : ∀ xs : List (List (ZMod q)),
                (xs.map fun τ => MvPolynomial.C (rowScalar i τ) * tupleProdLin (rowSupport M i) τ).sum =
                MvPolynomial.C (-(u i)) *
                  ((xs.map fun τ => MvPolynomial.C τ.sum * tupleProdLin (rowSupport M i) τ).sum -
                    MvPolynomial.C (b i) * (xs.map (tupleProdLin (rowSupport M i))).sum) := by
              intro xs; induction xs with
              | nil => simp
              | cons τ τs ih =>
                  simp only [List.map_cons, List.sum_cons, ih]
                  dsimp only [rowScalar]
                  rw [map_mul, map_sub]
                  exact ring_row_scalar _ _ _ _ _ _
            rw [hpull, (htuple_moments (rowSupport M i)).1, (htuple_moments (rowSupport M i)).2, mul_one]
          · -- Swap list sum over `filtTuples i` inside finite sums over `j, k₁, k₂`:
            have hswap : ∀ (ts : List (List (ZMod q))),
                (ts.map fun τ => ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                  if k₁.val < k₂.val then
                    (MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂) *
                      (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                  else 0).sum =
                ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                  if k₁.val < k₂.val then
                    (ts.map fun τ => MvPolynomial.C (rowScalar i τ) *
                      tupleErrCoeff (rowSupport M i) τ j k₁ k₂).sum *
                      (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                  else 0 := by
              intro ts; induction ts with
              | nil => simp
              | cons τ τs ih =>
                  simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₁ _ =>
                    Finset.sum_congr rfl fun k₂ _ => ?_
                  split_ifs
                  · rw [add_mul]
                  · rw [add_zero]
            exact hswap (filtTuples i)
        rw [List.map_congr_left fun i _ => hrow_i i]
        have hadd_i : ∀ (is : List (Fin (2 * n)))
            (f g : Fin (2 * n) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
            (is.map fun i => f i + g i).sum = (is.map f).sum + (is.map g).sum := by
          intro is f g; induction is with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; abel
        rw [hadd_i]
        -- Linear sum across rows equals `1` (by `Mᵀ u = 0` and `⟨u, b⟩ = 1`):
        have hlin_one : ((List.finRange (2 * n)).map fun i =>
            MvPolynomial.C (-(u i)) * (((rowSupport M i).map colLinPoly).sum - MvPolynomial.C (b i))).sum = 1 := by
          have hfs : ∀ (xs : List (Fin (2 * n))) (f : Fin (2 * n) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
              xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
            intro xs f hnd; induction xs with
            | nil => simp
            | cons a as ih =>
                rw [List.nodup_cons] at hnd
                rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                  Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
          rw [hfs _ _ (List.nodup_finRange _)]
          have huniv : (List.finRange (2 * n)).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
          rw [huniv]
          have hrow_fin : ∀ i : Fin (2 * n),
              ((rowSupport M i).map colLinPoly).sum = ∑ j : Fin n, if M i j then colLinPoly j else 0 := by
            intro i
            have hnd : (rowSupport M i).Nodup := (List.nodup_finRange n).filter _
            have h1 : ∀ (xs : List (Fin n)), xs.Nodup → (xs.map colLinPoly).sum = ∑ j ∈ xs.toFinset, colLinPoly j := by
              intro xs h; induction xs with
              | nil => simp
              | cons a as ih =>
                  rw [List.nodup_cons] at h
                  rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                    Finset.sum_insert (by simp [h.1]), ih h.2]
            rw [h1 _ hnd, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp [rowSupport, List.mem_filter, List.mem_finRange]
          simp_rw [hrow_fin, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcol_zero : (∑ j : Fin n, ∑ i : Fin (2 * n),
              MvPolynomial.C (-(u i)) * if M i j then colLinPoly j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hfac : (∑ i : Fin (2 * n), MvPolynomial.C (-(u i)) * if M i j then colLinPoly j else 0) =
                MvPolynomial.C (-(zmodMatT M u j)) * colLinPoly j := by
              dsimp only [zmodMatT]
              rw [map_neg, map_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              cases M i j <;> simp [map_neg]
            rw [hfac, congrFun hker j, Pi.zero_apply, neg_zero, map_zero, zero_mul]
          have hconst_one : -(∑ i : Fin (2 * n),
              (MvPolynomial.C (-(u i)) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) *
                MvPolynomial.C (b i)) = 1 := by
            have hinner : (∑ i : Fin (2 * n), u i * b i) = 1 := by
              have h1 := hrhs; dsimp only [zmodInner] at h1
              have h2 : ∀ (xs : List (Fin (2 * n))) (f : Fin (2 * n) → ZMod q),
                  xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
                intro xs f hnd; induction xs with
                | nil => simp
                | cons a as ih =>
                    rw [List.nodup_cons] at hnd
                    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                      Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
              rw [h2 _ _ (List.nodup_finRange _)] at h1
              simpa [List.mem_finRange] using h1
            have hrew : -(∑ i : Fin (2 * n),
                (MvPolynomial.C (-(u i)) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) *
                  MvPolynomial.C (b i)) =
                MvPolynomial.C (∑ i : Fin (2 * n), u i * b i) := by
              rw [map_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [← map_mul, neg_mul, map_neg, neg_neg]
            rw [hrew, hinner, map_one]
          rw [hcol_zero, zero_sub, hconst_one]
        -- Error sum across rows equals `-exclPart`:
        have herr_neg :
            ((List.finRange (2 * n)).map fun i =>
              ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                if k₁.val < k₂.val then
                  ((filtTuples i).map fun τ =>
                    MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂).sum *
                    (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                else 0).sum =
            -(∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                exclMult j k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0) := by
          have hswap : ∀ (is : List (Fin (2 * n))),
              (is.map fun i => ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                if k₁.val < k₂.val then
                  ((filtTuples i).map fun τ =>
                    MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂).sum *
                    (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                else 0).sum =
              -(∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
                if k₁.val < k₂.val then
                  (is.map fun i => ((filtTuples i).map fun τ =>
                    -(MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂)).sum).sum *
                    (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                else 0) := by
            intro is; induction is with
            | nil => simp
            | cons i rest ih =>
                have hneg_l : ∀ (ts : List (List (ZMod q)))
                    (f : List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
                    (ts.map fun τ => -(f τ)).sum = -(ts.map f).sum := by
                  intro ts f; induction ts with
                  | nil => simp
                  | cons t ts' iht => simp only [List.map_cons, List.sum_cons, iht]; ring
                simp only [List.map_cons, List.sum_cons, ih]
                rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                split_ifs
                · rw [hneg_l]; ring
                · simp
          exact hswap (List.finRange (2 * n))
        rw [hlin_one, herr_neg, sub_eq_add_neg]
      rw [hexcl_val, hrow_val]; ring
    let π : AlgNSRefutation (ZMod q) cnfPolys := ⟨axPolys, haxLen, fun _ => 0, hsum_eq⟩
    refine ⟨π, ?_⟩
    -- Polynomial monomial-size bound `≤ C_q * (n + 2) ^ 2`:
    dsimp only [AlgNSRefutation.size, π]
    have hbool0 : (∑ i : Fin ((q - 1) * n), polySize (0 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) * 2) = 0 := by
      simp [polySize]
    rw [hbool0, add_zero, hfin_zip (fun p f => polySize p * polySize f) axPolys cnfPolys haxLen]
    have hsz_split :
        ((axPolys.zip cnfPolys).map fun p => polySize p.1 * polySize p.2).sum =
        ((((List.finRange n).flatMap exclBlock).zip
          (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2).sum +
        ((((List.finRange (2 * n)).flatMap rowBlock).zip
          (((List.finRange (2 * n)).flatMap fun i =>
            modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2).sum := by
      dsimp only [axPolys, cnfPolys]; rw [hdef]; dsimp only [modQLinearSystemCNF]
      rw [List.map_append, List.zip_append hlen_excl, List.map_append, List.sum_append]
    rw [hsz_split]
    have hrow8 : ∀ i : Fin (2 * n), (rowSupport M i).length ≤ 8 := fun i => by
      by_cases hn8 : 8 ≤ n
      · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
      · exact le_trans (le_trans (List.length_filter_le _ _) (le_of_eq List.length_finRange)) (by omega)
    have hpoly_lsum : ∀ ps : List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q)),
        polySize ps.sum ≤ (ps.map polySize).sum := by
      intro ps; induction ps with
      | nil => simp [polySize]
      | cons p ps ih =>
          rw [List.sum_cons, List.map_cons, List.sum_cons]
          exact le_trans (polySize_add_le p ps.sum) (Nat.add_le_add_left ih _)
    have hexcl_sz_bound : ∀ j k₁ k₂,
        polySize (exclMult j k₁ k₂) ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) := by
      intro j k₁ k₂
      dsimp only [exclMult]
      refine le_trans (hpoly_lsum _) ?_
      have hper_i : ∀ x ∈ (List.finRange (2 * n)).map (fun i => polySize ((filtTuples i).map fun τ =>
          -(MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂)).sum),
          x ≤ q ^ 8 * (8 * (q * 2 ^ q) ^ 8) := by
        intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        refine le_trans (hpoly_lsum _) ?_
        have hper_t : ∀ y ∈ ((filtTuples i).map fun τ =>
            polySize (-(MvPolynomial.C (rowScalar i τ) * tupleErrCoeff (rowSupport M i) τ j k₁ k₂))),
            y ≤ 8 * (q * 2 ^ q) ^ 8 := by
          intro y hy; obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hy
          rw [polySize_neg]
          refine le_trans (polySize_mul_le _ _) ?_
          have h1 := polySize_C_le (R := ZMod q) (n := (q - 1) * n) (rowScalar i τ)
          have h2 := hsz_err (rowSupport M i) τ j k₁ k₂
          have h3 : (rowSupport M i).length * (q * 2 ^ q) ^ (rowSupport M i).length ≤ 8 * (q * 2 ^ q) ^ 8 :=
            Nat.mul_le_mul (hrow8 i) (Nat.pow_le_pow_right (by positivity) (hrow8 i))
          calc polySize (MvPolynomial.C (rowScalar i τ) : MvPolynomial _ (ZMod q)) * _
              ≤ 1 * (8 * (q * 2 ^ q) ^ 8) := Nat.mul_le_mul h1 (le_trans h2 h3)
            _ = 8 * (q * 2 ^ q) ^ 8 := Nat.one_mul _
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hsum_t := List.sum_le_length_nsmul _ (8 * (q * 2 ^ q) ^ 8) hper_t
        rw [List.length_map, smul_eq_mul] at hsum_t
        have hflen : (filtTuples i).length ≤ q ^ 8 := by
          dsimp only [filtTuples]
          refine le_trans (List.length_filter_le _ _) ?_
          rw [allZModQTuples_length]; exact Nat.pow_le_pow_right (by omega) (hrow8 i)
        exact le_trans hsum_t (Nat.mul_le_mul_right _ hflen)
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hsum_i := List.sum_le_length_nsmul _ (q ^ 8 * (8 * (q * 2 ^ q) ^ 8)) hper_i
      rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum_i
      exact le_trans hsum_i (Nat.le_of_eq (by ring))
    -- Bound exclusion zip-sum: every entry has `polySize p₁ ≤ 2 * n * q^8 * 8 * (q * 2^q)^8` and `polySize p₂ ≤ 4`:
    have hexcl_zip_bd :
        ((((List.finRange n).flatMap exclBlock).zip
          (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2).sum ≤
        n * q ^ 2 * (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) := by
      have hmem_bd : ∀ x ∈ ((((List.finRange n).flatMap exclBlock).zip
          (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2),
          x ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4 := by
        intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
        have hp1 := List.of_mem_zip hzip |>.1
        have hp2 := List.of_mem_zip hzip |>.2
        obtain ⟨j, _, hj1⟩ := List.mem_flatMap.mp hp1
        dsimp only [exclBlock] at hj1
        obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp hj1
        obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
        have h1 : polySize p₁ ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) := by
          by_cases hlt : k₁.val < k₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2; exact hexcl_sz_bound j k₁ k₂
          · simp [hlt] at hk2
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hp2
        obtain ⟨j', _, hj2⟩ := List.mem_flatMap.mp hcl
        dsimp only [modQExclClauses] at hj2
        obtain ⟨a₁, _, ha1⟩ := List.mem_flatMap.mp hj2
        obtain ⟨a₂, _, ha2⟩ := List.mem_filterMap.mp ha1
        have h2 : polySize (clausePoly (ZMod q) cl) ≤ 4 := by
          by_cases hlt : a₁.val < a₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at ha2; subst ha2
            exact le_trans (polySize_clausePoly_le (ZMod q) _) (by norm_num)
          · simp [hlt] at ha2
        exact Nat.mul_le_mul h1 h2
      have hsum := List.sum_le_length_nsmul _ (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) hmem_bd
      rw [List.length_map, List.length_zip, hlen_excl, min_self, ← hlen_excl, smul_eq_mul] at hsum
      have hlen_le : ((List.finRange n).flatMap exclBlock).length ≤ n * q ^ 2 := by
        rw [List.length_flatMap]
        have hper : ∀ y ∈ (List.finRange n).map (fun j => (exclBlock j).length), y ≤ q ^ 2 := by
          intro y hy; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          rw [hexcl_blk_len j]; dsimp only [modQExclClauses]; rw [List.length_flatMap]
          have h1 : ∀ z ∈ (List.finRange (q - 1)).map (fun k₁ =>
              ((List.finRange (q - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                else none).length), z ≤ q := by
            intro z hz; obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hz
            exact le_trans (List.length_filterMap_le _ _) (by simp)
          have hs := List.sum_le_length_nsmul _ q h1
          rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
          calc _ ≤ (q - 1) * q := hs
            _ ≤ q * q := Nat.mul_le_mul_right q (Nat.sub_le q 1)
            _ = q ^ 2 := (Nat.pow_two q).symm
        have hs := List.sum_le_length_nsmul _ (q ^ 2) hper
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
        exact hs
      exact le_trans hsum (Nat.mul_le_mul_right _ hlen_le)
    -- Bound row zip-sum: every entry has `polySize (C _) ≤ 1` and `polySize (clausePoly c) ≤ 2 ^ (8 * q)`:
    have hrow_zip_bd :
        ((((List.finRange (2 * n)).flatMap rowBlock).zip
          (((List.finRange (2 * n)).flatMap fun i =>
            modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2).sum ≤
        2 * n * q ^ 8 * 2 ^ (8 * q) := by
      have hmem_bd : ∀ x ∈ ((((List.finRange (2 * n)).flatMap rowBlock).zip
          (((List.finRange (2 * n)).flatMap fun i =>
            modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
            fun p => polySize p.1 * polySize p.2),
          x ≤ 2 ^ (8 * q) := by
        intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
        have hp1 := List.of_mem_zip hzip |>.1
        have hp2 := List.of_mem_zip hzip |>.2
        obtain ⟨i, _, hi1⟩ := List.mem_flatMap.mp hp1
        obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hi1
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hp2
        have hcl_mem : cl ∈ expanderModQCNF q n := by
          rw [hdef]; exact List.mem_append_right _ hcl
        have hcl_len := (expanderModQCNF_props q n).1 cl hcl_mem
        have h1 := polySize_C_le (R := ZMod q) (n := (q - 1) * n) (rowScalar i τ)
        have h2 : polySize (clausePoly (ZMod q) cl) ≤ 2 ^ (8 * q) :=
          le_trans (polySize_clausePoly_le (ZMod q) cl)
            (Nat.pow_le_pow_right (by decide) (le_trans hcl_len (Nat.mul_le_mul_left 8 (Nat.sub_le q 1))))
        calc _ ≤ 1 * 2 ^ (8 * q) := Nat.mul_le_mul h1 h2
          _ = 2 ^ (8 * q) := Nat.one_mul _
      have hsum := List.sum_le_length_nsmul _ (2 ^ (8 * q)) hmem_bd
      rw [List.length_map, List.length_zip, hlen_rows, min_self, ← hlen_rows, smul_eq_mul] at hsum
      have hlen_le : ((List.finRange (2 * n)).flatMap rowBlock).length ≤ 2 * n * q ^ 8 := by
        rw [List.length_flatMap]
        have hper : ∀ y ∈ (List.finRange (2 * n)).map (fun i => (rowBlock i).length), y ≤ q ^ 8 := by
          intro y hy; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
          dsimp only [rowBlock, filtTuples]; rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by
            rw [allZModQTuples_length]; exact Nat.pow_le_pow_right (by omega) (hrow8 i))
        have hs := List.sum_le_length_nsmul _ (q ^ 8) hper
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
        exact hs
      exact le_trans hsum (Nat.mul_le_mul_right _ hlen_le)
    -- Combine into `≤ C_q * (n + 2) ^ 2`:
    have hn_sq : n ≤ (n + 2) ^ 2 := by nlinarith
    have hn2_sq : n * n ≤ (n + 2) ^ 2 := by nlinarith
    have hcoeff1 : q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) + 2 * q ^ 8 * 2 ^ (8 * q) + 1 ≤ C_q := by
      have hpow_mul : (q * 2 ^ q) ^ 8 = q ^ 8 * 2 ^ (8 * q) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q 8]
      have h64 : q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) = 64 * q ^ 18 * 2 ^ (8 * q) := by
        rw [hpow_mul]; ring
      have h2pow : 2 ^ (8 * q) * 16 = 2 ^ (8 * q + 4) := by
        rw [Nat.pow_add, show (16 : Nat) = 2 ^ 4 by decide]
      have hq18 : 64 * q ^ 18 + 2 * q ^ 8 ≤ (q + 4) ^ 24 * 16 := by
        have hq8_le : q ^ 8 ≤ q ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
        have hsum_le : 64 * q ^ 18 + 2 * q ^ 8 ≤ 66 * q ^ 18 := by
          calc 64 * q ^ 18 + 2 * q ^ 8
              ≤ 64 * q ^ 18 + 2 * q ^ 18 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hq8_le) _
            _ = 66 * q ^ 18 := by rw [← Nat.add_mul]
        have hq4 : 4 ^ 2 ≤ (q + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h16_le : 16 ≤ (q + 4) ^ 2 := le_trans (by decide) hq4
        have hq20 : q ^ 18 * 16 ≤ (q + 4) ^ 24 := by
          calc q ^ 18 * 16
              ≤ (q + 4) ^ 18 * (q + 4) ^ 2 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 18) h16_le
            _ = (q + 4) ^ 20 := by rw [← Nat.pow_add]
            _ ≤ (q + 4) ^ 24 := Nat.pow_le_pow_right (by omega) (by decide)
        have h66_le : 66 * q ^ 18 ≤ (q + 4) ^ 24 * 16 := by
          calc 66 * q ^ 18
              ≤ 256 * q ^ 18 := Nat.mul_le_mul_right _ (by decide)
            _ = (q ^ 18 * 16) * 16 := by ring
            _ ≤ (q + 4) ^ 24 * 16 := Nat.mul_le_mul_right 16 hq20
        exact le_trans hsum_le h66_le
      dsimp only [C_q]
      rw [h64]
      calc 64 * q ^ 18 * 2 ^ (8 * q) + 2 * q ^ 8 * 2 ^ (8 * q) + 1
          = (64 * q ^ 18 + 2 * q ^ 8) * 2 ^ (8 * q) + 1 := by ring
        _ ≤ ((q + 4) ^ 24 * 16) * 2 ^ (8 * q) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hq18) 1
        _ = (q + 4) ^ 24 * (2 ^ (8 * q) * 16) + 1 := by ring
        _ = (q + 4) ^ 24 * 2 ^ (8 * q + 4) + 1 := by rw [h2pow]
        _ ≤ (q + 4) ^ 24 * 2 ^ (8 * q + 4) + 100 := Nat.add_le_add_left (by decide) _
    have hexcl_row_le := Nat.add_le_add_right (Nat.add_le_add hexcl_zip_bd hrow_zip_bd) 1
    calc _ ≤ n * q ^ 2 * (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) +
            2 * n * q ^ 8 * 2 ^ (8 * q) + 1 := hexcl_row_le
      _ = (q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4)) * (n * n) +
          (2 * q ^ 8 * 2 ^ (8 * q)) * n + 1 := by ring
      _ ≤ (q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4)) * (n + 2) ^ 2 +
          (2 * q ^ 8 * 2 ^ (8 * q)) * (n + 2) ^ 2 + 1 * (n + 2) ^ 2 := by
            have h1_sq : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
            exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn2_sq)
              (Nat.mul_le_mul_left _ hn_sq)) (by omega)
      _ = (q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) + 2 * q ^ 8 * 2 ^ (8 * q) + 1) * (n + 2) ^ 2 := by ring
      _ ≤ C_q * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hcoeff1

/-- **Arbitrary-Prime Expander `Mod_q` `PC_F` & `PCR_F` Degree & Exponential Size Lower Bounds
(`expanderModQCNF_pcr_exp_lb`):**
for EVERY prime `q` and EVERY field `F` with `(q : F) ≠ 0`, there exists a constant `C_lb ≥ 1`
such that for all `n ≥ C_lb`:
1. Every `π : PCRProof F (expanderModQCNF q n)` has `n / C_lb < π.deg` and `2 ^ (n / C_lb) ≤ π.size`;
2. Every `π : PCProof F ((expanderModQCNF q n).map (clausePoly F))` has `n / C_lb < π.deg`. -/
theorem expanderModQCNF_pcr_exp_lb (q : Nat) [Fact q.Prime] (F : Type) [Field F]
    (hqF : (q : F) ≠ 0) :
    ∃ C_lb : Nat, 1 ≤ C_lb ∧ ∀ n : Nat, C_lb ≤ n →
      (∀ π : PCRProof F (expanderModQCNF q n), n / C_lb < π.deg ∧ 2 ^ (n / C_lb) ≤ π.size) ∧
      (∀ π : PCProof F ((expanderModQCNF q n).map (clausePoly F)), n / C_lb < π.deg) := by
  have hqPrime : q.Prime := Fact.out
  have hq2 : 2 ≤ q := hqPrime.two_le
  let K_alg := AlgebraicClosure F
  obtain ⟨ω, hω, hω1⟩ := exists_qth_root_of_unity_field hqPrime hqF
  have hqK : (q : K_alg) ≠ 0 := by
    intro h0; exact hqF ((RingHom.injective (algebraMap F K_alg)) (by simpa using h0))
  -- Choose large enough threshold `C_lb` so `((n / 604) / 3 - (8 * q + 2)) ^ 2 / (8 * q * n) ≥ n / C_lb`:
  let C_lb := 2000000000 * q ^ 2
  have hClb1 : 1 ≤ C_lb := Nat.succ_le_of_lt (by dsimp only [C_lb]; positivity)
  refine ⟨C_lb, hClb1, fun n hn => ?_⟩
  have hn8 : 8 ≤ n := by
    have : 2000000000 * 4 ≤ C_lb := by dsimp only [C_lb]; nlinarith
    omega
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderModQCNF q n = modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1) := by
    simp [expanderModQCNF, hn0]
  let M := explicitExpanderMat n
  let b := expanderModQRHS q n 1
  have hexp : IsBoundaryExpander M (n / 604) 2 := explicitExpanderMat_boundary_expander n hn8
  have hwt8 : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n hn8
  let K_par := (n / 604) / 3
  let D_Z := K_par - 2
  have hK17 : 17 ≤ K_par := by
    have : 2000000000 * 4 ≤ n := by
      have : 2000000000 * 4 ≤ C_lb := by dsimp only [C_lb]; nlinarith
      omega
    dsimp only [K_par]; omega
  -- Generator map `gen w := modQIdemp ω (modQColOf q n hq2 w) (modQValOf q n w)`:
  let gen : Fin ((q - 1) * n) → ZModGroupAlg K_alg q n :=
    fun w => modQIdemp ω (modQColOf q n hq2 w) (modQValOf q n w)
  let genCoeffs : Fin ((q - 1) * n) → ZMod q → K_alg :=
    fun w s => (q : K_alg)⁻¹ * rootPow ω (-(s * modQValOf q n w))
  have hgen_decomp : ∀ w : Fin ((q - 1) * n),
      gen w = ∑ s : ZMod q, genCoeffs w s • ZModGroupAlg.basis (zmodUnitVec (modQColOf q n hq2 w) s) := by
    intro w; dsimp only [gen, genCoeffs, modQIdemp]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
  have hgen_idemp : ∀ w : Fin ((q - 1) * n), gen w ^ 2 = gen w := fun w => by
    dsimp only [gen]; rw [sq, modQIdemp_mul hω hω1 hqK]; simp only [↓reduceIte]
  have hgen_var : ∀ (j : Fin n) (k : Fin (q - 1)),
      gen (modQVar q n j k) = modQIdemp ω j ((k.val + 1 : Nat) : ZMod q) := by
    intro j k
    have hq1_pos : 0 < q - 1 := by omega
    have hcol : modQColOf q n hq2 (modQVar q n j k) = j := by
      apply Fin.ext; dsimp only [modQColOf, modQVar]
      rw [Nat.mul_comm j.val (q - 1), Nat.mul_add_div hq1_pos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
    have hval : modQValOf q n (modQVar q n j k) = ((k.val + 1 : Nat) : ZMod q) := by
      dsimp only [modQValOf, modQVar]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    dsimp only [gen]; rw [hcol, hval]
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp (algebraMap F K_alg)) gen
  -- Evaluate `forbidModQStateLits`: maps to `modQIdemp ω j t`!
  have hΦ_state : ∀ (j : Fin n) (t : ZMod q),
      Φ (clausePoly F (forbidModQStateLits q n j t)) = modQIdemp ω j t := by
    intro j t
    dsimp only [forbidModQStateLits]
    split_ifs with ht
    · subst ht
      have hprod : Φ (clausePoly F ((List.finRange (q - 1)).map fun k => ⟨modQVar q n j k, true⟩)) =
          ∏ k : Fin (q - 1), (1 - modQIdemp ω j ((k.val + 1 : Nat) : ZMod q)) := by
        have hlist : ∀ (ks : List (Fin (q - 1))), ks.Nodup →
            Φ (clausePoly F (ks.map fun k => ⟨modQVar q n j k, true⟩)) =
            ∏ k ∈ ks.toFinset, (1 - modQIdemp ω j ((k.val + 1 : Nat) : ZMod q)) := by
          intro ks hnd; induction ks with
          | nil => simp [clausePoly]
          | cons k rest ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, clausePoly, List.prod_cons, map_mul, litPoly, ↓reduceIte,
                map_sub, map_one, Φ, MvPolynomial.eval₂Hom_X', hgen_var j k]
              rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd.1])]
              congr 1; exact ih hnd.2
        rw [hlist _ (List.nodup_finRange _)]
        congr 1; ext k; simp [List.mem_finRange]
      rw [hprod]
      let nzSet : Finset (ZMod q) := Finset.univ.erase 0
      have heq_prod : (∏ k : Fin (q - 1), (1 - modQIdemp ω j ((k.val + 1 : Nat) : ZMod q))) =
          ∏ a ∈ nzSet, (1 - modQIdemp ω j a) := by
        refine Finset.prod_bij (fun k _ => ((k.val + 1 : Nat) : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h0; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) q).mp h0
          have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
        · intro k₁ _ k₂ _ heq
          have hv1 : ((k₁.val + 1 : Nat) : ZMod q).val = k₁.val + 1 := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((k₂.val + 1 : Nat) : ZMod q).val = k₂.val + 1 := ZMod.val_natCast_of_lt (by omega)
          have := congrArg ZMod.val heq; rw [hv1, hv2] at this; exact Fin.ext (by omega)
        · intro a ha
          have ha_nz : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha_nz ((ZMod.val_eq_zero a).mp h0))
          have ha_lt : a.val < q := ZMod.val_lt a
          refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          have : (a.val - 1) + 1 = a.val := by omega
          rw [this, ZMod.natCast_zmod_val]
      rw [heq_prod, prod_one_sub_modQIdemp hω hω1 hqK j nzSet]
      have hsdiff : (Finset.univ : Finset (ZMod q)) \ nzSet = {0} := by
        ext a; simp [nzSet]
      rw [hsdiff, Finset.sum_singleton]
    · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        litPoly, Bool.false_eq_true, ↓reduceIte, Φ, MvPolynomial.eval₂Hom_X', hgen_var]
      have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
      have : (t.val - 1) + 1 = t.val := by omega
      rw [this, ZMod.natCast_zmod_val]
  -- Verify `cosetROp (Φ ax) = 0` for every `ax ∈ (modQLinearSystemCNF q M b).map (clausePoly F)`:
  have hax_zero : ∀ ax ∈ (modQLinearSystemCNF q M b).map (clausePoly F),
      cosetROp M b (rootPow ω) K_par (Φ ax) = 0 := by
    intro ax hax
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hax
    dsimp only [modQLinearSystemCNF] at hcl
    rcases List.mem_append.mp hcl with hex | hrow
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hex
      dsimp only [modQExclClauses] at hj
      obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp hj
      obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
      by_cases hlt : k₁.val < k₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2
        have hne : ((k₁.val + 1 : Nat) : ZMod q) ≠ ((k₂.val + 1 : Nat) : ZMod q) := by
          intro heq
          have hv1 : ((k₁.val + 1 : Nat) : ZMod q).val = k₁.val + 1 := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((k₂.val + 1 : Nat) : ZMod q).val = k₂.val + 1 := ZMod.val_natCast_of_lt (by omega)
          have := congrArg ZMod.val heq; rw [hv1, hv2] at this; omega
        have h0 : Φ (clausePoly F [⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩]) = 0 := by
          simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, Φ, MvPolynomial.eval₂Hom_X',
            hgen_var, modQIdemp_mul hω hω1 hqK, hne, ↓reduceIte]
        rw [h0, cosetROp_zero]
      · simp [hlt] at hk2
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hrow
      dsimp only [modQRowClauses] at hi
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hi
      have ⟨hτ_mem, hτ_ne⟩ := List.mem_filter.mp hτ
      have hτ_sum_ne : τ.sum ≠ b i := of_decide_eq_true hτ_ne
      have hτ_len : τ.length = (rowSupport M i).length := by
        have hlen_all : ∀ k (ts : List (ZMod q)), ts ∈ allZModQTuples q k → ts.length = k := by
          intro k; induction k with
          | zero => intro ts h; rw [allZModQTuples, List.mem_singleton] at h; subst h; rfl
          | succ k ih =>
              intro ts h; obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
              obtain ⟨ts', hts', rfl⟩ := List.mem_map.mp ha
              simp [ih ts' hts']
        exact hlen_all _ τ hτ_mem
      let g := Φ (clausePoly F (forbidModQTupleClause q n (rowSupport M i) τ))
      -- Weight `≤ 8` and eigen-equation `basis (rowZModVec M i 1) * g = ω^{τ.sum} • g`:
      have hg_props : ∀ (vs : List (Fin n)) (ts : List (ZMod q)), vs.Nodup → ts.length = vs.length →
          ZModGroupAlg.algSupportWtLe vs.length (Φ (clausePoly F (forbidModQTupleClause q n vs ts))) ∧
          ZModGroupAlg.basis (fun j => if j ∈ vs then (1 : ZMod q) else 0) *
            Φ (clausePoly F (forbidModQTupleClause q n vs ts)) =
            rootPow ω ts.sum • Φ (clausePoly F (forbidModQTupleClause q n vs ts)) := by
        intro vs; induction vs with
        | nil =>
            intro ts _ hlen; cases ts with
            | nil =>
                refine ⟨by simp [forbidModQTupleClause, clausePoly, ZModGroupAlg.algSupportWtLe_one], ?_⟩
                have hz : (fun _ : Fin n => (0 : ZMod q)) = 0 := rfl
                simp [forbidModQTupleClause, clausePoly, hz, ZModGroupAlg.basis_zero, rootPow_zero]
            | cons _ _ => simp at hlen
        | cons j js ih =>
            intro ts hnd hlen; cases ts with
            | nil => simp at hlen
            | cons t ts' =>
                rw [List.nodup_cons] at hnd
                obtain ⟨ihw, ihe⟩ := ih ts' hnd.2 (by simpa using hlen)
                have hΦ_cons : Φ (clausePoly F (forbidModQTupleClause q n (j :: js) (t :: ts'))) =
                    modQIdemp ω j t * Φ (clausePoly F (forbidModQTupleClause q n js ts')) := by
                  simp only [forbidModQTupleClause, clausePoly, List.map_append, List.prod_append, map_mul]
                  exact congrArg (· * _) (hΦ_state j t)
                rw [hΦ_cons]
                refine ⟨?_, ?_⟩
                · rw [List.length_cons, Nat.add_comm]
                  exact ZModGroupAlg.algSupportWtLe_mul (modQIdemp_wt_le_one ω j t) ihw
                · have hvec : (fun x : Fin n => if x ∈ j :: js then (1 : ZMod q) else 0) =
                      zmodUnitVec j 1 + (fun x : Fin n => if x ∈ js then (1 : ZMod q) else 0) := by
                    funext x; dsimp only [zmodUnitVec, Pi.add_apply]
                    by_cases hxj : x = j
                    · subst hxj; simp [hnd.1]
                    · simp [hxj]
                  rw [hvec, ← ZModGroupAlg.basis_mul_basis, List.sum_cons, rootPow_add hω]
                  calc (ZModGroupAlg.basis (zmodUnitVec j 1) *
                          ZModGroupAlg.basis (fun x => if x ∈ js then (1 : ZMod q) else 0)) *
                        (modQIdemp ω j t * Φ (clausePoly F (forbidModQTupleClause q n js ts')))
                      = (ZModGroupAlg.basis (zmodUnitVec j 1) * modQIdemp ω j t) *
                        (ZModGroupAlg.basis (fun x => if x ∈ js then (1 : ZMod q) else 0) *
                          Φ (clausePoly F (forbidModQTupleClause q n js ts'))) := by ring
                    _ = (rootPow ω (1 * t) • modQIdemp ω j t) *
                        (rootPow ω ts'.sum • Φ (clausePoly F (forbidModQTupleClause q n js ts'))) := by
                        rw [basis_unitVec_mul_modQIdemp hω, ihe]
                    _ = (rootPow ω t * rootPow ω ts'.sum) •
                        (modQIdemp ω j t * Φ (clausePoly F (forbidModQTupleClause q n js ts'))) := by
                        rw [one_mul, ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
      obtain ⟨hg_wt, hg_eig⟩ := hg_props (rowSupport M i) τ ((List.nodup_finRange n).filter _) hτ_len
      have hvec_row : (fun j : Fin n => if j ∈ rowSupport M i then (1 : ZMod q) else 0) = rowZModVec M i 1 := by
        funext j; simp [rowZModVec, rowSupport, List.mem_filter, List.mem_finRange]
      rw [hvec_row] at hg_eig
      have hshift := cosetROp_row_shift M hexp hwt8 b (rootPow_add hω) (by omega)
        (Nat.mul_div_le (n / 604) 3) (by omega : 8 + 8 < K_par) i 1
        (ZModGroupAlg.algSupportWtLe_mono (hwt8 i) hg_wt)
      rw [hg_eig, cosetROp_smul, one_mul] at hshift
      have hdiff : (rootPow ω τ.sum - rootPow ω (b i)) • cosetROp M b (rootPow ω) K_par g = 0 := by
        rw [sub_smul, hshift, sub_self]
      exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (rootPow_ne_of_ne hω hω1 hτ_sum_ne))
  -- Apply `pc_deg_lb_of_groupAlg_R`!
  have hpc_lb : ∀ π : PCProof F ((expanderModQCNF q n).map (clausePoly F)), D_Z < π.deg := by
    rw [hdef]; intro π
    exact pc_deg_lb_of_groupAlg_R M hexp b (rootPow_zero ω) (rootPow_add hω)
      (by omega) (Nat.mul_div_le (n / 604) 3) (by dsimp only [D_Z]; omega)
      (algebraMap F K_alg) gen (modQColOf q n hq2) genCoeffs hgen_decomp hgen_idemp hax_zero π
  have hpcr_lb : ∀ π : PCRProof F (expanderModQCNF q n), D_Z < π.deg := by
    intro π
    obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin ((q - 1) * n) => (0 : Fin 1)) π
    exact Nat.lt_of_lt_of_le (hpc_lb π') hdeg_le
  -- Check `n / C_lb < D_Z` and apply `IPS99` `pcr_degree_to_monomial_size_lb`:
  have hdiv_lt : n / C_lb < D_Z := by
    have hK_eq : K_par = n / 1812 := by dsimp only [K_par]; rw [Nat.div_div_eq_div_mul]
    have hC_ge : 1000000 ≤ C_lb := by dsimp only [C_lb]; nlinarith
    have h1 : n / C_lb ≤ n / 1000000 := Nat.div_le_div_left hC_ge (by decide)
    dsimp only [D_Z]; rw [hK_eq]
    have hn_big : 8000000000 ≤ n := by
      have : 8000000000 ≤ C_lb := by dsimp only [C_lb]; nlinarith
      omega
    omega
  have hmaxLen : cnfMaxLen (expanderModQCNF q n) ≤ 8 * (q - 1) := by
    have hgen : ∀ (cnf : CNF ((q - 1) * n)) (W : Nat), (∀ c ∈ cnf, c.length ≤ W) →
        cnfMaxLen cnf ≤ W := by
      intro cnf W hW; dsimp only [cnfMaxLen]
      have hf : ∀ (xs : List (Clause ((q - 1) * n))) (a : Nat), a ≤ W → (∀ c ∈ xs, c.length ≤ W) →
          xs.foldl (fun acc c => max acc c.length) a ≤ W := by
        intro xs; induction xs with
        | nil => intro a ha _; exact ha
        | cons c cs ih =>
            intro a ha hall
            exact ih (max a c.length) (max_le ha (hall c List.mem_cons_self))
              (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
      exact hf cnf 0 (Nat.zero_le W) hW
    exact hgen _ _ (expanderModQCNF_props q n).1
  refine ⟨fun π => ⟨lt_trans hdiv_lt (hpcr_lb π), ?_⟩, fun π => lt_trans hdiv_lt (hpc_lb π)⟩
  have hips := pcr_degree_to_monomial_size_lb (w := D_Z) (fun π' => le_of_lt (hpcr_lb π')) π
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hips
  -- Show `n / C_lb ≤ (D_Z - (cnfMaxLen + 1)) ^ 2 / (8 * ((q - 1) * n))`:
  have hK_eq : K_par = n / 1812 := by dsimp only [K_par]; rw [Nat.div_div_eq_div_mul]
  have hnum_ge : n / 4000 ≤ D_Z - (cnfMaxLen (expanderModQCNF q n) + 1) := by
    have hq_le : 8 * (q - 1) + 1 ≤ n / 4000 := by
      have h1 : 8 * q ≤ 2000000000 * q ^ 2 / 4000 := by
        have : 500000 * q ^ 2 ≤ 2000000000 * q ^ 2 / 4000 := by
          exact (Nat.le_div_iff_mul_le (by decide)).mpr (by ring_nf; exact le_refl _)
        have : 8 * q ≤ 500000 * q ^ 2 := by nlinarith
        omega
      have h2 : C_lb / 4000 ≤ n / 4000 := Nat.div_le_div_right hn
      dsimp only [C_lb] at h2
      omega
    dsimp only [D_Z]; rw [hK_eq]
    have hn_big : 8000000000 ≤ n := by
      have : 8000000000 ≤ C_lb := by dsimp only [C_lb]; nlinarith
      omega
    omega
  have hden_le : 8 * ((q - 1) * n) ≤ 8 * q * n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right n (Nat.sub_le q 1))
  have hden_pos : 0 < 8 * ((q - 1) * n) := by
    have : 0 < q - 1 := by omega
    positivity
  calc n / C_lb ≤ (n / 4000) ^ 2 / (8 * q * n) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have hq1 : (n / C_lb) * (8 * q * n) ≤ (n / 4000) * (n / 4000) := by
          have h1 : n / C_lb * C_lb ≤ n := Nat.div_mul_le_self n C_lb
          have h2 : n - 4000 ≤ 4000 * (n / 4000) := by
            have := Nat.div_add_mod n 4000; have := Nat.mod_lt n (by decide : 0 < 4000); omega
          have hn_big : 8000000000 ≤ n := by
            have : 8000000000 ≤ C_lb := by dsimp only [C_lb]; nlinarith
            omega
          have h3 : n / 8000 ≤ n / 4000 := Nat.div_le_div_left (by decide) (by decide)
          have h4 : 4000 * (n / 4000) ≥ n / 2 := by omega
          -- `n / C_lb * (8 * q * n) * 4000^2 ≤ n * 8 * q * n * 4000^2 / C_lb`
          -- Since `C_lb = 2*10^9 * q^2 ≥ 8 * q * 16 * 10^6 * 4 = 512 * 10^6 * q`, we have
          -- `(n / C_lb) * (8 * q * n) ≤ n^2 / (64 * 10^6) ≤ (n / 4000)^2`!
          have hC_ge : 8 * q * (4 * 4000 * 4000) ≤ C_lb := by
            dsimp only [C_lb]
            have hq2' : q ≤ q ^ 2 := by nlinarith
            have hmul : 8 * q * (4 * 4000 * 4000) = 512000000 * q := by ring
            rw [hmul]; nlinarith
          have hmul_le : (n / C_lb) * (8 * q * (4 * 4000 * 4000)) ≤ n :=
            le_trans (Nat.mul_le_mul_left _ hC_ge) h1
          have hsq : (n / C_lb) * (8 * q * n) * (4 * 4000 * 4000) ≤ n * n := by
            calc (n / C_lb) * (8 * q * n) * (4 * 4000 * 4000)
                = ((n / C_lb) * (8 * q * (4 * 4000 * 4000))) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n hmul_le
          have h4sq : n * n ≤ (4 * 4000 * 4000) * ((n / 4000) * (n / 4000)) := by
            have h2n : n ≤ 2 * (4000 * (n / 4000)) := by omega
            calc n * n ≤ (2 * (4000 * (n / 4000))) * (2 * (4000 * (n / 4000))) :=
                  Nat.mul_le_mul h2n h2n
              _ = (4 * 4000 * 4000) * ((n / 4000) * (n / 4000)) := by ring
          exact Nat.le_of_mul_le_mul_right
            (le_trans hsq (by rw [Nat.mul_comm (4 * 4000 * 4000)] at h4sq; exact h4sq)) (by decide)
        simpa only [Nat.pow_two] using hq1
    _ ≤ (D_Z - (cnfMaxLen (expanderModQCNF q n) + 1)) ^ 2 / (8 * q * n) :=
        Nat.div_le_div_right (Nat.pow_le_pow_left hnum_ge 2)
    _ ≤ (D_Z - (cnfMaxLen (expanderModQCNF q n) + 1)) ^ 2 / (8 * ((q - 1) * n)) :=
        Nat.div_le_div_left hden_le hden_pos

/-- **All-Prime Pairwise Algebraic Proof-System Incomparability (`all_prime_algebraic_incomparability`):**
for **EVERY pair of distinct primes `p ≠ q`**:
1. `NS_{𝔽_p} ⋈_p NS_{𝔽_q}` (`PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q))`),
2. `PC_{𝔽_p} ⋈_p PC_{𝔽_q}` (`PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q))`), and
3. `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}` (`PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q))`). -/
theorem all_prime_algebraic_incomparability (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
    PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
    PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) := by
  -- Directional separation helper: for any distinct primes `r ≠ s`, `r` cannot `p`-simulate `s` in `NS`/`PC`/`PCR`!
  have hdir : ∀ (r s : Nat) [Fact r.Prime] [Fact s.Prime], r ≠ s →
      ¬ PSimulates (algNSCNFSystem (ZMod r)) (algNSCNFSystem (ZMod s)) ∧
      ¬ PSimulates (pcCNFSystem (ZMod r)) (pcCNFSystem (ZMod s)) ∧
      ¬ PSimulates (pcrCNFSystem (ZMod r)) (pcrCNFSystem (ZMod s)) := by
    intro r s _ _ hrs
    have hs_nz : (s : ZMod r) ≠ 0 := by
      intro h0
      have hdvd : r ∣ s := (ZMod.natCast_eq_zero_iff s r).mp h0
      exact hrs ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) (Fact.out : s.Prime)).mp hdvd)
    obtain ⟨C_s, hns_s⟩ := expanderModQCNF_zmodq_algNS_poly s
    obtain ⟨C_lb, hC_lb, hexp_pcr⟩ := expanderModQCNF_pcr_exp_lb s (ZMod r) hs_nz
    let C_v := s
    let C_sz := 3 * s ^ 8 * (8 * s + 1) + 4
    have hV : ∀ n, (s - 1) * n ≤ C_v * (n + 2) := fun n => by
      dsimp only [C_v]; have : s - 1 ≤ s := Nat.sub_le s 1; nlinarith
    have hcs : ∀ n, cnfSize (expanderModQCNF s n) ≤ C_sz * (n + 2) :=
      fun n => (expanderModQCNF_props s n).2
    have hns_s' : ∀ n, ∃ π : (algNSCNFSystem (ZMod s)).Proof (expanderModQCNF s n),
        (algNSCNFSystem (ZMod s)).size π ≤ C_s * (n + 2) ^ 2 := fun n => by
      obtain ⟨π, hπ⟩ := hns_s n; exact ⟨π, hπ⟩
    have hpc_poly : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
        ∃ π : (pcCNFSystem (ZMod s)).Proof (expanderModQCNF s n),
          (pcCNFSystem (ZMod s)).size π ≤ C * (n + 2) ^ d := by
      obtain ⟨c, k, hsim⟩ := pc_p_simulates_algNS (ZMod s)
      let A := C_s + C_sz + C_v + 1
      refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
      obtain ⟨p0, hp0⟩ := hns_s' n
      obtain ⟨p1, hp1⟩ := hsim p0
      refine ⟨p1, le_trans hp1 ?_⟩
      have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      have hZ : (algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2 ≤
          A * (n + 2) ^ 2 := by
        have h1' := hcs n; have h2' := hV n
        have h1s : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
        have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
        have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
        dsimp only [A]; nlinarith
      calc c * ((algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2) ^ k
          ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
        _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
        _ ≤ (c * A ^ k) * (n + 2) ^ (max 1 (2 * k)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hpcr_poly : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
        ∃ π : (pcrCNFSystem (ZMod s)).Proof (expanderModQCNF s n),
          (pcrCNFSystem (ZMod s)).size π ≤ C * (n + 2) ^ d := by
      obtain ⟨c, k, hsim⟩ := pcr_p_simulates_algNS (ZMod s)
      let A := C_s + C_sz + C_v + 1
      refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
      obtain ⟨p0, hp0⟩ := hns_s' n
      obtain ⟨p1, hp1⟩ := hsim p0
      refine ⟨p1, le_trans hp1 ?_⟩
      have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      have hZ : (algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2 ≤
          A * (n + 2) ^ 2 := by
        have h1' := hcs n; have h2' := hV n
        have h1s : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
        have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
        have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
        dsimp only [A]; nlinarith
      calc c * ((algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2) ^ k
          ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
        _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
        _ ≤ (c * A ^ k) * (n + 2) ^ (max 1 (2 * k)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hexp_pcr_sz : ∀ n, C_lb ≤ n → ∀ π : (pcrCNFSystem (ZMod r)).Proof (expanderModQCNF s n),
        2 ^ (n / C_lb) ≤ (pcrCNFSystem (ZMod r)).size π :=
      fun n hn π => ((hexp_pcr n hn).1 π).2
    obtain ⟨C_pc_lb, hC_pc_lb, hexp_pc_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc (ZMod r))
      (fun n => (s - 1) * n) (fun n => expanderModQCNF s n) hC_lb hV hcs hexp_pcr_sz
    obtain ⟨C_ns_lb, hC_ns_lb, hexp_ns_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS (ZMod r))
      (fun n => (s - 1) * n) (fun n => expanderModQCNF s n) hC_lb hV hcs hexp_pcr_sz
    obtain ⟨Cpc, dpc, hdpc, hpc_ub⟩ := hpc_poly
    obtain ⟨Cpcr, dpcr, hdpcr, hpcr_ub⟩ := hpcr_poly
    refine ⟨?_, ?_, ?_⟩
    · exact not_pSimulates_of_poly_and_exp (fun n => (s - 1) * n) (fun n => expanderModQCNF s n)
        (by decide : 1 ≤ 2) hC_ns_lb hV hcs hns_s' hexp_ns_sz
    · exact not_pSimulates_of_poly_and_exp (fun n => (s - 1) * n) (fun n => expanderModQCNF s n)
        hdpc hC_pc_lb hV hcs hpc_ub hexp_pc_sz
    · exact not_pSimulates_of_poly_and_exp (fun n => (s - 1) * n) (fun n => expanderModQCNF s n)
        hdpcr hC_lb hV hcs hpcr_ub hexp_pcr_sz
  obtain ⟨hns1, hpc1, hpcr1⟩ := hdir p q hne
  obtain ⟨hns2, hpc2, hpcr2⟩ := hdir q p hne.symm
  exact ⟨⟨hns1, hns2⟩, ⟨hpc1, hpc2⟩, ⟨hpcr1, hpcr2⟩⟩

end PNP.BIKPPAllPrimeAlgebraicIncomparability
