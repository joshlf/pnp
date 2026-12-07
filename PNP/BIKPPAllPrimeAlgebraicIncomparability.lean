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
    have hadd : (j.val + 1) * (q - 1) = j.val * (q - 1) + (q - 1) := Nat.succ_mul j.val (q - 1)
    have hk := k.isLt
    omega⟩

/-- Column projection `Fin ((q - 1) * n) → Fin n` (`w ↦ w / (q - 1)`) for `modQLinearSystemCNF`. -/
def modQColOf (q n : Nat) (hq : 2 ≤ q) (w : Fin ((q - 1) * n)) : Fin n :=
  ⟨w.val / (q - 1), by
    have h1 : 0 < q - 1 := by omega
    have hw : w.val < n * (q - 1) := Nat.mul_comm (q - 1) n ▸ w.isLt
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
        | cons _ _ ih => simp [Nat.succ_mul, Nat.add_comm]
      rw [hsum, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

private theorem allZModQTuples_mem_length (q : Nat) [Fact q.Prime] :
    ∀ k (ts : List (ZMod q)), ts ∈ allZModQTuples q k → ts.length = k
  | 0, ts, h => by rw [allZModQTuples, List.mem_singleton] at h; subst h; rfl
  | k + 1, ts, h => by
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨ts', hts', rfl⟩ := List.mem_map.mp ha
      simp [allZModQTuples_mem_length q k ts' hts']

private theorem list_map_sum_toFinset {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (xs : List α) (f : α → β) (hnd : xs.Nodup) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private theorem finRange_map_sum {m : Nat} {β : Type} [AddCommMonoid β] (f : Fin m → β) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [list_map_sum_toFinset _ f (List.nodup_finRange m)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i; simp

private theorem list_map_add_sum {α β : Type} [AddCommMonoid β]
    (xs : List α) (f g : α → β) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; exact add_add_add_comm _ _ _ _

private theorem list_map_neg_sum {α β : Type} [AddCommGroup β]
    (xs : List α) (f : α → β) :
    (xs.map fun a => -(f a)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

private theorem list_map_mul_right_sum {α β : Type} [NonUnitalSemiring β]
    (xs : List α) (f : α → β) (B : β) :
    (xs.map fun a => f a * B).sum = (xs.map f).sum * B := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_flatMap_map_sum {α γ β : Type} [AddCommMonoid β]
    (l : List α) (f : α → List γ) (g : γ → β) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem finRange_map_sum_le {m : Nat} (f : Fin m → Nat) (B : Nat) (hf : ∀ i, f i ≤ B) :
    ((List.finRange m).map f).sum ≤ m * B := by
  have hsum := List.sum_le_length_nsmul ((List.finRange m).map f) B
    (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hf i)
  rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
  exact hsum

private theorem list_filterMap_lt_length {α β : Type} {m : Nat} (ks : List (Fin m)) (k₁ : Fin m)
    (f : Fin m → α) (g : Fin m → β) :
    (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (f k₂) else none).length =
    (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (g k₂) else none).length := by
  induction ks with
  | nil => rfl
  | cons k₂ r ih =>
      simp only [List.filterMap_cons]
      by_cases h : k₁.val < k₂.val <;> simp only [h, ↓reduceIte, List.length_cons, ih]

private theorem finRange_split_zero (q : Nat) (hq : 0 < q) :
    List.finRange q = ⟨0, hq⟩ :: (List.finRange (q - 1)).map (fun k => ⟨k.val + 1, by omega⟩) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _; cases i with
  | zero => apply Fin.ext; simp
  | succ i' => simp

private theorem list_sum_polySize_le {n : Nat} {R : Type} [CommRing R]
    (ps : List (MvPolynomial (Fin n) R)) :
    polySize ps.sum ≤ (ps.map polySize).sum := by
  induction ps with
  | nil => simp [polySize]
  | cons p ps ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact le_trans (polySize_add_le p ps.sum) (Nat.add_le_add_left ih _)

private theorem bkp_sum2_lt_add {m : Nat} {β : Type} [AddCommMonoid β]
    (f g : Fin m → Fin m → β) :
    (∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f k₁ k₂ else 0) +
    (∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then g k₁ k₂ else 0) =
    ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f k₁ k₂ + g k₁ k₂ else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs <;> simp

private theorem bkp_sum3_lt_add {n m : Nat} {β : Type} [AddCommMonoid β]
    (f g : Fin n → Fin m → Fin m → β) :
    (∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f j k₁ k₂ else 0) +
    (∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then g j k₁ k₂ else 0) =
    ∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f j k₁ k₂ + g j k₁ k₂ else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => bkp_sum2_lt_add (f j) (g j)

private theorem bkp_sum3_lt_neg {n m : Nat} {β : Type} [AddCommGroup β]
    (f : Fin n → Fin m → Fin m → β) :
    -(∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f j k₁ k₂ else 0) =
    ∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then -(f j k₁ k₂) else 0 := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs <;> simp

private theorem bkp_sum3_lt_mul_left {n m : Nat} {β : Type} [NonUnitalNonAssocSemiring β]
    (c : β) (f : Fin n → Fin m → Fin m → β) :
    c * (∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then f j k₁ k₂ else 0) =
    ∑ j : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁.val < k₂.val then c * f j k₁ k₂ else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs <;> simp

private theorem rowSupport_length_le_8 (n : Nat) (i : Fin (2 * n)) :
    (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
  by_cases hn8 : 8 ≤ n
  · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
  · have hle : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
      dsimp only [rowSupport]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
    omega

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
    have hrow8 := rowSupport_length_le_8 n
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
    have hcnf_len : (modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1)).length ≤
        n * (q - 1) ^ 2 + 2 * n * q ^ 8 := by
      dsimp only [modQLinearSystemCNF]
      rw [List.length_append, List.length_flatMap, List.length_flatMap]
      have h1 : ((List.finRange n).map fun j => (modQExclClauses q n j).length).sum ≤ n * (q - 1) ^ 2 := by
        refine finRange_map_sum_le _ ((q - 1) ^ 2) fun j => ?_
        dsimp only [modQExclClauses]; rw [List.length_flatMap, Nat.pow_two (q - 1)]
        exact finRange_map_sum_le _ (q - 1) fun k₁ =>
          Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_finRange)
      have h2 : ((List.finRange (2 * n)).map fun i =>
          (modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).length).sum ≤
          2 * n * q ^ 8 := by
        refine finRange_map_sum_le _ (q ^ 8) fun i => ?_
        dsimp only [modQRowClauses]; rw [List.length_map]
        refine Nat.le_trans (List.length_filter_le _ _) ?_
        rw [allZModQTuples_length]; exact Nat.pow_le_pow_right (by omega) (hrow8 i)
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
          3 * q ^ 8 * (8 * q + 1) + 4 := by
        let X := q ^ 8 * (8 * q + 1)
        have h3 : X + 2 * X = 3 * q ^ 8 * (8 * q + 1) := by
          dsimp only [X]; rw [Nat.mul_assoc 3]; omega
        have hsum : q ^ 8 * (8 * q + 1) + 2 * q ^ 8 * (8 * q + 1) = X + 2 * X := by
          dsimp only [X]; rw [Nat.mul_assoc 2]
        omega
      calc (n * (q - 1) ^ 2 + 2 * n * q ^ 8) * (8 * (q - 1) + 1)
          = (n * (q - 1) ^ 2) * (8 * (q - 1) + 1) + (2 * n * q ^ 8) * (8 * (q - 1) + 1) := Nat.add_mul _ _ _
        _ = n * ((q - 1) ^ 2 * (8 * (q - 1) + 1)) + n * (2 * q ^ 8 * (8 * (q - 1) + 1)) := by
            rw [Nat.mul_assoc n ((q - 1) ^ 2), Nat.mul_comm 2 n,
              Nat.mul_assoc n 2 (q ^ 8), Nat.mul_assoc n (2 * q ^ 8)]
        _ = n * ((q - 1) ^ 2 * (8 * (q - 1) + 1) + 2 * q ^ 8 * (8 * (q - 1) + 1)) := (Nat.mul_add _ _ _).symm
        _ ≤ n * (3 * q ^ 8 * (8 * q + 1) + 4) := Nat.mul_le_mul_left n hq_le
        _ ≤ (3 * q ^ 8 * (8 * q + 1) + 4) * (n + 2) := by
            rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ (Nat.le_add_right n 2)
    exact le_trans hsz_le (le_trans (Nat.mul_le_mul_right _ hcnf_len) h2)

private theorem ring_pull1 {R : Type} [CommRing R] (c s p t sum1 sum2 : R) :
    (c + t) * (s * p) + (c * s * sum1 + s * sum2) =
      c * s * (p + sum1) + s * (t * p + sum2) := by ring

private theorem ring_row_scalar {R : Type} [CommRing R] (u a b p s1 s2 : R) :
    u * (a - b) * p + u * (s1 - b * s2) = u * (a * p + s1 - b * (p + s2)) := by ring

private noncomputable def bkpStatePoly (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) :
    MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
  clausePoly (ZMod q) (forbidModQStateLits q n j t)

private noncomputable def bkpStatePolyLin (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) :
    MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
  if ht : t = 0 then
    1 - ((List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k)).sum
  else
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < q := ZMod.val_lt t
    MvPolynomial.X (modQVar q n j ⟨t.val - 1, by omega⟩)

private noncomputable def bkpColLinPoly (q n : Nat) (j : Fin n) :
    MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
  ((List.finRange (q - 1)).map fun k =>
    MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * MvPolynomial.X (modQVar q n j k)).sum

private theorem bkpStatePoly_diff (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) :
    ∃ Q : Fin (q - 1) → Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q),
      (∀ k₁ k₂, polySize (Q k₁ k₂) ≤ 2 ^ (q - 1)) ∧
      bkpStatePoly q n j t - bkpStatePolyLin q n j t =
        ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            Q k₁ k₂ * (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0 := by
  by_cases ht : t = 0
  · subst ht
    let es := (List.finRange (q - 1)).map (modQVar q n j)
    obtain ⟨Q₀, hQ₀_bd, hQ₀_eq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := ZMod q) es
    have hlen_es : es.length = q - 1 := by simp [es]
    let eF : Fin (q - 1) ≃ Fin es.length := (Fin.castOrderIso hlen_es.symm).toEquiv
    refine ⟨fun k₁ k₂ => -(Q₀ (eF k₁) (eF k₂)), fun k₁ k₂ => ?_, ?_⟩
    · rw [polySize_neg]; exact le_trans (hQ₀_bd (eF k₁) (eF k₂)).2 (by rw [hlen_es])
    · have hcl : bkpStatePoly q n j 0 = clausePoly (ZMod q) (es.map fun e => (⟨e, true⟩ : Lit _)) := by
        simp [bkpStatePoly, forbidModQStateLits, es, List.map_map]; rfl
      have hlin : bkpStatePolyLin q n j 0 =
          1 - (es.map fun e => (MvPolynomial.X e : MvPolynomial _ (ZMod q))).sum := by
        simp [bkpStatePolyLin, es, List.map_map]; rfl
      rw [hcl, hlin]
      have hsub : clausePoly (ZMod q) (es.map fun e => (⟨e, true⟩ : Lit _)) -
          (1 - (es.map fun e => (MvPolynomial.X e : MvPolynomial _ (ZMod q))).sum) =
          -(∑ i : Fin es.length, ∑ j' : Fin es.length,
            if i.val < j'.val then Q₀ i j' * (MvPolynomial.X (es.get i) * MvPolynomial.X (es.get j'))
            else 0) := by
        rw [hQ₀_eq, sub_add_cancel_left]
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
      split_ifs <;> simp [neg_mul]
  · refine ⟨fun _ _ => 0, fun _ _ => by simp [polySize], ?_⟩
    simp [bkpStatePoly, bkpStatePolyLin, forbidModQStateLits, clausePoly, litPoly, ht]

private noncomputable def bkpQst (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) :
    Fin (q - 1) → Fin (q - 1) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
  Classical.choose (bkpStatePoly_diff q n j t)

private theorem bkpQst_sz (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q)
    (k₁ k₂ : Fin (q - 1)) : polySize (bkpQst q n j t k₁ k₂) ≤ 2 ^ (q - 1) :=
  (Classical.choose_spec (bkpStatePoly_diff q n j t)).1 k₁ k₂

private theorem bkpQst_eq (q n : Nat) [Fact q.Prime] (j : Fin n) (t : ZMod q) :
    bkpStatePoly q n j t - bkpStatePolyLin q n j t =
      ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
        if k₁.val < k₂.val then
          bkpQst q n j t k₁ k₂ *
            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
        else 0 :=
  (Classical.choose_spec (bkpStatePoly_diff q n j t)).2

attribute [irreducible] bkpQst

private theorem bkpStatePolyLin_succ (q n : Nat) [Fact q.Prime] (j : Fin n) (k : Fin (q - 1)) :
    bkpStatePolyLin q n j ((k.val + 1 : Nat) : ZMod q) = MvPolynomial.X (modQVar q n j k) := by
  have hlt : k.val + 1 < q := by have := k.isLt; omega
  have hnz : ((k.val + 1 : Nat) : ZMod q) ≠ 0 := by
    intro h0'; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) q).mp h0'
    have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
  have hval : ((k.val + 1 : Nat) : ZMod q).val = k.val + 1 := ZMod.val_natCast_of_lt hlt
  dsimp only [bkpStatePolyLin]; simp only [hnz, ↓reduceDIte]
  exact congrArg (fun x => (MvPolynomial.X (modQVar q n j x) : MvPolynomial _ (ZMod q)))
    (Fin.ext (by dsimp only; omega))

private theorem bkpSum_state_one (q n : Nat) [Fact q.Prime] (j : Fin n) :
    ((List.finRange q).map fun a => bkpStatePolyLin q n j (a.val : ZMod q)).sum = 1 := by
  rw [finRange_split_zero q (Fact.out : q.Prime).pos, List.map_cons, List.sum_cons, List.map_map]
  have h0 : bkpStatePolyLin q n j ((0 : Nat) : ZMod q) =
      1 - ((List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k)).sum := by
    simp [bkpStatePolyLin]
  have htail : ((List.finRange (q - 1)).map fun k =>
      bkpStatePolyLin q n j (((k.val + 1 : Nat) : ZMod q))) =
      (List.finRange (q - 1)).map fun k => MvPolynomial.X (modQVar q n j k) :=
    List.map_congr_left fun k _ => bkpStatePolyLin_succ q n j k
  change bkpStatePolyLin q n j ((0 : Nat) : ZMod q) +
    ((List.finRange (q - 1)).map fun k => bkpStatePolyLin q n j (((k.val + 1 : Nat) : ZMod q))).sum = 1
  rw [h0, htail, sub_add_cancel]

private theorem bkpSum_state_lin (q n : Nat) [Fact q.Prime] (j : Fin n) :
    ((List.finRange q).map fun a =>
      MvPolynomial.C (a.val : ZMod q) * bkpStatePolyLin q n j (a.val : ZMod q)).sum =
      bkpColLinPoly q n j := by
  rw [finRange_split_zero q (Fact.out : q.Prime).pos, List.map_cons, List.sum_cons, List.map_map]
  have h0 : MvPolynomial.C ((0 : Nat) : ZMod q) * bkpStatePolyLin q n j ((0 : Nat) : ZMod q) = 0 := by simp
  have htail : ((List.finRange (q - 1)).map fun k =>
      MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) *
        bkpStatePolyLin q n j (((k.val + 1 : Nat) : ZMod q))) =
      (List.finRange (q - 1)).map fun k =>
        MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) * MvPolynomial.X (modQVar q n j k) :=
    List.map_congr_left fun k _ => by rw [bkpStatePolyLin_succ]
  change MvPolynomial.C ((0 : Nat) : ZMod q) * bkpStatePolyLin q n j ((0 : Nat) : ZMod q) +
    ((List.finRange (q - 1)).map fun k =>
      MvPolynomial.C ((k.val + 1 : Nat) : ZMod q) *
        bkpStatePolyLin q n j (((k.val + 1 : Nat) : ZMod q))).sum = bkpColLinPoly q n j
  rw [h0, zero_add, htail]; rfl

private noncomputable def bkpTupleProdLin (q n : Nat) [Fact q.Prime] :
    List (Fin n) → List (ZMod q) → MvPolynomial (Fin ((q - 1) * n)) (ZMod q)
  | [], _ => 1
  | _, [] => 1
  | j :: js, t :: ts => bkpStatePolyLin q n j t * bkpTupleProdLin q n js ts

private noncomputable def bkpTupleErrCoeff (q n : Nat) [Fact q.Prime] :
    List (Fin n) → List (ZMod q) → Fin n → Fin (q - 1) → Fin (q - 1) →
      MvPolynomial (Fin ((q - 1) * n)) (ZMod q)
  | [], _, _, _, _ => 0
  | _, [], _, _, _ => 0
  | j₀ :: js, t₀ :: ts, j, k₁, k₂ =>
      (if j = j₀ then bkpQst q n j₀ t₀ k₁ k₂ * bkpTupleProdLin q n js ts else 0) +
        bkpStatePoly q n j₀ t₀ * bkpTupleErrCoeff q n js ts j k₁ k₂

private theorem bkpTupleProdLin_moments (q n : Nat) [Fact q.Prime] : ∀ vs : List (Fin n),
    ((allZModQTuples q vs.length).map (bkpTupleProdLin q n vs)).sum = 1 ∧
    ((allZModQTuples q vs.length).map fun τ =>
      MvPolynomial.C τ.sum * bkpTupleProdLin q n vs τ).sum =
      (vs.map (bkpColLinPoly q n)).sum
  | [] => by
      simp only [List.length_nil, allZModQTuples, bkpTupleProdLin, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, map_zero, zero_mul, and_self]
  | j :: js => by
      obtain ⟨ih0, ih1⟩ := bkpTupleProdLin_moments q n js
      dsimp only [List.length_cons, allZModQTuples]
      rw [list_flatMap_map_sum, list_flatMap_map_sum]
      have hpull0 : ∀ a : Fin q,
          (((allZModQTuples q js.length).map fun ts => ((a.val : ZMod q) :: ts)).map
            (bkpTupleProdLin q n (j :: js))).sum =
          bkpStatePolyLin q n j (a.val : ZMod q) := by
        intro a
        have hmul : ∀ xs : List (List (ZMod q)),
            ((xs.map fun ts => ((a.val : ZMod q) :: ts)).map
              (bkpTupleProdLin q n (j :: js))).sum =
              bkpStatePolyLin q n j (a.val : ZMod q) *
                (xs.map (bkpTupleProdLin q n js)).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons t ts iht =>
              simp only [List.map_cons, List.sum_cons, bkpTupleProdLin, iht, mul_add]
        exact (hmul _).trans (by rw [ih0, mul_one])
      have hpull1 : ∀ a : Fin q,
          (((allZModQTuples q js.length).map fun ts => ((a.val : ZMod q) :: ts)).map
            fun τ => MvPolynomial.C τ.sum * bkpTupleProdLin q n (j :: js) τ).sum =
          MvPolynomial.C (a.val : ZMod q) * bkpStatePolyLin q n j (a.val : ZMod q) +
            bkpStatePolyLin q n j (a.val : ZMod q) * (js.map (bkpColLinPoly q n)).sum := by
        intro a
        have hmul : ∀ xs : List (List (ZMod q)),
            ((xs.map fun ts => ((a.val : ZMod q) :: ts)).map
              fun τ => MvPolynomial.C τ.sum *
                bkpTupleProdLin q n (j :: js) τ).sum =
            (MvPolynomial.C (a.val : ZMod q) * bkpStatePolyLin q n j (a.val : ZMod q)) *
              (xs.map (bkpTupleProdLin q n js)).sum +
            bkpStatePolyLin q n j (a.val : ZMod q) *
              (xs.map fun ts => MvPolynomial.C ts.sum *
                bkpTupleProdLin q n js ts).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons t ts iht =>
              simp only [List.map_cons, List.sum_cons, bkpTupleProdLin, map_add, iht]
              exact ring_pull1 _ _ _ _ _ _
        exact (hmul _).trans (by rw [ih0, ih1, mul_one])
      refine ⟨?_, ?_⟩
      · rw [List.map_congr_left fun a _ => hpull0 a, bkpSum_state_one]
      · rw [List.map_congr_left fun a _ => hpull1 a, list_map_add_sum, bkpSum_state_lin,
          list_map_mul_right_sum, bkpSum_state_one, one_mul, List.map_cons, List.sum_cons]

private theorem bkpTupleErr_decomp (q n : Nat) [Fact q.Prime] :
    ∀ (vs : List (Fin n)) (τ : List (ZMod q)),
      clausePoly (ZMod q) (forbidModQTupleClause q n vs τ) -
          bkpTupleProdLin q n vs τ =
        ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            bkpTupleErrCoeff q n vs τ j k₁ k₂ *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0
  | [], _ => by simp [forbidModQTupleClause, bkpTupleProdLin, bkpTupleErrCoeff, clausePoly]
  | _ :: _, [] => by simp [forbidModQTupleClause, bkpTupleProdLin, bkpTupleErrCoeff, clausePoly]
  | j₀ :: js, t₀ :: ts => by
      dsimp only [forbidModQTupleClause, bkpTupleProdLin]
      have hcl_app : clausePoly (ZMod q) (forbidModQStateLits q n j₀ t₀ ++
          forbidModQTupleClause q n js ts) =
          bkpStatePoly q n j₀ t₀ * clausePoly (ZMod q) (forbidModQTupleClause q n js ts) := by
        simp [clausePoly, bkpStatePoly]
      rw [hcl_app]
      have hadd : ∀ j : Fin n, (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            bkpTupleErrCoeff q n
                (j₀ :: js) (t₀ :: ts) j k₁ k₂ *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0) =
          (if j = j₀ then (bkpStatePoly q n j₀ t₀ - bkpStatePolyLin q n j₀ t₀) *
              bkpTupleProdLin q n js ts else 0) +
          bkpStatePoly q n j₀ t₀ * (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
            if k₁.val < k₂.val then
              bkpTupleErrCoeff q n
                  js ts j k₁ k₂ *
                (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
            else 0) := by
        intro j
        dsimp only [bkpTupleErrCoeff]
        have hmul2 : bkpStatePoly q n j₀ t₀ *
            (∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                bkpTupleErrCoeff q n
                    js ts j k₁ k₂ *
                  (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0) =
            ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                (bkpStatePoly q n j₀ t₀ *
                  bkpTupleErrCoeff q n
                    js ts j k₁ k₂) *
                  (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          split_ifs
          · rw [mul_assoc]
          · simp
        have h1 : (if j = j₀ then (bkpStatePoly q n j₀ t₀ - bkpStatePolyLin q n j₀ t₀) *
              bkpTupleProdLin q n js ts else 0) =
            ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                ((if j = j₀ then bkpQst q n j₀ t₀ k₁ k₂ *
                    bkpTupleProdLin q n js ts else 0) *
                  (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂)))
              else 0 := by
          by_cases hj : j = j₀
          · subst hj
            simp only [↓reduceIte]; rw [bkpQst_eq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₂ _ => ?_
            by_cases hk : k₁.val < k₂.val
            · simp only [hk, ↓reduceIte]; exact mul_right_comm _ _ _
            · simp only [hk, ↓reduceIte, zero_mul]
          · simp [hj]
        rw [hmul2, h1, bkp_sum2_lt_add]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        split_ifs <;> simp [add_mul]
      have hsplit_s : (∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            bkpTupleErrCoeff q n
                (j₀ :: js) (t₀ :: ts) j k₁ k₂ *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0) =
          (bkpStatePoly q n j₀ t₀ - bkpStatePolyLin q n j₀ t₀) *
            bkpTupleProdLin q n js ts +
          bkpStatePoly q n j₀ t₀ *
            (clausePoly (ZMod q) (forbidModQTupleClause q n js ts) -
              bkpTupleProdLin q n js ts) := by
        rw [Finset.sum_congr rfl fun j _ => hadd j, Finset.sum_add_distrib]
        have hite_sum : (∑ j : Fin n, if j = j₀ then
            (bkpStatePoly q n j₀ t₀ - bkpStatePolyLin q n j₀ t₀) *
              bkpTupleProdLin q n js ts else 0) =
            (bkpStatePoly q n j₀ t₀ - bkpStatePolyLin q n j₀ t₀) *
              bkpTupleProdLin q n js ts := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hih := bkpTupleErr_decomp q n js ts
        rw [hite_sum, ← Finset.mul_sum, ← hih]
      rw [hsplit_s, sub_mul, mul_sub, add_comm]
      exact (sub_add_sub_cancel _ _ _).symm

private theorem bkpTupleProdLin_size (q n : Nat) [Fact q.Prime] :
    ∀ (vs : List (Fin n)) (τ : List (ZMod q)),
      polySize (bkpTupleProdLin q n vs τ) ≤ q ^ vs.length
  | [], _ => by
      simpa [bkpTupleProdLin, map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
  | _ :: _, [] => by
      have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
      have h1 : polySize (1 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) ≤ 1 := by
        simpa only [map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
      dsimp only [bkpTupleProdLin]; exact le_trans h1 (Nat.one_le_pow _ _ (by omega))
  | j :: js, t :: ts => by
      have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
      dsimp only [bkpTupleProdLin]
      have hst : polySize (bkpStatePolyLin q n j t) ≤ q := by
        dsimp only [bkpStatePolyLin]; split_ifs
        · rw [sub_eq_add_neg]; refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]
          have h1 : polySize (1 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) ≤ 1 := by
            simpa only [map_one] using polySize_C_le (R := ZMod q) (n := (q - 1) * n) (1 : ZMod q)
          have h2 : polySize (((List.finRange (q - 1)).map fun k =>
              (MvPolynomial.X (modQVar q n j k) : MvPolynomial _ (ZMod q))).sum) ≤ q - 1 := by
            have haux : ∀ ls : List (Fin (q - 1)),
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
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hst (bkpTupleProdLin_size q n js ts))

private theorem bkpTupleErrCoeff_size (q n : Nat) [Fact q.Prime] :
    ∀ (vs : List (Fin n)) (τ : List (ZMod q)) (j : Fin n) (k₁ k₂ : Fin (q - 1)),
      polySize (bkpTupleErrCoeff q n vs τ j k₁ k₂) ≤
        vs.length * (q * 2 ^ q) ^ vs.length
  | [], _, _, _, _ => by simp [bkpTupleErrCoeff, polySize]
  | _ :: _, [], _, _, _ => by simp [bkpTupleErrCoeff, polySize]
  | j₀ :: js, t₀ :: ts, j, k₁, k₂ => by
      have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
      dsimp only [bkpTupleErrCoeff]
      refine le_trans (polySize_add_le _ _) ?_
      have h1 : polySize (if j = j₀ then bkpQst q n j₀ t₀ k₁ k₂ *
          bkpTupleProdLin q n js ts else 0) ≤ (q * 2 ^ q) ^ (js.length + 1) := by
        split_ifs
        · calc polySize (bkpQst q n j₀ t₀ k₁ k₂ * bkpTupleProdLin q n js ts)
              ≤ polySize (bkpQst q n j₀ t₀ k₁ k₂) *
                  polySize (bkpTupleProdLin q n js ts) := polySize_mul_le _ _
            _ ≤ 2 ^ (q - 1) * q ^ js.length :=
                Nat.mul_le_mul (bkpQst_sz q n j₀ t₀ k₁ k₂) (bkpTupleProdLin_size q n js ts)
            _ ≤ (q * 2 ^ q) * (q * 2 ^ q) ^ js.length := by
                refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left ?_ _)
                · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1))
                    (Nat.le_mul_of_pos_left _ (by omega))
                · exact Nat.le_mul_of_pos_right q Nat.one_le_two_pow
            _ = (q * 2 ^ q) ^ (js.length + 1) := (Nat.pow_succ').symm
        · simp [polySize]
      have hst_sz : polySize (bkpStatePoly q n j₀ t₀) ≤ q * 2 ^ q := by
        dsimp only [bkpStatePoly]
        have hcl := polySize_clausePoly_le (ZMod q) (forbidModQStateLits q n j₀ t₀)
        have hlen : (forbidModQStateLits q n j₀ t₀).length ≤ q := by
          dsimp only [forbidModQStateLits]; split_ifs <;> simp; omega
        exact le_trans hcl (le_trans (Nat.pow_le_pow_right (by decide) hlen)
          (Nat.le_mul_of_pos_left _ (by omega)))
      have h2 : polySize (bkpStatePoly q n j₀ t₀ *
          bkpTupleErrCoeff q n js ts j k₁ k₂) ≤
          js.length * (q * 2 ^ q) ^ (js.length + 1) := by
        calc polySize (bkpStatePoly q n j₀ t₀ *
              bkpTupleErrCoeff q n js ts j k₁ k₂)
            ≤ (q * 2 ^ q) * (js.length * (q * 2 ^ q) ^ js.length) :=
              le_trans (polySize_mul_le _ _)
                (Nat.mul_le_mul hst_sz (bkpTupleErrCoeff_size q n js ts j k₁ k₂))
          _ = js.length * (q * 2 ^ q) ^ (js.length + 1) := by
              rw [Nat.mul_left_comm, ← Nat.pow_succ']
      rw [List.length_cons, Nat.succ_mul]
      omega

attribute [irreducible] bkpStatePoly bkpStatePolyLin bkpColLinPoly

private noncomputable def bkpFiltTuples (q n : Nat) [Fact q.Prime] (i : Fin (2 * n)) :
    List (List (ZMod q)) :=
  (allZModQTuples q (rowSupport (explicitExpanderMat n) i).length).filter
    fun τ => decide (τ.sum ≠ expanderModQRHS q n 1 i)

private noncomputable def bkpRowScalar (q n : Nat) [Fact q.Prime] (i : Fin (2 * n))
    (τ : List (ZMod q)) : ZMod q :=
  -(expanderModQDual q n i) * (τ.sum - expanderModQRHS q n 1 i)

private noncomputable def bkpExclMult (q n : Nat) [Fact q.Prime] (j : Fin n)
    (k₁ k₂ : Fin (q - 1)) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) :=
  ((List.finRange (2 * n)).map fun i =>
    ((bkpFiltTuples q n i).map fun τ =>
      -(MvPolynomial.C (bkpRowScalar q n i τ) *
        bkpTupleErrCoeff q n
          (rowSupport (explicitExpanderMat n) i) τ j k₁ k₂)).sum).sum

private noncomputable def bkpExclBlock (q n : Nat) [Fact q.Prime] (j : Fin n) :
    List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :=
  (List.finRange (q - 1)).flatMap fun k₁ =>
    (List.finRange (q - 1)).filterMap fun k₂ =>
      if k₁.val < k₂.val then some (bkpExclMult q n j k₁ k₂) else none

private noncomputable def bkpRowBlock (q n : Nat) [Fact q.Prime] (i : Fin (2 * n)) :
    List (MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) :=
  (bkpFiltTuples q n i).map fun τ => MvPolynomial.C (bkpRowScalar q n i τ)

private theorem bkpExclBlock_length (q n : Nat) [Fact q.Prime] (j : Fin n) :
    (bkpExclBlock q n j).length = (modQExclClauses q n j).length := by
  dsimp only [bkpExclBlock, modQExclClauses]
  rw [List.length_flatMap, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun k₁ _ => list_filterMap_lt_length _ k₁ _ _)

private theorem bkpExcl_zip_sum (q n : Nat) [Fact q.Prime] :
    ((((List.finRange n).flatMap (bkpExclBlock q n)).zip
      (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
        fun p => p.1 * p.2).sum =
    ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
      if k₁.val < k₂.val then
        bkpExclMult q n j k₁ k₂ *
          (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
      else 0 := by
  have hfl : ∀ js : List (Fin n),
      (((js.flatMap (bkpExclBlock q n)).zip
        ((js.flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
          fun p => p.1 * p.2).sum =
      (js.map fun j => ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
        if k₁.val < k₂.val then
          bkpExclMult q n j k₁ k₂ *
            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
        else 0).sum := by
    intro js; induction js with
    | nil => rfl
    | cons j rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
        rw [List.zip_append (by rw [List.length_map]; exact bkpExclBlock_length q n j),
          List.map_append, List.sum_append, ih]
        refine congrArg (· + _) ?_
        dsimp only [bkpExclBlock, modQExclClauses]
        have hk1 : ∀ ks : List (Fin (q - 1)),
            (((ks.flatMap fun k₁ => (List.finRange (q - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then some (bkpExclMult q n j k₁ k₂) else none).zip
              ((ks.flatMap fun k₁ => (List.finRange (q - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then
                  some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                else none).map (clausePoly (ZMod q)))).map fun p => p.1 * p.2).sum =
            (ks.map fun k₁ => ∑ k₂ : Fin (q - 1),
              if k₁.val < k₂.val then
                bkpExclMult q n j k₁ k₂ *
                  (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
              else 0).sum := by
          intro ks; induction ks with
          | nil => rfl
          | cons k₁ r ihr =>
              have hlen_k : ((List.finRange (q - 1)).filterMap fun k₂ =>
                  if k₁.val < k₂.val then some (bkpExclMult q n j k₁ k₂) else none).length =
                (((List.finRange (q - 1)).filterMap fun k₂ =>
                  if k₁.val < k₂.val then
                    some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                  else none).map (clausePoly (ZMod q))).length := by
                rw [List.length_map]; exact list_filterMap_lt_length _ k₁ _ _
              simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
              rw [List.zip_append hlen_k, List.map_append, List.sum_append, ihr]
              refine congrArg (· + _) ?_
              have hk2 : ∀ ks' : List (Fin (q - 1)),
                  (((ks'.filterMap fun k₂ =>
                      if k₁.val < k₂.val then some (bkpExclMult q n j k₁ k₂) else none).zip
                    ((ks'.filterMap fun k₂ =>
                      if k₁.val < k₂.val then
                        some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
                      else none).map (clausePoly (ZMod q)))).map fun p => p.1 * p.2).sum =
                  (ks'.map fun k₂ => if k₁.val < k₂.val then
                    bkpExclMult q n j k₁ k₂ *
                      (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
                    else 0).sum := by
                intro ks'; induction ks' with
                | nil => rfl
                | cons k₂ r' ihr' =>
                    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
                    by_cases h : k₁.val < k₂.val
                    · simp only [h, ↓reduceIte, List.map_cons, List.zip_cons_cons, List.sum_cons, ihr']
                      have hcl : clausePoly (ZMod q)
                          ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _) =
                          MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂) := by
                        simp [clausePoly, litPoly]
                      rw [hcl]
                    · simp only [h, ↓reduceIte, zero_add, ihr']
              rw [hk2 (List.finRange (q - 1)), finRange_map_sum]
        rw [hk1 (List.finRange (q - 1)), finRange_map_sum]
  rw [hfl (List.finRange n), finRange_map_sum]

private theorem bkpRow_i_eq (q n : Nat) [Fact q.Prime] (i : Fin (2 * n)) :
    ((bkpFiltTuples q n i).map fun τ =>
      MvPolynomial.C (bkpRowScalar q n i τ) *
        clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport (explicitExpanderMat n) i) τ)).sum =
    MvPolynomial.C (-(expanderModQDual q n i)) *
      (((rowSupport (explicitExpanderMat n) i).map (bkpColLinPoly q n)).sum -
        MvPolynomial.C (expanderModQRHS q n 1 i)) +
    ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
      if k₁.val < k₂.val then
        ((bkpFiltTuples q n i).map fun τ =>
          MvPolynomial.C (bkpRowScalar q n i τ) *
            bkpTupleErrCoeff q n
              (rowSupport (explicitExpanderMat n) i) τ j k₁ k₂).sum *
          (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
      else 0 := by
  let M := explicitExpanderMat n
  let b := expanderModQRHS q n 1
  have hterm : ∀ τ : List (ZMod q),
      MvPolynomial.C (bkpRowScalar q n i τ) *
        clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) =
      MvPolynomial.C (bkpRowScalar q n i τ) *
        bkpTupleProdLin q n (rowSupport M i) τ +
      ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
        if k₁.val < k₂.val then
          (MvPolynomial.C (bkpRowScalar q n i τ) *
            bkpTupleErrCoeff q n
              (rowSupport M i) τ j k₁ k₂) *
            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
        else 0 := by
    intro τ
    have hcl : clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) =
        bkpTupleProdLin q n (rowSupport M i) τ +
        ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            bkpTupleErrCoeff q n
                (rowSupport M i) τ j k₁ k₂ *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0 := (eq_add_of_sub_eq (bkpTupleErr_decomp q n (rowSupport M i) τ)).trans (add_comm _ _)
    rw [hcl, mul_add, bkp_sum3_lt_mul_left]
    refine congrArg (MvPolynomial.C (bkpRowScalar q n i τ) *
      bkpTupleProdLin q n (rowSupport M i) τ + ·) ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun k₂ _ => ?_
    split_ifs <;> simp [mul_assoc]
  rw [List.map_congr_left fun τ _ => hterm τ, list_map_add_sum]
  congr 1
  · have hfilt_drop : ∀ xs : List (List (ZMod q)),
        ((xs.filter fun τ => decide (τ.sum ≠ b i)).map fun τ =>
          MvPolynomial.C (bkpRowScalar q n i τ) *
            bkpTupleProdLin q n (rowSupport M i) τ).sum =
        (xs.map fun τ => MvPolynomial.C (bkpRowScalar q n i τ) *
          bkpTupleProdLin q n (rowSupport M i) τ).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons τ τs ih =>
          rw [List.filter_cons]
          by_cases hne : τ.sum ≠ b i
          · rw [decide_eq_true hne]; simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
          · have heq : τ.sum = b i := Classical.not_not.mp hne
            have hd : decide (τ.sum ≠ b i) = false := decide_eq_false hne
            rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.map_cons, List.sum_cons]
            have h0 : MvPolynomial.C (bkpRowScalar q n i τ) *
                bkpTupleProdLin q n (rowSupport M i) τ = 0 := by
              simp [bkpRowScalar, b, heq]
            rw [h0, zero_add, ih]
    dsimp only [bkpFiltTuples]
    rw [hfilt_drop]
    have hpull : ∀ xs : List (List (ZMod q)),
        (xs.map fun τ => MvPolynomial.C (bkpRowScalar q n i τ) *
          bkpTupleProdLin q n (rowSupport M i) τ).sum =
        MvPolynomial.C (-(expanderModQDual q n i)) *
          ((xs.map fun τ => MvPolynomial.C τ.sum *
              bkpTupleProdLin q n (rowSupport M i) τ).sum -
            MvPolynomial.C (b i) *
              (xs.map (bkpTupleProdLin q n (rowSupport M i))).sum) := by
      intro xs; induction xs with
      | nil => simp
      | cons τ τs ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          dsimp only [bkpRowScalar]
          rw [map_mul, map_sub]; exact ring_row_scalar _ _ _ _ _ _
    rw [hpull, (bkpTupleProdLin_moments q n (rowSupport M i)).1,
      (bkpTupleProdLin_moments q n (rowSupport M i)).2, mul_one]
  · have hswap : ∀ ts : List (List (ZMod q)),
        (ts.map fun τ => ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            (MvPolynomial.C (bkpRowScalar q n i τ) *
              bkpTupleErrCoeff q n
                (rowSupport M i) τ j k₁ k₂) *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0).sum =
        ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            (ts.map fun τ => MvPolynomial.C (bkpRowScalar q n i τ) *
              bkpTupleErrCoeff q n
                (rowSupport M i) τ j k₁ k₂).sum *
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
    exact hswap (bkpFiltTuples q n i)

private theorem bkpRow_zip_sum (q n : Nat) [Fact q.Prime] (hn1 : 1 ≤ n) :
    ((((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).zip
      (((List.finRange (2 * n)).flatMap fun i =>
        modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).map
          (clausePoly (ZMod q)))).map
        fun p => p.1 * p.2).sum =
    1 - ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
      if k₁.val < k₂.val then
        bkpExclMult q n j k₁ k₂ *
          (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
      else 0 := by
  let M := explicitExpanderMat n
  let u := expanderModQDual q n
  let b := expanderModQRHS q n 1
  obtain ⟨hker, hrhs⟩ := expanderModQDual_spec q n hn1 1
  have hrow_blk_len : ∀ i : Fin (2 * n),
      (bkpRowBlock q n i).length = (modQRowClauses q n (rowSupport M i) (b i)).length := by
    intro i; simp [bkpRowBlock, modQRowClauses, bkpFiltTuples, M, b]
  have hfl : ∀ is : List (Fin (2 * n)),
      (((is.flatMap (bkpRowBlock q n)).zip
        ((is.flatMap fun i => modQRowClauses q n (rowSupport M i) (b i)).map
          (clausePoly (ZMod q)))).map fun p => p.1 * p.2).sum =
      (is.map fun i => ((bkpFiltTuples q n i).map fun τ =>
        MvPolynomial.C (bkpRowScalar q n i τ) *
          clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ)).sum).sum := by
    intro is; induction is with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
        rw [List.zip_append (by rw [hrow_blk_len i, List.length_map]),
          List.map_append, List.sum_append, ih]
        congr 1
        dsimp only [bkpRowBlock, modQRowClauses]
        rw [List.map_map]
        have hzm : ∀ ts : List (List (ZMod q)),
            (((ts.map fun τ => MvPolynomial.C (bkpRowScalar q n i τ)).zip
              (ts.map (clausePoly (ZMod q) ∘ forbidModQTupleClause q n (rowSupport M i)))).map
                fun p => p.1 * p.2) =
            ts.map fun τ => MvPolynomial.C (bkpRowScalar q n i τ) *
              clausePoly (ZMod q) (forbidModQTupleClause q n (rowSupport M i) τ) := by
          intro ts; induction ts with
          | nil => rfl
          | cons t ts' iht => simp [iht]
        exact congrArg List.sum (hzm (bkpFiltTuples q n i))
  rw [hfl (List.finRange (2 * n))]
  rw [List.map_congr_left fun i _ => bkpRow_i_eq q n i, list_map_add_sum]
  have hlin_one : ((List.finRange (2 * n)).map fun i =>
      MvPolynomial.C (-(u i)) * (((rowSupport M i).map (bkpColLinPoly q n)).sum - MvPolynomial.C (b i))).sum =
      1 := by
    rw [finRange_map_sum]
    have hrow_fin : ∀ i : Fin (2 * n),
        ((rowSupport M i).map (bkpColLinPoly q n)).sum =
          ∑ j : Fin n, if M i j then bkpColLinPoly q n j else 0 := by
      intro i
      rw [list_map_sum_toFinset (rowSupport M i) (bkpColLinPoly q n) ((List.nodup_finRange n).filter _),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [rowSupport]
    simp_rw [hrow_fin, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol_zero : (∑ j : Fin n, ∑ i : Fin (2 * n),
        MvPolynomial.C (-(u i)) * if M i j then bkpColLinPoly q n j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfac : (∑ i : Fin (2 * n), MvPolynomial.C (-(u i)) * if M i j then bkpColLinPoly q n j else 0) =
          MvPolynomial.C (-(zmodMatT M u j)) * bkpColLinPoly q n j := by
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
        rw [finRange_map_sum] at h1; exact h1
      have hrew : -(∑ i : Fin (2 * n),
          (MvPolynomial.C (-(u i)) : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) *
            MvPolynomial.C (b i)) = MvPolynomial.C (∑ i : Fin (2 * n), u i * b i) := by
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [← map_mul, neg_mul, map_neg, neg_neg]
      rw [hrew, hinner, map_one]
    rw [hcol_zero, zero_sub, hconst_one]
  have herr_neg :
      ((List.finRange (2 * n)).map fun i =>
        ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            ((bkpFiltTuples q n i).map fun τ =>
              MvPolynomial.C (bkpRowScalar q n i τ) *
                bkpTupleErrCoeff q n
                  (rowSupport M i) τ j k₁ k₂).sum *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0).sum =
      -(∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
        if k₁.val < k₂.val then
          bkpExclMult q n j k₁ k₂ *
            (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
        else 0) := by
    have hswap : ∀ is : List (Fin (2 * n)),
        (is.map fun i => ∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            ((bkpFiltTuples q n i).map fun τ =>
              MvPolynomial.C (bkpRowScalar q n i τ) *
                bkpTupleErrCoeff q n
                  (rowSupport M i) τ j k₁ k₂).sum *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0).sum =
        -(∑ j : Fin n, ∑ k₁ : Fin (q - 1), ∑ k₂ : Fin (q - 1),
          if k₁.val < k₂.val then
            (is.map fun i => ((bkpFiltTuples q n i).map fun τ =>
              -(MvPolynomial.C (bkpRowScalar q n i τ) *
                bkpTupleErrCoeff q n
                  (rowSupport M i) τ j k₁ k₂)).sum).sum *
              (MvPolynomial.X (modQVar q n j k₁) * MvPolynomial.X (modQVar q n j k₂))
          else 0) := by
      intro is; induction is with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rw [bkp_sum3_lt_neg, bkp_sum3_lt_neg, bkp_sum3_lt_add]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₁ _ =>
            Finset.sum_congr rfl fun k₂ _ => ?_
          split_ifs
          · rw [list_map_neg_sum, add_mul, neg_mul, neg_add, neg_neg]
          · simp
    exact hswap (List.finRange (2 * n))
  rw [hlin_one, herr_neg, sub_eq_add_neg]

private theorem bkpExclMult_size (q n : Nat) [Fact q.Prime] (j : Fin n) (k₁ k₂ : Fin (q - 1)) :
    polySize (bkpExclMult q n j k₁ k₂) ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  dsimp only [bkpExclMult]
  refine le_trans (list_sum_polySize_le _) ?_
  rw [List.map_map]
  have hsum_i : ((List.finRange (2 * n)).map (polySize ∘ fun i =>
      ((bkpFiltTuples q n i).map fun τ =>
        -(MvPolynomial.C (bkpRowScalar q n i τ) *
          bkpTupleErrCoeff q n
            (rowSupport (explicitExpanderMat n) i) τ j k₁ k₂)).sum)).sum ≤
      (2 * n) * (q ^ 8 * (8 * (q * 2 ^ q) ^ 8)) := by
    refine finRange_map_sum_le _ (q ^ 8 * (8 * (q * 2 ^ q) ^ 8)) fun i => ?_
    dsimp only [Function.comp_def]
    refine le_trans (list_sum_polySize_le _) ?_
    have hper_t : ∀ y ∈ ((bkpFiltTuples q n i).map fun τ =>
        polySize (-(MvPolynomial.C (bkpRowScalar q n i τ) *
          bkpTupleErrCoeff q n
            (rowSupport (explicitExpanderMat n) i) τ j k₁ k₂))),
        y ≤ 8 * (q * 2 ^ q) ^ 8 := by
      intro y hy; obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hy
      rw [polySize_neg]
      refine le_trans (polySize_mul_le _ _) ?_
      have h1 := polySize_C_le (R := ZMod q) (n := (q - 1) * n) (bkpRowScalar q n i τ)
      have h2 := bkpTupleErrCoeff_size q n (rowSupport (explicitExpanderMat n) i) τ j k₁ k₂
      have hrow8 := rowSupport_length_le_8 n i
      have h3 : (rowSupport (explicitExpanderMat n) i).length *
          (q * 2 ^ q) ^ (rowSupport (explicitExpanderMat n) i).length ≤ 8 * (q * 2 ^ q) ^ 8 :=
        Nat.mul_le_mul hrow8 (Nat.pow_le_pow_right (by positivity) hrow8)
      calc polySize (MvPolynomial.C (bkpRowScalar q n i τ) : MvPolynomial _ (ZMod q)) * _
          ≤ 1 * (8 * (q * 2 ^ q) ^ 8) := Nat.mul_le_mul h1 (le_trans h2 h3)
        _ = 8 * (q * 2 ^ q) ^ 8 := Nat.one_mul _
    rw [List.map_map]
    have hsum_t := List.sum_le_length_nsmul _ (8 * (q * 2 ^ q) ^ 8) hper_t
    rw [List.length_map, smul_eq_mul] at hsum_t
    have hflen : (bkpFiltTuples q n i).length ≤ q ^ 8 := by
      dsimp only [bkpFiltTuples]
      refine le_trans (List.length_filter_le _ _) ?_
      rw [allZModQTuples_length]; exact Nat.pow_le_pow_right (by omega) (rowSupport_length_le_8 n i)
    exact le_trans hsum_t (Nat.mul_le_mul_right _ hflen)
  exact le_trans hsum_i (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)

private theorem bkpExcl_zip_size_bound (q n : Nat) [Fact q.Prime] :
    ((((List.finRange n).flatMap (bkpExclBlock q n)).zip
      (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
        fun p => polySize p.1 * polySize p.2).sum ≤
    n * q ^ 2 * (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) := by
  have hmem_bd : ∀ x ∈ ((((List.finRange n).flatMap (bkpExclBlock q n)).zip
      (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
        fun p => polySize p.1 * polySize p.2),
      x ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4 := by
    intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
    have hp1 := (List.of_mem_zip hzip).1
    have hp2 := (List.of_mem_zip hzip).2
    obtain ⟨j, _, hj1⟩ := List.mem_flatMap.mp hp1
    dsimp only [bkpExclBlock] at hj1
    obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp hj1
    obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
    have h1 : polySize p₁ ≤ 2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) := by
      by_cases hlt : k₁.val < k₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2
        exact bkpExclMult_size q n j k₁ k₂
      · simp [hlt] at hk2
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hp2
    obtain ⟨j', _, hj2⟩ := List.mem_flatMap.mp hcl
    dsimp only [modQExclClauses] at hj2
    obtain ⟨a₁, _, ha1⟩ := List.mem_flatMap.mp hj2
    obtain ⟨a₂, _, ha2⟩ := List.mem_filterMap.mp ha1
    have h2 : polySize (clausePoly (ZMod q) cl) ≤ 4 := by
      by_cases hlt : a₁.val < a₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at ha2; subst ha2
        have hlen2 : ([⟨modQVar q n j' a₁, false⟩, ⟨modQVar q n j' a₂, false⟩] : Clause _).length = 2 := rfl
        exact le_trans (polySize_clausePoly_le (ZMod q) _) (by rw [hlen2]; decide)
      · simp [hlt] at ha2
    exact Nat.mul_le_mul h1 h2
  have hlen_excl : ((List.finRange n).flatMap (bkpExclBlock q n)).length =
      (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q))).length := by
    rw [List.length_map, List.length_flatMap, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => bkpExclBlock_length q n j)
  have hsum := List.sum_le_length_nsmul _ (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) hmem_bd
  rw [List.length_map, List.length_zip, hlen_excl, min_self, ← hlen_excl, smul_eq_mul] at hsum
  have hlen_le : ((List.finRange n).flatMap (bkpExclBlock q n)).length ≤ n * q ^ 2 := by
    rw [List.length_flatMap]
    refine finRange_map_sum_le _ (q ^ 2) fun j => ?_
    rw [bkpExclBlock_length q n j]; dsimp only [modQExclClauses]; rw [List.length_flatMap]
    have hs : ((List.finRange (q - 1)).map fun k₁ =>
        ((List.finRange (q - 1)).filterMap fun k₂ =>
          if k₁.val < k₂.val then some ([⟨modQVar q n j k₁, false⟩, ⟨modQVar q n j k₂, false⟩] : Clause _)
          else none).length).sum ≤ (q - 1) * q :=
      finRange_map_sum_le _ q fun _ => le_trans (List.length_filterMap_le _ _) (by simp)
    exact le_trans hs (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1))
  exact le_trans hsum (Nat.mul_le_mul_right _ hlen_le)

private theorem bkpRow_zip_size_bound (q n : Nat) [Fact q.Prime] (hn0 : n ≠ 0) :
    ((((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).zip
      (((List.finRange (2 * n)).flatMap fun i =>
        modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).map
          (clausePoly (ZMod q)))).map
        fun p => polySize p.1 * polySize p.2).sum ≤
    2 * n * q ^ 8 * 2 ^ (8 * q) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hdef : expanderModQCNF q n =
      modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1) := by
    simp [expanderModQCNF, hn0]
  have hmem_bd : ∀ x ∈ ((((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).zip
      (((List.finRange (2 * n)).flatMap fun i =>
        modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).map
          (clausePoly (ZMod q)))).map
        fun p => polySize p.1 * polySize p.2),
      x ≤ 2 ^ (8 * q) := by
    intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
    have hp1 := (List.of_mem_zip hzip).1
    have hp2 := (List.of_mem_zip hzip).2
    obtain ⟨i, _, hi1⟩ := List.mem_flatMap.mp hp1
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hi1
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hp2
    have hcl_mem : cl ∈ expanderModQCNF q n := by rw [hdef]; exact List.mem_append_right _ hcl
    have hcl_len := (expanderModQCNF_props q n).1 cl hcl_mem
    have h1 := polySize_C_le (R := ZMod q) (n := (q - 1) * n) (bkpRowScalar q n i τ)
    have h2 : polySize (clausePoly (ZMod q) cl) ≤ 2 ^ (8 * q) :=
      le_trans (polySize_clausePoly_le (ZMod q) cl)
        (Nat.pow_le_pow_right (by decide) (le_trans hcl_len (Nat.mul_le_mul_left 8 (Nat.sub_le q 1))))
    exact le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq (Nat.one_mul _))
  have hlen_rows : ((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).length =
      (((List.finRange (2 * n)).flatMap fun i =>
        modQRowClauses q n (rowSupport (explicitExpanderMat n) i) (expanderModQRHS q n 1 i)).map
          (clausePoly (ZMod q))).length := by
    rw [List.length_map, List.length_flatMap, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun i _ => by simp [bkpRowBlock, modQRowClauses, bkpFiltTuples])
  have hsum := List.sum_le_length_nsmul _ (2 ^ (8 * q)) hmem_bd
  rw [List.length_map, List.length_zip, hlen_rows, min_self, ← hlen_rows, smul_eq_mul] at hsum
  have hlen_le : ((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).length ≤ 2 * n * q ^ 8 := by
    rw [List.length_flatMap]
    refine finRange_map_sum_le _ (q ^ 8) fun i => ?_
    dsimp only [bkpRowBlock, bkpFiltTuples]; rw [List.length_map]
    refine le_trans (List.length_filter_le _ _) ?_
    rw [allZModQTuples_length]; exact Nat.pow_le_pow_right (by omega) (rowSupport_length_le_8 n i)
  exact le_trans hsum (Nat.mul_le_mul_right _ hlen_le)

private theorem bkp_fin_zip_sum {α β : Type} [AddCommMonoid β]
    (f : α → α → β) :
    ∀ (l₁ l₂ : List α) (hl : l₁.length = l₂.length),
      (∑ idx : Fin l₂.length, f (l₁[idx.val]'(by rw [hl]; exact idx.isLt)) l₂[idx.val]) =
      ((l₁.zip l₂).map fun p => f p.1 p.2).sum
  | [], [], _ => by simp
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | a :: as, b :: bs, hl => by
      simp only [List.length_cons] at hl ⊢
      rw [Fin.sum_univ_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      exact congrArg (f a b + ·) (bkp_fin_zip_sum f as bs (by omega))

/-- **Polynomial-Size `ZMod q` `AlgNSRefutation` of `expanderModQCNF q n` (`expanderModQCNF_zmodq_algNS_poly`):**
for every prime `q`, there exists a constant `C_q` such that for every `n`, `expanderModQCNF q n`
admits a zero-Boolean-axiom `AlgNSRefutation (ZMod q)` of monomial size `≤ C_q * (n + 2) ^ 2`. -/
theorem expanderModQCNF_zmodq_algNS_poly (q : Nat) [Fact q.Prime] :
    ∃ C_q : Nat, ∀ n : Nat,
      ∃ π : AlgNSRefutation (ZMod q) ((expanderModQCNF q n).map (clausePoly (ZMod q))),
        π.size ≤ C_q * (n + 2) ^ 2 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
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
    have hbool0 : (∑ i : Fin ((q - 1) * 0),
        polySize (False.elim (by have := i.isLt; simp at this) :
          MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) * 2) = 0 :=
      Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; simp at this)
    let oneL : List (MvPolynomial (Fin ((q - 1) * 0)) (ZMod q)) := [1]
    let sys0 := (expanderModQCNF q 0).map (clausePoly (ZMod q))
    have hsum1 : (∑ j : Fin sys0.length,
        polySize (oneL[j.val]'(by have := j.isLt; simp only [sys0, hdef, List.length_map,
          List.length_singleton] at this; exact this)) *
          polySize sys0[j.val]) ≤ 1 := by
      rw [bkp_fin_zip_sum (fun p f => polySize p * polySize f) oneL sys0 (by simp [oneL, sys0, hdef])]
      simp [oneL, sys0, hdef, clausePoly]; exact h1
    rw [hbool0, add_zero]
    dsimp only [oneL, sys0] at hsum1
    have hpos : 1 ≤ (q + 4) ^ 24 * 2 ^ (8 * q + 4) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
    have h2 : 2 ≤ C_q * (0 + 2) ^ 2 := by dsimp only [C_q]; omega
    exact le_trans (Nat.add_le_add_right hsum1 1) h2
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let b := expanderModQRHS q n 1
    have hdef : expanderModQCNF q n = modQLinearSystemCNF q M b := by simp [expanderModQCNF, hn0, M, b]
    let axPolys := ((List.finRange n).flatMap (bkpExclBlock q n)) ++
      ((List.finRange (2 * n)).flatMap (bkpRowBlock q n))
    let cnfPolys := (expanderModQCNF q n).map (clausePoly (ZMod q))
    have hlen_excl : ((List.finRange n).flatMap (bkpExclBlock q n)).length =
        (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q))).length := by
      rw [List.length_map, List.length_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun j _ => bkpExclBlock_length q n j)
    have hlen_rows : ((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).length =
        (((List.finRange (2 * n)).flatMap fun i =>
          modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q))).length := by
      rw [List.length_map, List.length_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun i _ => by
        simp [bkpRowBlock, modQRowClauses, bkpFiltTuples, M, b])
    have haxLen : axPolys.length = cnfPolys.length := by
      dsimp only [axPolys, cnfPolys]; rw [hdef]; dsimp only [modQLinearSystemCNF]
      rw [List.map_append, List.length_append, List.length_append, hlen_excl, hlen_rows]
    have hzip_split : ∀ {β : Type} [AddCommMonoid β]
        (g : MvPolynomial (Fin ((q - 1) * n)) (ZMod q) →
          MvPolynomial (Fin ((q - 1) * n)) (ZMod q) → β),
        ((axPolys.zip cnfPolys).map fun p => g p.1 p.2).sum =
        ((((List.finRange n).flatMap (bkpExclBlock q n)).zip
          (((List.finRange n).flatMap (modQExclClauses q n)).map (clausePoly (ZMod q)))).map
            fun p => g p.1 p.2).sum +
        ((((List.finRange (2 * n)).flatMap (bkpRowBlock q n)).zip
          (((List.finRange (2 * n)).flatMap fun i =>
            modQRowClauses q n (rowSupport M i) (b i)).map (clausePoly (ZMod q)))).map
            fun p => g p.1 p.2).sum := by
      intro β _ g
      dsimp only [axPolys, cnfPolys]; rw [hdef]; dsimp only [modQLinearSystemCNF]
      rw [List.map_append, List.zip_append hlen_excl, List.map_append, List.sum_append]
    have hsum_eq :
        (∑ idx : Fin cnfPolys.length,
          (axPolys[idx.val]'(by rw [haxLen]; exact idx.isLt)) * cnfPolys[idx.val]) +
        (∑ v : Fin ((q - 1) * n), (0 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) *
          (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 1 := by
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      rw [bkp_fin_zip_sum (· * ·) axPolys cnfPolys haxLen, hzip_split (· * ·),
        bkpExcl_zip_sum q n, bkpRow_zip_sum q n hn1, add_sub_cancel]
    let π : AlgNSRefutation (ZMod q) cnfPolys := ⟨axPolys, haxLen, fun _ => 0, hsum_eq⟩
    refine ⟨π, ?_⟩
    dsimp only [AlgNSRefutation.size, π]
    have hbool0 : (∑ i : Fin ((q - 1) * n), polySize (0 : MvPolynomial (Fin ((q - 1) * n)) (ZMod q)) * 2) = 0 := by
      simp [polySize]
    rw [hbool0, add_zero, bkp_fin_zip_sum (fun p f => polySize p * polySize f) axPolys cnfPolys haxLen,
      hzip_split (fun p f => polySize p * polySize f)]
    have hexcl_zip_bd := bkpExcl_zip_size_bound q n
    have hrow_zip_bd := bkpRow_zip_size_bound q n hn0
    have hn_sq : n ≤ (n + 2) ^ 2 := le_trans (Nat.le_add_right n 2) (Nat.le_self_pow (by decide) (n + 2))
    have hn2_sq : n * n ≤ (n + 2) ^ 2 := by
      rw [← Nat.pow_two]; exact Nat.pow_le_pow_left (Nat.le_add_right n 2) 2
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
        have h16_le : 16 ≤ (q + 4) ^ 2 :=
          le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
        have hq20 : q ^ 18 * 16 ≤ (q + 4) ^ 24 := by
          calc q ^ 18 * 16
              ≤ (q + 4) ^ 18 * (q + 4) ^ 2 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 18) h16_le
            _ = (q + 4) ^ 20 := (Nat.pow_add _ 18 2).symm
            _ ≤ (q + 4) ^ 24 := Nat.pow_le_pow_right (by omega) (by decide)
        have h66_le : 66 * q ^ 18 ≤ (q + 4) ^ 24 * 16 := by
          calc 66 * q ^ 18
              ≤ 256 * q ^ 18 := Nat.mul_le_mul_right _ (by decide)
            _ = (q ^ 18 * 16) * 16 := by
                rw [Nat.mul_comm 256, show (256 : Nat) = 16 * 16 by decide, ← Nat.mul_assoc]
            _ ≤ (q + 4) ^ 24 * 16 := Nat.mul_le_mul_right 16 hq20
        exact le_trans hsum_le h66_le
      dsimp only [C_q]
      rw [h64, ← Nat.add_mul]
      calc (64 * q ^ 18 + 2 * q ^ 8) * 2 ^ (8 * q) + 1
          ≤ ((q + 4) ^ 24 * 16) * 2 ^ (8 * q) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hq18) 1
        _ = (q + 4) ^ 24 * (2 ^ (8 * q) * 16) + 1 := by
            rw [Nat.mul_assoc, Nat.mul_comm 16 (2 ^ (8 * q))]
        _ = (q + 4) ^ 24 * 2 ^ (8 * q + 4) + 1 := by rw [h2pow]
        _ ≤ (q + 4) ^ 24 * 2 ^ (8 * q + 4) + 100 := Nat.add_le_add_left (by decide) _
    have hexcl_row_le := Nat.add_le_add_right (Nat.add_le_add hexcl_zip_bd hrow_zip_bd) 1
    let A := q ^ 2 * (2 * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4)
    let B := 2 * q ^ 8 * 2 ^ (8 * q)
    have hrearr1 : n * q ^ 2 * (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) = A * (n * n) := by
      dsimp only [A]; ring
    have hrearr2 : 2 * n * q ^ 8 * 2 ^ (8 * q) = B * n := by
      dsimp only [B]; rw [Nat.mul_right_comm 2 n (q ^ 8), Nat.mul_right_comm (2 * q ^ 8) n]
    calc _ ≤ n * q ^ 2 * (2 * n * q ^ 8 * (8 * (q * 2 ^ q) ^ 8) * 4) +
            2 * n * q ^ 8 * 2 ^ (8 * q) + 1 := hexcl_row_le
      _ = A * (n * n) + B * n + 1 := by rw [hrearr1, hrearr2]
      _ ≤ A * (n + 2) ^ 2 + B * (n + 2) ^ 2 + 1 * (n + 2) ^ 2 := by
            have h1_sq : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
            exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A hn2_sq)
              (Nat.mul_le_mul_left B hn_sq)) (by omega)
      _ = (A + B + 1) * (n + 2) ^ 2 := by rw [← Nat.add_mul, ← Nat.add_mul]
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
  let C_lb := 2000000000 * q ^ 2
  have hq_sq_ge4 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
  have hq_le_sq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have hC_ge_8b : 8000000000 ≤ C_lb :=
    le_trans (by decide) (Nat.mul_le_mul_left 2000000000 hq_sq_ge4)
  have hClb1 : 1 ≤ C_lb := le_trans (by decide) hC_ge_8b
  refine ⟨C_lb, hClb1, fun n hn => ?_⟩
  have hn8b : 8000000000 ≤ n := le_trans hC_ge_8b hn
  have hn8 : 8 ≤ n := le_trans (by decide) hn8b
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderModQCNF q n = modQLinearSystemCNF q (explicitExpanderMat n) (expanderModQRHS q n 1) := by
    simp [expanderModQCNF, hn0]
  let M := explicitExpanderMat n
  let b := expanderModQRHS q n 1
  have hexp : IsBoundaryExpander M (n / 604) 2 := explicitExpanderMat_boundary_expander n hn8
  have hwt8 : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n hn8
  let K_par := (n / 604) / 3
  let D_Z := K_par - 2
  have hK17 : 17 ≤ K_par := by dsimp only [K_par]; omega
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
              exact congrArg (_ * ·) (ih hnd.2)
        rw [hlist _ (List.nodup_finRange _)]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext k; simp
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
      have hτ_len : τ.length = (rowSupport M i).length :=
        allZModQTuples_mem_length q (rowSupport M i).length τ hτ_mem
      let Ψ (vs : List (Fin n)) (ts : List (ZMod q)) :=
        Φ (clausePoly F (forbidModQTupleClause q n vs ts))
      let g := Ψ (rowSupport M i) τ
      have hg_props : ∀ (vs : List (Fin n)) (ts : List (ZMod q)), vs.Nodup → ts.length = vs.length →
          ZModGroupAlg.algSupportWtLe vs.length (Ψ vs ts) ∧
          ZModGroupAlg.basis (fun j => if j ∈ vs then (1 : ZMod q) else 0) * Ψ vs ts =
            rootPow ω ts.sum • Ψ vs ts := by
        intro vs; induction vs with
        | nil =>
            intro ts _ hlen; cases ts with
            | nil =>
                refine ⟨by simp [Ψ, forbidModQTupleClause, clausePoly, ZModGroupAlg.algSupportWtLe_one], ?_⟩
                have hz : (fun _ : Fin n => (0 : ZMod q)) = 0 := rfl
                simp [Ψ, forbidModQTupleClause, clausePoly, hz, ZModGroupAlg.basis_zero, rootPow_zero]
            | cons _ _ => simp at hlen
        | cons j js ih =>
            intro ts hnd hlen; cases ts with
            | nil => simp at hlen
            | cons t ts' =>
                rw [List.nodup_cons] at hnd
                obtain ⟨ihw, ihe⟩ := ih ts' hnd.2 (by simpa using hlen)
                have hΦ_cons : Ψ (j :: js) (t :: ts') = modQIdemp ω j t * Ψ js ts' := by
                  simp only [Ψ, forbidModQTupleClause, clausePoly, List.map_append, List.prod_append, map_mul]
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
                        (modQIdemp ω j t * Ψ js ts')
                      = (ZModGroupAlg.basis (zmodUnitVec j 1) * modQIdemp ω j t) *
                        (ZModGroupAlg.basis (fun x => if x ∈ js then (1 : ZMod q) else 0) * Ψ js ts') :=
                          mul_mul_mul_comm _ _ _ _
                    _ = (rootPow ω (1 * t) • modQIdemp ω j t) * (rootPow ω ts'.sum • Ψ js ts') := by
                        rw [basis_unitVec_mul_modQIdemp hω, ihe]
                    _ = (rootPow ω t * rootPow ω ts'.sum) • (modQIdemp ω j t * Ψ js ts') := by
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
  have hpc_lb : ∀ π : PCProof F ((expanderModQCNF q n).map (clausePoly F)), D_Z < π.deg := by
    rw [hdef]; intro π
    exact pc_deg_lb_of_groupAlg_R M hexp b (rootPow_zero ω) (rootPow_add hω)
      (by omega) (Nat.mul_div_le (n / 604) 3) (by dsimp only [D_Z]; omega)
      (algebraMap F K_alg) gen (modQColOf q n hq2) genCoeffs hgen_decomp hgen_idemp hax_zero π
  have hpcr_lb : ∀ π : PCRProof F (expanderModQCNF q n), D_Z < π.deg := by
    intro π
    obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin ((q - 1) * n) => (0 : Fin 1)) π
    exact Nat.lt_of_lt_of_le (hpc_lb π') hdeg_le
  have hK_eq : K_par = n / 1812 := by dsimp only [K_par]; rw [Nat.div_div_eq_div_mul]
  have hdiv_lt : n / C_lb < D_Z := by
    have hC_ge : 1000000 ≤ C_lb := le_trans (by decide) hC_ge_8b
    have h1 : n / C_lb ≤ n / 1000000 := Nat.div_le_div_left hC_ge (by decide)
    dsimp only [D_Z]; rw [hK_eq]; omega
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
  have hnum_ge : n / 4000 ≤ D_Z - (cnfMaxLen (expanderModQCNF q n) + 1) := by
    have hq_le : 8 * (q - 1) + 1 ≤ n / 4000 := by
      have h1 : 8 * q ≤ C_lb / 4000 := by
        have hdiv : 500000 * q ^ 2 ≤ C_lb / 4000 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by dsimp only [C_lb]; rw [Nat.mul_right_comm])
        have h8q : 8 * q ≤ 500000 * q ^ 2 := Nat.mul_le_mul (by decide) hq_le_sq
        omega
      have h2 : C_lb / 4000 ≤ n / 4000 := Nat.div_le_div_right hn
      omega
    dsimp only [D_Z]; rw [hK_eq]; omega
  have hden_le : 8 * ((q - 1) * n) ≤ 8 * q * n := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right n (Nat.sub_le q 1))
  have hden_pos : 0 < 8 * ((q - 1) * n) := by
    have : 0 < q - 1 := by omega
    have : 0 < n := by omega
    positivity
  calc n / C_lb ≤ (n / 4000) ^ 2 / (8 * q * n) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have hq1 : (n / C_lb) * (8 * q * n) ≤ (n / 4000) * (n / 4000) := by
          have h1 : n / C_lb * C_lb ≤ n := Nat.div_mul_le_self n C_lb
          have hC_ge : 8 * q * (4 * 4000 * 4000) ≤ C_lb := by
            have hmul : 8 * q * (4 * 4000 * 4000) = 512000000 * q := by
              rw [Nat.mul_right_comm 8 q]
            rw [hmul]; exact Nat.mul_le_mul (by decide) hq_le_sq
          have hmul_le : (n / C_lb) * (8 * q * (4 * 4000 * 4000)) ≤ n :=
            le_trans (Nat.mul_le_mul_left _ hC_ge) h1
          have hsq : (n / C_lb) * (8 * q * n) * (4 * 4000 * 4000) ≤ n * n := by
            calc (n / C_lb) * (8 * q * n) * (4 * 4000 * 4000)
                = ((n / C_lb) * (8 * q * (4 * 4000 * 4000))) * n := by
                    rw [Nat.mul_assoc (n / C_lb), Nat.mul_assoc (8 * q) n,
                      Nat.mul_comm n (4 * 4000 * 4000), ← Nat.mul_assoc (8 * q),
                      ← Nat.mul_assoc (n / C_lb)]
              _ ≤ n * n := Nat.mul_le_mul_right n hmul_le
          have h2n : n ≤ 2 * (4000 * (n / 4000)) := by
            have := Nat.div_add_mod n 4000; have := Nat.mod_lt n (by decide : 0 < 4000); omega
          have h4sq : n * n ≤ (4 * 4000 * 4000) * ((n / 4000) * (n / 4000)) := by
            calc n * n ≤ (2 * (4000 * (n / 4000))) * (2 * (4000 * (n / 4000))) :=
                  Nat.mul_le_mul h2n h2n
              _ = (4 * 4000 * 4000) * ((n / 4000) * (n / 4000)) := by
                  rw [Nat.mul_mul_mul_comm 2 (4000 * (n / 4000)) 2 (4000 * (n / 4000)),
                    Nat.mul_mul_mul_comm 4000 (n / 4000) 4000 (n / 4000),
                    ← Nat.mul_assoc (2 * 2), show (2 * 2) * (4000 * 4000) = 4 * 4000 * 4000 by decide]
          exact Nat.le_of_mul_le_mul_right
            (le_trans hsq (by rw [Nat.mul_comm (4 * 4000 * 4000)] at h4sq; exact h4sq)) (by decide)
        simpa only [Nat.pow_two] using hq1
    _ ≤ (D_Z - (cnfMaxLen (expanderModQCNF q n) + 1)) ^ 2 / (8 * q * n) :=
        Nat.div_le_div_right (Nat.pow_le_pow_left hnum_ge 2)
    _ ≤ (D_Z - (cnfMaxLen (expanderModQCNF q n) + 1)) ^ 2 / (8 * ((q - 1) * n)) :=
        Nat.div_le_div_left hden_le hden_pos

private theorem bkp_poly_of_algNS_sim (s : Nat) [Fact s.Prime]
    (sys : CNFProofSystem)
    (hsim : ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n}
      (π : (algNSCNFSystem (ZMod s)).Proof cnf),
      ∃ π' : sys.Proof cnf, sys.size π' ≤ c * ((algNSCNFSystem (ZMod s)).size π + cnfSize cnf + n + 2) ^ k)
    (C_s C_sz C_v : Nat)
    (hns : ∀ n, ∃ π : (algNSCNFSystem (ZMod s)).Proof (expanderModQCNF s n),
      (algNSCNFSystem (ZMod s)).size π ≤ C_s * (n + 2) ^ 2)
    (hcs : ∀ n, cnfSize (expanderModQCNF s n) ≤ C_sz * (n + 2))
    (hV : ∀ n, (s - 1) * n ≤ C_v * (n + 2)) :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : sys.Proof (expanderModQCNF s n), sys.size π ≤ C * (n + 2) ^ d := by
  obtain ⟨c, k, hsim⟩ := hsim
  let A := C_s + C_sz + C_v + 1
  refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
  obtain ⟨p0, hp0⟩ := hns n
  obtain ⟨p1, hp1⟩ := hsim p0
  refine ⟨p1, le_trans hp1 ?_⟩
  have h1 : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by decide) (n + 2)
  have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (n := 2) (by omega) 2
  have hZ : (algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2 ≤
      A * (n + 2) ^ 2 := by
    have h1s : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
    have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
    have h1' := hcs n; have h2' := hV n
    have hsum : (algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2 ≤
        C_s * (n + 2) ^ 2 + C_sz * (n + 2) ^ 2 + C_v * (n + 2) ^ 2 + 1 * (n + 2) ^ 2 := by omega
    refine le_trans hsum (Nat.le_of_eq ?_)
    dsimp only [A]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  calc c * ((algNSCNFSystem (ZMod s)).size p0 + cnfSize (expanderModQCNF s n) + (s - 1) * n + 2) ^ k
      ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
    _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ (c * A ^ k) * (n + 2) ^ (max 1 (2 * k)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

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
    have hV : ∀ n, (s - 1) * n ≤ C_v * (n + 2) := fun n =>
      Nat.mul_le_mul (Nat.sub_le s 1) (Nat.le_add_right n 2)
    have hcs : ∀ n, cnfSize (expanderModQCNF s n) ≤ C_sz * (n + 2) :=
      fun n => (expanderModQCNF_props s n).2
    have hns_s' : ∀ n, ∃ π : (algNSCNFSystem (ZMod s)).Proof (expanderModQCNF s n),
        (algNSCNFSystem (ZMod s)).size π ≤ C_s * (n + 2) ^ 2 := fun n => by
      obtain ⟨π, hπ⟩ := hns_s n; exact ⟨π, hπ⟩
    obtain ⟨Cpc, dpc, hdpc, hpc_ub⟩ :=
      bkp_poly_of_algNS_sim s (pcCNFSystem (ZMod s)) (pc_p_simulates_algNS (ZMod s)) C_s C_sz C_v hns_s' hcs hV
    obtain ⟨Cpcr, dpcr, hdpcr, hpcr_ub⟩ :=
      bkp_poly_of_algNS_sim s (pcrCNFSystem (ZMod s)) (pcr_p_simulates_algNS (ZMod s)) C_s C_sz C_v hns_s' hcs hV
    have hexp_pcr_sz : ∀ n, C_lb ≤ n → ∀ π : (pcrCNFSystem (ZMod r)).Proof (expanderModQCNF s n),
        2 ^ (n / C_lb) ≤ (pcrCNFSystem (ZMod r)).size π :=
      fun n hn π => ((hexp_pcr n hn).1 π).2
    obtain ⟨C_pc_lb, hC_pc_lb, hexp_pc_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc (ZMod r))
      (fun n => (s - 1) * n) (fun n => expanderModQCNF s n) hC_lb hV hcs hexp_pcr_sz
    obtain ⟨C_ns_lb, hC_ns_lb, hexp_ns_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS (ZMod r))
      (fun n => (s - 1) * n) (fun n => expanderModQCNF s n) hC_lb hV hcs hexp_pcr_sz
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
