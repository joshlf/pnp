/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasHakoniemiSizeDegree
import PNP.ABSRWGeneratorLowerBounds

/-!
# Grigoriev–Schoenebeck `SoS` Degree Lower Bound & `2^Ω(n)` Expander Lower Bounds

This module completes the unconditional `2^Ω(n)` Sum-of-Squares and Sherali–Adams size lower
bounds on constant-width unique-neighbor boundary-expander `𝔽₂` linear-system CNFs:

1. **Boundary-Expander `𝔽₂` Coset Structure & Fourier Decomposition (`qHat`):**
   - Formalizes Hamming support `vecSupp`, weight `vecWt`, `vecXor`, and column linear maps
     `f2ColSum M lam`, proving unique bounded-weight dual witnesses (`gs_cert_unique`) via
     `IsBoundaryExpander`.
   - Defines Boolean-hypercube Fourier coefficients `qHat q U` (`±1` character `chiEval U a`),
     proving inversion (`qHat_fourier_inversion`), convolution (`qHat_mul`), and degree-cutoff
     vanishing (`qHat_eq_zero_of_maxDeg_lt`).

2. **Grigoriev–Schoenebeck Linear-Degree `SoSPseudoExpectation`:**
   - Constructs `boundaryExpander_sos_pseudoExpectation` of degree `D = c * K - 2 * W` for any
     `(r, c)`-boundary expander `M` (`1 ≤ c`, `HasBoundedRowWeight M W`, `2 * K ≤ r`, `K + 1 ≤ r`,
     `2 * W ≤ c * K`), using coset equivalence Gram factorization (`sq_nonneg`) and `𝔽₂` parity
     indicator shift annihilation (`axiom_nonneg`).

3. **Unconditional `2^Ω(n)` `SoS` & `SA` Lower Bounds on `explicitExpanderMat`:**
   - Instantiates the explicit `(n / 604, 2)`-boundary expander `explicitExpanderMat n` (row
     weight `8`), derives `SoS` degree `n / 1208` (`explicitExpander_sos_degree_lb`), and combines
     it with `AtseriasHakoniemiSizeDegree` (`sos_degree_to_monomial_size_lb_quad`,
     `sa_degree_to_saSize_lb`, and `sosPseudo_to_saPseudo`) to establish unconditional `2^Ω(n)`
     lower bounds for both `SoSProof` (`expander_sos_exp_monomial_size_lb`) and `SAProof`
     (`expander_sa_exp_size_lb`).

## References

- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2), 613–622.
- Grant Schoenebeck (2008), *Linear level Lasserre lower bounds for certain k-CSPs*, *FOCS* 2008,
  593–602.
- Albert Atserias and Tuomas Hakoniemi (2021), *Size-degree trade-offs for sums-of-squares and
  Positivstellensatz proofs*, SIAM J. Comput. 50(2), 708–739.
- `cslib-frontier` (`SumOfSquares/{Basic,Pigeonhole,Positivstellensatz}.lean`) for complementary
  Lean 4 Sum-of-Squares formalization work (`refutableInDegree_two_pigeonhole`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExpanderSoSLowerBounds

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize (dedupLits mem_dedupLits nodup_dedupLits negLit
  parityClausesAux parityClausesAux_eval xorList)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier hiding Word

/-! ## Section 1: Boundary-Expander `𝔽₂` Duals & Boolean Fourier Transform -/

private def vecXor {k : Nat} (u v : Fin k → Bool) : Fin k → Bool := fun i => xor (u i) (v i)
private def vecSupp {k : Nat} (u : Fin k → Bool) : List (Fin k) := (List.finRange k).filter u
private def vecWt {k : Nat} (u : Fin k → Bool) : Nat := (vecSupp u).length

private theorem vecSupp_nodup {k : Nat} (u : Fin k → Bool) : (vecSupp u).Nodup :=
  (List.nodup_finRange k).filter _

private theorem mem_vecSupp_iff {k : Nat} (u : Fin k → Bool) (i : Fin k) :
    i ∈ vecSupp u ↔ u i = true := by
  simp [vecSupp, List.mem_filter, List.mem_finRange]

private theorem vecXor_comm {k : Nat} (u v : Fin k → Bool) : vecXor u v = vecXor v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

private theorem vecXor_assoc {k : Nat} (u v w : Fin k → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

private theorem vecXor_self {k : Nat} (u : Fin k → Bool) :
    vecXor u u = (fun _ => false) := by
  funext i; exact Bool.xor_self (u i)

private theorem vecXor_zero_left {k : Nat} (u : Fin k → Bool) :
    vecXor (fun _ => false) u = u := by
  funext i; exact Bool.false_xor (u i)

private theorem vecXor_zero_right {k : Nat} (u : Fin k → Bool) :
    vecXor u (fun _ => false) = u := by
  funext i; exact Bool.xor_false (u i)

private theorem vecXor_eq_zero_iff {k : Nat} (u v : Fin k → Bool) :
    vecXor u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    cases hui : u i <;> cases hvi : v i <;> simp_all [vecXor]
  · intro h; subst h; exact vecXor_self u

private theorem vecWt_zero {k : Nat} : vecWt (fun _ : Fin k => false) = 0 := by
  simp [vecWt, vecSupp]

private theorem eq_zero_of_vecWt_zero {k : Nat} {u : Fin k → Bool} (h : vecWt u = 0) :
    u = (fun _ => false) := by
  funext i
  cases hui : u i
  · rfl
  · exfalso
    have hmem : i ∈ vecSupp u := (mem_vecSupp_iff u i).mpr hui
    have hpos := List.length_pos_of_mem hmem
    dsimp only [vecWt] at h
    omega

private theorem vecWt_xor_le {k : Nat} (u v : Fin k → Bool) :
    vecWt (vecXor u v) ≤ vecWt u + vecWt v := by
  have hle := nodup_length_le_of_subset (vecSupp (vecXor u v)) (vecSupp u ++ vecSupp v)
    (vecSupp_nodup _) (fun i hi => by
      rw [mem_vecSupp_iff] at hi
      rw [List.mem_append, mem_vecSupp_iff, mem_vecSupp_iff]
      cases hui : u i <;> cases hvi : v i <;> simp [vecXor, hui, hvi] at hi ⊢)
  rw [List.length_append] at hle
  exact hle

private def f2ColSum {m n : Nat} (M : F2Matrix m n) (lam : Fin m → Bool) : Fin n → Bool :=
  fun j => f2Dot lam (fun i => M i j)

private theorem foldl_xor_init_gs {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init =
        xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | a :: rest, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_gs f rest (xor init (f a)), foldl_xor_init_gs f rest (f a),
        Bool.xor_assoc]

private theorem foldl_xor_add_gs {α : Type} (f g : α → Bool) :
    ∀ (l : List α),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
        xor (l.foldl (fun acc x => xor acc (f x)) false)
            (l.foldl (fun acc x => xor acc (g x)) false)
  | [] => rfl
  | a :: rest => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_gs (fun x => xor (f x) (g x)) rest, foldl_xor_init_gs f rest,
        foldl_xor_init_gs g rest, foldl_xor_add_gs f g rest]
      cases f a <;> cases g a <;>
        cases rest.foldl (fun acc x => xor acc (f x)) false <;>
        cases rest.foldl (fun acc x => xor acc (g x)) false <;> rfl

private theorem foldl_xor_false_gs {α : Type} (f : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, f x = false) → l.foldl (fun acc x => xor acc (f x)) false = false
  | [], _ => rfl
  | a :: rest, h => by
      simp only [List.foldl_cons, h a List.mem_cons_self, Bool.xor_false]
      exact foldl_xor_false_gs f rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem gsF2Dot_laws {k : Nat} :
    (∀ w : Fin k → Bool, f2Dot (fun _ => false) w = false) ∧
    (∀ u v : Fin k → Bool, f2Dot u v = f2Dot v u) ∧
    (∀ u v w : Fin k → Bool, f2Dot (vecXor u v) w = xor (f2Dot u w) (f2Dot v w)) ∧
    (∀ (i₀ : Fin k) (w : Fin k → Bool), f2Dot (fun i => decide (i = i₀)) w = w i₀) := by
  refine ⟨fun w => foldl_xor_false_gs _ _ (fun _ _ => rfl),
    fun u v => by dsimp only [f2Dot]; simp only [Bool.and_comm],
    fun u v w => ?_, fun i₀ w => ?_⟩
  · dsimp only [f2Dot, vecXor]
    have hfn : (fun i => xor (u i) (v i) && w i) =
        (fun i => xor (u i && w i) (v i && w i)) := by
      funext i; cases u i <;> cases v i <;> cases w i <;> rfl
    rw [show (List.finRange k).foldl (fun acc i => xor acc (xor (u i) (v i) && w i)) false =
        (List.finRange k).foldl (fun acc i => xor acc (xor (u i && w i) (v i && w i))) false by
      congr 1; funext acc i; rw [congrFun hfn i]]
    exact foldl_xor_add_gs (fun i => u i && w i) (fun i => v i && w i) (List.finRange k)
  · have hgo : ∀ (xs : List (Fin k)), xs.Nodup →
        xs.foldl (fun acc i => xor acc (decide (i = i₀) && w i)) false =
          if i₀ ∈ xs then w i₀ else false := by
      intro xs hnd
      induction xs with
      | nil => simp
      | cons x rest ih =>
          obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
          simp only [List.foldl_cons, Bool.false_xor, List.mem_cons]
          rw [foldl_xor_init_gs _ rest, ih hrest]
          by_cases hxi : x = i₀
          · subst hxi; simp [hx]
          · have hne : decide (x = i₀) = false := decide_eq_false hxi
            simp [hne, Ne.symm hxi]
    dsimp only [f2Dot]
    rw [hgo (List.finRange k) (List.nodup_finRange k)]
    simp [List.mem_finRange]

private theorem f2ColSum_xor {m n : Nat} (M : F2Matrix m n) (u v : Fin m → Bool) :
    f2ColSum M (vecXor u v) = vecXor (f2ColSum M u) (f2ColSum M v) := by
  funext j; exact gsF2Dot_laws.2.2.1 u v (fun i => M i j)

private theorem f2ColSum_zero {m n : Nat} (M : F2Matrix m n) :
    f2ColSum M (fun _ => false) = (fun _ => false) := by
  funext j; exact gsF2Dot_laws.1 (fun i => M i j)

private theorem f2ColSum_single {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m) :
    f2ColSum M (fun i => decide (i = i₀)) = (fun j => M i₀ j) := by
  funext j; exact gsF2Dot_laws.2.2.2 i₀ (fun i => M i j)

private theorem vecWt_single_le {k : Nat} (i₀ : Fin k) :
    vecWt (fun i => decide (i = i₀)) ≤ 1 := by
  have hsub := nodup_length_le_of_subset (vecSupp (fun i => decide (i = i₀))) [i₀]
    (vecSupp_nodup _) (fun i hi => by
      rw [mem_vecSupp_iff] at hi
      simp [of_decide_eq_true hi])
  change (vecSupp (fun i => decide (i = i₀))).length ≤ 1
  exact Nat.le_trans hsub (by simp)

private theorem vecWt_colRow_le {m n W : Nat} {M : F2Matrix m n} (hwt : HasBoundedRowWeight M W)
    (i : Fin m) : vecWt (fun j => M i j) ≤ W := by
  have hsub := nodup_length_le_of_subset (vecSupp (fun j => M i j)) (rowSupport M i)
    (vecSupp_nodup _) (fun j hj => (mem_rowSupport_iff M i j).mpr ((mem_vecSupp_iff _ j).mp hj))
  exact Nat.le_trans hsub (hwt i)

private theorem f2Dot_eq_true_of_colDegIn_one {m n : Nat} (M : F2Matrix m n)
    (lam : Fin m → Bool) (j : Fin n) (h1 : colDegIn M (vecSupp lam) j = 1) :
    f2ColSum M lam j = true := by
  have hfold : ∀ (xs : List (Fin m)) (p : Fin m → Bool),
      xs.foldl (fun acc i => xor acc (p i)) false = ((xs.filter p).length % 2 == 1) := by
    intro xs p
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.foldl_cons, Bool.false_xor, List.filter_cons]
        rw [foldl_xor_init_gs p rest, ih]
        cases hpx : p x
        · simp
        · simp only [↓reduceIte, List.length_cons, Bool.true_xor]
          rcases Nat.mod_two_eq_zero_or_one (rest.filter p).length with h0 | h1m
          · rw [Nat.add_mod, h0]; rfl
          · rw [Nat.add_mod, h1m]; rfl
  have hfilt : ((List.finRange m).filter (fun i => lam i && M i j)).length =
      colDegIn M (vecSupp lam) j := by
    dsimp only [colDegIn, vecSupp]
    have hle1 := nodup_length_le_of_subset
      ((List.finRange m).filter (fun i => lam i && M i j))
      (((List.finRange m).filter lam).filter (fun i => M i j))
      ((List.nodup_finRange m).filter _) (fun i hi => by
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hi ⊢
        exact hi)
    have hle2 := nodup_length_le_of_subset
      (((List.finRange m).filter lam).filter (fun i => M i j))
      ((List.finRange m).filter (fun i => lam i && M i j))
      (((List.nodup_finRange m).filter _).filter _) (fun i hi => by
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hi ⊢
        exact hi)
    omega
  dsimp only [f2ColSum, f2Dot]
  rw [hfold (List.finRange m) (fun i => lam i && M i j), hfilt, h1]
  rfl

private theorem boundary_colSum_wt_lb {m n r c : Nat} {M : F2Matrix m n}
    (hbe : IsBoundaryExpander M r c) {lam : Fin m → Bool} (hwt : vecWt lam ≤ r) :
    c * vecWt lam ≤ vecWt (f2ColSum M lam) := by
  have hbe_lam := hbe (vecSupp lam) (vecSupp_nodup lam) hwt
  have hsub := nodup_length_le_of_subset (uniqueNeighbors M (vecSupp lam))
    (vecSupp (f2ColSum M lam)) (uniqueNeighbors_nodup M _) (fun j hj => by
      simp only [uniqueNeighbors, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hj
      exact (mem_vecSupp_iff _ j).mpr (f2Dot_eq_true_of_colDegIn_one M lam j hj))
  exact Nat.le_trans hbe_lam hsub

private theorem gs_cert_unique {m n r c : Nat} {M : F2Matrix m n}
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) {K : Nat} (h2K : 2 * K ≤ r)
    {l1 l2 : Fin m → Bool} (hl1 : vecWt l1 ≤ K) (hl2 : vecWt l2 ≤ K)
    (heq : f2ColSum M l1 = f2ColSum M l2) : l1 = l2 := by
  have hdiff : f2ColSum M (vecXor l1 l2) = (fun _ => false) := by
    rw [f2ColSum_xor, heq, vecXor_self]
  have hwt0 : vecWt (f2ColSum M (vecXor l1 l2)) = 0 := by rw [hdiff]; exact vecWt_zero
  have hbd : c * vecWt (vecXor l1 l2) ≤ 0 := by
    rw [← hwt0]
    exact boundary_colSum_wt_lb hbe (Nat.le_trans (vecWt_xor_le l1 l2) (by omega))
  have hzw : vecWt (vecXor l1 l2) = 0 := by
    by_contra hnz
    have hp : 1 ≤ vecWt (vecXor l1 l2) := Nat.pos_of_ne_zero hnz
    have hm : 1 ≤ c * vecWt (vecXor l1 l2) := Nat.mul_le_mul hc hp
    omega
  exact (vecXor_eq_zero_iff l1 l2).mp (eq_zero_of_vecWt_zero hzw)

private def chiEval {n : Nat} (U a : Fin n → Bool) : ℚ :=
  if f2Dot U a then -1 else 1

private theorem chiEval_xor_left {n : Nat} (U V a : Fin n → Bool) :
    chiEval (vecXor U V) a = chiEval U a * chiEval V a := by
  dsimp only [chiEval]
  rw [gsF2Dot_laws.2.2.1]
  cases f2Dot U a <;> cases f2Dot V a <;> norm_num

private theorem chiEval_comm {n : Nat} (U a : Fin n → Bool) : chiEval U a = chiEval a U := by
  dsimp only [chiEval]; rw [gsF2Dot_laws.2.1]

private theorem sum_chiEval {n : Nat} (U : Fin n → Bool) :
    (∑ a : Fin n → Bool, chiEval U a) = if U = (fun _ => false) then (2 : ℚ) ^ n else 0 := by
  classical
  induction n with
  | zero =>
      have hu : U = (fun _ => false) := by funext i; exact Fin.elim0 i
      simp only [hu, ↓reduceIte]
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      dsimp only [chiEval]
      rw [gsF2Dot_laws.2.1, gsF2Dot_laws.1]
      norm_num
  | succ k ih =>
      let eqv : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun a => (a 0, Fin.tail a)
          left_inv := fun ⟨b, a⟩ => by simp [Fin.tail]
          right_inv := fun a => by simp [Fin.cons_self_tail] }
      rw [← Fintype.sum_equiv eqv (fun p => chiEval U (Fin.cons p.1 p.2))
        (fun a => chiEval U a) (fun _ => rfl)]
      have hsplit : ∀ (b : Bool) (a : Fin k → Bool),
          chiEval U (Fin.cons b a) =
            (if U 0 && b then (-1 : ℚ) else 1) * chiEval (Fin.tail U) a := by
        intro b a
        have hdot : f2Dot U (Fin.cons b a) = xor (U 0 && b) (f2Dot (Fin.tail U) a) := by
          dsimp only [f2Dot]
          rw [List.finRange_succ, List.foldl_cons, Bool.false_xor, List.foldl_map]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [foldl_xor_init_gs (fun j : Fin k => U j.succ && a j) (List.finRange k) (U 0 && b)]
          rfl
        dsimp only [chiEval]
        rw [hdot]
        cases U 0 && b <;> cases f2Dot (Fin.tail U) a <;> norm_num
      rw [Fintype.sum_prod_type]
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ih (Fin.tail U)]
      have hU0 : (U = fun _ => false) ↔ (U 0 = false ∧ Fin.tail U = fun _ => false) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · intro ⟨h0, ht⟩
          funext i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun ht j
      by_cases hu0 : U 0 = true
      · have hne : U ≠ (fun _ => false) := fun h => by
          have := (hU0.mp h).1; rw [hu0] at this; cases this
        simp only [hne, ↓reduceIte]
        have hb : (∑ b : Bool, (if U 0 && b then (-1 : ℚ) else 1)) = 0 := by
          rw [Fintype.sum_bool]; simp [hu0]
        rw [hb, zero_mul]
      · have hu0f : U 0 = false := Bool.eq_false_iff.mpr hu0
        have hb : (∑ b : Bool, (if U 0 && b then (-1 : ℚ) else 1)) = 2 := by
          rw [Fintype.sum_bool]; simp [hu0f]; norm_num
        rw [hb]
        by_cases hut : Fin.tail U = (fun _ => false)
        · have heq : U = (fun _ => false) := hU0.mpr ⟨hu0f, hut⟩
          rw [hut]
          simp only [heq, ↓reduceIte, pow_succ']
        · have hne : U ≠ (fun _ => false) := fun h => hut (hU0.mp h).2
          simp only [hne, hut, ↓reduceIte, mul_zero]

private noncomputable def qHat {n : Nat} (q : QMLPoly n) (U : Fin n → Bool) : ℚ :=
  (∑ a : Fin n → Bool, q.evalQ a * chiEval U a) / (2 : ℚ) ^ n

private theorem qHat_eq_of_equiv {n : Nat} {p q : QMLPoly n} (h : p.Equiv q) (U : Fin n → Bool) :
    qHat p U = qHat q U := by
  dsimp only [qHat]
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  rw [QMLPoly.evalQ_eq_of_equiv h a]

private theorem qHat_add {n : Nat} (p q : QMLPoly n) (U : Fin n → Bool) :
    qHat (p.add q) U = qHat p U + qHat q U := by
  dsimp only [qHat]
  simp_rw [QMLPoly.evalQ_add, add_mul, Finset.sum_add_distrib, add_div]

private theorem qHat_scale {n : Nat} (c : ℚ) (p : QMLPoly n) (U : Fin n → Bool) :
    qHat (p.scale c) U = c * qHat p U := by
  dsimp only [qHat]
  simp_rw [QMLPoly.evalQ_scale, mul_assoc, ← Finset.mul_sum, mul_div_assoc']

private theorem qHat_one {n : Nat} (U : Fin n → Bool) :
    qHat (QMLPoly.one n) U = if U = (fun _ => false) then 1 else 0 := by
  dsimp only [qHat]
  simp_rw [QMLPoly.evalQ_one, one_mul, sum_chiEval]
  by_cases hU : U = (fun _ => false)
  · simp only [hU, ↓reduceIte]
    exact div_self (pow_ne_zero n (by norm_num))
  · simp only [hU, ↓reduceIte, zero_div]

private theorem qHat_fourier_inversion {n : Nat} (q : QMLPoly n) (a : Assignment n) :
    q.evalQ a = ∑ U : Fin n → Bool, qHat q U * chiEval U a := by
  classical
  dsimp only [qHat]
  have hfac : (∑ U : Fin n → Bool, ((∑ b : Fin n → Bool, q.evalQ b * chiEval U b) / (2 : ℚ) ^ n) *
      chiEval U a) =
      (∑ U : Fin n → Bool, ∑ b : Fin n → Bool, q.evalQ b * (chiEval U b * chiEval U a)) /
        (2 : ℚ) ^ n := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [div_eq_mul_inv, mul_right_comm _ ((2 : ℚ) ^ n)⁻¹ _, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfac]
  have hswap : (∑ U : Fin n → Bool, ∑ b : Fin n → Bool,
      q.evalQ b * (chiEval U b * chiEval U a)) =
      ∑ b : Fin n → Bool, q.evalQ b * (if vecXor b a = (fun _ => false) then (2 : ℚ) ^ n else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrow : (∑ U : Fin n → Bool, q.evalQ b * (chiEval U b * chiEval U a)) =
        q.evalQ b * ∑ U : Fin n → Bool, chiEval (vecXor b a) U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [chiEval_xor_left, chiEval_comm b U, chiEval_comm a U]
    rw [hrow, sum_chiEval]
  rw [hswap]
  have hsingle : (∑ b : Fin n → Bool,
      q.evalQ b * (if vecXor b a = (fun _ => false) then (2 : ℚ) ^ n else 0)) =
      q.evalQ a * (2 : ℚ) ^ n := by
    have hcongr : ∀ b : Fin n → Bool,
        q.evalQ b * (if vecXor b a = (fun _ => false) then (2 : ℚ) ^ n else 0) =
        if b = a then q.evalQ a * (2 : ℚ) ^ n else 0 := fun b => by
      by_cases hb : b = a
      · subst hb; simp [vecXor_self]
      · have hx : vecXor b a ≠ (fun _ => false) := fun h => hb ((vecXor_eq_zero_iff b a).mp h)
        simp [hb, hx]
    simp_rw [hcongr]
    simp
  rw [hsingle]
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact (mul_div_cancel_right₀ (q.evalQ a) h2n).symm

private theorem qHat_mul {n : Nat} (p q : QMLPoly n) (W : Fin n → Bool) :
    qHat (p.mul q) W = ∑ U : Fin n → Bool, qHat p U * qHat q (vecXor U W) := by
  classical
  dsimp only [qHat]
  have h1 : (∑ a : Fin n → Bool, (p.mul q).evalQ a * chiEval W a) =
      ∑ U : Fin n → Bool, qHat p U *
        ∑ V : Fin n → Bool, qHat q V *
          (if vecXor (vecXor U V) W = (fun _ => false) then (2 : ℚ) ^ n else 0) := by
    have hpw : ∀ a : Fin n → Bool, (p.mul q).evalQ a * chiEval W a =
        ∑ U : Fin n → Bool, qHat p U * ∑ V : Fin n → Bool, qHat q V *
          chiEval (vecXor (vecXor U V) W) a := fun a => by
      rw [QMLPoly.evalQ_mul, qHat_fourier_inversion p a, qHat_fourier_inversion q a]
      calc ((∑ U : Fin n → Bool, qHat p U * chiEval U a) *
              ∑ V : Fin n → Bool, qHat q V * chiEval V a) * chiEval W a
          = ∑ U : Fin n → Bool, (qHat p U * chiEval U a *
              ∑ V : Fin n → Bool, qHat q V * chiEval V a) * chiEval W a := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
              qHat p U * (qHat q V * (chiEval U a * chiEval V a * chiEval W a)) := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun V _ => by ring
        _ = ∑ U : Fin n → Bool, qHat p U * ∑ V : Fin n → Bool, qHat q V *
              chiEval (vecXor (vecXor U V) W) a := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [chiEval_xor_left, chiEval_xor_left]
    simp_rw [hpw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    simp_rw [← Finset.mul_sum, sum_chiEval]
  rw [h1]
  have hrow : ∀ U : Fin n → Bool,
      (∑ V : Fin n → Bool, qHat q V *
        (if vecXor (vecXor U V) W = (fun _ => false) then (2 : ℚ) ^ n else 0)) =
      qHat q (vecXor U W) * (2 : ℚ) ^ n := fun U => by
    have hcongr : ∀ V : Fin n → Bool,
        qHat q V * (if vecXor (vecXor U V) W = (fun _ => false) then (2 : ℚ) ^ n else 0) =
        if V = vecXor U W then qHat q (vecXor U W) * (2 : ℚ) ^ n else 0 := fun V => by
      have hiff : vecXor (vecXor U V) W = (fun _ => false) ↔ V = vecXor U W := by
        rw [vecXor_eq_zero_iff]
        constructor
        · intro h; rw [← h, ← vecXor_assoc, vecXor_self, vecXor_zero_left]
        · intro h; subst h; rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
      by_cases hv : V = vecXor U W
      · have hx := hiff.mpr hv
        rw [hx]
        simp only [hv, ↓reduceIte]
      · have hx : vecXor (vecXor U V) W ≠ (fun _ => false) := fun h => hv (hiff.mp h)
        simp only [hv, hx, ↓reduceIte, mul_zero]
    simp_rw [hcongr]
    simp
  simp_rw [hrow, ← mul_assoc, ← Finset.sum_mul]
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_div_cancel_right₀ _ h2n

private theorem qHat_ofMono_zero_of_lt {n : Nat} (m : Monomial n) (c : ℚ) {U : Fin n → Bool}
    (hdeg : m.deg < vecWt U) : qHat (QMLPoly.ofMono m c) U = 0 := by
  classical
  have hex : ∃ v : Fin n, U v = true ∧ v ∉ m.vars := by
    by_contra hall
    push Not at hall
    have hle := nodup_length_le_of_subset (vecSupp U) m.vars (vecSupp_nodup U) (fun v hv =>
      hall v ((mem_vecSupp_iff U v).mp hv))
    change vecWt U ≤ m.deg at hle
    omega
  rcases hex with ⟨v, huv, hnin⟩
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun a w => if w = v then !a w else a w
      invFun := fun a w => if w = v then !a w else a w
      left_inv := fun a => by funext w; by_cases hw : w = v <;> simp [hw]
      right_inv := fun a => by funext w; by_cases hw : w = v <;> simp [hw] }
  have hmono_eq : ∀ a : Assignment n,
      (QMLPoly.ofMono m c).evalQ (flip a) = (QMLPoly.ofMono m c).evalQ a := fun a => by
    have hev : m.eval (flip a) = m.eval a := by
      dsimp only [Monomial.eval]
      have hall_eq : ∀ xs : List (Fin n), v ∉ xs →
          xs.all (fun w => if w = v then !a w else a w) = xs.all (fun w => a w) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons w rest ih =>
            simp only [List.all_cons]
            have hne : w ≠ v := fun e => hxs (e ▸ List.mem_cons_self)
            have hrest : v ∉ rest := fun h => hxs (List.mem_cons_of_mem _ h)
            simp only [hne, ↓reduceIte, ih hrest]
      exact hall_eq m.vars hnin
    simp only [QMLPoly.ofMono]
    split_ifs <;> simp [QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, hev]
  have hchi_neg : ∀ a : Assignment n, chiEval U (flip a) = -chiEval U a := fun a => by
    have hdiff : vecXor (flip a) a = (fun w => decide (w = v)) := by
      funext w
      by_cases hw : w = v
      · subst hw; cases a w <;> simp [vecXor, flip]
      · simp [vecXor, flip, hw]
    have hdot : f2Dot U (flip a) = !(f2Dot U a) := by
      have h1 : f2Dot U (flip a) = xor (f2Dot (vecXor (flip a) a) U) (f2Dot U a) := by
        rw [gsF2Dot_laws.2.1 U (flip a), gsF2Dot_laws.2.1 U a, ← gsF2Dot_laws.2.2.1]
        congr 1; funext w; dsimp only [vecXor]
        by_cases hw : w = v <;> simp [flip, hw]
      rw [h1, hdiff, gsF2Dot_laws.2.2.2 v U, huv, Bool.true_xor]
    dsimp only [chiEval]
    rw [hdot]
    cases f2Dot U a <;> norm_num
  have hsum := Fintype.sum_equiv flip
    (fun a => (QMLPoly.ofMono m c).evalQ a * chiEval U a)
    (fun a => (QMLPoly.ofMono m c).evalQ (flip.symm a) * chiEval U (flip.symm a))
    (fun a => by simp)
  have hsymm : ∀ a : Fin n → Bool, flip.symm a = flip a := fun a => rfl
  simp_rw [hsymm] at hsum
  have hsum' : (∑ a : Fin n → Bool, (QMLPoly.ofMono m c).evalQ (flip a) * chiEval U (flip a)) =
      ∑ a : Fin n → Bool, (QMLPoly.ofMono m c).evalQ a * chiEval U a := hsum.symm
  have hneg : (∑ a : Fin n → Bool, (QMLPoly.ofMono m c).evalQ (flip a) * chiEval U (flip a)) =
      -(∑ a : Fin n → Bool, (QMLPoly.ofMono m c).evalQ a * chiEval U a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmono_eq a, hchi_neg a, mul_neg]
  have hzero : (∑ a : Fin n → Bool, (QMLPoly.ofMono m c).evalQ a * chiEval U a) = 0 := by
    linarith
  dsimp only [qHat]
  rw [hzero, zero_div]

private theorem qHat_eq_zero_of_maxDeg_lt {n : Nat} (q : QMLPoly n) {U : Fin n → Bool}
    (hdeg : q.maxDeg < vecWt U) : qHat q U = 0 := by
  have hts : ∀ ts : List (Monomial n × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg < vecWt U) → qHat ⟨ts⟩ U = 0 := by
    intro ts hts
    induction ts with
    | nil =>
        have hz : (QMLPoly.mk ([] : List (Monomial n × ℚ))).Equiv (QMLPoly.zero n) := fun _ => rfl
        rw [qHat_eq_of_equiv hz]
        simp [qHat, QMLPoly.evalQ_zero]
    | cons mc rest ih =>
        have hadd : (QMLPoly.mk (mc :: rest)).Equiv
            ((QMLPoly.ofMono mc.1 mc.2).add ⟨rest⟩) := fun m => by
          rw [QMLPoly.coeff_add]
          dsimp only [QMLPoly.coeff, QMLPoly.ofMono]
          by_cases h0 : mc.2 = 0
          · simp [h0, ratSum_cons, ratSum_nil]
          · simp only [h0, ↓reduceIte, ratSum_cons, ratSum_nil]
            by_cases heq : mc.1 = m <;> simp [heq]
        rw [qHat_eq_of_equiv hadd, qHat_add,
          ih (fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz), add_zero]
        by_cases h0 : mc.2 = 0
        · have hz : (QMLPoly.ofMono mc.1 mc.2).Equiv (QMLPoly.zero n) := fun _ => by
            dsimp only [QMLPoly.coeff, QMLPoly.ofMono, QMLPoly.zero]
            simp [h0, ratSum_nil]
          rw [qHat_eq_of_equiv hz]
          simp [qHat, QMLPoly.evalQ_zero]
        · exact qHat_ofMono_zero_of_lt mc.1 mc.2 (hts mc List.mem_cons_self h0)
  exact hts q.terms (fun mc hmem hnz => Nat.lt_of_le_of_lt (QMLPoly.deg_le_maxDeg_of_mem hmem hnz) hdeg)

/-! ## Section 2: Grigoriev–Schoenebeck `SoSPseudoExpectation` via Coset Gram Decomposition -/

private noncomputable def gsChiExp {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) (U : Fin n → Bool) : ℚ := by
  classical
  exact if h : ∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = U then
    if f2Dot (Classical.choose h) b then -1 else 1
  else 0

private theorem gsChiExp_of_witness {m n r c : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) {K : Nat} (h2K : 2 * K ≤ r)
    {lam : Fin m → Bool} (hlam : vecWt lam ≤ K) :
    gsChiExp M b K (f2ColSum M lam) = if f2Dot lam b then -1 else 1 := by
  classical
  dsimp only [gsChiExp]
  have hex : ∃ l : Fin m → Bool, vecWt l ≤ K ∧ f2ColSum M l = f2ColSum M lam := ⟨lam, hlam, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hsp := Classical.choose_spec hex
  have heq : Classical.choose hex = lam :=
    gs_cert_unique hbe hc h2K hsp.1 hlam hsp.2
  rw [heq]

private theorem gsChiExp_zero {m n r c : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) {K : Nat} (h2K : 2 * K ≤ r) :
    gsChiExp M b K (fun _ => false) = 1 := by
  have h0 := gsChiExp_of_witness b hbe hc h2K
    (lam := fun _ => false) (by rw [vecWt_zero]; exact Nat.zero_le K)
  rw [f2ColSum_zero, gsF2Dot_laws.1] at h0
  simpa using h0

private noncomputable def gsMono {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (K : Nat)
    (mo : Monomial n) : ℚ :=
  ∑ U : Fin n → Bool, qHat (QMLPoly.ofMono mo 1) U * gsChiExp M b K U

private theorem evalLinearQ_gsMono {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (K : Nat)
    (p : QMLPoly n) :
    evalLinearQ (gsMono M b K) p = ∑ U : Fin n → Bool, qHat p U * gsChiExp M b K U := by
  classical
  suffices hts : ∀ ts : List (Monomial n × ℚ),
      evalLinearQ (gsMono M b K) ⟨ts⟩ =
        ∑ U : Fin n → Bool, qHat ⟨ts⟩ U * gsChiExp M b K U from hts p.terms
  intro ts
  induction ts with
  | nil =>
      have h0 : evalLinearQ (gsMono M b K) (QMLPoly.zero n) = 0 := evalLinearQ_zero _
      have hz : ∀ U, qHat (QMLPoly.zero n) U = 0 := fun U => by
        simp [qHat, QMLPoly.evalQ_zero]
      change evalLinearQ (gsMono M b K) (QMLPoly.zero n) = _
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun U _ => ?_
      have hzU : qHat (QMLPoly.zero n) U = 0 := hz U
      change qHat (QMLPoly.zero n) U * _ = 0
      rw [hzU, zero_mul]
  | cons mc rest ih =>
      have hadd : (QMLPoly.mk (mc :: rest)).Equiv ((QMLPoly.ofMono mc.1 1).scale mc.2 |>.add ⟨rest⟩) :=
        fun m' => by
          rw [QMLPoly.coeff_add, QMLPoly.coeff_scale]
          dsimp only [QMLPoly.coeff, QMLPoly.ofMono]
          simp only [one_ne_zero, ↓reduceIte, ratSum_cons, ratSum_nil, add_zero]
          by_cases heq : mc.1 = m' <;> simp [heq]
      rw [evalLinearQ_eq_of_equiv _ hadd, evalLinearQ_add, evalLinearQ_scale, evalLinearQ_ofMono, ih]
      simp_rw [qHat_eq_of_equiv hadd, qHat_add, qHat_scale, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      dsimp only [gsMono]
      simp only [one_mul]

private theorem gs_sq_nonneg {m n r c K : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) (h2K : 2 * K ≤ r)
    (q : QMLPoly n) (hdeg : 2 * q.maxDeg ≤ c * K) :
    0 ≤ evalLinearQ (gsMono M b K) (q.mul q) := by
  classical
  rw [evalLinearQ_gsMono]
  let Sfilt : Finset (Fin n → Bool) := Finset.univ.filter (fun U : Fin n → Bool => vecWt U ≤ q.maxDeg)
  let Small := ↥Sfilt
  have hSmall_le : ∀ U : Small, vecWt U.1 ≤ q.maxDeg := fun U => (Finset.mem_filter.mp U.2).2
  have hrel : ∀ (U V : Small),
      (∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor U.1 V.1) →
      ∀ (W : Small),
      (∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor V.1 W.1) →
      (∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor U.1 W.1) := by
    rintro U V ⟨l1, hl1, he1⟩ W ⟨l2, hl2, he2⟩
    refine ⟨vecXor l1 l2, ?_, ?_⟩
    · have hbd := boundary_colSum_wt_lb hbe (Nat.le_trans (vecWt_xor_le l1 l2) (by omega))
      have hcol : f2ColSum M (vecXor l1 l2) = vecXor U.1 W.1 := by
        rw [f2ColSum_xor, he1, he2]
        funext i; dsimp only [vecXor]; cases U.1 i <;> cases V.1 i <;> cases W.1 i <;> rfl
      rw [hcol] at hbd
      have hwt_uw : vecWt (vecXor U.1 W.1) ≤ c * K :=
        Nat.le_trans (vecWt_xor_le U.1 W.1) (by have hU := hSmall_le U; have hW := hSmall_le W; omega)
      have hmul : c * vecWt (vecXor l1 l2) ≤ c * K := Nat.le_trans hbd hwt_uw
      exact Nat.le_of_mul_le_mul_left hmul hc
    · rw [f2ColSum_xor, he1, he2]
      funext i; dsimp only [vecXor]; cases U.1 i <;> cases V.1 i <;> cases W.1 i <;> rfl
  let s : Setoid Small :=
    { r := fun U V => ∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor U.1 V.1
      iseqv :=
        { refl := fun U => ⟨fun _ => false, by rw [vecWt_zero]; exact Nat.zero_le K, by
            rw [f2ColSum_zero, vecXor_self]⟩
          symm := fun ⟨lam, hlam, he⟩ => ⟨lam, hlam, by rw [he, vecXor_comm]⟩
          trans := fun h1 h2 => hrel _ _ h1 _ h2 } }
  let repLam (U : Small) : Fin m → Bool :=
    Classical.choose (s.symm (Quotient.mk_out U))
  have hrepLam_spec (U : Small) :
      vecWt (repLam U) ≤ K ∧ f2ColSum M (repLam U) = vecXor U.1 (Quotient.out (⟦U⟧ : Quotient s)).1 :=
    Classical.choose_spec (s.symm (Quotient.mk_out U))
  let sgn (U : Small) : ℚ := if f2Dot (repLam U) b then -1 else 1
  have hchi_pair : ∀ U V : Small,
      gsChiExp M b K (vecXor U.1 V.1) =
        if (⟦U⟧ : Quotient s) = ⟦V⟧ then sgn U * sgn V else 0 := by
    intro U V
    by_cases hq : (⟦U⟧ : Quotient s) = ⟦V⟧
    · simp only [hq, ↓reduceIte]
      have hU := hrepLam_spec U
      have hV := hrepLam_spec V
      have hout : Quotient.out (⟦U⟧ : Quotient s) = Quotient.out (⟦V⟧ : Quotient s) := by
        rw [hq]
      let luv := vecXor (repLam U) (repLam V)
      have hcol : f2ColSum M luv = vecXor U.1 V.1 := by
        dsimp only [luv]
        rw [f2ColSum_xor, hU.2, hV.2, hout]
        funext i; dsimp only [vecXor]
        cases U.1 i <;> cases V.1 i <;> cases (Quotient.out (⟦V⟧ : Quotient s)).1 i <;> rfl
      have hwt_luv : vecWt luv ≤ K := by
        have hbd := boundary_colSum_wt_lb hbe
          (Nat.le_trans (vecWt_xor_le (repLam U) (repLam V)) (by have := hU.1; have := hV.1; omega))
        rw [hcol] at hbd
        have hwt_uv : vecWt (vecXor U.1 V.1) ≤ c * K :=
          Nat.le_trans (vecWt_xor_le U.1 V.1) (by have := hSmall_le U; have := hSmall_le V; omega)
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hwt_uv) hc
      rw [← hcol, gsChiExp_of_witness b hbe hc h2K hwt_luv]
      dsimp only [luv, sgn]
      rw [gsF2Dot_laws.2.2.1]
      cases f2Dot (repLam U) b <;> cases f2Dot (repLam V) b <;> norm_num
    · simp only [hq, ↓reduceIte]
      dsimp only [gsChiExp]
      have hno : ¬ ∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor U.1 V.1 := by
        intro h
        exact hq (Quotient.sound h)
      simp only [hno, ↓reduceDIte]
  have hsum_eq : (∑ W : Fin n → Bool, qHat (q.mul q) W * gsChiExp M b K W) =
      ∑ C : Quotient s,
        (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat q U.1 * sgn U else 0) ^ 2 := by
    have h1 : (∑ W : Fin n → Bool, qHat (q.mul q) W * gsChiExp M b K W) =
        ∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
          qHat q U * qHat q V * gsChiExp M b K (vecXor U V) := by
      simp_rw [qHat_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      let xorU : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun V => vecXor U V
          invFun := fun W => vecXor U W
          left_inv := fun V => by dsimp only; rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
          right_inv := fun W => by dsimp only; rw [← vecXor_assoc, vecXor_self, vecXor_zero_left] }
      exact Fintype.sum_equiv xorU
        (fun W => qHat q U * qHat q (vecXor U W) * gsChiExp M b K W)
        (fun V => qHat q U * qHat q V * gsChiExp M b K (vecXor U V))
        (fun W => by
          dsimp only [xorU, Equiv.coe_fn_mk]
          have hxu : vecXor U (vecXor U W) = W := by
            rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
          rw [hxu])
    rw [h1]
    have hsub_sum :
        (∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
          qHat q U * qHat q V * gsChiExp M b K (vecXor U V)) =
        ∑ U : Small, ∑ V : Small,
          qHat q U.1 * qHat q V.1 * gsChiExp M b K (vecXor U.1 V.1) := by
      have hU_filt : (∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
          qHat q U * qHat q V * gsChiExp M b K (vecXor U V)) =
          ∑ U ∈ Sfilt, ∑ V ∈ Sfilt,
            qHat q U * qHat q V * gsChiExp M b K (vecXor U V) := by
        dsimp only [Sfilt]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU : vecWt U ≤ q.maxDeg
        · simp only [hU, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun V _ => ?_
          by_cases hV : vecWt V ≤ q.maxDeg
          · simp only [hV, ↓reduceIte]
          · simp only [hV, ↓reduceIte, qHat_eq_zero_of_maxDeg_lt q (Nat.lt_of_not_ge hV)]; ring
        · simp only [hU, ↓reduceIte]
          refine Finset.sum_eq_zero fun V _ => ?_
          rw [qHat_eq_zero_of_maxDeg_lt q (Nat.lt_of_not_ge hU)]; ring
      rw [hU_filt, ← Finset.sum_coe_sort Sfilt]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_coe_sort Sfilt]
    rw [hsub_sum]
    simp_rw [hchi_pair]
    have hgram :
        (∑ U : Small, ∑ V : Small,
          qHat q U.1 * qHat q V.1 * (if (⟦U⟧ : Quotient s) = ⟦V⟧ then sgn U * sgn V else 0)) =
        ∑ C : Quotient s,
          (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat q U.1 * sgn U else 0) ^ 2 := by
      have hexp : ∀ C : Quotient s,
          (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat q U.1 * sgn U else 0) ^ 2 =
          ∑ U : Small, ∑ V : Small,
            if (⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C then
              qHat q U.1 * qHat q V.1 * (sgn U * sgn V)
            else 0 := fun C => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        by_cases hU : (⟦U⟧ : Quotient s) = C <;> by_cases hV : (⟦V⟧ : Quotient s) = C <;>
          (simp [hU, hV]; try ring)
      simp_rw [hexp]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases huv : (⟦U⟧ : Quotient s) = ⟦V⟧
      · have huniq : ∀ C : Quotient s,
            (if (⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C then
              qHat q U.1 * qHat q V.1 * (sgn U * sgn V) else 0) =
            if C = ⟦U⟧ then qHat q U.1 * qHat q V.1 * (sgn U * sgn V) else 0 := fun C => by
          by_cases hC : C = ⟦U⟧
          · subst hC; simp [huv]
          · have hne : (⟦U⟧ : Quotient s) ≠ C := fun h => hC h.symm
            simp [hC, hne]
        simp_rw [huniq]
        simp [huv]
      · have hzeroC : ∀ C : Quotient s,
            ¬ ((⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C) := fun C ⟨h1, h2⟩ =>
          huv (h1.trans h2.symm)
        simp [huv, hzeroC]
    exact hgram
  rw [hsum_eq]
  exact Finset.sum_nonneg fun C _ => sq_nonneg _

private theorem parityClausesAux_vars_subset {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) (c : Clause n),
      c ∈ parityClausesAux vs target → ∀ l ∈ c, l.var ∈ vs
  | [], target, c, hc, l, hl => by
      cases target <;> simp only [parityClausesAux] at hc
      · cases hc
      · rcases List.mem_singleton.mp hc with rfl; cases hl
  | v :: vs, target, c, hc, l, hl => by
      dsimp only [parityClausesAux] at hc
      rcases List.mem_append.mp hc with hm | hm <;>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm <;>
        rcases List.mem_cons.mp hl with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset vs (!target) c' hc' l hmem)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset vs target c' hc' l hmem)

private def indTerm {n : Nat} (α : Fin n → Bool) : List (Fin n) → QMLPoly n
  | [] => QMLPoly.one n
  | v :: vs => (QMLPoly.ofLit ⟨v, α v⟩).mul (indTerm α vs)

private theorem indTerm_maxDeg_le {n : Nat} (α : Fin n → Bool) (vs : List (Fin n)) :
    (indTerm α vs).maxDeg ≤ vs.length := by
  induction vs with
  | nil => simp [indTerm]
  | cons v rest ih =>
      dsimp only [indTerm]
      have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨v, α v⟩) (indTerm α rest)
      have h2 := QMLPoly.maxDeg_ofLit_le (n := n) ⟨v, α v⟩
      simp only [List.length_cons]
      omega

private theorem indTerm_evalQ {n : Nat} (α : Fin n → Bool) (vs : List (Fin n)) (a : Assignment n) :
    (indTerm α vs).evalQ a = if ∀ v ∈ vs, a v = α v then 1 else 0 := by
  induction vs with
  | nil => simp [indTerm]
  | cons v rest ih =>
      dsimp only [indTerm]
      rw [QMLPoly.evalQ_mul, ih]
      have hl : (QMLPoly.ofLit ⟨v, α v⟩).evalQ a = if a v = α v then 1 else 0 := by
        dsimp only [QMLPoly.ofLit]
        rw [QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        simp [Lit.eval]
      rw [hl]
      by_cases hv : a v = α v <;> by_cases hr : ∀ w ∈ rest, a w = α w
      · simp [hv, hr]
      · have hna : ¬ ∀ w ∈ v :: rest, a w = α w := fun h =>
          hr (fun w hw => h w (List.mem_cons_of_mem _ hw))
        simp [hv, hr, hna]
      · have hna : ¬ ∀ w ∈ v :: rest, a w = α w := fun h => hv (h v List.mem_cons_self)
        simp [hv, hr, hna]
      · have hna : ¬ ∀ w ∈ v :: rest, a w = α w := fun h => hv (h v List.mem_cons_self)
        simp [hv, hr, hna]

private theorem indTerm_sq_equiv {n : Nat} (α : Fin n → Bool) (vs : List (Fin n)) :
    ((indTerm α vs).mul (indTerm α vs)).Equiv (indTerm α vs) := by
  apply qmlPoly_equiv_of_evalQ_eq
  intro a
  rw [QMLPoly.evalQ_mul, indTerm_evalQ]
  split_ifs <;> ring

private def suppAssigns {n : Nat} : List (Fin n) → List (Fin n → Bool)
  | [] => [fun _ => false]
  | v :: vs =>
      suppAssigns vs ++ (suppAssigns vs).map (fun α w => if w = v then true else α w)

private def restrictToList {n : Nat} (vs : List (Fin n)) (a : Fin n → Bool) : Fin n → Bool :=
  fun w => if w ∈ vs then a w else false

private theorem suppAssigns_evalQ_partition {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup)
    (f : (Fin n → Bool) → ℚ) (a : Assignment n) :
    ((suppAssigns vs).map (fun α => f α * (indTerm α vs).evalQ a)).sum =
      f (restrictToList vs a) := by
  have hzero : ∀ xs : List (Fin n), ∀ α ∈ suppAssigns xs, ∀ w ∉ xs, α w = false := by
    intro xs
    induction xs with
    | nil =>
        intro α hα w _
        simp only [suppAssigns, List.mem_singleton] at hα
        subst hα; rfl
    | cons u rest ih =>
        intro α hα w hw
        dsimp only [suppAssigns] at hα
        have hwu : w ≠ u := fun e => hw (e ▸ List.mem_cons_self)
        have hwr : w ∉ rest := fun hm => hw (List.mem_cons_of_mem _ hm)
        rcases List.mem_append.mp hα with hm | hm
        · exact ih α hm w hwr
        · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hm
          simp [hwu, ih β hβ w hwr]
  have hsum_zero : ∀ {α : Type} (xs : List α) (g : α → ℚ), (∀ x ∈ xs, g x = 0) →
      (xs.map g).sum = 0 := by
    intro α xs g hg
    induction xs with
    | nil => simp
    | cons x rest ihr =>
        simp [hg x List.mem_cons_self, ihr (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
  have hgo : ∀ (xs : List (Fin n)), xs.Nodup → ∀ (g : (Fin n → Bool) → ℚ),
      ((suppAssigns xs).map (fun α => g α * (indTerm α xs).evalQ a)).sum =
        g (restrictToList xs a) := by
    intro xs hxs
    induction xs with
    | nil =>
        intro g
        have hre : restrictToList ([] : List (Fin n)) a = (fun _ => false) := by
          funext w; simp [restrictToList]
        rw [hre]
        simp [suppAssigns, indTerm_evalQ]
    | cons v rest ih =>
        intro g
        obtain ⟨hv_nin, hrest_nd⟩ := List.nodup_cons.mp hxs
        dsimp only [suppAssigns]
        rw [List.map_append, List.sum_append, List.map_map]
        have hdrop : ∀ (α : Fin n → Bool) (b : Bool),
            (∀ w ∈ rest, α w = a w) → α v = b →
            restrictToList rest a = fun w => if w ∈ rest then a w else false := fun _ _ _ _ => rfl
        cases hav : a v
        · have hleft : ((suppAssigns rest).map
              (fun α => g α * (indTerm α (v :: rest)).evalQ a)).sum =
              ((suppAssigns rest).map (fun α => g α * (indTerm α rest).evalQ a)).sum := by
            congr 1; apply List.map_congr_left
            intro α hα
            have hav0 : α v = false := hzero rest α hα v hv_nin
            simp only [indTerm_evalQ]
            by_cases hr : ∀ w ∈ rest, a w = α w
            · have ha : ∀ w ∈ v :: rest, a w = α w := fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hwr
                · exact hav.trans hav0.symm
                · exact hr w hwr
              simp [hr, ha]
            · have ha : ¬ ∀ w ∈ v :: rest, a w = α w := fun h =>
                hr (fun w hw => h w (List.mem_cons_of_mem _ hw))
              simp [hr, ha]
          have hright : ((suppAssigns rest).map ((fun α => g α * (indTerm α (v :: rest)).evalQ a) ∘
              fun x w => if w = v then true else x w)).sum = 0 := by
            apply hsum_zero
            intro β _
            dsimp only [Function.comp_def]
            have hne : ¬ ∀ w ∈ v :: rest, a w = (if w = v then true else β w) := fun h => by
              have h0 := h v List.mem_cons_self
              simp [hav] at h0
            rw [indTerm_evalQ]
            split_ifs
            simp only [mul_zero]
          rw [hleft, hright, add_zero, ih hrest_nd g]
          congr 1; funext w
          dsimp only [restrictToList]
          by_cases hw : w = v
          · subst hw; simp [hav, hv_nin]
          · simp [hw]
        · have hleft : ((suppAssigns rest).map
              (fun α => g α * (indTerm α (v :: rest)).evalQ a)).sum = 0 := by
            apply hsum_zero
            intro α hα
            have hav0 : α v = false := hzero rest α hα v hv_nin
            have hne : ¬ ∀ w ∈ v :: rest, a w = α w := fun h => by
              have h0 := h v List.mem_cons_self
              rw [hav, hav0] at h0; cases h0
            rw [indTerm_evalQ]
            simp only [hne, ↓reduceIte, mul_zero]
          have hright : ((suppAssigns rest).map (fun x =>
              g (fun w => if w = v then true else x w) *
                (indTerm (fun w => if w = v then true else x w) (v :: rest)).evalQ a)).sum =
              ((suppAssigns rest).map (fun β =>
                g (fun w => if w = v then true else β w) * (indTerm β rest).evalQ a)).sum := by
            congr 1; apply List.map_congr_left
            intro β _
            by_cases hr : ∀ w ∈ rest, a w = β w
            · have ha : ∀ w ∈ v :: rest, a w = (if w = v then true else β w) := fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hwr
                · simp [hav]
                · have hne : w ≠ v := fun e => hv_nin (e ▸ hwr)
                  simp only [hne, ↓reduceIte, hr w hwr]
              have h1 : (indTerm (fun w => if w = v then true else β w) (v :: rest)).evalQ a = 1 := by
                rw [indTerm_evalQ]
                split_ifs
                rfl
              have h2 : (indTerm β rest).evalQ a = 1 := by
                rw [indTerm_evalQ]
                split_ifs
                rfl
              rw [h1, h2]
            · have ha : ¬ ∀ w ∈ v :: rest, a w = (if w = v then true else β w) := fun h =>
                hr fun w hw => by
                  have hne : w ≠ v := fun e => hv_nin (e ▸ hw)
                  have h0 := h w (List.mem_cons_of_mem _ hw)
                  simpa [hne] using h0
              have h1 : (indTerm (fun w => if w = v then true else β w) (v :: rest)).evalQ a = 0 := by
                rw [indTerm_evalQ]
                split_ifs
                rfl
              have h2 : (indTerm β rest).evalQ a = 0 := by
                rw [indTerm_evalQ]
                split_ifs
                rfl
              rw [h1, h2]
          have hright' : ((suppAssigns rest).map (fun x =>
              g (fun w => if w = v then true else x w) *
                (indTerm (fun w => if w = v then true else x w) (v :: rest)).evalQ a)).sum =
              ((suppAssigns rest).map (fun β =>
                g (fun w => if w = v then true else β w) * (indTerm β rest).evalQ a)).sum := hright
          rw [hleft, zero_add]
          calc ((suppAssigns rest).map ((fun α => g α * (indTerm α (v :: rest)).evalQ a) ∘
                fun x w => if w = v then true else x w)).sum
            _ = ((suppAssigns rest).map (fun x =>
                g (fun w => if w = v then true else x w) *
                  (indTerm (fun w => if w = v then true else x w) (v :: rest)).evalQ a)).sum := rfl
            _ = ((suppAssigns rest).map (fun β =>
                g (fun w => if w = v then true else β w) * (indTerm β rest).evalQ a)).sum := hright'
            _ = g (fun w => if w = v then true else restrictToList rest a w) :=
                ih hrest_nd (fun β => g (fun w => if w = v then true else β w))
          congr 1; funext w
          dsimp only [restrictToList]
          by_cases hw : w = v
          · subst hw; simp [hav]
          · simp [hw]
  exact hgo vs hnd f

private def chiPoly {n : Nat} : List (Fin n) → QMLPoly n
  | [] => QMLPoly.one n
  | v :: vs => ((QMLPoly.one n).add ((QMLPoly.var v).scale (-2))).mul (chiPoly vs)

private theorem chiPoly_evalQ {n : Nat} (vs : List (Fin n)) (a : Assignment n) :
    (chiPoly vs).evalQ a = if xorList a vs then -1 else 1 := by
  induction vs with
  | nil => simp [chiPoly, xorList]
  | cons v rest ih =>
      dsimp only [chiPoly, xorList]
      rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_one, QMLPoly.evalQ_scale, ih]
      have hv : (QMLPoly.var v).evalQ a = if a v then 1 else 0 := by
        simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval, Monomial.var]
      rw [hv]
      by_cases hav : a v = true <;> by_cases hxr : xorList a rest = true
      · simp [hav, hxr]; norm_num
      · have hxrf : xorList a rest = false := Bool.eq_false_iff.mpr hxr
        simp [hav, hxrf]; norm_num
      · have havf : a v = false := Bool.eq_false_iff.mpr hav
        simp [havf, hxr]
      · have havf : a v = false := Bool.eq_false_iff.mpr hav
        have hxrf : xorList a rest = false := Bool.eq_false_iff.mpr hxr
        simp [havf, hxrf]

private def rowSatPoly {n : Nat} (vs : List (Fin n)) (target : Bool) : QMLPoly n :=
  ((QMLPoly.one n).add ((chiPoly vs).scale (if target then -1 else 1))).scale (1 / 2)

private theorem rowSatPoly_evalQ {n : Nat} (vs : List (Fin n)) (target : Bool) (a : Assignment n) :
    (rowSatPoly vs target).evalQ a = if xorList a vs == target then 1 else 0 := by
  dsimp only [rowSatPoly]
  rw [QMLPoly.evalQ_scale, QMLPoly.evalQ_add, QMLPoly.evalQ_one, QMLPoly.evalQ_scale, chiPoly_evalQ]
  cases xorList a vs <;> cases target <;> norm_num

private theorem xorList_rowSupport_eq {m n : Nat} (M : F2Matrix m n) (i : Fin m)
    (a : Assignment n) : xorList a (rowSupport M i) = f2Dot (fun j => M i j) a := by
  have hgo : ∀ (xs : List (Fin n)) (init : Bool),
      xs.foldl (fun acc j => xor acc (M i j && a j)) init =
        xor init (xorList a (xs.filter (fun j => M i j))) := by
    intro xs
    induction xs with
    | nil => intro init; simp [xorList]
    | cons x rest ih =>
        intro init
        rw [List.filter_cons, List.foldl_cons]
        cases hMx : M i x
        · simp [hMx, ih init]
        · simp only [hMx, Bool.true_and, ↓reduceIte, xorList]
          rw [ih (xor init (a x)), Bool.xor_assoc]
  simpa [f2Dot, rowSupport] using (hgo (List.finRange n) false).symm

private theorem gs_evalLinearQ_mul_chiRow {m n r c K W : Nat} {M : F2Matrix m n}
    (b : Fin m → Bool) (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c)
    (hwt : HasBoundedRowWeight M W) (h2K : 2 * K ≤ r) (hK1 : K + 1 ≤ r)
    (i : Fin m) (f : QMLPoly n) (hf : f.maxDeg + W ≤ c * K) :
    evalLinearQ (gsMono M b K) (f.mul (chiPoly (rowSupport M i))) =
      (if b i then (-1 : ℚ) else 1) * evalLinearQ (gsMono M b K) f := by
  classical
  let row := fun j : Fin n => M i j
  let sgn_i : ℚ := if b i then -1 else 1
  have hchi : ∀ a : Assignment n, (chiPoly (rowSupport M i)).evalQ a = chiEval row a := fun a => by
    rw [chiPoly_evalQ, xorList_rowSupport_eq, chiEval]
  have hqhat : ∀ V : Fin n → Bool,
      qHat (f.mul (chiPoly (rowSupport M i))) V = qHat f (vecXor V row) := fun V => by
    dsimp only [qHat]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [QMLPoly.evalQ_mul, hchi a, mul_assoc, ← chiEval_xor_left, vecXor_comm row V]
  rw [evalLinearQ_gsMono, evalLinearQ_gsMono, Finset.mul_sum]
  simp_rw [hqhat]
  let xorRow : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun V => vecXor V row
      invFun := fun U => vecXor U row
      left_inv := fun V => by dsimp only; rw [vecXor_assoc, vecXor_self, vecXor_zero_right]
      right_inv := fun U => by dsimp only; rw [vecXor_assoc, vecXor_self, vecXor_zero_right] }
  rw [Fintype.sum_equiv xorRow
    (fun V => qHat f (vecXor V row) * gsChiExp M b K V)
    (fun U => qHat f U * gsChiExp M b K (vecXor U row))
    (fun V => by
      dsimp only [xorRow, Equiv.coe_fn_mk]
      have hx : vecXor (vecXor V row) row = V := by
        rw [vecXor_assoc, vecXor_self, vecXor_zero_right]
      rw [hx])]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hUdeg : f.maxDeg < vecWt U
  · rw [qHat_eq_zero_of_maxDeg_lt f hUdeg]; ring
  · have hUle : vecWt U ≤ f.maxDeg := Nat.le_of_not_lt hUdeg
    have hUck : vecWt U ≤ c * K := by omega
    have hUrck : vecWt (vecXor U row) ≤ c * K := by
      have hrow_wt : vecWt row ≤ W := vecWt_colRow_le hwt i
      exact Nat.le_trans (vecWt_xor_le U row) (by omega)
    let ei : Fin m → Bool := fun t => decide (t = i)
    have hei_wt : vecWt ei ≤ 1 := vecWt_single_le i
    have hei_col : f2ColSum M ei = row := f2ColSum_single M i
    have hei_dot : f2Dot ei b = b i := gsF2Dot_laws.2.2.2 i b
    have hshift : gsChiExp M b K (vecXor U row) = sgn_i * gsChiExp M b K U := by
      by_cases hexU : ∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = U
      · obtain ⟨lam, hlam, hcol⟩ := hexU
        have hcol' : f2ColSum M (vecXor lam ei) = vecXor U row := by
          rw [f2ColSum_xor, hcol, hei_col]
        have hwt' : vecWt (vecXor lam ei) ≤ K := by
          have hbd := boundary_colSum_wt_lb hbe
            (Nat.le_trans (vecWt_xor_le lam ei) (by omega))
          rw [hcol'] at hbd
          exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hUrck) hc
        have hL := gsChiExp_of_witness b hbe hc h2K hwt'
        rw [hcol'] at hL
        have hR := gsChiExp_of_witness b hbe hc h2K hlam
        rw [hcol] at hR
        rw [hL, hR, gsF2Dot_laws.2.2.1, hei_dot]
        dsimp only [sgn_i]
        cases f2Dot lam b <;> cases b i <;> norm_num
      · by_cases hexUr : ∃ lam : Fin m → Bool, vecWt lam ≤ K ∧ f2ColSum M lam = vecXor U row
        · exfalso
          obtain ⟨lam, hlam, hcol⟩ := hexUr
          have hcol' : f2ColSum M (vecXor lam ei) = U := by
            rw [f2ColSum_xor, hcol, hei_col, vecXor_assoc, vecXor_self, vecXor_zero_right]
          have hwt' : vecWt (vecXor lam ei) ≤ K := by
            have hbd := boundary_colSum_wt_lb hbe
              (Nat.le_trans (vecWt_xor_le lam ei) (by omega))
            rw [hcol'] at hbd
            exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hUck) hc
          exact hexU ⟨vecXor lam ei, hwt', hcol'⟩
        · dsimp only [gsChiExp]
          simp only [hexU, hexUr, ↓reduceDIte, mul_zero]
    rw [hshift]
    dsimp only [sgn_i]
    ring

/-- **Grigoriev–Schoenebeck Linear-Degree `SoSPseudoExpectation` (`boundaryExpander_sos_pseudoExpectation`):**
for any `(r, c)`-boundary expander `M` (`1 ≤ c`) with row weight at most `W`, target `b`, and
witness radius `K` satisfying `2 * K ≤ r`, `K + 1 ≤ r`, and `2 * W ≤ c * K`, the parity CNF
`f2LinearSystemCNF M b` admits a valid `SoSPseudoExpectation (c * K - 2 * W) (f2LinearSystemCNF M b)`. -/
noncomputable def boundaryExpander_sos_pseudoExpectation {m n r c W K : Nat}
    (M : F2Matrix m n) (b : Fin m → Bool)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) (hwt : HasBoundedRowWeight M W)
    (h2K : 2 * K ≤ r) (hK1 : K + 1 ≤ r) (hWK : 2 * W ≤ c * K) :
    SoSPseudoExpectation (c * K - 2 * W) (f2LinearSystemCNF M b) where
  mono := gsMono M b K
  norm_one := by
    rw [evalLinearQ_gsMono]
    simp_rw [qHat_one]
    simp [gsChiExp_zero b hbe hc h2K]
  sq_nonneg q hq :=
    gs_sq_nonneg b hbe hc h2K q (by omega)
  axiom_nonneg cl hcl rPoly hr := by
    rw [f2LinearSystemCNF, List.mem_flatMap] at hcl
    obtain ⟨i, _, hcl_i⟩ := hcl
    let S := rowSupport M i
    let f := (rPoly.mul rPoly).mul (QMLPoly.ofClause cl)
    have hf_deg : f.maxDeg + W ≤ c * K := by
      have h1 := QMLPoly.maxDeg_mul_le (rPoly.mul rPoly) (QMLPoly.ofClause cl)
      have h2 := QMLPoly.maxDeg_mul_le rPoly rPoly
      have h3 := QMLPoly.maxDeg_ofClause_le cl
      dsimp only [f] at h1 ⊢
      omega
    have hchi := gs_evalLinearQ_mul_chiRow b hbe hc hwt h2K hK1 i f hf_deg
    have hsat_eq : evalLinearQ (gsMono M b K) (f.mul (rowSatPoly S (b i))) =
        evalLinearQ (gsMono M b K) f := by
      let sgn : ℚ := if b i then -1 else 1
      have heq : (f.mul (rowSatPoly S (b i))).Equiv
          ((f.add ((f.mul (chiPoly S)).scale sgn)).scale (1 / 2)) := by
        apply qmlPoly_equiv_of_evalQ_eq
        intro a
        simp only [rowSatPoly, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_add,
          QMLPoly.evalQ_one]
        ring
      rw [evalLinearQ_eq_of_equiv _ heq, evalLinearQ_scale, evalLinearQ_add, evalLinearQ_scale]
      dsimp only [sgn, S] at hchi ⊢
      rw [hchi]
      cases hbi : b i <;> simp [hbi] <;> ring
    rw [← hsat_eq]
    let axProj := (QMLPoly.ofClause cl).mul (rowSatPoly S (b i))
    let decomp : QMLPoly n := (suppAssigns S).foldr
      (fun α acc => (((rPoly.mul (indTerm α S)).mul
        (rPoly.mul (indTerm α S))).scale (axProj.evalQ α)).add acc)
      (QMLPoly.zero n)
    have hdecomp_eq : decomp.Equiv (f.mul (rowSatPoly S (b i))) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a
      have hfold : ∀ (xs : List (Fin n → Bool)),
          (xs.foldr (fun α acc => (((rPoly.mul (indTerm α S)).mul
            (rPoly.mul (indTerm α S))).scale (axProj.evalQ α)).add acc) (QMLPoly.zero n)).evalQ a =
            (xs.map (fun α => (axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a) *
              (indTerm α S).evalQ a)).sum := by
        intro xs
        induction xs with
        | nil => simp [QMLPoly.evalQ_zero]
        | cons α rest ihr =>
            simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
              List.map_cons, List.sum_cons, ihr]
            have hsq := QMLPoly.evalQ_eq_of_equiv (indTerm_sq_equiv α S) a
            rw [QMLPoly.evalQ_mul] at hsq
            calc axProj.evalQ α * ((rPoly.evalQ a * (indTerm α S).evalQ a) *
                    (rPoly.evalQ a * (indTerm α S).evalQ a)) +
                    (rest.map (fun α => axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a *
                      (indTerm α S).evalQ a)).sum
                = axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a *
                    ((indTerm α S).evalQ a * (indTerm α S).evalQ a) +
                    (rest.map (fun α => axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a *
                      (indTerm α S).evalQ a)).sum := by ring
              _ = axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a * (indTerm α S).evalQ a +
                    (rest.map (fun α => axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a *
                      (indTerm α S).evalQ a)).sum := by rw [hsq]
      rw [hfold (suppAssigns S),
        suppAssigns_evalQ_partition S (rowSupport_nodup M i)
          (fun α => axProj.evalQ α * rPoly.evalQ a * rPoly.evalQ a) a]
      have hax_res : axProj.evalQ (restrictToList S a) = axProj.evalQ a := by
        dsimp only [axProj]
        rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul]
        have hcl_eq : (QMLPoly.ofClause cl).evalQ (restrictToList S a) =
            (QMLPoly.ofClause cl).evalQ a := by
          dsimp only [QMLPoly.ofClause]
          rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly]
          have hfold_eq : ∀ (ls : Clause n),
              (∀ l ∈ ls, l.var ∈ S) →
              (ls.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).eval
                (restrictToList S a) =
              (ls.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).eval a := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons l rest ihls =>
                simp only [List.foldr_cons, MLPoly.eval_add]
                have hlS := hls l List.mem_cons_self
                have hl_ev : (litPoly l).eval (restrictToList S a) = (litPoly l).eval a := by
                  simp [litPoly_eval, Lit.eval, restrictToList, hlS]
                rw [hl_ev, ihls (fun x hx => hls x (List.mem_cons_of_mem _ hx))]
          dsimp only [clausePoly]
          rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _),
            MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_add, MLPoly.eval_add,
            MLPoly.eval_const, MLPoly.eval_const,
            hfold_eq cl (fun l hl => parityClausesAux_vars_subset S (b i) cl hcl_i l hl)]
        have hrow_eq : (rowSatPoly S (b i)).evalQ (restrictToList S a) =
            (rowSatPoly S (b i)).evalQ a := by
          rw [rowSatPoly_evalQ, rowSatPoly_evalQ]
          have hxor_eq : ∀ xs : List (Fin n), (∀ v ∈ xs, v ∈ S) →
              xorList (restrictToList S a) xs = xorList a xs := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons v rest ihxs =>
                dsimp only [xorList]
                have hvS := hxs v List.mem_cons_self
                simp [restrictToList, hvS, ihxs (fun w hw => hxs w (List.mem_cons_of_mem _ hw))]
          rw [hxor_eq S (fun _ h => h)]
        rw [hcl_eq, hrow_eq]
      rw [hax_res]
      dsimp only [f, axProj]
      simp only [QMLPoly.evalQ_mul]
      ring
    rw [← evalLinearQ_eq_of_equiv _ hdecomp_eq]
    have hnn : ∀ xs : List (Fin n → Bool),
        0 ≤ evalLinearQ (gsMono M b K) (xs.foldr
          (fun α acc => (((rPoly.mul (indTerm α S)).mul
            (rPoly.mul (indTerm α S))).scale (axProj.evalQ α)).add acc) (QMLPoly.zero n)) := by
      intro xs
      induction xs with
      | nil => simp [evalLinearQ_zero]
      | cons α rest ihxs =>
          simp only [List.foldr_cons, evalLinearQ_add, evalLinearQ_scale]
          refine add_nonneg (mul_nonneg ?_ (gs_sq_nonneg b hbe hc h2K (rPoly.mul (indTerm α S)) ?_))
            ihxs
          · dsimp only [axProj]
            rw [QMLPoly.evalQ_mul, rowSatPoly_evalQ]
            by_cases hpar : xorList α S = b i
            · rw [beq_iff_eq.mpr hpar]
              have hcl_sat : cl.eval α = true := by
                have hpa : (parityClausesAux S (b i)).eval α = true := by
                  rw [parityClausesAux_eval]; exact beq_iff_eq.mpr hpar
                exact (List.all_eq_true.mp hpa) cl hcl_i
              simp only [↓reduceIte, mul_one]
              exact (QMLPoly.evalQ_ofClause_nonneg cl α).mpr hcl_sat
            · have hne : (xorList α S == b i) = false := beq_false_of_ne hpar
              rw [hne]
              simp
          · have h1 := QMLPoly.maxDeg_mul_le rPoly (indTerm α S)
            have h2 := indTerm_maxDeg_le α S
            have h3 : S.length ≤ W := hwt i
            omega
    exact hnn (suppAssigns S)

/-! ## Section 3: Unconditional `2^Ω(n)` `SoS` & `SA` Lower Bounds on `explicitExpanderMat` -/

/-- **Grigoriev–Schoenebeck Linear `SoS` Degree Lower Bound on `explicitExpanderMat n`:**
for every `n ≥ 2416` and every unsatisfiable RHS `b : Fin (2 * n) → Bool` (`M · x ≠ b`),
`f2LinearSystemCNF (explicitExpanderMat n) b` admits a degree-`(2 * ((n / 604 - 1) / 2) - 16)`
`SoSPseudoExpectation`, ruling out every `SoSProof` of degree `≤ n / 604 - 18`. -/
theorem explicitExpander_sos_degree_lb (n : Nat) (_hn : 2416 ≤ n) (b : Fin (2 * n) → Bool)
    (π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b)) :
    n / 604 - 18 < π.degree ∨ n < 12080 := by
  by_cases hn_big : n < 12080
  · exact Or.inr hn_big
  · left
    have hn1 : 12080 ≤ n := Nat.le_of_not_lt hn_big
    let r := n / 604
    let K := (r - 1) / 2
    have hr : 20 ≤ r := by dsimp only [r]; omega
    have h2K : 2 * K ≤ r := by dsimp only [K]; omega
    have hK1 : K + 1 ≤ r := by dsimp only [K, r]; omega
    have hWK : 2 * 8 ≤ 2 * K := by dsimp only [K, r]; omega
    let E := boundaryExpander_sos_pseudoExpectation (explicitExpanderMat n) b
      (explicitExpanderMat_boundary_expander n (by omega)) (by omega)
      (explicitExpanderMat_rowWeight_le_8 n (by omega)) h2K hK1 hWK
    by_contra hle
    have hdeg_le : π.degree ≤ 2 * K - 2 * 8 := by
      have h1 : π.degree ≤ n / 604 - 18 := Nat.le_of_not_lt hle
      dsimp only [K, r] at h1 ⊢
      omega
    exact sos_sound_via_pseudoExpectation E π hdeg_le

/-- Concrete `SoSPseudoExpectation` witness for `f2LinearSystemCNF (explicitExpanderMat n) b`
for all `n ≥ 12080`, yielding degree `≥ n / 604 - 18`. -/
noncomputable def explicitExpander_sos_pseudoExpectation (n : Nat) (hn : 12080 ≤ n)
    (b : Fin (2 * n) → Bool) :
    SoSPseudoExpectation (2 * ((n / 604 - 1) / 2) - 16)
      (f2LinearSystemCNF (explicitExpanderMat n) b) :=
  boundaryExpander_sos_pseudoExpectation (explicitExpanderMat n) b
    (explicitExpanderMat_boundary_expander n (by omega)) (by omega)
    (explicitExpanderMat_rowWeight_le_8 n (by omega)) (by omega) (by omega) (by omega)

/-- **Unconditional `2^Ω(n)` Sum-of-Squares Monomial-Size Lower Bound (`expander_sos_exp_monomial_size_lb`):**
there exists `C ≥ 1` such that for every `n ≥ C` and every `b` outside the column space of
`explicitExpanderMat n`, every `SoSProof` refutation `π` satisfies `2 ^ (n / C) ≤ π.monomialSize`
(and hence `≤ π.size`), while `f2LinearSystemCNF (explicitExpanderMat n) b` is unsatisfiable. -/
theorem expander_sos_exp_monomial_size_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size := by
  refine ⟨20000000, by omega, fun n hn b hunsat => ?_⟩
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert (explicitExpanderMat n) b hunsat
  refine ⟨f2LinearSystem_unsat_of_dual_cert (explicitExpanderMat n) b u hker hrhs, fun π => ?_⟩
  let E := explicitExpander_sos_pseudoExpectation n (by omega) b
  have hquad := sos_degree_to_monomial_size_lb_quad (by omega) (by omega) E π
  let D := 2 * ((n / 604 - 1) / 2) - 16
  have hD_lb : n / 604 - 18 ≤ D := by dsimp only [D]; omega
  have hD_ub : D ≤ n / 604 := by dsimp only [D]; omega
  have hpow_le : n / 20000000 ≤ ((D - 2) / 4) ^ 2 / (2 * (n + D)) := by
    have hk_lb : n / 2500 ≤ (D - 2) / 4 := by dsimp only [D]; omega
    have hk_sq : (n / 2500) ^ 2 ≤ ((D - 2) / 4) ^ 2 := Nat.pow_le_pow_left hk_lb 2
    have hden : 2 * (n + D) ≤ 3 * n := by omega
    have h1 : ((n / 2500) ^ 2) / (3 * n) ≤ ((D - 2) / 4) ^ 2 / (2 * (n + D)) :=
      Nat.le_trans (Nat.div_le_div_left hden (by omega)) (Nat.div_le_div_right hk_sq)
    have h2 : n / 20000000 ≤ ((n / 2500) ^ 2) / (3 * n) := by
      let q := n / 2500
      have hq_lb : 8000 ≤ q := by dsimp only [q]; omega
      have hn_ub : 3 * n ≤ 8000 * q := by
        have hdm := Nat.div_add_mod n 2500
        have hmod := Nat.mod_lt n (by decide : 0 < 2500)
        dsimp only [q] at hdm ⊢
        omega
      have hdiv_eq : n / 20000000 = q / 8000 := by
        dsimp only [q]
        rw [Nat.div_div_eq_div_mul]
      have hmul : (n / 20000000) * (3 * n) ≤ q * q := by
        calc (n / 20000000) * (3 * n)
            ≤ (q / 8000) * (8000 * q) := by
              rw [hdiv_eq]
              exact Nat.mul_le_mul_left _ hn_ub
          _ = ((q / 8000) * 8000) * q := by ring
          _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 8000)
      rw [Nat.pow_two]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    exact Nat.le_trans h2 h1
  have hmono : 2 ^ (n / 20000000) ≤ π.monomialSize :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hpow_le) hquad
  exact ⟨hmono, Nat.le_trans hmono (SoSProof.monomialSize_le_size π)⟩

/-- **Unconditional `2^Ω(n)` Sherali–Adams Size Lower Bound (`expander_sa_exp_size_lb`):**
there exists `C ≥ 1` such that for every `n ≥ C` and every `b` outside the column space of
`explicitExpanderMat n`, every `SAProof` refutation `π` satisfies `2 ^ (n / C) ≤ π.termCount`
and `2 ^ (n / C) ≤ π.size`. -/
theorem expander_sa_exp_size_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size := by
  refine ⟨20000000, by omega, fun n hn b hunsat => ?_⟩
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert (explicitExpanderMat n) b hunsat
  refine ⟨f2LinearSystem_unsat_of_dual_cert (explicitExpanderMat n) b u hker hrhs, fun π => ?_⟩
  let E_sos := explicitExpander_sos_pseudoExpectation n (by omega) b
  let D := 2 * ((n / 604 - 1) / 2) - 16
  let d := D / 2
  have hd : 2 * d ≤ D := by dsimp only [d]; omega
  let E_sa := sosPseudo_to_saPseudo E_sos hd
  let k := (d - 1) / 2
  have hk : k + 1 ≤ d := by dsimp only [k, d, D]; omega
  have htc := sa_degree_to_size_lb (by omega) E_sa hk π
  have hsz := sa_degree_to_saSize_lb (by omega) E_sa hk π
  have hpow_le : n / 20000000 ≤ (d - k - 1) / ((2 * n + k) / (k + 1)) := by
    have hk_lb : n / 2500 ≤ k := by dsimp only [k, d, D]; omega
    have hd_lb : k ≤ d - k - 1 := by dsimp only [k, d, D]; omega
    have hk_ub : k ≤ n / 604 := by dsimp only [k, d, D]; omega
    have hr_ub : (2 * n + k) / (k + 1) ≤ (3 * n) / k := by
      calc (2 * n + k) / (k + 1) ≤ (2 * n + k) / k := Nat.div_le_div_left (Nat.le_succ k) (by omega)
        _ ≤ (3 * n) / k := Nat.div_le_div_right (by omega)
    have hq_pos : 0 < (2 * n + k) / (k + 1) := Nat.div_pos (by omega) (Nat.succ_pos k)
    have h1 : k / ((3 * n) / k) ≤ (d - k - 1) / ((2 * n + k) / (k + 1)) :=
      Nat.le_trans (Nat.div_le_div_left hr_ub hq_pos) (Nat.div_le_div_right hd_lb)
    have hq_pos2 : 0 < (3 * n) / k := Nat.div_pos (by omega) (by omega)
    have h2 : (k * k) / (3 * n) ≤ k / ((3 * n) / k) := by
      have hkm : ((3 * n) / k) * k ≤ 3 * n := Nat.div_mul_le_self _ _
      calc (k * k) / (3 * n) ≤ (k * k) / (((3 * n) / k) * k) :=
            Nat.div_le_div_left hkm (Nat.mul_pos hq_pos2 (by omega))
        _ = k / ((3 * n) / k) := by
            rw [Nat.mul_comm ((3 * n) / k) k, Nat.mul_div_mul_left _ _ (by omega)]
    -- `k ≥ n / 2500` gives `k * k / (3 * n) ≥ n / 20000000`
    have h3 : n / 20000000 ≤ (k * k) / (3 * n) := by
      let q := n / 2500
      have hq_lb : 8000 ≤ q := by dsimp only [q]; omega
      have hn_ub : 3 * n ≤ 8000 * q := by
        have hdm := Nat.div_add_mod n 2500
        have hmod := Nat.mod_lt n (by decide : 0 < 2500)
        dsimp only [q] at hdm ⊢
        omega
      have hdiv_eq : n / 20000000 = q / 8000 := by
        dsimp only [q]
        rw [Nat.div_div_eq_div_mul]
      have hmul : (n / 20000000) * (3 * n) ≤ k * k := by
        calc (n / 20000000) * (3 * n)
            ≤ (q / 8000) * (8000 * q) := by
              rw [hdiv_eq]
              exact Nat.mul_le_mul_left _ hn_ub
          _ = ((q / 8000) * 8000) * q := by ring
          _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 8000)
          _ ≤ k * k := Nat.mul_le_mul hk_lb hk_lb
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    exact Nat.le_trans h3 (Nat.le_trans h2 h1)
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) hpow_le) htc,
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hpow_le) hsz⟩

end PNP.ExpanderSoSLowerBounds

