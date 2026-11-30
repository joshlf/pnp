/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import PNP.ABSRWBoundaryExpansion
import PNP.ABSRWGeneratorLowerBounds

/-!
# Boundary-Expander `Mod_2`, `Mod_3`, and Universal Constant-Width `k`-CNF Families

This module constructs the explicit constant-width boundary-expander `k`-CNF formula families
underlying our Resolution and arbitrary-field Polynomial Calculus lower-bound hierarchy, building
directly on the choice-free `(n / 604, 2)`-unique-neighbor boundary expander `explicitExpanderMat n`
of row weight `8` from `PNP.ABSRWBoundaryExpansion`:

1. **Choice-Free Left-Kernel & Dual-Certificate Extraction (`Section 1`):**
   - Formalizes `zmodRowSum`, `zmodColSum`, and `zmodInner` over `ZMod q`, together with the
     computable Gaussian-elimination left-kernel extractor `selfInvLeftKernelVec` for rings with
     involutive units (`x ≠ 0 → x * x = 1`, covering both `ZMod 2` and `ZMod 3` with zero
     `Classical.choice`).
   - Extracts canonical computable dual witnesses and unsatisfiable right-hand sides for
     `explicitExpanderMat n` over both `𝔽₂` (`expanderMod2Dual`, `expanderMod2RHS`) and `𝔽₃`
     (`expanderMod3Dual`, `expanderMod3RHS`).

2. **Explicit `Mod_2` Boundary-Expander `8`-CNF (`expanderMod2CNF`, `Section 2`):**
   - Packages `f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n)` (with `[[]]` at `n = 0`),
     proving duplicate-free clauses (`Nodup`), width `≤ 8`, linear clause count `≤ 256 * n + 1`,
     unconditional unsatisfiability (`expanderMod2CNF_unsat`), and sub-critical (`≤ n / 604`)
     local satisfiability (`expanderMod2CNF_subcritical_sat`).

3. **Explicit `Mod_3` Boundary-Expander `16`-CNF (`mod3LinearSystemCNF`, `expanderMod3CNF`, `Section 3`):**
   - Encodes each column `j ∈ Fin n` by two Boolean variables `(mod3VarU j, mod3VarV j)` with
     pairwise exclusion `[¬u_j, ¬v_j]` (`(0,0) ↦ 0, (1,0) ↦ 1, (0,1) ↦ 2` in `ZMod 3`), and encodes
     each row equation `∑_{j ∈ rowSupport A i} val_3(u_j, v_j) = b_i` by forbidding falsifying
     `ZMod 3`-tuples on `rowSupport A i`.
   - Proves `Nodup`, constant width `≤ 16`, linear clause count `≤ 13123 * n + 1`, exact evaluation
     equivalence (`mod3LinearSystemCNF_eval_iff`), dual-certificate unsatisfiability
     (`expanderMod3CNF_unsat`), unique-neighbor `1`-column repair (`mod3_unique_flip_repair`), and
     sub-critical (`≤ r`) satisfiability (`mod3BoundaryExpander_subsys_sat`).

4. **Selector-Guarded Universal Constant-Width Expander `17`-CNF (`universalExpanderKCNF`, `Section 4`):**
   - Combines `expanderMod2CNF n` and `expanderMod3CNF n` on `3 * n + 1` variables via selector `z`
     (`(z → expanderMod2CNF(x)) ∧ (¬z → expanderMod3CNF(y))`), yielding an explicit `17`-CNF with
     `O(n)` clauses that is unsatisfiable for every `n`, locally satisfiable on sub-critical
     subsystems, and projects under `z := true` (resp. `z := false`) to `expanderMod2CNF n`
     (resp. `expanderMod3CNF n`).

## References & Attribution

- Vašek Chvátal and Endre Szemerédi (1988), *"Many hard examples for resolution"*, J. ACM 35(4),
  759–766.
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2), 149–169 (preliminary version in *STOC* 1999).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps between
  degrees for the polynomial calculus modulo distinct primes"*, J. Comput. Syst. Sci. 62(2), 267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *"Lower bounds for polynomial calculus:
  non-binomial case"*, *FOCS* 2001, 290–299.
- `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SpaceWidth.lean`,
  `TseitinExpander`, and `Logics/Propositional/Algebraic/PolynomialCalculus/Resolution.lean`) for
  related Lean 4 propositional Resolution and `PCR` developments; here we unify explicit
  `(r, c)`-boundary-expander `Mod_2`/`Mod_3`/universal `k`-CNF constructions with general `BSW`,
  `IPS99`, and `BGIP`/`Alekhnovich–Razborov` arbitrary-field lower bounds.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundaryExpanderKCNFCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier
  (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff
   f2LinearSystem_unsat_of_dual_cert f2_left_kernel_exists)
open PNP.ABSRWGenerator

private theorem mem_rowSupport_iff_local {m n : Nat} (A : F2Matrix m n) (i : Fin m) (j : Fin n) :
    j ∈ rowSupport A i ↔ A i j = true := by
  simp [rowSupport, List.mem_filter, List.mem_finRange]

/-! ## Section 1: Choice-Free Left-Kernel & Dual-Certificate Extraction Over Involutive-Unit Rings -/

/-- Insert an index in `Fin m` into `Fin (m + 1)` skipping pivot `p`. -/
def skipFinIdx {m : Nat} (p : Fin (m + 1)) (i' : Fin m) : Fin (m + 1) :=
  if i'.val < p.val then ⟨i'.val, Nat.lt_trans i'.isLt (Nat.lt_succ_self _)⟩
  else ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩

/-- Project an index `i ≠ p` in `Fin (m + 1)` down to `Fin m`. -/
def unskipFinIdx {m : Nat} (p i : Fin (m + 1)) (hne : i ≠ p) : Fin m :=
  if hlt : i.val < p.val then ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨i.val - 1, by
    have hne_val : i.val ≠ p.val := fun h => hne (Fin.ext h)
    have hi := i.isLt
    omega⟩

/-- `skipFinIdx p i'` never equals `p`. -/
theorem skipFinIdx_ne {m : Nat} (p : Fin (m + 1)) (i' : Fin m) :
    skipFinIdx p i' ≠ p := by
  dsimp only [skipFinIdx]
  intro heq
  have hv := congrArg Fin.val heq
  split_ifs at hv <;> simp only at hv <;> omega

/-- Left inverse `unskipFinIdx p (skipFinIdx p i') _ = i'`. -/
@[simp] theorem unskipFinIdx_skipFinIdx {m : Nat} (p : Fin (m + 1)) (i' : Fin m) :
    unskipFinIdx p (skipFinIdx p i') (skipFinIdx_ne p i') = i' := by
  apply Fin.ext
  dsimp only [skipFinIdx, unskipFinIdx]
  by_cases h : i'.val < p.val
  · simp [h]
  · have h2 : ¬ (i'.val + 1 < p.val) := by omega
    simp [h, h2]

/-- Right inverse `skipFinIdx p (unskipFinIdx p i hne) = i`. -/
@[simp] theorem skipFinIdx_unskipFinIdx {m : Nat} (p i : Fin (m + 1)) (hne : i ≠ p) :
    skipFinIdx p (unskipFinIdx p i hne) = i := by
  apply Fin.ext
  have hne_val : i.val ≠ p.val := fun h => hne (Fin.ext h)
  dsimp only [skipFinIdx, unskipFinIdx]
  by_cases h : i.val < p.val
  · simp [h]
  · have h2 : ¬ (i.val - 1 < p.val) := by omega
    simp only [h, ↓reduceDIte, h2, ↓reduceIte]
    omega

/-- `skipFinIdx p` is injective. -/
theorem skipFinIdx_injective {m : Nat} (p : Fin (m + 1)) :
    Function.Injective (skipFinIdx p) := by
  intro a b hab
  have hval : (skipFinIdx p a).val = (skipFinIdx p b).val := congrArg Fin.val hab
  dsimp only [skipFinIdx] at hval
  apply Fin.ext
  by_cases ha : a.val < p.val <;> by_cases hb : b.val < p.val <;>
    simp only [ha, hb, ↓reduceIte] at hval <;> omega

/-- Decompose a sum over `List.finRange (m + 1)` into pivot `p` plus `List.finRange m` via `skipFinIdx p`. -/
theorem sum_finRange_split_pivot {R : Type} [AddCommMonoid R] {m : Nat}
    (p : Fin (m + 1)) (f : Fin (m + 1) → R) :
    ((List.finRange (m + 1)).map f).sum =
      f p + ((List.finRange m).map fun i' => f (skipFinIdx p i')).sum := by
  induction m with
  | zero =>
      have hp0 : p = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      subst hp0
      simp [List.finRange_succ]
  | succ m ih =>
      by_cases hp0 : p.val = 0
      · have hp_eq : p = 0 := Fin.ext hp0
        subst hp_eq
        rw [List.finRange_succ, List.map_cons, List.sum_cons]
        congr 1
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun i' _ => ?_)
        dsimp only [Function.comp, skipFinIdx]
        have hnot : ¬ (i'.val < (0 : Fin (m + 2)).val) := by simp
        simp only [hnot, ↓reduceIte]
        rfl
      · let p' : Fin (m + 1) := ⟨p.val - 1, by omega⟩
        have hp_succ : p = p'.succ := Fin.ext (by dsimp [p']; omega)
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have htail : ((List.finRange (m + 1)).map (f ∘ Fin.succ)).sum =
            f p + ((List.finRange m).map fun i' => f ( (skipFinIdx p' i').succ )).sum := by
          have h1 := ih p' (fun x => f x.succ)
          rw [← hp_succ] at h1
          exact h1
        rw [htail, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have h0 : skipFinIdx p 0 = 0 := by
          apply Fin.ext
          dsimp only [skipFinIdx]
          have hpos : (0 : Fin (m + 1)).val < p.val := Nat.pos_of_ne_zero hp0
          simp only [hpos, ↓reduceIte]
          rfl
        have hsucc : ∀ i' : Fin m, skipFinIdx p i'.succ = (skipFinIdx p' i').succ := fun i' => by
          apply Fin.ext
          dsimp only [skipFinIdx, p']
          by_cases h : i'.val + 1 < p.val
          · have h' : i'.val < p.val - 1 := by omega
            simp [h, h']
          · have h' : ¬ (i'.val < p.val - 1) := by omega
            simp [h, h']
        rw [h0]
        have hmap_eq : ((List.finRange m).map ((fun i' => f (skipFinIdx p i')) ∘ Fin.succ)) =
            ((List.finRange m).map fun i' => f ((skipFinIdx p' i').succ)) := by
          refine List.map_congr_left fun i' _ => ?_
          dsimp only [Function.comp]
          rw [hsucc i']
        rw [hmap_eq]
        abel

/-- Computable Gaussian-elimination left-kernel vector over any commutative ring `R` whose
nonzero elements are self-inverse (`∀ x : R, x ≠ 0 → x * x = 1`, e.g. `ZMod 2` and `ZMod 3`). -/
def selfInvLeftKernelVec {R : Type} [CommRing R] [DecidableEq R] :
    ∀ {m n : Nat}, n < m → (Fin m → Fin n → R) → (Fin m → R)
  | m, 0, hlt, _ =>
      let i0 : Fin m := ⟨0, hlt⟩
      fun i => if i = i0 then 1 else 0
  | m + 1, n + 1, hlt, M =>
      match (List.finRange (m + 1)).find? (fun i => decide (M i 0 ≠ 0)) with
      | none =>
          selfInvLeftKernelVec (Nat.lt_of_succ_lt hlt) (fun i j => M i j.succ)
      | some p =>
          let invP : R := M p 0
          let M' : Fin m → Fin n → R := fun i' j' =>
            M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * invP) * M p j'.succ
          let u' : Fin m → R := selfInvLeftKernelVec (Nat.lt_of_succ_lt_succ hlt) M'
          let up : R := - (((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum) * invP
          fun i =>
            if h : i = p then up
            else u' (unskipFinIdx p i h)

/-- Correctness of `selfInvLeftKernelVec`: whenever `n < m`, `[Nontrivial R]`, and every nonzero
element of `R` squares to `1`, `selfInvLeftKernelVec hlt M` is nonzero and annihilates all `n`
columns of `M`. -/
theorem selfInvLeftKernelVec_spec {R : Type} [CommRing R] [DecidableEq R] [Nontrivial R]
    (hinv : ∀ x : R, x ≠ 0 → x * x = 1) :
    ∀ {m n : Nat} (hlt : n < m) (M : Fin m → Fin n → R),
      let u := selfInvLeftKernelVec hlt M
      (∃ i₀ : Fin m, u i₀ ≠ 0) ∧
      (∀ j : Fin n, ((List.finRange m).map fun i => u i * M i j).sum = 0)
  | m, 0, hlt, M => by
      refine ⟨⟨⟨0, hlt⟩, ?_⟩, fun j => Fin.elim0 j⟩
      dsimp only [selfInvLeftKernelVec]
      simp [one_ne_zero]
  | m + 1, n + 1, hlt, M => by
      dsimp only [selfInvLeftKernelVec]
      cases hf : (List.finRange (m + 1)).find? (fun i => decide (M i 0 ≠ 0)) with
      | none =>
          dsimp only
          obtain ⟨hne, hker⟩ := selfInvLeftKernelVec_spec hinv (Nat.lt_of_succ_lt hlt)
            (fun i j => M i j.succ)
          refine ⟨hne, fun j => ?_⟩
          refine Fin.cases ?_ (fun j' => hker j') j
          have hall0 : ∀ i : Fin (m + 1), M i 0 = 0 := fun i => by
            by_contra hnz
            have h1 := List.find?_eq_none.mp hf i (List.mem_finRange i)
            simp [hnz] at h1
          have hmap0 : ((List.finRange (m + 1)).map fun i =>
              selfInvLeftKernelVec (Nat.lt_of_succ_lt hlt) (fun i j => M i j.succ) i * M i 0) =
              (List.finRange (m + 1)).map (fun _ => (0 : R)) := by
            refine List.map_congr_left fun i _ => by rw [hall0 i, mul_zero]
          rw [hmap0, List.sum_eq_zero]
          intro x hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          rfl
      | some p =>
          dsimp only
          have hp_nz : M p 0 ≠ 0 :=
            of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
          have hp_sq : M p 0 * M p 0 = 1 := hinv (M p 0) hp_nz
          let M' : Fin m → Fin n → R := fun i' j' =>
            M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * M p 0) * M p j'.succ
          let u' : Fin m → R := selfInvLeftKernelVec (Nat.lt_of_succ_lt_succ hlt) M'
          let up : R := - (((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum) * M p 0
          let u : Fin (m + 1) → R := fun i => if h : i = p then up else u' (unskipFinIdx p i h)
          obtain ⟨⟨i₀', hi₀'⟩, hker'⟩ := selfInvLeftKernelVec_spec hinv (Nat.lt_of_succ_lt_succ hlt) M'
          have hu_p : u p = up := by dsimp only [u]; simp
          have hu_skip : ∀ i' : Fin m, u (skipFinIdx p i') = u' i' := fun i' => by
            dsimp only [u]
            simp [skipFinIdx_ne p i']
          refine ⟨⟨skipFinIdx p i₀', ?_⟩, fun j => ?_⟩
          · change u (skipFinIdx p i₀') ≠ 0
            rw [hu_skip i₀']
            exact hi₀'
          · change ((List.finRange (m + 1)).map fun i => u i * M i j).sum = 0
            rw [sum_finRange_split_pivot p (fun i => u i * M i j), hu_p]
            have hmap_u : ((List.finRange m).map fun i' => u (skipFinIdx p i') * M (skipFinIdx p i') j) =
                ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') j) :=
              List.map_congr_left fun i' _ => by rw [hu_skip i']
            rw [hmap_u]
            refine Fin.cases ?_ (fun j' => ?_) j
            · dsimp only [up]
              set S0 := ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum
              calc (-S0 * M p 0) * M p 0 + S0
                  = -S0 * (M p 0 * M p 0) + S0 := by ring
                _ = -S0 * 1 + S0 := by rw [hp_sq]
                _ = 0 := by ring
            · have hk := hker' j'
              dsimp only [M'] at hk
              have hlin : ∀ l : List (Fin m),
                  (l.map fun i' => u' i' *
                    (M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * M p 0) * M p j'.succ)).sum =
                  (l.map fun i' => u' i' * M (skipFinIdx p i') j'.succ).sum -
                    (l.map fun i' => u' i' * M (skipFinIdx p i') 0).sum * (M p 0 * M p j'.succ) := by
                intro l
                induction l with
                | nil => simp
                | cons a as iha =>
                    simp only [List.map_cons, List.sum_cons, iha]
                    ring
              rw [hlin (List.finRange m)] at hk
              have heq_sum : ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') j'.succ).sum =
                  ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum *
                    (M p 0 * M p j'.succ) := sub_eq_zero.mp hk
              rw [heq_sum]
              dsimp only [up]
              ring

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv : x.val < 2 := ZMod.val_lt x
  have h2 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h2 with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (h0.trans (rfl : 0 = ZMod.val (0 : ZMod 2))))
  · exact Or.inr (ZMod.val_injective 2 (h1.trans (rfl : 1 = ZMod.val (1 : ZMod 2))))

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hv : x.val < 3 := ZMod.val_lt x
  have h3 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · exact Or.inl (ZMod.val_injective 3 (h0.trans (rfl : 0 = ZMod.val (0 : ZMod 3))))
  · exact Or.inr (Or.inl (ZMod.val_injective 3 (h1.trans (rfl : 1 = ZMod.val (1 : ZMod 3)))))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 (h2.trans (rfl : 2 = ZMod.val (2 : ZMod 3)))))

/-- Every nonzero element of `ZMod 2` squares to `1`. -/
theorem zmod2_mul_self_eq_one (x : ZMod 2) (hx : x ≠ 0) : x * x = 1 := by
  rcases zmod2_cases x with rfl | rfl
  · exact absurd rfl hx
  · decide

/-- Every nonzero element of `ZMod 3` squares to `1`. -/
theorem zmod3_mul_self_eq_one (x : ZMod 3) (hx : x ≠ 0) : x * x = 1 := by
  rcases zmod3_cases x with rfl | rfl | rfl
  · exact absurd rfl hx
  · decide
  · decide

/-- Inner product of two `Fin k → ZMod q` vectors. -/
def zmodInner {q k : Nat} (u v : Fin k → ZMod q) : ZMod q :=
  ((List.finRange k).map fun i => u i * v i).sum

/-- Row evaluation `(A · x)_i` over `ZMod q` for binary incidence matrix `A : F2Matrix m n`. -/
def zmodRowEval {q m n : Nat} (A : F2Matrix m n) (x : Fin n → ZMod q) (i : Fin m) : ZMod q :=
  ((rowSupport A i).map x).sum

/-- Column linear combination `(Aᵀ · u)_j` over `ZMod q` for `A : F2Matrix m n`. -/
def zmodColEval {q m n : Nat} (A : F2Matrix m n) (u : Fin m → ZMod q) (j : Fin n) : ZMod q :=
  ((List.finRange m).map fun i => u i * (if A i j then 1 else 0)).sum

private theorem filter_map_sum_eq_ite_sum {R : Type} [AddCommMonoid R] {α : Type}
    (l : List α) (p : α → Bool) (f : α → R) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a <;> simp [ih]

/-- `zmodRowEval A x i` equals the `ZMod q` dot product of row `i` of `A` with `x`. -/
theorem zmodRowEval_eq_dot {q m n : Nat} (A : F2Matrix m n) (x : Fin n → ZMod q) (i : Fin m) :
    zmodRowEval A x i = ((List.finRange n).map fun j => (if A i j then (1 : ZMod q) else 0) * x j).sum := by
  dsimp only [zmodRowEval, rowSupport]
  rw [filter_map_sum_eq_ite_sum]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  cases A i j <;> simp

private theorem list_sum_comm {R : Type} [AddCommMonoid R] {α β : Type}
    (xs : List α) (ys : List β) (f : α → β → R) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  have hadd : ∀ (l : List β) (g h : β → R),
      (l.map fun y => g y + h y).sum = (l.map g).sum + (l.map h).sum := by
    intro l g h
    induction l with
    | nil => simp
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ihb]; abel
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      rw [List.sum_eq_zero]
      intro z hz
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      rfl
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, hadd]

/-- Bilinear transpose identity `∑_i u_i (A x)_i = ∑_j (Aᵀ u)_j x_j` over `ZMod q`. -/
theorem zmodInner_rowEval_eq_colEval {q m n : Nat} (A : F2Matrix m n)
    (u : Fin m → ZMod q) (x : Fin n → ZMod q) :
    zmodInner u (zmodRowEval A x) = zmodInner (zmodColEval A u) x := by
  dsimp only [zmodInner, zmodColEval]
  have h1 : ((List.finRange m).map fun i => u i * zmodRowEval A x i) =
      (List.finRange m).map (fun i => ((List.finRange n).map fun j =>
        (u i * if A i j then 1 else 0) * x j).sum) := by
    refine List.map_congr_left fun i _ => ?_
    rw [zmodRowEval_eq_dot]
    clear * -
    induction (List.finRange n) with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih, mul_assoc]
  rw [h1, list_sum_comm]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  clear * -
  induction (List.finRange m) with
  | nil => simp
  | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, ih]

/-- Computable canonical left-kernel dual vector `u : Fin (2 * n) → Bool` of `explicitExpanderMat n`
over `𝔽₂` (`n ≥ 1`). -/
def expanderMod2Dual (n : Nat) : Fin (2 * n) → Bool :=
  if hn : 1 ≤ n then
    let uZ : Fin (2 * n) → ZMod 2 :=
      selfInvLeftKernelVec (by omega : n < 2 * n)
        (fun i j => if explicitExpanderMat n i j then 1 else 0)
    fun i => decide (uZ i ≠ 0)
  else
    fun _ => false

/-- First nonzero coordinate of `expanderMod2Dual n` (defaults to `0` when `n = 0`). -/
def expanderMod2Pivot (n : Nat) : Option (Fin (2 * n)) :=
  (List.finRange (2 * n)).find? (fun i => expanderMod2Dual n i)

/-- Computable canonical unsatisfiable right-hand side `b : Fin (2 * n) → Bool` for
`explicitExpanderMat n`: unit vector `1` at `expanderMod2Pivot n`. -/
def expanderMod2RHS (n : Nat) : Fin (2 * n) → Bool :=
  match expanderMod2Pivot n with
  | some i₀ => fun i => decide (i = i₀)
  | none => fun _ => true

private theorem zmod2_sum_eq_xor {k : Nat} (p : Fin k → Bool) :
    (((List.finRange k).map fun i => if p i then (1 : ZMod 2) else 0).sum = 0) ↔
      (List.finRange k).foldl (fun acc i => xor acc (p i)) false = false := by
  have hfold_init : ∀ (l : List (Fin k)) (init : Bool),
      l.foldl (fun acc i => xor acc (p i)) init =
        xor init (l.foldl (fun acc i => xor acc (p i)) false) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init (p a)), ih (p a), Bool.xor_assoc]
  suffices hgen : ∀ l : List (Fin k),
      (l.map fun i => if p i then (1 : ZMod 2) else 0).sum =
        if l.foldl (fun acc i => xor acc (p i)) false then 1 else 0 by
    rw [hgen]
    cases (List.finRange k).foldl (fun acc i => xor acc (p i)) false <;> decide
  intro l
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.foldl_cons, Bool.false_xor]
      rw [hfold_init as (p a), ih]
      cases p a <;> cases as.foldl (fun acc i => xor acc (p i)) false <;> decide

/-- Dual-certificate specification for `expanderMod2Dual n` and `expanderMod2RHS n` (`n ≥ 1`):
`expanderMod2Dual n` annihilates all columns of `explicitExpanderMat n` and has dot product `true`
with `expanderMod2RHS n`. -/
theorem expanderMod2Dual_spec {n : Nat} (hn : 1 ≤ n) :
    (∀ j : Fin n, f2Dot (expanderMod2Dual n) (fun i => explicitExpanderMat n i j) = false) ∧
    f2Dot (expanderMod2Dual n) (expanderMod2RHS n) = true := by
  have hlt : n < 2 * n := by omega
  let M2 : Fin (2 * n) → Fin n → ZMod 2 :=
    fun i j => if explicitExpanderMat n i j then 1 else 0
  obtain ⟨⟨i₀, hi₀⟩, hker⟩ := selfInvLeftKernelVec_spec zmod2_mul_self_eq_one hlt M2
  let uZ := selfInvLeftKernelVec hlt M2
  have hu_eq : ∀ i : Fin (2 * n), expanderMod2Dual n i = decide (uZ i ≠ 0) := fun i => by
    dsimp only [expanderMod2Dual, uZ, M2]
    simp [hn]
  have hu_val : ∀ i : Fin (2 * n), (if expanderMod2Dual n i then (1 : ZMod 2) else 0) = uZ i := fun i => by
    rw [hu_eq i]
    rcases zmod2_cases (uZ i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hker_f2 : ∀ j : Fin n, f2Dot (expanderMod2Dual n) (fun i => explicitExpanderMat n i j) = false := by
    intro j
    dsimp only [f2Dot]
    rw [← zmod2_sum_eq_xor]
    refine Eq.trans ?_ (hker j)
    congr 1
    refine List.map_congr_left fun i _ => ?_
    have hui := hu_val i
    dsimp only [uZ] at hui
    rw [← hui]
    dsimp only [M2]
    cases expanderMod2Dual n i <;> cases explicitExpanderMat n i j <;> decide
  have hpiv : ∃ p : Fin (2 * n), expanderMod2Pivot n = some p ∧ expanderMod2Dual n p = true := by
    dsimp only [expanderMod2Pivot]
    cases hf : (List.finRange (2 * n)).find? (fun i => expanderMod2Dual n i) with
    | some p => exact ⟨p, rfl, (List.find?_eq_some_iff_append.mp hf).1⟩
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
        rw [hu_eq i₀] at hnone
        exact hnone (decide_eq_true hi₀)
  obtain ⟨p, hp_eq, hp_true⟩ := hpiv
  refine ⟨hker_f2, ?_⟩
  dsimp only [expanderMod2RHS]
  rw [hp_eq]
  have hcomm : f2Dot (expanderMod2Dual n) (fun i => decide (i = p)) =
      f2Dot (fun i => decide (i = p)) (expanderMod2Dual n) := by
    dsimp only [f2Dot]; simp only [Bool.and_comm]
  rw [hcomm]
  have hbasis : ∀ {k : Nat} (q : Fin k) (v : Fin k → Bool),
      f2Dot (fun i => decide (i = q)) v = v q := by
    intro k q v
    rw [f2Dot_eq_xorList]
    have hz : ∀ (zs : List (Fin k)), q ∉ zs →
        xorList (fun i => decide (i = q) && v i) zs = false := by
      intro zs
      induction zs with
      | nil => intro _; rfl
      | cons y ys ihy =>
          intro hnin
          have hne : y ≠ q := fun h => hnin (h ▸ List.mem_cons_self)
          dsimp only [xorList]
          rw [decide_eq_false hne, Bool.false_and, Bool.false_xor]
          exact ihy (fun hm => hnin (List.mem_cons_of_mem y hm))
    have hs : ∀ (l : List (Fin k)), l.Nodup → q ∈ l →
        xorList (fun i => decide (i = q) && v i) l = v q := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
          intro hnd hmem
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          dsimp only [xorList]
          rcases List.mem_cons.mp hmem with hqx | htl
          · subst hqx
            simp only [decide_true, Bool.true_and]
            rw [hz xs hx_nin, Bool.xor_false]
          · have hne : x ≠ q := fun h => hx_nin (h ▸ htl)
            rw [decide_eq_false hne, Bool.false_and, Bool.false_xor]
            exact ih hxs_nd htl
    exact hs (List.finRange k) (List.nodup_finRange k) (List.mem_finRange q)
  rw [hbasis p (expanderMod2Dual n), hp_true]

/-- Computable canonical left-kernel dual vector `u : Fin (2 * n) → ZMod 3` of
`explicitExpanderMat n` over `𝔽₃` (`n ≥ 1`). -/
def expanderMod3Dual (n : Nat) : Fin (2 * n) → ZMod 3 :=
  if hn : 1 ≤ n then
    selfInvLeftKernelVec (by omega : n < 2 * n)
      (fun i j => if explicitExpanderMat n i j then 1 else 0)
  else
    fun _ => 0

/-- First nonzero coordinate of `expanderMod3Dual n`. -/
def expanderMod3Pivot (n : Nat) : Option (Fin (2 * n)) :=
  (List.finRange (2 * n)).find? (fun i => decide (expanderMod3Dual n i ≠ 0))

/-- Computable canonical unsatisfiable right-hand side `b : Fin (2 * n) → ZMod 3` for
`explicitExpanderMat n`: places `expanderMod3Dual n i₀` at the pivot `i₀` so `⟨u, b⟩ = 1`. -/
def expanderMod3RHS (n : Nat) : Fin (2 * n) → ZMod 3 :=
  match expanderMod3Pivot n with
  | some i₀ => fun i => if i = i₀ then expanderMod3Dual n i₀ else 0
  | none => fun _ => 1

private theorem sum_finRange_single_zmod {q k : Nat} (p : Fin k) (f : Fin k → ZMod q) :
    ((List.finRange k).map fun i => if i = p then f i else 0).sum = f p := by
  have hgen : ∀ (l : List (Fin k)), l.Nodup → p ∈ l →
      (l.map fun i => if i = p then f i else 0).sum = f p := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
        intro hnd hmem
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hpx | htl
        · subst hpx
          simp only [↓reduceIte]
          have hz : (xs.map fun i => if i = p then f i else 0).sum = 0 := by
            rw [List.sum_eq_zero]
            intro v hv
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
            have hne : y ≠ p := fun h => hx_nin (h ▸ hy)
            simp [hne]
          rw [hz, add_zero]
        · have hne : x ≠ p := fun h => hx_nin (h ▸ htl)
          simp only [hne, ↓reduceIte, zero_add]
          exact ih hxs_nd htl
  exact hgen (List.finRange k) (List.nodup_finRange k) (List.mem_finRange p)

/-- Dual-certificate specification for `expanderMod3Dual n` and `expanderMod3RHS n` (`n ≥ 1`):
`expanderMod3Dual n` annihilates every column of `explicitExpanderMat n` over `ZMod 3` and has
inner product `1` with `expanderMod3RHS n`. -/
theorem expanderMod3Dual_spec {n : Nat} (hn : 1 ≤ n) :
    (∀ j : Fin n, zmodColEval (explicitExpanderMat n) (expanderMod3Dual n) j = 0) ∧
    zmodInner (expanderMod3Dual n) (expanderMod3RHS n) = 1 := by
  have hlt : n < 2 * n := by omega
  let M3 : Fin (2 * n) → Fin n → ZMod 3 :=
    fun i j => if explicitExpanderMat n i j then 1 else 0
  obtain ⟨⟨i₀, hi₀⟩, hker⟩ := selfInvLeftKernelVec_spec zmod3_mul_self_eq_one hlt M3
  have hu_eq : expanderMod3Dual n = selfInvLeftKernelVec hlt M3 := by
    funext i; dsimp only [expanderMod3Dual, M3]; simp [hn]
  have hpiv : ∃ p : Fin (2 * n), expanderMod3Pivot n = some p ∧ expanderMod3Dual n p ≠ 0 := by
    dsimp only [expanderMod3Pivot]
    cases hf : (List.finRange (2 * n)).find? (fun i => decide (expanderMod3Dual n i ≠ 0)) with
    | some p => exact ⟨p, rfl, of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1⟩
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
        rw [hu_eq] at hnone
        exact hnone (decide_eq_true hi₀)
  obtain ⟨p, hp_eq, hp_nz⟩ := hpiv
  refine ⟨fun j => ?_, ?_⟩
  · dsimp only [zmodColEval]
    rw [hu_eq]
    exact hker j
  · dsimp only [zmodInner, expanderMod3RHS]
    rw [hp_eq]
    have hmap : ((List.finRange (2 * n)).map fun i =>
        expanderMod3Dual n i * (if i = p then expanderMod3Dual n p else 0)) =
        ((List.finRange (2 * n)).map fun i =>
          if i = p then expanderMod3Dual n i * expanderMod3Dual n i else 0) := by
      refine List.map_congr_left fun i _ => ?_
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip]
    rw [hmap, sum_finRange_single_zmod p (fun i => expanderMod3Dual n i * expanderMod3Dual n i)]
    exact zmod3_mul_self_eq_one (expanderMod3Dual n p) hp_nz

/-! ## Section 2: Explicit `Mod_2` Boundary-Expander `8`-CNF (`expanderMod2CNF`) -/

/-- Explicit unsatisfiable `8`-CNF over `n` variables encoding `explicitExpanderMat n · x = expanderMod2RHS n`
over `𝔽₂` (with `[[]]` at `n = 0`). -/
def expanderMod2CNF (n : Nat) : CNF n :=
  if n = 0 then [[]]
  else f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n)

/-- Every clause of `parityClausesAux vs b` is duplicate-free (`Nodup`) whenever `vs.Nodup`. -/
theorem parityClausesAux_nodup {n : Nat} :
    ∀ {vs : List (Fin n)} (_hnd : vs.Nodup) (b : Bool) {c : Clause n},
      c ∈ parityClausesAux vs b → c.Nodup ∧ (∀ l ∈ c, l.var ∈ vs) ∧ c.length = vs.length
  | [], _, b, c, hc => by
      cases b <;> simp only [parityClausesAux] at hc
      · cases hc
      · rcases List.mem_singleton.mp hc with rfl
        exact ⟨List.nodup_nil, (fun _ h => nomatch h), rfl⟩
  | v :: vs, hnd, b, c, hc => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [parityClausesAux] at hc
      rcases List.mem_append.mp hc with hm | hm <;>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
      · obtain ⟨hnd', hvars', hlen'⟩ := parityClausesAux_nodup hvs_nd (!b) hc'
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => hv_nin (hvars' _ hmem), hnd'⟩, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem v (hvars' l htl)
        · simp [hlen']
      · obtain ⟨hnd', hvars', hlen'⟩ := parityClausesAux_nodup hvs_nd b hc'
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => hv_nin (hvars' _ hmem), hnd'⟩, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem v (hvars' l htl)
        · simp [hlen']

/-- Clause count of `parityClausesAux vs b` is at most `2 ^ vs.length`. -/
theorem parityClausesAux_length_le_pow {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool), (parityClausesAux vs b).length ≤ 2 ^ vs.length
  | [], b => by cases b <;> simp [parityClausesAux]
  | v :: vs, b => by
      dsimp only [parityClausesAux]
      rw [List.length_append, List.length_map, List.length_map, List.length_cons, Nat.pow_succ']
      have h1 := parityClausesAux_length_le_pow vs (!b)
      have h2 := parityClausesAux_length_le_pow vs b
      omega

/-- Structural properties of `expanderMod2CNF n`: every clause is duplicate-free (`Nodup`), has
length `≤ 8` (for `n ≥ 8`, and `≤ n` for all `n`), `cnfWidth ≤ 8` (for `n ≥ 8`), and clause count
`≤ 512 * n + 1`. -/
theorem expanderMod2CNF_props (n : Nat) :
    (∀ c ∈ expanderMod2CNF n, c.Nodup) ∧
    (8 ≤ n → ∀ c ∈ expanderMod2CNF n, c.length ≤ 8) ∧
    (8 ≤ n → cnfWidth (expanderMod2CNF n) ≤ 8) ∧
    (expanderMod2CNF n).length ≤ 512 * n + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [expanderMod2CNF, ↓reduceIte, List.mem_singleton]
    refine ⟨fun c hc => by subst hc; exact List.nodup_nil,
      fun h => absurd h (by decide), fun h => absurd h (by decide), by simp⟩
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      simp [expanderMod2CNF, hn0]
    rw [hdef]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      dsimp only [f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      exact (parityClausesAux_nodup (rowSupport_nodup (explicitExpanderMat n) i) _ hci).1
    · intro hn8 c hc
      dsimp only [f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      have hlen := (parityClausesAux_nodup (rowSupport_nodup (explicitExpanderMat n) i) _ hci).2.2
      rw [hlen]
      exact explicitExpanderMat_rowWeight_le_8 n hn8 i
    · intro hn8
      refine cnfWidth_le_of_all fun c hc => ?_
      dsimp only [f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      have hlen := (parityClausesAux_nodup (rowSupport_nodup (explicitExpanderMat n) i) _ hci).2.2
      exact Nat.le_trans (length_dedupLits_le c)
        (by rw [hlen]; exact explicitExpanderMat_rowWeight_le_8 n hn8 i)
    · by_cases hn8 : 8 ≤ n
      · dsimp only [f2LinearSystemCNF]
        have hsum : ∀ l : List (Fin (2 * n)),
            (l.flatMap fun i => parityClausesAux (rowSupport (explicitExpanderMat n) i)
              (expanderMod2RHS n i)).length ≤ 256 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons i is ih =>
              rw [List.flatMap_cons, List.length_append, List.length_cons]
              have h1 := parityClausesAux_length_le_pow (rowSupport (explicitExpanderMat n) i)
                (expanderMod2RHS n i)
              have hw := explicitExpanderMat_rowWeight_le_8 n hn8 i
              have h256 : 2 ^ (rowSupport (explicitExpanderMat n) i).length ≤ 256 :=
                Nat.le_trans (Nat.pow_le_pow_right (by decide) hw) (by decide)
              omega
        have htot := hsum (List.finRange (2 * n))
        rw [List.length_finRange] at htot
        omega
      · dsimp only [f2LinearSystemCNF]
        have hsum : ∀ l : List (Fin (2 * n)),
            (l.flatMap fun i => parityClausesAux (rowSupport (explicitExpanderMat n) i)
              (expanderMod2RHS n i)).length ≤ 256 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons i is ih =>
              rw [List.flatMap_cons, List.length_append, List.length_cons]
              have h1 := parityClausesAux_length_le_pow (rowSupport (explicitExpanderMat n) i)
                (expanderMod2RHS n i)
              have hw : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
                have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
                simpa [rowSupport] using hle
              have h256 : 2 ^ (rowSupport (explicitExpanderMat n) i).length ≤ 256 :=
                Nat.le_trans
                  (Nat.pow_le_pow_right (by decide)
                    (show (rowSupport (explicitExpanderMat n) i).length ≤ 8 by omega))
                  (by decide)
              omega
        have htot := hsum (List.finRange (2 * n))
        rw [List.length_finRange] at htot
        omega

/-- Unsatisfiability of `expanderMod2CNF n` for all `n : Nat`. -/
theorem expanderMod2CNF_unsat (n : Nat) : (expanderMod2CNF n).Unsatisfiable := by
  by_cases hn0 : n = 0
  · subst hn0
    intro a
    simp [expanderMod2CNF, CNF.eval, Clause.eval]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      simp [expanderMod2CNF, hn0]
    rw [hdef]
    obtain ⟨hker, hrhs⟩ := expanderMod2Dual_spec hn1
    exact f2LinearSystem_unsat_of_dual_cert (explicitExpanderMat n) (expanderMod2RHS n)
      (expanderMod2Dual n) hker hrhs

/-- Sub-critical Hall local satisfiability of `expanderMod2CNF n`: for `n ≥ 8`, every duplicate-free
subset `I` of `≤ n / 604` row equations of `explicitExpanderMat n · x = expanderMod2RHS n` is
simultaneously satisfiable. -/
theorem expanderMod2CNF_subcritical_sat {n : Nat} (hn : 8 ≤ n)
    (I : List (Fin (2 * n))) (hnd : I.Nodup) (hlen : I.length ≤ n / 604) :
    ∃ x : Assignment n, ∀ i ∈ I,
      (parityClausesAux (rowSupport (explicitExpanderMat n) i) (expanderMod2RHS n i)).eval x = true := by
  obtain ⟨x, hx⟩ := boundaryExpander_subsys_sat (explicitExpanderMat n)
    (explicitExpanderMat_boundary_expander n hn) (by omega) (expanderMod2RHS n) I hnd hlen
  refine ⟨x, fun i hi => ?_⟩
  rw [parityClausesAux_eval]
  have hxor : xorList x (rowSupport (explicitExpanderMat n) i) = f2Dot (explicitExpanderMat n i) x := by
    rw [f2Dot_eq_xorList]
    dsimp only [rowSupport]
    have hgo : ∀ l : List (Fin n),
        xorList x (l.filter fun j => explicitExpanderMat n i j) =
          xorList (fun j => explicitExpanderMat n i j && x j) l := by
      intro l
      induction l with
      | nil => rfl
      | cons j js ih =>
          rw [List.filter_cons]
          cases hA : explicitExpanderMat n i j <;> simp [xorList, hA, ih]
    exact hgo (List.finRange n)
  rw [hxor, hx i hi]
  exact beq_self_eq_true _

/-! ## Section 3: Explicit `Mod_3` Boundary-Expander `16`-CNF (`mod3LinearSystemCNF` & `expanderMod3CNF`) -/

/-- First Boolean variable `u_j` (`2 * j`) encoding column `j : Fin n` in `mod3LinearSystemCNF`. -/
def mod3VarU {n : Nat} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val, by omega⟩

/-- Second Boolean variable `v_j` (`2 * j + 1`) encoding column `j : Fin n` in `mod3LinearSystemCNF`. -/
def mod3VarV {n : Nat} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + 1, by omega⟩

/-- `mod3VarU` is injective. -/
theorem mod3VarU_injective {n : Nat} : Function.Injective (@mod3VarU n) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [mod3VarU] at hv
  exact Fin.ext (by omega)

/-- `mod3VarV` is injective. -/
theorem mod3VarV_injective {n : Nat} : Function.Injective (@mod3VarV n) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [mod3VarV] at hv
  exact Fin.ext (by omega)

/-- `mod3VarU j₁` and `mod3VarV j₂` never collide. -/
theorem mod3VarU_ne_mod3VarV {n : Nat} (j₁ j₂ : Fin n) :
    mod3VarU j₁ ≠ mod3VarV j₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [mod3VarU, mod3VarV] at hv
  omega

/-- Pairwise exclusion clause `¬u_j ∨ ¬v_j` ruling out `(u_j, v_j) = (true, true)`. -/
def mod3ExclClause {n : Nat} (j : Fin n) : Clause (2 * n) :=
  [⟨mod3VarU j, false⟩, ⟨mod3VarV j, false⟩]

/-- Validity of a Boolean assignment on `Fin (2 * n)`: no column `j` sets both `u_j` and `v_j` to `true`. -/
def Mod3ValidAssign {n : Nat} (a : Assignment (2 * n)) : Prop :=
  ∀ j : Fin n, !(a (mod3VarU j) && a (mod3VarV j)) = true

/-- Decode column `j` of a Boolean assignment `a : Assignment (2 * n)` into `ZMod 3`:
`(false, false) ↦ 0`, `(true, false) ↦ 1`, `(false, true) ↦ 2` (and `(true, true) ↦ 0`). -/
def mod3ColVal {n : Nat} (a : Assignment (2 * n)) (j : Fin n) : ZMod 3 :=
  (if a (mod3VarU j) then 1 else 0) + (if a (mod3VarV j) then 2 else 0)

/-- Canonical Boolean pair `(u, v) : Bool × Bool` encoding `t : ZMod 3` with `!(u && v) = true`. -/
def encodeZMod3Pair (t : ZMod 3) : Bool × Bool :=
  if t = 0 then (false, false)
  else if t = 1 then (true, false)
  else (false, true)

/-- Setting `(a (mod3VarU j), a (mod3VarV j)) := encodeZMod3Pair t` preserves `Mod3ValidAssign` on `j`
and evaluates `mod3ColVal` to `t`. -/
def setMod3Col {n : Nat} (a : Assignment (2 * n)) (j : Fin n) (t : ZMod 3) : Assignment (2 * n) :=
  let p := encodeZMod3Pair t
  fun w =>
    if w = mod3VarU j then p.1
    else if w = mod3VarV j then p.2
    else a w

/-- Correctness of `setMod3Col` on target column `j`, other columns `k ≠ j`, and `Mod3ValidAssign`. -/
theorem setMod3Col_spec {n : Nat} (a : Assignment (2 * n)) (j : Fin n) (t : ZMod 3) :
    mod3ColVal (setMod3Col a j t) j = t ∧
    (∀ k : Fin n, k ≠ j → mod3ColVal (setMod3Col a j t) k = mod3ColVal a k) ∧
    (Mod3ValidAssign a → Mod3ValidAssign (setMod3Col a j t)) ∧
    (∀ w : Fin (2 * n), setMod3Col a j t w ≠ a w → w = mod3VarU j ∨ w = mod3VarV j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [mod3ColVal, setMod3Col]
    have hne : mod3VarV j ≠ mod3VarU j := (mod3VarU_ne_mod3VarV j j).symm
    simp only [↓reduceIte, hne]
    rcases zmod3_cases t with rfl | rfl | rfl <;> decide
  · intro k hkj
    have h1 : mod3VarU k ≠ mod3VarU j := fun h => hkj (mod3VarU_injective h)
    have h2 : mod3VarU k ≠ mod3VarV j := mod3VarU_ne_mod3VarV k j
    have h3 : mod3VarV k ≠ mod3VarU j := (mod3VarU_ne_mod3VarV j k).symm
    have h4 : mod3VarV k ≠ mod3VarV j := fun h => hkj (mod3VarV_injective h)
    dsimp only [mod3ColVal, setMod3Col]
    simp [h1, h2, h3, h4]
  · intro hval k
    by_cases hkj : k = j
    · subst hkj
      dsimp only [setMod3Col]
      have hne : mod3VarV k ≠ mod3VarU k := (mod3VarU_ne_mod3VarV k k).symm
      simp only [↓reduceIte, hne]
      rcases zmod3_cases t with rfl | rfl | rfl <;> decide
    · have h1 : mod3VarU k ≠ mod3VarU j := fun h => hkj (mod3VarU_injective h)
      have h2 : mod3VarU k ≠ mod3VarV j := mod3VarU_ne_mod3VarV k j
      have h3 : mod3VarV k ≠ mod3VarU j := (mod3VarU_ne_mod3VarV j k).symm
      have h4 : mod3VarV k ≠ mod3VarV j := fun h => hkj (mod3VarV_injective h)
      dsimp only [setMod3Col]
      simp only [h1, h2, h3, h4, ↓reduceIte]
      exact hval k
  · intro w hw
    dsimp only [setMod3Col] at hw
    by_cases h1 : w = mod3VarU j
    · exact Or.inl h1
    · by_cases h2 : w = mod3VarV j
      · exact Or.inr h2
      · simp [h1, h2] at hw

/-- Literal snippet forbidding `mod3ColVal a j = t` on valid `(u_j, v_j)` pairs:
- `t = 0`: `[u_j, v_j]` (`u_j ∨ v_j`),
- `t = 1`: `[¬u_j]`,
- `t = 2`: `[¬v_j]`. -/
def forbidMod3StateLits {n : Nat} (j : Fin n) (t : ZMod 3) : Clause (2 * n) :=
  if t = 0 then [⟨mod3VarU j, true⟩, ⟨mod3VarV j, true⟩]
  else if t = 1 then [⟨mod3VarU j, false⟩]
  else [⟨mod3VarV j, false⟩]

/-- On any valid pair `!(a u_j && a v_j) = true`, `forbidMod3StateLits j t` evaluates to `false`
iff `mod3ColVal a j = t`. -/
theorem forbidMod3StateLits_eval {n : Nat} (j : Fin n) (t : ZMod 3) (a : Assignment (2 * n))
    (hvalid : !(a (mod3VarU j) && a (mod3VarV j)) = true) :
    (forbidMod3StateLits j t).eval a = decide (mod3ColVal a j ≠ t) := by
  have haux : ∀ (bu bv : Bool), !(bu && bv) = true →
      (if t = 0 then (bu == true || bv == true)
       else if t = 1 then (bu == false)
       else (bv == false)) =
      decide (((if bu then (1 : ZMod 3) else 0) + (if bv then 2 else 0)) ≠ t) := by
    intro bu bv hv
    rcases zmod3_cases t with rfl | rfl | rfl <;>
      cases bu <;> cases bv <;> first | decide | cases hv
  have h1 := haux (a (mod3VarU j)) (a (mod3VarV j)) hvalid
  dsimp only [forbidMod3StateLits, mod3ColVal]
  rcases zmod3_cases t with rfl | rfl | rfl
  · simp only [↓reduceIte, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at h1 ⊢
    exact h1
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at h1 ⊢
    exact h1
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [h20, h21, ↓reduceIte, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at h1 ⊢
    exact h1

/-- Enumerate all `3 ^ k` tuples of length `k` over `ZMod 3`. -/
def allZMod3Tuples : Nat → List (List (ZMod 3))
  | 0 => [[]]
  | k + 1 =>
      let rest := allZMod3Tuples k
      (rest.map (0 :: ·)) ++ (rest.map (1 :: ·)) ++ (rest.map (2 :: ·))

/-- Length of `allZMod3Tuples k` is `3 ^ k`. -/
theorem allZMod3Tuples_length (k : Nat) : (allZMod3Tuples k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [allZMod3Tuples, List.length_append, List.length_map, ih, Nat.pow_succ']
      omega

/-- Every `ZMod 3`-list of length `k` belongs to `allZMod3Tuples k`, and conversely. -/
theorem mem_allZMod3Tuples_iff {k : Nat} (τ : List (ZMod 3)) :
    τ ∈ allZMod3Tuples k ↔ τ.length = k := by
  induction k generalizing τ with
  | zero =>
      simp only [allZMod3Tuples, List.mem_singleton, List.length_eq_zero_iff]
  | succ k ih =>
      cases τ with
      | nil =>
          simp [allZMod3Tuples]
      | cons x xs =>
          dsimp only [allZMod3Tuples]
          rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map]
          constructor
          · rintro ((⟨ys, hys, hcons⟩ | ⟨ys, hys, hcons⟩) | ⟨ys, hys, hcons⟩) <;>
              { injection hcons with _ htl; subst htl; simp [(ih ys).mp hys] }
          · intro hlen
            have hxs : xs ∈ allZMod3Tuples k := (ih xs).mpr (by simpa using hlen)
            rcases zmod3_cases x with rfl | rfl | rfl
            · exact Or.inl (Or.inl ⟨xs, hxs, rfl⟩)
            · exact Or.inl (Or.inr ⟨xs, hxs, rfl⟩)
            · exact Or.inr ⟨xs, hxs, rfl⟩

/-- Build the clause forbidding `ZMod 3`-tuple `τ` across column list `vs`. -/
def forbidMod3TupleClause {n : Nat} : List (Fin n) → List (ZMod 3) → Clause (2 * n)
  | [], _ => []
  | _, [] => []
  | j :: js, t :: ts => forbidMod3StateLits j t ++ forbidMod3TupleClause js ts

private theorem clause_eval_append {N : Nat} (c₁ c₂ : Clause N) (a : Assignment N) :
    (c₁ ++ c₂).eval a = (c₁.eval a || c₂.eval a) := by
  simp [Clause.eval, List.any_append]

/-- Structural & semantic properties of `forbidMod3TupleClause vs τ`:
when `vs.Nodup` and `τ.length = vs.length`, the clause is `Nodup`, has length `≤ 2 * vs.length`,
uses only `{mod3VarU j, mod3VarV j | j ∈ vs}`, and on valid assignments evaluates to `true` iff
`vs.map (mod3ColVal a) ≠ τ`. -/
theorem forbidMod3TupleClause_spec {n : Nat} :
    ∀ {vs : List (Fin n)} (_hnd : vs.Nodup) {τ : List (ZMod 3)} (_hlen : τ.length = vs.length),
      let c := forbidMod3TupleClause vs τ
      c.Nodup ∧
      c.length ≤ 2 * vs.length ∧
      (∀ l ∈ c, ∃ j ∈ vs, l.var = mod3VarU j ∨ l.var = mod3VarV j) ∧
      (∀ a : Assignment (2 * n), (∀ j ∈ vs, !(a (mod3VarU j) && a (mod3VarV j)) = true) →
        c.eval a = decide (vs.map (mod3ColVal a) ≠ τ))
  | [], _, [], _ => by
      exact ⟨List.nodup_nil, Nat.zero_le 0, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | [], _, _ :: _, hlen => by simp at hlen
  | _ :: _, _, [], hlen => by simp at hlen
  | j :: js, hnd, t :: ts, hlen => by
      obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hnd
      have hlen' : ts.length = js.length := by simpa using hlen
      obtain ⟨hnd_tl, hlen_tl, hvars_tl, hev_tl⟩ := forbidMod3TupleClause_spec hjs_nd hlen'
      have hhead_nd : (forbidMod3StateLits j t).Nodup := by
        dsimp only [forbidMod3StateLits]
        split_ifs
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
          rw [List.mem_singleton]
          intro heq
          exact mod3VarU_ne_mod3VarV j j (congrArg Lit.var heq)
        · exact List.nodup_singleton _
        · exact List.nodup_singleton _
      have hhead_len : (forbidMod3StateLits j t).length ≤ 2 := by
        dsimp only [forbidMod3StateLits]; split_ifs <;> simp
      have hhead_vars : ∀ l ∈ forbidMod3StateLits j t, l.var = mod3VarU j ∨ l.var = mod3VarV j := by
        intro l hl
        dsimp only [forbidMod3StateLits] at hl
        split_ifs at hl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [List.mem_singleton] at hl; subst hl; exact Or.inl rfl
        · rw [List.mem_singleton] at hl; subst hl; exact Or.inr rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [forbidMod3TupleClause]
        refine List.nodup_append.mpr ⟨hhead_nd, hnd_tl, fun l₁ hl₁ l₂ hl₂ heq => ?_⟩
        subst heq
        obtain ⟨k, hk_js, hk_v⟩ := hvars_tl l₁ hl₂
        have hkj : k ≠ j := fun h => hj_nin (h ▸ hk_js)
        rcases hhead_vars l₁ hl₁ with hv1 | hv1 <;> rcases hk_v with hv2 | hv2
        · exact hkj (mod3VarU_injective (hv2.symm.trans hv1))
        · exact mod3VarU_ne_mod3VarV j k (hv1.symm.trans hv2)
        · exact mod3VarU_ne_mod3VarV k j (hv2.symm.trans hv1)
        · exact hkj (mod3VarV_injective (hv2.symm.trans hv1))
      · dsimp only [forbidMod3TupleClause]
        rw [List.length_append, List.length_cons]
        omega
      · intro l hl
        dsimp only [forbidMod3TupleClause] at hl
        rcases List.mem_append.mp hl with h1 | h2
        · exact ⟨j, List.mem_cons_self, hhead_vars l h1⟩
        · obtain ⟨k, hk, hkv⟩ := hvars_tl l h2
          exact ⟨k, List.mem_cons_of_mem j hk, hkv⟩
      · intro a ha
        dsimp only [forbidMod3TupleClause]
        rw [clause_eval_append, forbidMod3StateLits_eval j t a (ha j List.mem_cons_self),
          hev_tl a (fun k hk => ha k (List.mem_cons_of_mem j hk))]
        by_cases h1 : mod3ColVal a j = t <;> by_cases h2 : js.map (mod3ColVal a) = ts <;>
          simp [h1, h2]

/-- Clauses encoding a single `Mod_3` row equation `∑_{j ∈ vs} mod3ColVal a j = rhs` (assuming valid
column pairs). -/
def mod3RowClauses {n : Nat} (vs : List (Fin n)) (rhs : ZMod 3) : CNF (2 * n) :=
  ((allZMod3Tuples vs.length).filter fun τ => decide (τ.sum ≠ rhs)).map (forbidMod3TupleClause vs)

/-- Semantic evaluation of `mod3RowClauses vs rhs` on assignments valid over `vs`. -/
theorem mod3RowClauses_eval {n : Nat} {vs : List (Fin n)} (hnd : vs.Nodup) (rhs : ZMod 3)
    (a : Assignment (2 * n)) (hvalid : ∀ j ∈ vs, !(a (mod3VarU j) && a (mod3VarV j)) = true) :
    (mod3RowClauses vs rhs).eval a = decide ((vs.map (mod3ColVal a)).sum = rhs) := by
  dsimp only [mod3RowClauses, CNF.eval]
  by_cases hsum : (vs.map (mod3ColVal a)).sum = rhs
  · rw [decide_eq_true hsum, List.all_eq_true]
    intro c hc
    obtain ⟨τ, hτ_filt, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hτ_mem, hτ_ne⟩ := List.mem_filter.mp hτ_filt
    have hlen : τ.length = vs.length := (mem_allZMod3Tuples_iff τ).mp hτ_mem
    have hev := (forbidMod3TupleClause_spec hnd hlen).2.2.2 a hvalid
    rw [hev]
    refine decide_eq_true fun heq => ?_
    exact of_decide_eq_true hτ_ne (heq ▸ hsum)
  · rw [decide_eq_false hsum]
    refine Bool.eq_false_iff.mpr fun hall => ?_
    let τ₀ := vs.map (mod3ColVal a)
    have hτ₀_in : τ₀ ∈ (allZMod3Tuples vs.length).filter (fun τ => decide (τ.sum ≠ rhs)) := by
      refine List.mem_filter.mpr ⟨(mem_allZMod3Tuples_iff τ₀).mpr (List.length_map _),
        decide_eq_true hsum⟩
    have hc_in : forbidMod3TupleClause vs τ₀ ∈
        ((allZMod3Tuples vs.length).filter fun τ => decide (τ.sum ≠ rhs)).map
          (forbidMod3TupleClause vs) :=
      List.mem_map.mpr ⟨τ₀, hτ₀_in, rfl⟩
    have hc_true := List.all_eq_true.mp hall _ hc_in
    have hlen₀ : τ₀.length = vs.length := List.length_map (mod3ColVal a)
    have hev := (forbidMod3TupleClause_spec hnd hlen₀).2.2.2 a hvalid
    rw [hev] at hc_true
    exact of_decide_eq_true hc_true rfl

/-- Full `Mod_3` linear-system CNF over `2 * n` Boolean variables for `A : F2Matrix m n` and
`b : Fin m → ZMod 3`: `n` column exclusion clauses `[¬u_j, ¬v_j]` followed by the `m` row blocks
`mod3RowClauses (rowSupport A i) (b i)`. -/
def mod3LinearSystemCNF {m n : Nat} (A : F2Matrix m n) (b : Fin m → ZMod 3) : CNF (2 * n) :=
  ((List.finRange n).map mod3ExclClause) ++
    ((List.finRange m).flatMap fun i => mod3RowClauses (rowSupport A i) (b i))

/-- Exact evaluation theorem for `mod3LinearSystemCNF A b`: `a` satisfies `mod3LinearSystemCNF A b`
iff `Mod3ValidAssign a` holds and `zmodRowEval A (mod3ColVal a) = b`. -/
theorem mod3LinearSystemCNF_eval_iff {m n : Nat} (A : F2Matrix m n) (b : Fin m → ZMod 3)
    (a : Assignment (2 * n)) :
    (mod3LinearSystemCNF A b).eval a = true ↔
      Mod3ValidAssign a ∧ zmodRowEval A (mod3ColVal a) = b := by
  dsimp only [mod3LinearSystemCNF, CNF.eval]
  rw [List.all_append, Bool.and_eq_true, List.all_map]
  have hexcl_iff : ((List.finRange n).all ((fun c => c.eval a) ∘ mod3ExclClause) = true) ↔
      Mod3ValidAssign a := by
    rw [List.all_eq_true]
    constructor
    · intro h j
      have hj := h j (List.mem_finRange j)
      dsimp only [Function.comp, mod3ExclClause, Clause.eval, Lit.eval] at hj
      cases hu : a (mod3VarU j) <;> cases hv : a (mod3VarV j) <;> simp_all
    · intro h j _
      have hj := h j
      dsimp only [Function.comp, mod3ExclClause, Clause.eval, Lit.eval]
      cases hu : a (mod3VarU j) <;> cases hv : a (mod3VarV j) <;> simp_all
  rw [hexcl_iff]
  constructor
  · rintro ⟨hval, hrows⟩
    refine ⟨hval, funext fun i => ?_⟩
    have hi : (mod3RowClauses (rowSupport A i) (b i)).eval a = true := by
      rw [CNF.eval, List.all_eq_true]
      intro c hc
      exact List.all_eq_true.mp hrows c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
    rw [mod3RowClauses_eval (rowSupport_nodup A i) (b i) a (fun j _ => hval j)] at hi
    exact of_decide_eq_true hi
  · rintro ⟨hval, hmat⟩
    refine ⟨hval, List.all_eq_true.mpr fun c hc => ?_⟩
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    have hi_eq : zmodRowEval A (mod3ColVal a) i = b i := congrFun hmat i
    have hrow_ev : (mod3RowClauses (rowSupport A i) (b i)).eval a = true := by
      rw [mod3RowClauses_eval (rowSupport_nodup A i) (b i) a (fun j _ => hval j)]
      exact decide_eq_true hi_eq
    exact List.all_eq_true.mp hrow_ev c hci

/-- Dual-certificate unsatisfiability of `mod3LinearSystemCNF A b`: if `u` annihilates all columns
of `A` over `ZMod 3` (`zmodColEval A u = 0`) while `zmodInner u b ≠ 0`, then `mod3LinearSystemCNF A b`
is unsatisfiable. -/
theorem mod3LinearSystem_unsat_of_dual_cert {m n : Nat} (A : F2Matrix m n) (b : Fin m → ZMod 3)
    (u : Fin m → ZMod 3) (hker : ∀ j : Fin n, zmodColEval A u j = 0)
    (hrhs : zmodInner u b ≠ 0) :
    (mod3LinearSystemCNF A b).Unsatisfiable := by
  intro a
  by_contra hne
  have hsat : (mod3LinearSystemCNF A b).eval a = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨_, hmat⟩ := (mod3LinearSystemCNF_eval_iff A b a).mp hsat
  have h1 := zmodInner_rowEval_eq_colEval A u (mod3ColVal a)
  rw [hmat] at h1
  have hcol0 : zmodInner (zmodColEval A u) (mod3ColVal a) = 0 := by
    dsimp only [zmodInner]
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [hker j, zero_mul]
  exact hrhs (h1.trans hcol0)

/-- Clause structural bounds for `mod3LinearSystemCNF A b` when `HasBoundedRowWeight A D`:
every clause is `Nodup`, has length `≤ max 2 (2 * D)`, `cnfWidth ≤ max 2 (2 * D)`, and total
clause count `≤ n + m * 3 ^ D`. -/
theorem mod3LinearSystemCNF_props {m n D : Nat} (A : F2Matrix m n) (b : Fin m → ZMod 3)
    (hwt : HasBoundedRowWeight A D) :
    (∀ c ∈ mod3LinearSystemCNF A b, c.Nodup) ∧
    (∀ c ∈ mod3LinearSystemCNF A b, c.length ≤ max 2 (2 * D)) ∧
    cnfWidth (mod3LinearSystemCNF A b) ≤ max 2 (2 * D) ∧
    (mod3LinearSystemCNF A b).length ≤ n + m * 3 ^ D := by
  have hnodup_and_len : ∀ c ∈ mod3LinearSystemCNF A b,
      c.Nodup ∧ c.length ≤ max 2 (2 * D) := by
    intro c hc
    dsimp only [mod3LinearSystemCNF] at hc
    rcases List.mem_append.mp hc with hexcl | hrow
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hexcl
      dsimp only [mod3ExclClause]
      refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩, Nat.le_max_left 2 (2 * D)⟩
      rw [List.mem_singleton]
      intro heq
      exact mod3VarU_ne_mod3VarV j j (congrArg Lit.var heq)
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hrow
      dsimp only [mod3RowClauses] at hci
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp hci
      have hlen : τ.length = (rowSupport A i).length :=
        (mem_allZMod3Tuples_iff τ).mp (List.mem_filter.mp hτ_f).1
      obtain ⟨hnd_c, hlen_c, _, _⟩ := forbidMod3TupleClause_spec (rowSupport_nodup A i) hlen
      refine ⟨hnd_c, ?_⟩
      have hw := hwt i
      exact le_trans hlen_c (le_trans (Nat.mul_le_mul_left 2 hw) (Nat.le_max_right 2 (2 * D)))
  refine ⟨fun c hc => (hnodup_and_len c hc).1, fun c hc => (hnodup_and_len c hc).2, ?_, ?_⟩
  · refine cnfWidth_le_of_all fun c hc =>
      le_trans (length_dedupLits_le c) (hnodup_and_len c hc).2
  · dsimp only [mod3LinearSystemCNF]
    rw [List.length_append, List.length_map, List.length_finRange]
    apply Nat.add_le_add_left
    have hsum : ∀ l : List (Fin m),
        (l.flatMap fun i => mod3RowClauses (rowSupport A i) (b i)).length ≤ l.length * 3 ^ D := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
          have hhd : (mod3RowClauses (rowSupport A i) (b i)).length ≤ 3 ^ D := by
            dsimp only [mod3RowClauses]
            rw [List.length_map]
            exact le_trans (List.length_filter_le _ _)
              (by rw [allZMod3Tuples_length]; exact Nat.pow_le_pow_right (by decide) (hwt i))
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          omega
    have htot := hsum (List.finRange m)
    rwa [List.length_finRange] at htot

/-- Unique-neighbor `1`-column repair for `mod3LinearSystemCNF`: if `j` is incident to `i₀ ∈ I` and
to no other `i ∈ I`, any `Mod3ValidAssign` assignment satisfying `I \ {i₀}` can be repaired on
column `j` alone (`u_j, v_j`) to satisfy all of `I` while preserving `Mod3ValidAssign`. -/
theorem mod3_unique_flip_repair {m n : Nat} (A : F2Matrix m n) (b : Fin m → ZMod 3)
    (I : List (Fin m)) (j : Fin n) (i₀ : Fin m)
    (_hi₀ : i₀ ∈ I) (hA0 : A i₀ j = true) (huniq : ∀ i ∈ I, i ≠ i₀ → A i j = false)
    (a : Assignment (2 * n)) (hvalid : Mod3ValidAssign a)
    (ha_other : ∀ i ∈ I, i ≠ i₀ → zmodRowEval A (mod3ColVal a) i = b i) :
    ∃ a' : Assignment (2 * n),
      Mod3ValidAssign a' ∧
      (∀ i ∈ I, zmodRowEval A (mod3ColVal a') i = b i) ∧
      (∀ w : Fin (2 * n), a w ≠ a' w → w = mod3VarU j ∨ w = mod3VarV j) := by
  let restSum : ZMod 3 :=
    (((rowSupport A i₀).filter fun k => decide (k ≠ j)).map (mod3ColVal a)).sum
  let target : ZMod 3 := b i₀ - restSum
  let a' := setMod3Col a j target
  obtain ⟨hcol_j, hcol_ne, hval', hdiff⟩ := setMod3Col_spec a j target
  refine ⟨a', hval' hvalid, ?_, fun w hw => hdiff w hw.symm⟩
  intro i hi
  by_cases hie : i = i₀
  · subst hie
    have hj_in : j ∈ rowSupport A i := (mem_rowSupport_iff_local A i j).mpr hA0
    have hsplit : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
        (l.map (mod3ColVal a')).sum =
          mod3ColVal a' j + ((l.filter fun k => decide (k ≠ j)).map (mod3ColVal a')).sum := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
          intro hnd hmem
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp hmem with hxj | htl
          · subst hxj
            simp only [List.map_cons, List.sum_cons, List.filter_cons, ne_eq, not_true_eq_false,
              decide_false, Bool.false_eq_true, ↓reduceIte]
            congr 1
            have hfilt_self : xs.filter (fun k => decide (k ≠ j)) = xs :=
              List.filter_eq_self.mpr fun k hk => decide_eq_true fun hkx => hx_nin (hkx ▸ hk)
            rw [hfilt_self]
          · have hxj : x ≠ j := fun h => hx_nin (h ▸ htl)
            simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hxj,
              ↓reduceIte, ih hxs_nd htl]
            abel
    dsimp only [zmodRowEval]
    rw [hsplit (rowSupport A i) (rowSupport_nodup A i) hj_in, hcol_j]
    have hmap_eq : ((rowSupport A i).filter fun k => decide (k ≠ j)).map (mod3ColVal a') =
        ((rowSupport A i).filter fun k => decide (k ≠ j)).map (mod3ColVal a) := by
      refine List.map_congr_left fun k hk => ?_
      exact hcol_ne k (of_decide_eq_true (List.mem_filter.mp hk).2)
    rw [hmap_eq]
    dsimp only [target, restSum]
    ring
  · have hAj0 : A i j = false := huniq i hi hie
    have hj_nin : j ∉ rowSupport A i := fun hm => by
      have := (mem_rowSupport_iff_local A i j).mp hm; rw [hAj0] at this; cases this
    have hmap_eq : (rowSupport A i).map (mod3ColVal a') = (rowSupport A i).map (mod3ColVal a) := by
      refine List.map_congr_left fun k hk => ?_
      have hkj : k ≠ j := fun h => hj_nin (h ▸ hk)
      exact hcol_ne k hkj
    dsimp only [zmodRowEval]
    rw [hmap_eq]
    exact ha_other i hi hie

/-- Sub-critical Hall local satisfiability for `mod3LinearSystemCNF`: in any `(r, c)`-boundary
expander `A` (`1 ≤ c`), every duplicate-free subset `I` of `≤ r` rows admits a valid assignment
satisfying all exclusion clauses and all row equations in `I`. -/
theorem mod3BoundaryExpander_subsys_sat {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (hc : 1 ≤ c) (b : Fin m → ZMod 3) :
    ∀ (I : List (Fin m)), I.Nodup → I.length ≤ r →
      ∃ a : Assignment (2 * n), Mod3ValidAssign a ∧
        ∀ i ∈ I, zmodRowEval A (mod3ColVal a) i = b i := by
  intro I hnd hlen
  induction hk : I.length generalizing I with
  | zero =>
      have hnil : I = [] := List.length_eq_zero_iff.mp hk
      subst hnil
      exact ⟨fun _ => false, fun _ => rfl, fun _ h => by cases h⟩
  | succ k ih =>
      have huniq_pos : 0 < (uniqueNeighbors A I).length := by
        have h := hexp I hnd hlen
        have hc1 : 1 * I.length ≤ c * I.length := Nat.mul_le_mul_right I.length hc
        omega
      cases hu : uniqueNeighbors A I with
      | nil => rw [hu, List.length_nil] at huniq_pos; omega
      | cons j _ =>
          have hj : j ∈ uniqueNeighbors A I := by rw [hu]; exact List.mem_cons_self
          obtain ⟨i₀, hi₀I, hAi₀, hother, _⟩ := uniqueNeighbor_unique_row A hj
          let I' := removeFirst i₀ I
          have hI'_nd : I'.Nodup := by
            have hsubl : ∀ (l : List (Fin m)), (removeFirst i₀ l).Sublist l := by
              intro l
              induction l with
              | nil => exact List.Sublist.slnil
              | cons y ys ihl =>
                  dsimp only [removeFirst]
                  split_ifs
                  · exact List.Sublist.cons y (List.Sublist.refl ys)
                  · exact List.Sublist.cons_cons y ihl
            exact hnd.sublist (hsubl I)
          have hI'_len : I'.length = k := by
            have hrem : ∀ (l : List (Fin m)), i₀ ∈ l → (removeFirst i₀ l).length + 1 = l.length := by
              intro l
              induction l with
              | nil => intro h; cases h
              | cons y ys ihl =>
                  intro hmem
                  dsimp only [removeFirst]
                  split_ifs with hy
                  · rw [List.length_cons]
                  · rcases List.mem_cons.mp hmem with rfl | hys
                    · exact absurd rfl hy
                    · have := ihl hys; rw [List.length_cons, List.length_cons]; omega
            have := hrem I hi₀I
            dsimp only [I']; omega
          have hI'_mem : ∀ i ∈ I, i ≠ i₀ → i ∈ I' := by
            have hrm : ∀ (l : List (Fin m)) (i : Fin m), i ∈ l → i ≠ i₀ → i ∈ removeFirst i₀ l := by
              intro l i
              induction l with
              | nil => intro h _; cases h
              | cons y ys ihl =>
                  intro hi hne
                  dsimp only [removeFirst]
                  split_ifs with hy
                  · rcases List.mem_cons.mp hi with rfl | hys
                    · exact absurd hy hne
                    · exact hys
                  · rcases List.mem_cons.mp hi with rfl | hys
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem y (ihl hys hne)
            exact fun i hi hne => hrm I i hi hne
          obtain ⟨a, hval, ha_sat⟩ := ih I' hI'_nd (by omega) hI'_len
          obtain ⟨a', hval', ha'_sat, _⟩ := mod3_unique_flip_repair A b I j i₀ hi₀I hAi₀ hother
            a hval (fun i hi hne => ha_sat i (hI'_mem i hi hne))
          exact ⟨a', hval', ha'_sat⟩

/-- Explicit unsatisfiable `16`-CNF over `2 * n` Boolean variables encoding
`explicitExpanderMat n · y = expanderMod3RHS n` over `𝔽₃` (with `[[]]` at `n = 0`). -/
def expanderMod3CNF (n : Nat) : CNF (2 * n) :=
  if n = 0 then [[]]
  else mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n)

/-- Structural bounds on `expanderMod3CNF n`: duplicate-free clauses, width `≤ 16` (for `n ≥ 8`),
and clause count `≤ 13123 * n + 1`. -/
theorem expanderMod3CNF_props (n : Nat) :
    (∀ c ∈ expanderMod3CNF n, c.Nodup) ∧
    (8 ≤ n → ∀ c ∈ expanderMod3CNF n, c.length ≤ 16) ∧
    (8 ≤ n → cnfWidth (expanderMod3CNF n) ≤ 16) ∧
    (expanderMod3CNF n).length ≤ 13123 * n + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [expanderMod3CNF, ↓reduceIte, List.mem_singleton]
    refine ⟨fun c hc => by subst hc; exact List.nodup_nil,
      fun h => absurd h (by decide), fun h => absurd h (by decide), by simp⟩
  · have hdef : expanderMod3CNF n = mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n) := by
      simp [expanderMod3CNF, hn0]
    rw [hdef]
    by_cases hn8 : 8 ≤ n
    · obtain ⟨hnd, hlen, hw, hcnt⟩ := mod3LinearSystemCNF_props (explicitExpanderMat n)
        (expanderMod3RHS n) (explicitExpanderMat_rowWeight_le_8 n hn8)
      have hmax : max 2 (2 * 8) = 16 := by decide
      rw [hmax] at hlen hw
      have h38 : (3 : Nat) ^ 8 = 6561 := by decide
      rw [h38] at hcnt
      refine ⟨hnd, fun _ => hlen, fun _ => hw, by omega⟩
    · have hwt_small : HasBoundedRowWeight (explicitExpanderMat n) 8 := fun i => by
        have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
        have hlen : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
          simpa [rowSupport] using hle
        omega
      obtain ⟨hnd, _, _, hcnt⟩ := mod3LinearSystemCNF_props (explicitExpanderMat n)
        (expanderMod3RHS n) hwt_small
      have h38 : (3 : Nat) ^ 8 = 6561 := by decide
      rw [h38] at hcnt
      exact ⟨hnd, fun h => absurd h hn8, fun h => absurd h hn8, by omega⟩

/-- Unsatisfiability of `expanderMod3CNF n` for every `n : Nat`. -/
theorem expanderMod3CNF_unsat (n : Nat) : (expanderMod3CNF n).Unsatisfiable := by
  by_cases hn0 : n = 0
  · subst hn0
    intro a
    simp [expanderMod3CNF, CNF.eval, Clause.eval]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hdef : expanderMod3CNF n = mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n) := by
      simp [expanderMod3CNF, hn0]
    rw [hdef]
    obtain ⟨hker, hrhs⟩ := expanderMod3Dual_spec hn1
    exact mod3LinearSystem_unsat_of_dual_cert (explicitExpanderMat n) (expanderMod3RHS n)
      (expanderMod3Dual n) hker (by rw [hrhs]; decide)

/-! ## Section 4: Selector-Guarded Universal Constant-Width Expander `17`-CNF (`universalExpanderKCNF`) -/

/-- Selector variable `z` (`0`) in `Fin (3 * n + 1)`. -/
def univSelVar (n : Nat) : Fin (3 * n + 1) :=
  ⟨0, by omega⟩

/-- Embed `Mod_2` variable `x_j : Fin n` into `Fin (3 * n + 1)` at `1 + j`. -/
def univMod2Var {n : Nat} (j : Fin n) : Fin (3 * n + 1) :=
  ⟨1 + j.val, by omega⟩

/-- Embed `Mod_3` variable `y_k : Fin (2 * n)` into `Fin (3 * n + 1)` at `1 + n + k`. -/
def univMod3Var {n : Nat} (k : Fin (2 * n)) : Fin (3 * n + 1) :=
  ⟨1 + n + k.val, by omega⟩

/-- `univMod2Var` is injective. -/
theorem univMod2Var_injective {n : Nat} : Function.Injective (@univMod2Var n) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [univMod2Var] at hv
  exact Fin.ext (by omega)

/-- `univMod3Var` is injective. -/
theorem univMod3Var_injective {n : Nat} : Function.Injective (@univMod3Var n) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [univMod3Var] at hv
  exact Fin.ext (by omega)

/-- `univSelVar n` is disjoint from `univMod2Var j`. -/
theorem univSelVar_ne_mod2Var {n : Nat} (j : Fin n) :
    univSelVar n ≠ univMod2Var j := by
  intro h; have hv := congrArg Fin.val h; dsimp only [univSelVar, univMod2Var] at hv; omega

/-- `univSelVar n` is disjoint from `univMod3Var k`. -/
theorem univSelVar_ne_mod3Var {n : Nat} (k : Fin (2 * n)) :
    univSelVar n ≠ univMod3Var k := by
  intro h; have hv := congrArg Fin.val h; dsimp only [univSelVar, univMod3Var] at hv; omega

/-- `univMod2Var j` and `univMod3Var k` have disjoint ranges. -/
theorem univMod2Var_ne_mod3Var {n : Nat} (j : Fin n) (k : Fin (2 * n)) :
    univMod2Var j ≠ univMod3Var k := by
  intro h; have hv := congrArg Fin.val h; dsimp only [univMod2Var, univMod3Var] at hv; omega

/-- Guard a `Clause n` (`Mod_2` branch) with `¬z`, shifting variables via `univMod2Var`. -/
def guardMod2Clause {n : Nat} (c : Clause n) : Clause (3 * n + 1) :=
  ⟨univSelVar n, false⟩ :: c.map (fun l => ⟨univMod2Var l.var, l.sign⟩)

/-- Guard a `Clause (2 * n)` (`Mod_3` branch) with `z`, shifting variables via `univMod3Var`. -/
def guardMod3Clause {n : Nat} (d : Clause (2 * n)) : Clause (3 * n + 1) :=
  ⟨univSelVar n, true⟩ :: d.map (fun l => ⟨univMod3Var l.var, l.sign⟩)

/-- **Universal Selector-Branched Boundary-Expander `17`-CNF (`universalExpanderKCNF n`):**
encodes `(z → expanderMod2CNF n (x)) ∧ (¬z → expanderMod3CNF n (y))` over `3 * n + 1` Boolean
variables. -/
def universalExpanderKCNF (n : Nat) : CNF (3 * n + 1) :=
  (expanderMod2CNF n).map guardMod2Clause ++ (expanderMod3CNF n).map guardMod3Clause

/-- Lift assignments `x : Assignment n` and `y : Assignment (2 * n)` with selector bit `z : Bool`
to `Assignment (3 * n + 1)`. -/
def packUnivAssign {n : Nat} (z : Bool) (x : Assignment n) (y : Assignment (2 * n)) :
    Assignment (3 * n + 1) :=
  fun w =>
    if hw0 : w.val = 0 then z
    else if hw1 : w.val < 1 + n then x ⟨w.val - 1, by omega⟩
    else y ⟨w.val - (1 + n), by omega⟩

/-- Coordinate evaluations of `packUnivAssign`. -/
@[simp] theorem packUnivAssign_sel {n : Nat} (z : Bool) (x : Assignment n) (y : Assignment (2 * n)) :
    packUnivAssign z x y (univSelVar n) = z := rfl

/-- Evaluation of `packUnivAssign` on `univMod2Var j`. -/
@[simp] theorem packUnivAssign_mod2 {n : Nat} (z : Bool) (x : Assignment n) (y : Assignment (2 * n))
    (j : Fin n) :
    packUnivAssign z x y (univMod2Var j) = x j := by
  dsimp only [packUnivAssign, univMod2Var]
  have h0 : 1 + j.val ≠ 0 := by omega
  have h1 : 1 + j.val < 1 + n := by omega
  simp only [h0, ↓reduceDIte, h1]
  congr 1; apply Fin.ext; dsimp; omega

/-- Evaluation of `packUnivAssign` on `univMod3Var k`. -/
@[simp] theorem packUnivAssign_mod3 {n : Nat} (z : Bool) (x : Assignment n) (y : Assignment (2 * n))
    (k : Fin (2 * n)) :
    packUnivAssign z x y (univMod3Var k) = y k := by
  dsimp only [packUnivAssign, univMod3Var]
  have h0 : 1 + n + k.val ≠ 0 := by omega
  have h1 : ¬ (1 + n + k.val < 1 + n) := by omega
  simp only [h0, ↓reduceDIte, h1]
  congr 1; apply Fin.ext; dsimp; omega

/-- Evaluation of `guardMod2Clause c` on any assignment `a : Assignment (3 * n + 1)`. -/
theorem guardMod2Clause_eval {n : Nat} (c : Clause n) (a : Assignment (3 * n + 1)) :
    (guardMod2Clause c).eval a = (!(a (univSelVar n)) || c.eval (fun j => a (univMod2Var j))) := by
  dsimp only [guardMod2Clause, Clause.eval]
  rw [List.any_cons, List.any_map]
  have hl : (⟨univSelVar n, false⟩ : Lit (3 * n + 1)).eval a = !(a (univSelVar n)) := by
    simp [Lit.eval]
  have hr : c.any ((fun x : Lit (3 * n + 1) => x.eval a) ∘
        fun l : Lit n => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1))) =
      c.any (fun l => l.eval (fun j => a (univMod2Var j))) := rfl
  rw [hl, hr]

/-- Evaluation of `guardMod3Clause d` on any assignment `a : Assignment (3 * n + 1)`. -/
theorem guardMod3Clause_eval {n : Nat} (d : Clause (2 * n)) (a : Assignment (3 * n + 1)) :
    (guardMod3Clause d).eval a = (a (univSelVar n) || d.eval (fun k => a (univMod3Var k))) := by
  dsimp only [guardMod3Clause, Clause.eval]
  rw [List.any_cons, List.any_map]
  have hl : (⟨univSelVar n, true⟩ : Lit (3 * n + 1)).eval a = a (univSelVar n) := by
    simp [Lit.eval]
  have hr : d.any ((fun x : Lit (3 * n + 1) => x.eval a) ∘
        fun l : Lit (2 * n) => (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1))) =
      d.any (fun l => l.eval (fun k => a (univMod3Var k))) := rfl
  rw [hl, hr]

/-- Structural properties of `universalExpanderKCNF n`: every clause is `Nodup`, has width `≤ 17`
(for `n ≥ 8`), and total clause count `≤ 13635 * n + 2`. -/
theorem universalExpanderKCNF_props (n : Nat) :
    (∀ c ∈ universalExpanderKCNF n, c.Nodup) ∧
    (8 ≤ n → ∀ c ∈ universalExpanderKCNF n, c.length ≤ 17) ∧
    (8 ≤ n → cnfWidth (universalExpanderKCNF n) ≤ 17) ∧
    (universalExpanderKCNF n).length ≤ 13635 * n + 2 := by
  obtain ⟨hnd2, hlen2, _, hcnt2⟩ := expanderMod2CNF_props n
  obtain ⟨hnd3, hlen3, _, hcnt3⟩ := expanderMod3CNF_props n
  have hnd_all : ∀ c ∈ universalExpanderKCNF n, c.Nodup := by
    intro c hc
    dsimp only [universalExpanderKCNF] at hc
    rcases List.mem_append.mp hc with hm2 | hm3
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm2
      dsimp only [guardMod2Clause]
      refine List.nodup_cons.mpr ⟨?_, (hnd2 c₀ hc₀).map ?_⟩
      · intro hmem
        obtain ⟨l, _, heq⟩ := List.mem_map.mp hmem
        exact univSelVar_ne_mod2Var l.var (congrArg Lit.var heq).symm
      · intro l₁ l₂ heq
        rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
        simp only [Lit.mk.injEq] at heq
        exact congrArg₂ Lit.mk (univMod2Var_injective heq.1) heq.2
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hm3
      dsimp only [guardMod3Clause]
      refine List.nodup_cons.mpr ⟨?_, (hnd3 d₀ hd₀).map ?_⟩
      · intro hmem
        obtain ⟨l, _, heq⟩ := List.mem_map.mp hmem
        exact univSelVar_ne_mod3Var l.var (congrArg Lit.var heq).symm
      · intro l₁ l₂ heq
        rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
        simp only [Lit.mk.injEq] at heq
        exact congrArg₂ Lit.mk (univMod3Var_injective heq.1) heq.2
  have hlen_all : 8 ≤ n → ∀ c ∈ universalExpanderKCNF n, c.length ≤ 17 := by
    intro hn8 c hc
    dsimp only [universalExpanderKCNF] at hc
    rcases List.mem_append.mp hc with hm2 | hm3
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm2
      simp only [guardMod2Clause, List.length_cons, List.length_map]
      have := hlen2 hn8 c₀ hc₀
      omega
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hm3
      simp only [guardMod3Clause, List.length_cons, List.length_map]
      have := hlen3 hn8 d₀ hd₀
      omega
  refine ⟨hnd_all, hlen_all, fun hn8 => cnfWidth_le_of_all fun c hc =>
    le_trans (length_dedupLits_le c) (hlen_all hn8 c hc), ?_⟩
  dsimp only [universalExpanderKCNF]
  rw [List.length_append, List.length_map, List.length_map]
  omega

/-- Unsatisfiability of `universalExpanderKCNF n` for every `n : Nat`. -/
theorem universalExpanderKCNF_unsat (n : Nat) : (universalExpanderKCNF n).Unsatisfiable := by
  intro a
  by_contra hne
  have hsat : (universalExpanderKCNF n).eval a = true := Bool.eq_true_of_not_eq_false hne
  dsimp only [universalExpanderKCNF, CNF.eval] at hsat
  rw [List.all_append, Bool.and_eq_true, List.all_map, List.all_map] at hsat
  obtain ⟨h2, h3⟩ := hsat
  cases hz : a (univSelVar n)
  · -- `z = false` forces `expanderMod3CNF n` to be satisfied by `k ↦ a (univMod3Var k)`
    have hsat3 : (expanderMod3CNF n).eval (fun k => a (univMod3Var k)) = true := by
      rw [CNF.eval, List.all_eq_true]
      intro d hd
      have hd_ev := List.all_eq_true.mp h3 d hd
      dsimp only [Function.comp] at hd_ev
      rw [guardMod3Clause_eval, hz, Bool.false_or] at hd_ev
      exact hd_ev
    have hf := expanderMod3CNF_unsat n (fun k => a (univMod3Var k))
    rw [hsat3] at hf; cases hf
  · -- `z = true` forces `expanderMod2CNF n` to be satisfied by `j ↦ a (univMod2Var j)`
    have hsat2 : (expanderMod2CNF n).eval (fun j => a (univMod2Var j)) = true := by
      rw [CNF.eval, List.all_eq_true]
      intro c hc
      have hc_ev := List.all_eq_true.mp h2 c hc
      dsimp only [Function.comp] at hc_ev
      rw [guardMod2Clause_eval, hz, Bool.not_true, Bool.false_or] at hc_ev
      exact hc_ev
    have hf := expanderMod2CNF_unsat n (fun j => a (univMod2Var j))
    rw [hsat2] at hf; cases hf

/-- Sub-critical local satisfiability of `universalExpanderKCNF n`: for `n ≥ 8`, for any subset
`I₂` of `≤ n / 604` `Mod_2` rows (together with *all* `Mod_3` guarded clauses!), setting `z := true`
satisfies all `Mod_3`-guarded clauses and all `I₂`-guarded `Mod_2` clauses; symmetrically, for any
subset `I₃` of `≤ n / 604` `Mod_3` rows, setting `z := false` satisfies all `Mod_2`-guarded clauses
and all `I₃`-guarded `Mod_3` clauses. -/
theorem universalExpanderKCNF_subcritical_sat {n : Nat} (hn : 8 ≤ n) :
    (∀ (I₂ : List (Fin (2 * n))), I₂.Nodup → I₂.length ≤ n / 604 →
      ∃ a : Assignment (3 * n + 1),
        (∀ i ∈ I₂, ∀ c ∈ parityClausesAux (rowSupport (explicitExpanderMat n) i) (expanderMod2RHS n i),
          (guardMod2Clause c).eval a = true) ∧
        (∀ d ∈ expanderMod3CNF n, (guardMod3Clause d).eval a = true)) ∧
    (∀ (I₃ : List (Fin (2 * n))), I₃.Nodup → I₃.length ≤ n / 604 →
      ∃ a : Assignment (3 * n + 1),
        (∀ c ∈ expanderMod2CNF n, (guardMod2Clause c).eval a = true) ∧
        (∀ j : Fin n, (guardMod3Clause (mod3ExclClause j)).eval a = true) ∧
        (∀ i ∈ I₃, ∀ d ∈ mod3RowClauses (rowSupport (explicitExpanderMat n) i) (expanderMod3RHS n i),
          (guardMod3Clause d).eval a = true)) := by
  refine ⟨?_, ?_⟩
  · intro I₂ hnd₂ hlen₂
    obtain ⟨x, hx⟩ := expanderMod2CNF_subcritical_sat hn I₂ hnd₂ hlen₂
    let a := packUnivAssign true x (fun _ => false)
    refine ⟨a, ?_, ?_⟩
    · intro i hi c hc
      rw [guardMod2Clause_eval]
      simp only [a, packUnivAssign_sel, packUnivAssign_mod2, Bool.not_true, Bool.false_or]
      exact List.all_eq_true.mp (hx i hi) c hc
    · intro d _
      rw [guardMod3Clause_eval]
      simp [a]
  · intro I₃ hnd₃ hlen₃
    obtain ⟨y, hval, hy⟩ := mod3BoundaryExpander_subsys_sat (explicitExpanderMat n)
      (explicitExpanderMat_boundary_expander n hn) (by omega) (expanderMod3RHS n) I₃ hnd₃ hlen₃
    let a := packUnivAssign false (fun _ => false) y
    refine ⟨a, ?_, ?_, ?_⟩
    · intro c _
      rw [guardMod2Clause_eval]
      simp [a]
    · intro j
      rw [guardMod3Clause_eval]
      simp only [a, packUnivAssign_sel, packUnivAssign_mod3, Bool.false_or]
      have hj := hval j
      dsimp only [mod3ExclClause, Clause.eval, Lit.eval]
      cases h1 : y (mod3VarU j) <;> cases h2 : y (mod3VarV j) <;> simp_all
    · intro i hi d hd
      rw [guardMod3Clause_eval]
      simp only [a, packUnivAssign_sel, Bool.false_or]
      have hfn : (fun k : Fin (2 * n) => a (univMod3Var k)) = y :=
        funext fun k => packUnivAssign_mod3 false (fun _ => false) y k
      rw [hfn]
      have hrow_ev : (mod3RowClauses (rowSupport (explicitExpanderMat n) i) (expanderMod3RHS n i)).eval y = true := by
        rw [mod3RowClauses_eval (rowSupport_nodup _ i) _ y (fun j _ => hval j)]
        exact decide_eq_true (hy i hi)
      exact List.all_eq_true.mp hrow_ev d hd

end PNP.BoundaryExpanderKCNFCore
