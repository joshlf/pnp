/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussFregePHPCountingCore
import PNP.ParisWilkieAC0FregeCore
import PNP.AC0FregePHPLowerBound

/-!
# Buss (1987): Polynomial-Size Frege Refutations of the Pigeonhole Principle and Separations

This module proves that the propositional pigeonhole principle `phpCNF n` (`n + 1` pigeons, `n`
holes; the exact CNF of `PigeonholeTreeResolution.phpCNF`) has unrestricted Frege (`PK`)
refutations of explicit polynomial symbol size, following the counting strategy of Buss
(*Polynomial size proofs of the propositional pigeonhole principle*, J. Symbolic Logic 52(4),
1987), and derives proof-complexity simulations and separations from it. It builds on the Frege
calculus, truth-table completeness, and counting formulas of `PNP.BussFregePHPCountingCore`. All
theorems are proved constructively without `Classical.choice` (`[propext, Quot.sound]`), except the
four corollaries that apply the imported `AC⁰`-Frege lower bound of `PNP.AC0FregePHPLowerBound`
(listed under Modeling Boundaries), which inherit `Classical.choice` from it.

## The Refutation

Write `p_{i, j}` for "pigeon `i` sits in hole `j`" (`pv`), and let `qf n i ℓ` be
`p_{i, 0} ∨ … ∨ p_{i, ℓ - 1}`: pigeon `i` sits in one of the first `ℓ` holes. For a tree height `D`
with `n + 1 ≤ 2 ^ D`, the count `A_ℓ` of the vector `(qf n i ℓ)_{i ≤ n}` is a vector of `D + 1`
formulas (`Cv`). The refutation derives:

1. `A_0 = 0`, since every `qf n i 0` is `⊥` (`php_init`, by `frege_count_const`).
2. `A_{ℓ + 1} ≤ A_ℓ + 1` for every hole `ℓ`, by passing through the hybrid vectors `hyb n ℓ t`
   in which the first `t` pigeons already use `qf n i (ℓ + 1)`. Consecutive hybrids differ in the
   single leaf `t`, so the single-bit increment lemma applies (`php_step`), and the invariant
   `Kinv n D ℓ t` (count `≤ ℓ`, plus one if one of the first `t` pigeons sits in hole `ℓ`) is
   propagated using the hole axioms `¬p_{t', ℓ} ∨ ¬p_{t, ℓ}` (`php_inj`). Hence `A_n ≤ n`
   (`frege_php_col_sum_le_n`).
3. `A_n = n + 1`, since every `qf n i n` follows from the pigeon axiom of pigeon `i`
   (`php_row`, `frege_php_row_sum_ge_n_add_1`).
4. The contradiction `n + 1 ≤ n` (`php_refute`), extracted as a concrete refutation
   (`php_refutation_of_height`).

## Main Results

- `buss_frege_php_poly_proof`: for every `n` there is `π : FregeRefutation (phpCNF n)` with
  `π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19` (`php_size_bound` bounds the step and width budgets
  through the monomial calculus `PolyBd`).
- `PSimulates S T`: `S` `p`-simulates `T`, with size overhead polynomial in the proof size, the
  CNF size, and the number of variables.
- `frege_p_simulates_ac0_frege`, `frege_p_simulates_dagRes`, `frege_p_simulates_treeRes`: Frege
  `p`-simulates `AC⁰`-Frege of every depth (with no overhead), DAG resolution (`dagRes_to_frege`,
  line by line, representing a clause by a duplicate-free sequent of variables), and tree-like
  resolution.
- `treeRes_cannot_p_simulate_frege`, `frege_strictly_stronger_than_treeRes`,
  `frege_exponentially_separates_from_treeRes`: unconditional exponential separation of Frege from
  tree-like resolution on `phpCNF n`, using `php_tree_resolution_exp_lower_bound`.
- `cannot_p_simulate_frege_of_php_lower_bound`: any proof system with a superpolynomial lower bound
  for `phpCNF n` fails to `p`-simulate Frege; instantiated to `AC⁰`-Frege
  (`ac0_frege_cannot_p_simulate_frege_of_php_lower_bound`,
  `frege_strictly_stronger_than_ac0_frege_of_php_lower_bound`) and to DAG resolution
  (`dagRes_cannot_p_simulate_frege_of_php_lower_bound`,
  `frege_strictly_stronger_than_dagRes_of_php_lower_bound`).
- `ac0_frege_cannot_p_simulate_frege`, `frege_strictly_stronger_than_ac0_frege`,
  `frege_exponentially_separates_from_ac0_frege`: unconditional separation of Frege from
  `AC⁰`-Frege of every depth, discharging the hypothesis with
  `AC0FregePHPLowerBound.ac0_frege_php_superpoly_lower_bound` and
  `AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound`.
- `buss_frege_php_and_separation_synthesis` (choice-free, with the lower bounds as hypotheses) and
  `buss_frege_php_unconditional_separation_synthesis` bundle these statements.

## Modeling Boundaries

- The separation from DAG resolution is *conditional*: it takes a superpolynomial DAG-resolution
  lower bound for `phpCNF n` (Haken's theorem, in the form
  `∀ k C, ∃ n, 2 ≤ n ∧ ∀ π, C * (n + 2) ^ k < π.size`) as a hypothesis, which is neither proved
  nor imported in this module. The separations from tree-like resolution and from `AC⁰`-Frege are
  unconditional.
- `ac0_frege_cannot_p_simulate_frege`, `frege_strictly_stronger_than_ac0_frege`,
  `frege_exponentially_separates_from_ac0_frege`, and
  `buss_frege_php_unconditional_separation_synthesis` depend on `Classical.choice` only through
  the imported `AC⁰`-Frege lower bound; every other declaration of this module is choice-free.
- The size measure of `dagResSystem` and `treeResSystem` is the number of proof lines, which does
  not account for the CNF; `PSimulates` therefore allows overhead polynomial in the CNF size and the
  number of variables as well.
- The exponent `19` and the constant `2 ^ 49` are not optimized.
-/

namespace PNP.BussFregePHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word

/-! ## Section 1: Pigeonhole Formulas, Hybrid Vectors, and Their Sizes -/

/-- The pigeonhole variable `p_{i, j}` ("pigeon `i` sits in hole `j`") as a `BForm`, with the
default `⊥` outside the range `i ≤ n`, `j < n`. -/
def pv (n i j : Nat) : BForm (Fin ((n + 1) * n)) :=
  if h : i < n + 1 ∧ j < n then .var (phpVar n ⟨i, h.1⟩ ⟨j, h.2⟩) else .cst false

/-- A pigeonhole variable has size `1`. -/
theorem pv_size (n i j : Nat) : (pv n i j).size = 1 := by
  unfold pv
  split <;> rfl

/-- In range, `pv` is the variable `phpVar`. -/
theorem pv_eq {n i j : Nat} (hi : i < n + 1) (hj : j < n) :
    pv n i j = .var (phpVar n ⟨i, hi⟩ ⟨j, hj⟩) := by
  unfold pv
  simp only [hi, hj, and_self, ↓reduceDIte]

/-- `qf n i ℓ`: pigeon `i` sits in one of the first `ℓ` holes, `p_{i, 0} ∨ … ∨ p_{i, ℓ - 1}`. -/
def qf (n i : Nat) : Nat → BForm (Fin ((n + 1) * n))
  | 0 => .cst false
  | ℓ + 1 => .or (qf n i ℓ) (pv n i ℓ)

/-- Size of `qf`. -/
theorem qf_size (n i : Nat) : ∀ ℓ : Nat, (qf n i ℓ).size = 2 * ℓ + 1
  | 0 => rfl
  | ℓ + 1 => by simp only [qf, BForm.size, qf_size n i ℓ, pv_size]; omega

/-- `Pf n ℓ t`: one of the first `t` pigeons sits in hole `ℓ`, `p_{0, ℓ} ∨ … ∨ p_{t - 1, ℓ}`. -/
def Pf (n ℓ : Nat) : Nat → BForm (Fin ((n + 1) * n))
  | 0 => .cst false
  | t + 1 => .or (Pf n ℓ t) (pv n t ℓ)

/-- Size of `Pf`. -/
theorem Pf_size (n ℓ : Nat) : ∀ t : Nat, (Pf n ℓ t).size = 2 * t + 1
  | 0 => rfl
  | t + 1 => by simp only [Pf, BForm.size, Pf_size n ℓ t, pv_size]; omega

/-- Hybrid leaf vector between phases `ℓ` and `ℓ + 1`: pigeons `i < t` already use
`qf n i (ℓ + 1)`, the remaining pigeons still use `qf n i ℓ`, and padding leaves are `⊥`. -/
def hyb (n ℓ t : Nat) : Nat → BForm (Fin ((n + 1) * n)) :=
  fun i => if i < n + 1 then (if i < t then qf n i (ℓ + 1) else qf n i ℓ) else .cst false

/-- Hybrid leaves have size at most `2 * n + 3` in phases `ℓ ≤ n`. -/
theorem hyb_size {n ℓ : Nat} (hℓ : ℓ ≤ n) (t i : Nat) : (hyb n ℓ t i).size ≤ 2 * n + 3 := by
  unfold hyb
  split
  · split
    · rw [qf_size]; omega
    · rw [qf_size]; omega
  · simp only [BForm.size]; omega

/-- Consecutive hybrids agree away from position `t`. -/
theorem hyb_succ_agree (n ℓ t i : Nat) (hi : i ≠ t) : hyb n ℓ t i = hyb n ℓ (t + 1) i := by
  unfold hyb
  rcases Nat.lt_or_ge i t with h | h
  · have h' : i < t + 1 := by omega
    simp only [h, h', ↓reduceIte]
  · have h₁ : ¬ i < t := by omega
    have h₂ : ¬ i < t + 1 := by omega
    simp only [h₁, h₂, ↓reduceIte]

/-- The `t`-th leaf of hybrid `t` is still `qf n t ℓ`. -/
theorem hyb_at {n t : Nat} (ℓ : Nat) (ht : t < n + 1) : hyb n ℓ t t = qf n t ℓ := by
  unfold hyb
  simp only [ht, Nat.lt_irrefl, ↓reduceIte]

/-- The `t`-th leaf of hybrid `t + 1` is `qf n t (ℓ + 1)`. -/
theorem hyb_succ_at {n t : Nat} (ℓ : Nat) (ht : t < n + 1) :
    hyb n ℓ (t + 1) t = qf n t (ℓ + 1) := by
  unfold hyb
  simp only [ht, Nat.lt_succ_self, ↓reduceIte]

/-- The last hybrid of phase `ℓ` is the first hybrid of phase `ℓ + 1`. -/
theorem hyb_full (n ℓ i : Nat) : hyb n ℓ (n + 1) i = hyb n (ℓ + 1) 0 i := by
  unfold hyb
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · simp only [h, Nat.not_lt_zero, ↓reduceIte]
  · have h₁ : ¬ i < n + 1 := by omega
    simp only [h₁, ↓reduceIte]

/-- Bit-size budget of the pigeonhole counting formulas at tree height `D`. -/
def phpE (n D : Nat) : Nat := 2 * 78 ^ D * (2 * n + 3)

/-- Width budget of the pigeonhole refutation at tree height `D`. -/
def phpW (n D : Nat) : Nat := widthReq D (phpE n D)

/-- The bit-size budget dominates the leaf sizes. -/
theorem le_phpE (n D : Nat) : 2 * (2 * n + 3) ≤ phpE n D := by
  have h₁ : 2 * 1 ≤ 2 * 78 ^ D := Nat.mul_le_mul_left 2 (Nat.pow_pos (by decide))
  have h₂ : 2 * 1 * (2 * n + 3) ≤ 2 * 78 ^ D * (2 * n + 3) := Nat.mul_le_mul_right _ h₁
  unfold phpE
  omega

/-- The width budget dominates the bit-size budget plus four truth-table formulas. -/
theorem le_phpW (n D : Nat) : phpE n D + 4 * ttSize D (phpE n D) + 8 ≤ phpW n D :=
  le_widthReq D (phpE n D)

/-- The hybrid counting trees satisfy the size hypothesis with budget `phpE n D`. -/
theorem hyb_sizeOK {n ℓ : Nat} (hℓ : ℓ ≤ n) (t D : Nat) : CountSizeOK (hyb n ℓ t) D (phpE n D) :=
  countSizeOK_of_leaf (by omega) (hyb_size hℓ t) D

/-- The count of the hybrid vector `hyb n ℓ t` over a padded tree of height `D`. -/
def Cv (n D ℓ t : Nat) : List (BForm (Fin ((n + 1) * n))) :=
  countBits (hyb n ℓ t) D 0

/-- The invariant of Buss's argument: the count of hybrid `(ℓ, t)` is at most `ℓ`, plus one if one
of the first `t` pigeons sits in hole `ℓ`. -/
def Kinv (n D ℓ t : Nat) : BForm (Fin ((n + 1) * n)) :=
  kF ℓ (Pf n ℓ t) (Cv n D ℓ t)

/-- The hybrid count has `D + 1` bits. -/
theorem Cv_length (n D ℓ t : Nat) : (Cv n D ℓ t).length = D + 1 :=
  countBits_length _ D 0

/-- The hybrid count bits respect the bit-size budget. -/
theorem Cv_size {n ℓ : Nat} (hℓ : ℓ ≤ n) (t D : Nat) : ∀ x ∈ Cv n D ℓ t, x.size ≤ phpE n D :=
  hyb_sizeOK hℓ t D D (Nat.le_refl D) 0

/-- The invariant formula respects the uniform truth-table bound. -/
theorem Kinv_size {n ℓ t : Nat} (hℓ : ℓ ≤ n) (ht : t ≤ n + 1) (D : Nat) :
    (Kinv n D ℓ t).size ≤ ttSize D (phpE n D) := by
  have h₁ := le_phpE n D
  exact size_kF_le _ _ _ (by rw [Pf_size]; omega) (Cv_size hℓ t D) (by rw [Cv_length]; omega)

/-- The last hybrid count of phase `ℓ` is the first hybrid count of phase `ℓ + 1`. -/
theorem Cv_full (n D ℓ : Nat) : Cv n D ℓ (n + 1) = Cv n D (ℓ + 1) 0 :=
  countBits_congr _ _ D 0 (fun i _ _ => hyb_full n ℓ i)

/-! ## Section 2: Using the Pigeon and Hole Axioms -/

/-- The literals `p_{i, ℓ}, …, p_{i, ℓ + k - 1}` of pigeon `i`. -/
def tailL (n i ℓ k : Nat) : List (BForm (Fin ((n + 1) * n))) :=
  (List.range k).map fun j => pv n i (ℓ + j)

/-- Total size of a tail of pigeon literals. -/
theorem fsum_tailL_le (n i ℓ k : Nat) : fsum (tailL n i ℓ k) ≤ k := by
  have h := fsum_le_length_mul (E := 1) (tailL n i ℓ k) (fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [pv_size])
  rw [tailL, List.length_map, List.length_range, Nat.mul_one] at h
  exact h

section Axioms

variable {n : Nat} {avail : List (AC0Sequent ((n + 1) * n))} {w : Nat}

/-- **Pigeon axioms give `qf n i n`:** from the totality clause of pigeon `i`, Frege derives
`⇒ qf n i ℓ, p_{i, ℓ}, …, p_{i, n - 1}` for every `ℓ`, absorbing one literal at a time. -/
theorem php_row_aux (i : Nat) (hi : i < n + 1) (hw : 6 * n + 8 ≤ w) :
    ∀ ℓ k : Nat, ℓ + k = n →
      Derives (phpCNF n) avail w (bseq [] (qf n i ℓ :: tailL n i ℓ k)) (2 * n + 5 + 4 * ℓ)
  | 0, k, hk => by
      have hk' : k = n := by omega
      subst hk'
      have hmem := phpTotalityClause_mem_phpCNF k ⟨i, hi⟩
      have hlen : (phpTotalityClause k ⟨i, hi⟩).length = k := by
        rw [phpTotalityClause, List.length_map, List.length_finRange]
      have hfs : fsum ((phpTotalityClause k ⟨i, hi⟩).map litB) ≤ k * 2 := by
        have h := fsum_le_length_mul (E := 2) ((phpTotalityClause k ⟨i, hi⟩).map litB) (fun x hx => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
          exact litB_size_le l)
        rw [List.length_map, hlen] at h
        exact h
      have h₀ := Derives.clause (avail := avail) (w := w) hmem (by omega)
      rw [hlen] at h₀
      have ht := fsum_tailL_le k i 0 k
      refine (Derives.struct h₀ (fun x hx => by cases hx) (fun x hx => ?_)
        (by simp only [fsum_cons, fsum_nil, qf, BForm.size]; omega)).steps_le (by omega)
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩)
      rw [Nat.zero_add, pv_eq hi j.isLt]
      rfl
  | ℓ + 1, k, hk => by
      have ih := php_row_aux i hi hw ℓ (k + 1) (by omega)
      have hq := qf_size n i ℓ
      have ht₁ := fsum_tailL_le n i ℓ (k + 1)
      have ht₂ := fsum_tailL_le n i (ℓ + 1) k
      have hp := pv_size n i ℓ
      have h₁ := Derives.orR₁ (qf n i ℓ) (pv n i ℓ) ih
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
      have h₂ : Derives (phpCNF n) avail w
          (bseq [] (pv n i ℓ :: BForm.or (qf n i ℓ) (pv n i ℓ) :: tailL n i (ℓ + 1) k)) _ :=
        Derives.struct h₁ (fun x hx => hx) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            cases j with
            | zero => exact List.mem_cons_self
            | succ j =>
                refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_map.mpr ⟨j, List.mem_range.mpr ?_, ?_⟩))
                · have := List.mem_range.mp hj; omega
                · rw [show ℓ + 1 + j = ℓ + (j + 1) by omega])
          (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
      have h₃ := Derives.orR₂ (qf n i ℓ) (pv n i ℓ) h₂
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
      refine (Derives.struct h₃ (fun x hx => hx) (fun x hx => ?_)
        (by simp only [fsum_cons, fsum_nil, qf, BForm.size]; omega)).steps_le (by omega)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact hx

/-- **Pigeon axioms give `qf n i n`:** `⇒ p_{i, 0} ∨ … ∨ p_{i, n - 1}` in `6 * n + 5` steps. -/
theorem php_row (i : Nat) (hi : i < n + 1) (hw : 6 * n + 8 ≤ w) :
    Derives (phpCNF n) avail w (bseq [] [qf n i n]) (6 * n + 5) :=
  (php_row_aux i hi hw n 0 (Nat.add_zero n)).steps_le (by omega)

/-- **Hole axioms as sequents:** `p_{t', ℓ}, p_{t, ℓ} ⇒` for `t' < t`. -/
theorem php_inj_pair (t' t ℓ : Nat) (h : t' < t) (ht : t < n + 1) (hℓ : ℓ < n) (hw : 16 ≤ w) :
    Derives (phpCNF n) avail w (bseq [pv n t' ℓ, pv n t ℓ] []) 19 := by
  have hmem := phpInjectivityClause_mem_phpCNF (n := n) (i₁ := ⟨t', by omega⟩) (i₂ := ⟨t, ht⟩) h
    ⟨ℓ, hℓ⟩
  have h₀ : Derives (phpCNF n) avail w
      (bseq [] [BForm.neg (.var (phpVar n ⟨t', by omega⟩ ⟨ℓ, hℓ⟩)),
        BForm.neg (.var (phpVar n ⟨t, ht⟩ ⟨ℓ, hℓ⟩))]) 8 :=
    Derives.clause (avail := avail) (w := w) hmem (by
      simp only [phpInjectivityClause, List.map_cons, List.map_nil, fsum_cons, fsum_nil]
      have h₁ := litB_size_le (⟨phpVar n ⟨t', by omega⟩ ⟨ℓ, hℓ⟩, false⟩ : Lit ((n + 1) * n))
      have h₂ := litB_size_le (⟨phpVar n ⟨t, ht⟩ ⟨ℓ, hℓ⟩, false⟩ : Lit ((n + 1) * n))
      omega)
  have h₁ := Derives.negR_inv _ h₀ (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  have h₂ := Derives.negR_inv _ h₁ (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  rw [pv_eq (by omega) hℓ, pv_eq ht hℓ]
  exact (Derives.struct h₂ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun x hx => hx) (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)).steps_le (by omega)

/-- **Hole axioms against a prefix:** `Pf n ℓ t', p_{t, ℓ} ⇒` for `t' ≤ t`. -/
theorem php_inj_prefix (t ℓ : Nat) (ht : t < n + 1) (hℓ : ℓ < n) (hw : 2 * n + 16 ≤ w) :
    ∀ t' : Nat, t' ≤ t →
      Derives (phpCNF n) avail w (bseq [Pf n ℓ t', pv n t ℓ] []) (20 * t' + 2)
  | 0, _ => by
      have hp := pv_size n t ℓ
      exact (Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)).steps_le (by omega)
  | t' + 1, h => by
      have ih := php_inj_prefix t ℓ ht hℓ hw t' (by omega)
      have hpair := php_inj_pair (avail := avail) (w := w) t' t ℓ (by omega) ht hℓ (by omega)
      have hp := pv_size n t ℓ
      have hp' := pv_size n t' ℓ
      have hP := Pf_size n ℓ t'
      exact (Derives.orL (Pf n ℓ t') (pv n t' ℓ) ih hpair
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)).steps_le (by omega)

/-- **Hole axioms, packaged:** `⇒ ¬(p_{t, ℓ} ∧ Pf n ℓ t)` in `20 * t + 7` steps. -/
theorem php_inj (t ℓ : Nat) (ht : t < n + 1) (hℓ : ℓ < n) (hw : 4 * n + 16 ≤ w) :
    Derives (phpCNF n) avail w (bseq [] [BForm.neg (BForm.and (pv n t ℓ) (Pf n ℓ t))])
      (20 * t + 7) := by
  have h₀ := php_inj_prefix (avail := avail) (w := w) t ℓ ht hℓ (by omega) t (Nat.le_refl t)
  have hp := pv_size n t ℓ
  have hP := Pf_size n ℓ t
  have h₁ := Derives.andL₂ (pv n t ℓ) (Pf n ℓ t) h₀
    (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  have h₂ : Derives (phpCNF n) avail w
      (bseq [pv n t ℓ, BForm.and (pv n t ℓ) (Pf n ℓ t)] []) _ :=
    Derives.struct h₁ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => hx) (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  have h₃ := Derives.andL₁ (pv n t ℓ) (Pf n ℓ t) h₂
    (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  have h₄ : Derives (phpCNF n) avail w (bseq [BForm.and (pv n t ℓ) (Pf n ℓ t)] []) _ :=
    Derives.struct h₃ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact hx)
      (fun x hx => hx) (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)
  exact (Derives.negR _ h₄ (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)).steps_le
    (by omega)

end Axioms

/-! ## Section 3: Buss's Counting Argument as a Frege Derivation -/

/-- The first hybrid of a phase consists of the formulas `qf n i ℓ`. -/
theorem hyb_zero_lt {n i : Nat} (ℓ : Nat) (hi : i < n + 1) : hyb n ℓ 0 i = qf n i ℓ := by
  unfold hyb
  simp only [hi, Nat.not_lt_zero, ↓reduceIte]

/-- Padding leaves of every hybrid are `⊥`. -/
theorem hyb_ge {n i : Nat} (ℓ t : Nat) (hi : ¬ i < n + 1) : hyb n ℓ t i = .cst false := by
  unfold hyb
  simp only [hi, ↓reduceIte]

/-- Every leaf of the very first hybrid is `⊥`. -/
theorem hyb_zero_zero (n i : Nat) : hyb n 0 0 i = .cst false := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · rw [hyb_zero_lt 0 h]; rfl
  · exact hyb_ge 0 0 (by omega)

/-- No index satisfies the constantly false predicate. -/
theorem cntRange_false (off : Nat) : ∀ len : Nat, cntRange (fun _ => false) off len = 0
  | 0 => rfl
  | len + 1 => by simp only [cntRange, cntRange_false off len, Bool.toNat_false]

/-- The number of indices below `m` in `[0, len)` is `min m len`. -/
theorem cntRange_lt (m : Nat) : ∀ len : Nat, cntRange (fun i => decide (i < m)) 0 len = min m len
  | 0 => by simp only [cntRange]; omega
  | len + 1 => by
      rw [cntRange, cntRange_lt m len, Nat.zero_add]
      rcases Nat.lt_or_ge len m with h | h
      · rw [decide_eq_true h, Bool.toNat_true]; omega
      · rw [decide_eq_false (by omega : ¬ len < m), Bool.toNat_false]; omega

/-- The single-bit relation between the counts of consecutive hybrids `(ℓ, t)` and `(ℓ, t + 1)`. -/
def Rel (n D ℓ t : Nat) : BForm (Fin ((n + 1) * n)) :=
  relF (qf n t ℓ) (qf n t (ℓ + 1)) (Cv n D ℓ t) (Cv n D ℓ (t + 1))

/-- Number of Frege steps of one invariant step `(ℓ, t) → (ℓ, t + 1)`. -/
def stepCost (n D : Nat) : Nat := (D + 1) * (bacSteps D + 2) + bacSteps D + 20 * n + 13

/-- Number of Frege steps of one full phase `ℓ → ℓ + 1`. -/
def phaseCost (n D : Nat) : Nat := (n + 1) * stepCost n D + bacSteps D + 2

/-- Number of Frege steps establishing the initial invariant. -/
def initSteps (D : Nat) : Nat := cstSteps (bacSteps D + 6) D + bacSteps D + 2

/-- Total number of Frege steps of the pigeonhole refutation at tree height `D`. -/
def phpSteps (n D : Nat) : Nat :=
  cstSteps (6 * n + 5 + bacSteps D + 4) D + (initSteps D + n * phaseCost n D) + bacSteps D + 4

section Chain

variable {n D : Nat}

/-- **One invariant step:** from the invariant for hybrid `(ℓ, t)` derive the invariant for
hybrid `(ℓ, t + 1)`, using the single-bit increment lemma along one root-to-leaf path and the hole
axioms for hole `ℓ`. -/
theorem php_step (hD : n + 1 ≤ 2 ^ D) (ℓ t : Nat) (hℓ : ℓ < n) (ht : t < n + 1) {k : Nat}
    (h : Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ t]) k) :
    Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ (t + 1)]) (k + stepCost n D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hTT := le_ttSize D (phpE n D)
  have hPsz := Pf_size n ℓ t
  have hqsz := qf_size n t ℓ
  have hpsz := pv_size n t ℓ
  have hSP : Derives (phpCNF n) [] (phpW n D) (bseq [] [Rel n D ℓ t])
      ((D + 1) * (bacSteps D + 2)) := by
    have h₀ := frege_count_inc_single_bit (cnf := phpCNF n) (avail := []) (w := phpW n D)
      (hyb n ℓ t) (hyb n ℓ (t + 1)) t (hyb_sizeOK (by omega) t D) (hyb_sizeOK (by omega) (t + 1) D)
      (Nat.le_refl _) D 0 (Nat.le_refl D) (Nat.zero_le t) (by omega)
      (fun i _ _ hne => hyb_succ_agree n ℓ t i hne)
    rw [hyb_at ℓ ht, hyb_succ_at ℓ ht] at h₀
    exact h₀
  have hInj := php_inj (avail := []) (w := phpW n D) t ℓ ht hℓ (by omega)
  have hStep : Derives (phpCNF n) [] (phpW n D)
      (bseq [BForm.neg (BForm.and (pv n t ℓ) (Pf n ℓ t)), Rel n D ℓ t, Kinv n D ℓ t]
        [Kinv n D ℓ (t + 1)]) (bacSteps D) :=
    frege_le_step (H := D) (E := phpE n D) (ℓ := ℓ) (Pf n ℓ t) (pv n t ℓ) (qf n t ℓ)
      (Cv n D ℓ t) (Cv n D ℓ (t + 1)) (Cv_length n D ℓ t) (Cv_length n D ℓ (t + 1)) (Nat.le_refl _)
      (by omega) (by omega) (by simp only [BForm.size]; omega) (by simp only [BForm.size]; omega)
      (Cv_size (by omega) t D) (Cv_size (by omega) (t + 1) D) (Nat.le_refl _)
  have hA₁ : (BForm.neg (BForm.and (pv n t ℓ) (Pf n ℓ t))).size ≤ phpE n D := by
    simp only [BForm.size]; omega
  have hA₂ : (Rel n D ℓ t).size ≤ ttSize D (phpE n D) :=
    size_relF_le _ _ _ _ (by omega) (by simp only [qf, BForm.size]; omega)
      (Cv_size (by omega) t D) (Cv_size (by omega) (t + 1) D)
      (by rw [Cv_length, Cv_length]; omega)
  have hA₃ := Kinv_size (n := n) (ℓ := ℓ) (t := t) (by omega) (by omega) D
  have hB := Kinv_size (n := n) (ℓ := ℓ) (t := t + 1) (by omega) (by omega) D
  have h₁ : Derives (phpCNF n) [] (phpW n D)
      (bseq [Rel n D ℓ t, Kinv n D ℓ t]
        [BForm.neg (BForm.and (pv n t ℓ) (Pf n ℓ t)), Kinv n D ℓ (t + 1)]) _ :=
    Derives.struct hInj (fun x hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [fsum_cons, fsum_nil]; omega)
  have c₁ : Derives (phpCNF n) [] (phpW n D)
      (bseq [Rel n D ℓ t, Kinv n D ℓ t] [Kinv n D ℓ (t + 1)]) _ :=
    Derives.cut _ h₁ hStep (by simp only [fsum_cons, fsum_nil]; omega)
  have h₂ : Derives (phpCNF n) [] (phpW n D)
      (bseq [Kinv n D ℓ t] [Rel n D ℓ t, Kinv n D ℓ (t + 1)]) _ :=
    Derives.struct hSP (fun x hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [fsum_cons, fsum_nil]; omega)
  have c₂ : Derives (phpCNF n) [] (phpW n D) (bseq [Kinv n D ℓ t] [Kinv n D ℓ (t + 1)]) _ :=
    Derives.cut _ h₂ c₁ (by simp only [fsum_cons, fsum_nil]; omega)
  refine (Derives.mp _ h c₂ (by simp only [fsum_cons, fsum_nil]; omega)).steps_le ?_
  unfold stepCost
  omega

/-- **One phase:** iterate the invariant step over all pigeons `t = 0, …, n`. -/
theorem php_phase (hD : n + 1 ≤ 2 ^ D) (ℓ : Nat) (hℓ : ℓ < n) {k : Nat}
    (h : Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ 0]) k) :
    ∀ t : Nat, t ≤ n + 1 →
      Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ t]) (k + t * stepCost n D)
  | 0, _ => h.steps_le (by omega)
  | t + 1, ht => by
      have ih := php_phase hD ℓ hℓ h t (by omega)
      have hE : (t + 1) * stepCost n D = t * stepCost n D + stepCost n D := Nat.succ_mul _ _
      exact (php_step hD ℓ t hℓ (by omega) ih).steps_le (by omega)

/-- **Phase change:** the invariant at the end of phase `ℓ` yields the invariant at the start of
phase `ℓ + 1`. -/
theorem php_next_phase (ℓ : Nat) (hℓ : ℓ < n) {k : Nat}
    (h : Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ (n + 1)]) k) :
    Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D (ℓ + 1) 0]) (k + bacSteps D + 2) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hPsz := Pf_size n ℓ (n + 1)
  have hwk : Derives (phpCNF n) [] (phpW n D)
      (bseq [Kinv n D ℓ (n + 1)] [kF (ℓ + 1) (BForm.cst false) (Cv n D ℓ (n + 1))]) (bacSteps D) :=
    frege_le_weaken (H := D) (E := phpE n D) (ℓ := ℓ) (Pf n ℓ (n + 1)) (Cv n D ℓ (n + 1))
      (Cv_length n D ℓ (n + 1)) (Nat.le_refl _) (by omega) (by omega)
      (Cv_size (by omega) (n + 1) D) (Nat.le_refl _)
  have hA := Kinv_size (n := n) (ℓ := ℓ) (t := n + 1) (by omega) (Nat.le_refl _) D
  have hB : (kF (ℓ + 1) (BForm.cst false) (Cv n D ℓ (n + 1))).size ≤ ttSize D (phpE n D) :=
    size_kF_le _ _ _ (by simp only [BForm.size]; omega) (Cv_size (by omega) (n + 1) D)
      (by rw [Cv_length]; omega)
  show Derives (phpCNF n) [] (phpW n D) (bseq [] [kF (ℓ + 1) (BForm.cst false) (Cv n D (ℓ + 1) 0)]) _
  rw [← Cv_full]
  exact (Derives.mp (Kinv n D ℓ (n + 1)) h hwk
    (by simp only [fsum_cons, fsum_nil]; omega)).steps_le (by omega)

/-- **Initial invariant:** all leaves of the first hybrid are `⊥`, so its count is `0`. -/
theorem php_init (n D : Nat) :
    Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D 0 0]) (initSteps D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hTT := le_ttSize D (phpE n D)
  have h₀ := frege_count_const (cnf := phpCNF n) (avail := []) (w := phpW n D) (kL := 2)
    (hyb n 0 0) (fun _ => false) (hyb_sizeOK (Nat.zero_le n) 0 D) (Nat.le_refl _) D 0 (Nat.le_refl D)
    (fun i _ _ => ⟨fun hg => (by cases hg), fun _ => (by
      rw [hyb_zero_zero]
      exact Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega))⟩)
  rw [cntRange_false, show 2 + bacSteps D + 4 = bacSteps D + 6 by omega] at h₀
  have hin : Derives (phpCNF n) [] (phpW n D) (bseq [eqF (Cv n D 0 0) 0] [Kinv n D 0 0])
      (bacSteps D) :=
    frege_le_init (H := D) (E := phpE n D) (Cv n D 0 0) (Cv_length n D 0 0) (Nat.le_refl _)
      (by omega) (Cv_size (Nat.zero_le n) 0 D) (Nat.le_refl _)
  have hA : (eqF (Cv n D 0 0) 0).size ≤ ttSize D (phpE n D) :=
    size_eqF_le _ _ (Cv_size (Nat.zero_le n) 0 D) (by rw [Cv_length]; omega)
  have hB := Kinv_size (n := n) (ℓ := 0) (t := 0) (Nat.zero_le n) (Nat.zero_le _) D
  exact (Derives.mp (eqF (Cv n D 0 0) 0) h₀ hin
    (by simp only [fsum_cons, fsum_nil]; omega)).steps_le (by unfold initSteps; omega)

/-- **All phases:** the invariant at the start of phase `ℓ`, for every `ℓ ≤ n`. -/
theorem php_phases (hD : n + 1 ≤ 2 ^ D) :
    ∀ ℓ : Nat, ℓ ≤ n →
      Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D ℓ 0]) (initSteps D + ℓ * phaseCost n D)
  | 0, _ => (php_init n D).steps_le (by omega)
  | ℓ + 1, hℓ => by
      have ih := php_phases hD ℓ (by omega)
      have h₁ := php_phase hD ℓ (by omega) ih (n + 1) (Nat.le_refl _)
      have h₂ := php_next_phase ℓ (by omega) h₁
      have hE : (ℓ + 1) * phaseCost n D = ℓ * phaseCost n D + phaseCost n D := Nat.succ_mul _ _
      exact h₂.steps_le (by unfold phaseCost at hE ⊢; omega)

/-- **Hole axioms bound the final count by `n`:** after all `n` phases, the number of pigeons
sitting in one of the `n` holes (the count of the leaves `qf n i n`) is at most `n`. -/
theorem frege_php_col_sum_le_n (hD : n + 1 ≤ 2 ^ D) :
    Derives (phpCNF n) [] (phpW n D) (bseq [] [kF n (BForm.cst false) (Cv n D n 0)])
      (initSteps D + n * phaseCost n D) :=
  php_phases hD n (Nat.le_refl n)

/-- **Pigeon axioms force the final count to be `n + 1`:** every leaf `qf n i n` of the last
hybrid is provable, so the number of pigeons sitting in one of the `n` holes evaluates to exactly
the number `n + 1` of pigeons. -/
theorem frege_php_row_sum_ge_n_add_1 (hD : n + 1 ≤ 2 ^ D) :
    Derives (phpCNF n) [] (phpW n D) (bseq [] [eqF (Cv n D n 0) (n + 1)])
      (cstSteps (6 * n + 5 + bacSteps D + 4) D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hTT := le_ttSize D (phpE n D)
  have h₀ := frege_count_const (cnf := phpCNF n) (avail := []) (w := phpW n D) (kL := 6 * n + 5)
    (hyb n n 0) (fun i => decide (i < n + 1)) (hyb_sizeOK (Nat.le_refl n) 0 D) (Nat.le_refl _) D 0
    (Nat.le_refl D)
    (fun i _ _ => ⟨fun hg => (by
      rw [hyb_zero_lt n (of_decide_eq_true hg)]
      exact php_row i (of_decide_eq_true hg) (by omega)), fun hg => (by
      rw [hyb_ge n 0 (of_decide_eq_false hg)]
      exact (Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega)).steps_le (by omega))⟩)
  rw [cntRange_lt, Nat.min_eq_left hD] at h₀
  exact h₀

/-- **Buss's refutation as a budgeted derivation:** the empty sequent is derivable from `phpCNF n`
in `phpSteps n D` steps of width `phpW n D`, for any tree height `D` with `n + 1 ≤ 2 ^ D`. -/
theorem php_refute (hD : n + 1 ≤ 2 ^ D) :
    Derives (phpCNF n) [] (phpW n D) ⟨[], []⟩ (phpSteps n D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hK : Derives (phpCNF n) [] (phpW n D) (bseq [] [Kinv n D n 0]) _ :=
    frege_php_col_sum_le_n hD
  have hT := frege_php_row_sum_ge_n_add_1 hD
  have hC : Derives (phpCNF n) [] (phpW n D)
      (bseq [Kinv n D n 0, eqF (Cv n D n 0) (n + 1)] []) (bacSteps D) :=
    frege_le_contra (H := D) (E := phpE n D) (ℓ := n) (Cv n D n 0) (Cv_length n D n 0)
      (Nat.le_refl _) (by omega) (Cv_size (Nat.le_refl n) 0 D) (Nat.le_refl _)
  have hA := Kinv_size (n := n) (ℓ := n) (t := 0) (Nat.le_refl n) (Nat.zero_le _) D
  have hB : (eqF (Cv n D n 0) (n + 1)).size ≤ ttSize D (phpE n D) :=
    size_eqF_le _ _ (Cv_size (Nat.le_refl n) 0 D) (by rw [Cv_length]; omega)
  have h₁ : Derives (phpCNF n) [] (phpW n D)
      (bseq [eqF (Cv n D n 0) (n + 1)] [Kinv n D n 0]) _ :=
    Derives.struct hK (fun x hx => by cases hx) (fun x hx => hx)
      (by simp only [fsum_cons, fsum_nil]; omega)
  have c₁ : Derives (phpCNF n) [] (phpW n D) (bseq [eqF (Cv n D n 0) (n + 1)] []) _ :=
    Derives.cut (Kinv n D n 0) h₁ hC (by simp only [fsum_cons, fsum_nil]; omega)
  have c₂ : Derives (phpCNF n) [] (phpW n D) (bseq [] []) _ :=
    Derives.mp (eqF (Cv n D n 0) (n + 1)) hT c₁ (by simp only [fsum_cons, fsum_nil]; omega)
  exact c₂.steps_le (by unfold phpSteps; omega)

/-- **Buss's refutation as a concrete Frege refutation:** `phpCNF n` has an unrestricted Frege
refutation of symbol size at most `phpSteps n D * phpW n D + 2`. -/
theorem php_refutation_of_height (hD : n + 1 ≤ 2 ^ D) :
    ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ phpSteps n D * phpW n D + 2 :=
  (php_refute hD).toRefutation

end Chain

/-! ## Section 4: The Explicit Polynomial Size Bound -/

/-- `PolyBd Z a c k`: the quantity `a` is bounded by the monomial `c * Z ^ k`. -/
def PolyBd (Z a c k : Nat) : Prop := a ≤ c * Z ^ k

/-- Monomial bounds can be weakened in both the coefficient and the degree. -/
theorem PolyBd.weaken {Z a c k c' k' : Nat} (hZ : 1 ≤ Z) (h : PolyBd Z a c k) (hc : c ≤ c')
    (hk : k ≤ k') : PolyBd Z a c' k' :=
  Nat.le_trans h (Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hk))

/-- Monomial bounds are closed under products. -/
theorem PolyBd.mul {Z a b c c' k k' : Nat} (h₁ : PolyBd Z a c k) (h₂ : PolyBd Z b c' k') :
    PolyBd Z (a * b) (c * c') (k + k') := by
  have h := Nat.mul_le_mul h₁ h₂
  unfold PolyBd
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact h

/-- Monomial bounds of equal degree are closed under sums. -/
theorem PolyBd.add {Z a b c c' k : Nat} (h₁ : PolyBd Z a c k) (h₂ : PolyBd Z b c' k) :
    PolyBd Z (a + b) (c + c') k := by
  unfold PolyBd at *
  rw [Nat.add_mul]
  exact Nat.add_le_add h₁ h₂

/-- Monomial bounds are closed under sums, at the larger degree. -/
theorem PolyBd.add_of {Z a b c c' k k' : Nat} (hZ : 1 ≤ Z) (h₁ : PolyBd Z a c k)
    (h₂ : PolyBd Z b c' k') (hk : k' ≤ k) : PolyBd Z (a + b) (c + c') k :=
  PolyBd.add h₁ (h₂.weaken hZ (Nat.le_refl _) hk)

/-- A constant is bounded by itself at any degree. -/
theorem PolyBd.const {Z : Nat} (hZ : 1 ≤ Z) (c k : Nat) : PolyBd Z c c k :=
  Nat.le_mul_of_pos_right c (Nat.pow_pos hZ)

/-- Monomial bounds are monotone in the bounded quantity. -/
theorem PolyBd.of_le {Z a b c k : Nat} (h : a ≤ b) (hb : PolyBd Z b c k) : PolyBd Z a c k :=
  Nat.le_trans h hb

/-- The base `Z` is bounded by the monomial `1 * Z ^ 1`. -/
theorem PolyBd.self (Z : Nat) : PolyBd Z Z 1 1 := by
  unfold PolyBd
  rw [Nat.pow_one, Nat.one_mul]

/-- Monomial bounds are closed under powers. -/
theorem PolyBd.pow {Z a c k : Nat} (h : PolyBd Z a c k) (m : Nat) :
    PolyBd Z (a ^ m) (c ^ m) (k * m) := by
  have h' := Nat.pow_le_pow_left h m
  unfold PolyBd
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact h'

/-- A tree height `D` with `m ≤ 2 ^ D ≤ 2 * m` exists for every `m ≥ 1`. -/
theorem exists_height : ∀ m : Nat, 1 ≤ m → ∃ D : Nat, m ≤ 2 ^ D ∧ 2 ^ D ≤ 2 * m
  | 0, h => absurd h (by decide)
  | 1, _ => ⟨0, by decide, by decide⟩
  | m + 2, _ => by
      obtain ⟨D, h₁, h₂⟩ := exists_height (m + 1) (by omega)
      rcases Nat.lt_or_ge (2 ^ D) (m + 2) with h | h
      · exact ⟨D + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩
      · exact ⟨D, h, by omega⟩

/-- **Explicit polynomial bound for Buss's refutation:** with tree height `D` chosen so that
`2 ^ D ≤ 2 * (n + 1)`, the symbol-size budget `phpSteps n D * phpW n D + 2` of the refutation is
at most `2 ^ 49 * (n + 2) ^ 19`. -/
theorem php_size_bound {n D : Nat} (h₂ : 2 ^ D ≤ 2 * (n + 1)) :
    phpSteps n D * phpW n D + 2 ≤ 2 ^ 49 * (n + 2) ^ 19 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Nat, Z = 2 * (n + 2) := ⟨_, rfl⟩
  have hZ : 1 ≤ Z := by omega
  have hDlt : D < 2 ^ D := Nat.lt_two_pow_self
  have hQ : PolyBd Z (2 ^ D) 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hD : PolyBd Z D 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hn : PolyBd Z n 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hc : ∀ c : Nat, PolyBd Z c c 0 := fun c => PolyBd.const hZ c 0
  -- `78 ^ D ≤ Z ^ 7`
  have h78 : PolyBd Z (78 ^ D) 1 7 := by
    have e : (128 : Nat) ^ D = (2 ^ D) ^ 7 := by
      rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_mul, Nat.mul_comm 7 D, Nat.pow_mul]
    have h := (hQ.pow 7).weaken hZ (by decide : 1 ^ 7 ≤ 1) (by decide : 1 * 7 ≤ 7)
    rw [← e] at h
    exact PolyBd.of_le (Nat.pow_le_pow_left (by decide) D) h
  -- the bit-size budget
  have hE : PolyBd Z (phpE n D) 2 8 := by
    unfold phpE
    have h3 : PolyBd Z (2 * n + 3) 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
    exact (((hc 2).mul h78).mul h3).weaken hZ (by decide) (by decide)
  -- powers of two
  have hp2 : PolyBd Z (2 ^ (2 * D + 4)) 16 2 := by
    rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
    exact ((hQ.mul hQ).mul (PolyBd.of_le (by decide : 2 ^ 4 ≤ 16) (hc 16))).weaken hZ
      (by decide) (by decide)
  have hp3 : PolyBd Z (2 ^ (3 * D + 5)) 32 3 := by
    rw [Nat.pow_add, show 3 * D = D + D + D by omega, Nat.pow_add, Nat.pow_add]
    exact (((hQ.mul hQ).mul hQ).mul (PolyBd.of_le (by decide : 2 ^ 5 ≤ 32) (hc 32))).weaken hZ
      (by decide) (by decide)
  have hp1 : PolyBd Z (2 ^ (D + 1)) 2 1 := by
    rw [Nat.pow_succ]
    exact (hQ.mul (hc 2)).weaken hZ (by decide) (by decide)
  -- truth-table and width budgets
  have htt : PolyBd Z (ttSize D (phpE n D)) 144 10 := by
    unfold ttSize
    exact (hp2.mul ((((hc 2).mul hE).add_of hZ (hc 5) (by decide)))).weaken hZ
      (by decide) (by decide)
  have hW : PolyBd Z (phpW n D) 606 10 := by
    unfold phpW widthReq
    have ha : PolyBd Z (3 * D + 8) 11 1 :=
      (((hc 3).mul hD).add_of hZ (hc 8) (by decide)).weaken hZ (by decide) (by decide)
    have hb : PolyBd Z ((3 * D + 8) * phpE n D) 22 10 :=
      (ha.mul hE).weaken hZ (by decide) (by decide)
    have hd : PolyBd Z (4 * ttSize D (phpE n D)) 576 10 :=
      ((hc 4).mul htt).weaken hZ (by decide) (by decide)
    exact ((hb.add hd).add_of hZ (hc 8) (by decide)).weaken hZ (by decide) (by decide)
  -- template size and steps of one truth-table argument
  have htm : PolyBd Z (tmplSize D) 2576 3 := by
    unfold tmplSize ttSize
    have ha : PolyBd Z (2 * (78 * 2 ^ D) + 5) 161 1 :=
      (((hc 2).mul ((hc 78).mul hQ)).add_of hZ (hc 5) (by decide)).weaken hZ
        (by decide) (by decide)
    exact (hp2.mul ha).weaken hZ (by decide) (by decide)
  have hb : PolyBd Z (bacSteps D) 164928 6 := by
    unfold bacSteps
    have ha : PolyBd Z (2 * tmplSize D + 2) 5154 3 :=
      (((hc 2).mul htm).add_of hZ (hc 2) (by decide)).weaken hZ (by decide) (by decide)
    exact (hp3.mul ha).weaken hZ (by decide) (by decide)
  -- one invariant step, one phase
  have hst : PolyBd Z (stepCost n D) 329891 7 := by
    unfold stepCost
    have ha : PolyBd Z (D + 1) 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
    have hb2 : PolyBd Z (bacSteps D + 2) 164930 6 :=
      (hb.add_of hZ (hc 2) (by decide)).weaken hZ (by decide) (by decide)
    have h1 : PolyBd Z ((D + 1) * (bacSteps D + 2)) 164930 7 :=
      (ha.mul hb2).weaken hZ (by decide) (by decide)
    have h2 : PolyBd Z (20 * n) 20 1 := ((hc 20).mul hn).weaken hZ (by decide) (by decide)
    exact ((((h1.add_of hZ hb (by decide)).add_of hZ h2 (by decide)).add_of hZ (hc 13)
      (by decide))).weaken hZ (by decide) (by decide)
  have hph : PolyBd Z (phaseCost n D) 494821 8 := by
    unfold phaseCost
    have ha : PolyBd Z (n + 1) 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
    have h1 : PolyBd Z ((n + 1) * stepCost n D) 329891 8 :=
      (ha.mul hst).weaken hZ (by decide) (by decide)
    exact ((h1.add_of hZ hb (by decide)).add_of hZ (hc 2) (by decide)).weaken hZ
      (by decide) (by decide)
  -- initialization and the two constant evaluations
  have hcs : ∀ c C : Nat, PolyBd Z c C 6 → PolyBd Z (cstSteps c D) (2 * C) 7 := fun c C h => by
    have h₀ := cstSteps_le c D
    exact PolyBd.of_le (by omega) ((hp1.mul h).weaken hZ (Nat.le_refl _) (by decide))
  have hin : PolyBd Z (initSteps D) 494798 7 := by
    unfold initSteps
    have h1 := hcs (bacSteps D + 6) 164934
      ((hb.add_of hZ (hc 6) (by decide)).weaken hZ (by decide) (by decide))
    exact ((h1.add_of hZ hb (by decide)).add_of hZ (hc 2) (by decide)).weaken hZ
      (by decide) (by decide)
  have hsteps : PolyBd Z (phpSteps n D) 1484437 9 := by
    unfold phpSteps
    have h6n : PolyBd Z (6 * n + 5 + bacSteps D + 4) 164943 6 :=
      (((((hc 6).mul hn).add_of hZ (hc 5) (by decide)).weaken hZ (Nat.le_refl _)
        (by decide : 0 + 1 ≤ 6)).add hb |>.add_of hZ (hc 4) (by decide)).weaken hZ
        (by decide) (by decide)
    have h1 := hcs _ 164943 h6n
    have h2 : PolyBd Z (n * phaseCost n D) 494821 9 :=
      (hn.mul hph).weaken hZ (by decide) (by decide)
    have h3 : PolyBd Z (initSteps D + n * phaseCost n D) 989619 9 :=
      ((hin.weaken hZ (Nat.le_refl _) (by decide : 7 ≤ 9)).add h2).weaken hZ
        (by decide) (by decide)
    exact ((((h1.weaken hZ (Nat.le_refl _) (by decide : 7 ≤ 9)).add h3).add_of hZ hb
      (by decide)).add_of hZ (hc 4) (by decide)).weaken hZ (by decide) (by decide)
  -- total
  have htot : PolyBd Z (phpSteps n D * phpW n D + 2) 899568824 19 :=
    ((hsteps.mul hW).add_of hZ (hc 2) (by decide)).weaken hZ (by decide) (by decide)
  unfold PolyBd at htot
  rw [hZdef, Nat.mul_pow, ← Nat.mul_assoc] at htot
  exact Nat.le_trans htot (Nat.mul_le_mul_right _ (by decide))

/-- **Buss (1987): polynomial-size Frege refutations of the pigeonhole principle.** For every `n`,
the pigeonhole CNF `phpCNF n` (`n + 1` pigeons, `n` holes) has an unrestricted Frege (`PK`)
refutation of symbol size at most `2 ^ 49 * (n + 2) ^ 19`. -/
theorem buss_frege_php_poly_proof (n : Nat) :
    ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19 := by
  obtain ⟨D, h₁, h₂⟩ := exists_height (n + 1) (by omega)
  obtain ⟨π, hπ⟩ := php_refutation_of_height h₁
  exact ⟨π, Nat.le_trans hπ (php_size_bound h₂)⟩

/-! ## Section 5: Polynomial Simulations by Frege -/

/-- Symbol size of a CNF: total number of literal occurrences plus the number of clauses. -/
def cnfSize {n : Nat} : CNF n → Nat
  | [] => 0
  | c :: cs => c.length + 1 + cnfSize cs

/-- Every clause of a CNF is shorter than the CNF's size. -/
theorem length_lt_cnfSize {n : Nat} {c : Clause n} :
    ∀ {cnf : CNF n}, c ∈ cnf → c.length + 1 ≤ cnfSize cnf
  | [], h => by cases h
  | d :: ds, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp only [cnfSize]; omega
      · have := length_lt_cnfSize h'; simp only [cnfSize]; omega

/-- A CNF with `m` clauses of length less than `b` has size at most `m * b`. -/
theorem cnfSize_le {n : Nat} (b : Nat) :
    ∀ cnf : CNF n, (∀ c ∈ cnf, c.length + 1 ≤ b) → cnfSize cnf ≤ cnf.length * b
  | [], _ => Nat.zero_le _
  | c :: cs, h => by
      have ih := cnfSize_le b cs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have hc := h c List.mem_cons_self
      simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The size of a concatenation of CNFs is the sum of the sizes. -/
theorem cnfSize_append {n : Nat} : ∀ a b : CNF n, cnfSize (a ++ b) = cnfSize a + cnfSize b
  | [], _ => by simp only [List.nil_append, cnfSize, Nat.zero_add]
  | c :: cs, b => by simp only [List.cons_append, cnfSize, cnfSize_append cs b]; omega

/-- **`p`-simulation between CNF refutation systems:** `S` `p`-simulates `T` if every `T`-refutation
`π` of a CNF over `n` variables can be replaced by an `S`-refutation of size polynomial in the size
of `π`, the size of the CNF, and `n`. -/
def PSimulates (S T : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n} (π : T.Proof cnf),
    ∃ π' : S.Proof cnf, S.size π' ≤ c * (T.size π + cnfSize cnf + n + 2) ^ k

/-- Tree-like resolution packaged as a `CNFProofSystem` (size = number of tree nodes). -/
def treeResSystem : CNFProofSystem where
  Proof := fun cnf => TreeResProof cnf
  size := fun p => p.tree.size
  sound := fun p => treeRes_sound p.valid p.root_nil

/-- **Frege `p`-simulates `AC⁰`-Frege of every depth,** with no size overhead at all. -/
theorem frege_p_simulates_ac0_frege (d : Nat) : PSimulates pkFregeSystem (ac0PKFregeSystem d) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨ac0FregeDerivation_to_frege π, ?_⟩⟩
  show π.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- Variables occurring negatively in a clause, as formulas (duplicate-free, in index order). -/
def negVars {n : Nat} (c : Clause n) : List (BForm (Fin n)) :=
  ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ c)).map BForm.var

/-- Variables occurring positively in a clause, as formulas (duplicate-free, in index order). -/
def posVars {n : Nat} (c : Clause n) : List (BForm (Fin n)) :=
  ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ c)).map BForm.var

/-- The sequent `negVars c ⇒ posVars c` representing a clause `c` in the Frege simulation of
resolution; its size is at most `2 * n + 1` regardless of repetitions in `c`. -/
def clSeq {n : Nat} (c : Clause n) : AC0Sequent n :=
  bseq (negVars c) (posVars c)

/-- Membership in `negVars`. -/
theorem mem_negVars {n : Nat} {c : Clause n} {x : BForm (Fin n)} :
    x ∈ negVars c ↔ ∃ v : Fin n, (⟨v, false⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

/-- Membership in `posVars`. -/
theorem mem_posVars {n : Nat} {c : Clause n} {x : BForm (Fin n)} :
    x ∈ posVars c ↔ ∃ v : Fin n, (⟨v, true⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

/-- Total size of `negVars`. -/
theorem fsum_negVars_le {n : Nat} (c : Clause n) : fsum (negVars c) ≤ n := by
  have h := fsum_le_length_mul (E := 1) (negVars c) (fun x hx => by
    obtain ⟨v, _, rfl⟩ := mem_negVars.mp hx
    exact Nat.le_refl 1)
  have hl : (negVars c).length ≤ n := by
    rw [negVars, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  omega

/-- Total size of `posVars`. -/
theorem fsum_posVars_le {n : Nat} (c : Clause n) : fsum (posVars c) ≤ n := by
  have h := fsum_le_length_mul (E := 1) (posVars c) (fun x hx => by
    obtain ⟨v, _, rfl⟩ := mem_posVars.mp hx
    exact Nat.le_refl 1)
  have hl : (posVars c).length ≤ n := by
    rw [posVars, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  omega

section ResolutionSimulation

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- Cut away a list of right-hand formulas, each of which is refutable against the context. -/
theorem Derives.cutList {Γ Δ : List (BForm (Fin n))} (k₀ : Nat) :
    ∀ (L : List (BForm (Fin n))) {k : Nat}, Derives cnf avail w (bseq Γ (L ++ Δ)) k →
      (∀ φ ∈ L, Derives cnf avail w (bseq (φ :: Γ) Δ) k₀) →
      fsum Γ + fsum L + fsum Δ + 1 ≤ w →
      Derives cnf avail w (bseq Γ Δ) (k + L.length * (k₀ + 2))
  | [], k, h, _, _ => h.steps_le (by simp only [List.length_nil]; omega)
  | φ :: L, k, h, hL, hw => by
      simp only [fsum_cons] at hw
      have h₁ : Derives cnf avail w (bseq (φ :: Γ) (L ++ Δ)) (k₀ + 1) :=
        Derives.struct (hL φ List.mem_cons_self) (fun x hx => hx)
          (fun x hx => List.mem_append_right _ hx)
          (by simp only [fsum_cons, fsum_append]; omega)
      have h₂ : Derives cnf avail w (bseq Γ (L ++ Δ)) (k + (k₀ + 1) + 1) :=
        Derives.cut φ h h₁ (by simp only [fsum_append]; omega)
      have h₃ := Derives.cutList k₀ L h₂ (fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))
        (by omega)
      have hE : (L.length + 1) * (k₀ + 2) = L.length * (k₀ + 2) + (k₀ + 2) := Nat.succ_mul _ _
      exact h₃.steps_le (by simp only [List.length_cons]; omega)

/-- **Simulation of a resolution axiom:** a clause of `cnf` yields its sequent form. -/
theorem sim_axiom {c : Clause n} (hc : c ∈ cnf) (hw : 4 * c.length + 2 * n + 4 ≤ w) :
    Derives cnf avail w (clSeq c) (7 * c.length + 5) := by
  have hfs : fsum (c.map litB) ≤ c.length * 2 := by
    have h := fsum_le_length_mul (E := 2) (c.map litB) (fun x hx => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      exact litB_size_le l)
    rw [List.length_map] at h
    exact h
  have hn := fsum_negVars_le c
  have hp := fsum_posVars_le c
  have h₀ := Derives.clause (avail := avail) (w := w) hc (by omega)
  have h₁ : Derives cnf avail w (bseq (negVars c) (c.map litB ++ posVars c)) (2 * c.length + 5) :=
    Derives.struct h₀ (fun x hx => by cases hx) (fun x hx => List.mem_append_left _ hx)
      (by simp only [fsum_append]; omega)
  have hlit : ∀ φ ∈ c.map litB, Derives cnf avail w (bseq (φ :: negVars c) (posVars c)) 3 := by
    intro φ hφ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hφ
    have hsz := litB_size_le l
    rcases l with ⟨v, s⟩
    cases s with
    | true =>
        exact (Derives.ax (BForm.var v) List.mem_cons_self (mem_posVars.mpr ⟨v, hl, rfl⟩)
          (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
    | false =>
        have h₂ : Derives cnf avail w (bseq (negVars c) (BForm.var v :: posVars c)) 2 :=
          Derives.ax (BForm.var v) (mem_negVars.mpr ⟨v, hl, rfl⟩) List.mem_cons_self
            (by simp only [fsum_cons, BForm.size]; omega)
        exact Derives.negL (BForm.var v) h₂ (by simp only [fsum_cons, BForm.size]; omega)
  have h₂ := Derives.cutList 3 (c.map litB) h₁ hlit (by omega)
  rw [List.length_map] at h₂
  exact h₂.steps_le (by omega)

/-- **Simulation of resolution weakening:** one structural step. -/
theorem sim_weaken {c₀ c : Clause n} (h₀ : clSeq c₀ ∈ avail) (hsub : ∀ l ∈ c₀, l ∈ c)
    (hw : 2 * n + 2 ≤ w) : Derives cnf avail w (clSeq c) 1 := by
  have hn := fsum_negVars_le c
  have hp := fsum_posVars_le c
  refine Derives.struct (DerivesL.of_avail (fun S hS => by rw [List.mem_singleton.mp hS]; exact h₀))
    (fun x hx => ?_) (fun x hx => ?_) (by omega)
  · obtain ⟨v, hv, rfl⟩ := mem_negVars.mp hx
    exact mem_negVars.mpr ⟨v, hsub _ hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_posVars.mp hx
    exact mem_posVars.mpr ⟨v, hsub _ hv, rfl⟩

/-- **Simulation of a resolution step:** two structural steps and one cut on the resolved
variable. -/
theorem sim_resolve {cL cR c : Clause n} (v : Fin n) (hL : clSeq cL ∈ avail)
    (hR : clSeq cR ∈ avail)
    (hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hw : 2 * n + 2 ≤ w) : Derives cnf avail w (clSeq c) 3 := by
  have hn := fsum_negVars_le c
  have hp := fsum_posVars_le c
  have h₁ : Derives cnf avail w (bseq (negVars c) (BForm.var v :: posVars c)) 1 := by
    refine Derives.struct
      (DerivesL.of_avail (fun S hS => by rw [List.mem_singleton.mp hS]; exact hL))
      (fun x hx => ?_) (fun x hx => ?_) (by simp only [fsum_cons, BForm.size]; omega)
    · obtain ⟨u, hu, rfl⟩ := mem_negVars.mp hx
      rcases hsL _ hu with h | h
      · cases h
      · exact mem_negVars.mpr ⟨u, h, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := mem_posVars.mp hx
      rcases hsL _ hu with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_posVars.mpr ⟨u, h, rfl⟩)
  have h₂ : Derives cnf avail w (bseq (BForm.var v :: negVars c) (posVars c)) 1 := by
    refine Derives.struct
      (DerivesL.of_avail (fun S hS => by rw [List.mem_singleton.mp hS]; exact hR))
      (fun x hx => ?_) (fun x hx => ?_) (by simp only [fsum_cons, BForm.size]; omega)
    · obtain ⟨u, hu, rfl⟩ := mem_negVars.mp hx
      rcases hsR _ hu with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_negVars.mpr ⟨u, h, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ := mem_posVars.mp hx
      rcases hsR _ hu with h | h
      · cases h
      · exact mem_posVars.mpr ⟨u, h, rfl⟩
  exact Derives.cut (BForm.var v) h₁ h₂ (by omega)

/-- **Line-by-line simulation of DAG resolution:** every clause derived by a valid resolution
derivation has its sequent form derived by Frege, at `7 * L + 5` steps per resolution step, where
`L` bounds the clause lengths of `cnf`. -/
theorem dag_sim_aux (L : Nat) (hL : ∀ c ∈ cnf, c.length ≤ L) (hw : 4 * L + 2 * n + 4 ≤ w) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      DerivesL cnf (prev.map clSeq) w (steps.map fun s => clSeq s.clause)
        (steps.length * (7 * L + 5))
  | [], _, _ => DerivesL.nil.steps_le (Nat.zero_le _)
  | s :: ss, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dag_sim_aux L hL hw ss (prev ++ [s.clause]) hv.2
      have hs : Derives cnf (prev.map clSeq) w (clSeq s.clause) (7 * L + 5) := by
        have hv₁ := hv.1
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv₁
            have hlen := hL c hc
            exact (sim_axiom hc (by omega)).steps_le (by omega)
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hv₁
            cases hi : prev[idx]? with
            | none => simp only [hi] at hv₁; cases hv₁
            | some c₀ =>
                simp only [hi] at hv₁
                exact (sim_weaken (List.mem_map_of_mem (List.mem_of_getElem? hi))
                  (fun l hl => of_decide_eq_true (List.all_eq_true.mp hv₁ l hl))
                  (by omega)).steps_le (by omega)
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hv₁
            cases hiL : prev[iL]? with
            | none => simp only [hiL] at hv₁; cases hv₁
            | some cL =>
                cases hiR : prev[iR]? with
                | none => simp only [hiL, hiR] at hv₁; cases hv₁
                | some cR =>
                    simp only [hiL, hiR, Bool.and_eq_true] at hv₁
                    refine (sim_resolve v (List.mem_map_of_mem (List.mem_of_getElem? hiL))
                      (List.mem_map_of_mem (List.mem_of_getElem? hiR))
                      (fun l hl => ?_) (fun l hl => ?_) (by omega)).steps_le (by omega)
                    · have h := List.all_eq_true.mp hv₁.1.2 l hl
                      rw [Bool.or_eq_true] at h
                      exact h.elim (fun h => Or.inl (of_decide_eq_true h))
                        (fun h => Or.inr (of_decide_eq_true h))
                    · have h := List.all_eq_true.mp hv₁.2 l hl
                      rw [Bool.or_eq_true] at h
                      exact h.elim (fun h => Or.inl (of_decide_eq_true h))
                        (fun h => Or.inr (of_decide_eq_true h))
      have ih' : DerivesL cnf ([clSeq s.clause] ++ prev.map clSeq) w
          (ss.map fun s => clSeq s.clause) (ss.length * (7 * L + 5)) :=
        ih.mono (fun A hA => by
          rw [List.map_append] at hA
          rcases List.mem_append.mp hA with h | h
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ h) (Nat.le_refl _) (Nat.le_refl _)
      have hE : (ss.length + 1) * (7 * L + 5) = ss.length * (7 * L + 5) + (7 * L + 5) :=
        Nat.succ_mul _ _
      exact (DerivesL.chain_keep hs ih').steps_le (by simp only [List.length_cons]; omega)

/-- **Frege simulates DAG resolution with explicit polynomial overhead:** every DAG resolution
refutation `π` of `cnf` (with clause lengths at most `L`) yields a Frege refutation of symbol size
at most `(π.size * (7 * L + 5) + 1) * (4 * L + 2 * n + 4) + 2`. -/
theorem dagRes_to_frege (π : DAGResProof cnf) (L : Nat) (hL : ∀ c ∈ cnf, c.length ≤ L) :
    ∃ π' : FregeRefutation cnf,
      π'.symbolSize ≤ (π.size * (7 * L + 5) + 1) * (4 * L + 2 * n + 4) + 2 := by
  have h := dag_sim_aux (w := 4 * L + 2 * n + 4) L hL (Nat.le_refl _) π.steps [] π.valid
  have hlast : Derives cnf [] (4 * L + 2 * n + 4) (clSeq ([] : Clause n))
      (π.steps.length * (7 * L + 5)) := by
    refine h.subset (fun T hT => ?_)
    rw [List.mem_singleton.mp hT, ← π.last_nil]
    exact List.mem_map_of_mem (f := fun s => clSeq s.clause) (List.getLast_mem π.nonempty)
  have hfin : Derives cnf [] (4 * L + 2 * n + 4) (bseq [] []) (π.steps.length * (7 * L + 5) + 1) :=
    Derives.struct hlast
      (fun x hx => by obtain ⟨v, hv, _⟩ := mem_negVars.mp hx; cases hv)
      (fun x hx => by obtain ⟨v, hv, _⟩ := mem_posVars.mp hx; cases hv)
      (by simp only [fsum_nil]; omega)
  exact hfin.toRefutation

end ResolutionSimulation

/-- Polynomial form of the resolution-simulation overhead. -/
theorem dagRes_overhead_le (S S' L n : Nat) (hS : S' ≤ S) :
    (S' * (7 * L + 5) + 1) * (4 * L + 2 * n + 4) + 2 ≤ 132 * (S + L + n + 2) ^ 3 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Nat, Z = S + L + n + 2 := ⟨_, rfl⟩
  have hZ : 1 ≤ Z := by omega
  have hc : ∀ c : Nat, PolyBd Z c c 0 := fun c => PolyBd.const hZ c 0
  have hS' : PolyBd Z S' 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hLb : PolyBd Z L 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hn : PolyBd Z n 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have h₁ : PolyBd Z (7 * L + 5) 12 1 :=
    (((hc 7).mul hLb).add_of hZ (hc 5) (by decide)).weaken hZ (by decide) (by decide)
  have h₂ : PolyBd Z (S' * (7 * L + 5) + 1) 13 2 :=
    ((hS'.mul h₁).add_of hZ (hc 1) (by decide)).weaken hZ (by decide) (by decide)
  have h₃ : PolyBd Z (4 * L + 2 * n + 4) 10 1 :=
    ((((hc 4).mul hLb).add ((hc 2).mul hn)).add_of hZ (hc 4) (by decide)).weaken hZ
      (by decide) (by decide)
  have h₄ : PolyBd Z ((S' * (7 * L + 5) + 1) * (4 * L + 2 * n + 4) + 2) 132 3 :=
    ((h₂.mul h₃).add_of hZ (hc 2) (by decide)).weaken hZ (by decide) (by decide)
  rw [← hZdef]
  exact h₄

/-- **Frege `p`-simulates DAG resolution.** -/
theorem frege_p_simulates_dagRes : PSimulates pkFregeSystem dagResSystem := by
  refine ⟨132, 3, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := dagRes_to_frege π (cnfSize cnf)
    (fun c hc => by have := length_lt_cnfSize hc; omega)
  exact ⟨π', Nat.le_trans hπ' (dagRes_overhead_le _ _ _ _ (Nat.le_refl _))⟩

/-- **Frege `p`-simulates tree-like resolution.** -/
theorem frege_p_simulates_treeRes : PSimulates pkFregeSystem treeResSystem := by
  refine ⟨132, 3, fun {n cnf} t => ?_⟩
  obtain ⟨π, hπ, _⟩ := treeRes_embeds_in_dagRes t
  obtain ⟨π', hπ'⟩ := dagRes_to_frege π (cnfSize cnf)
    (fun c hc => by have := length_lt_cnfSize hc; omega)
  exact ⟨π', Nat.le_trans hπ' (dagRes_overhead_le _ _ _ _ hπ)⟩

/-! ## Section 6: Proof-Complexity Separations from the Pigeonhole Principle -/

/-- `m + 2 ≤ 2 ^ m` for `m ≥ 2`. -/
theorem add_two_le_two_pow : ∀ m : Nat, 2 ≤ m → m + 2 ≤ 2 ^ m
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => by decide
  | m + 3, _ => by
      have ih := add_two_le_two_pow (m + 2) (by omega)
      rw [Nat.pow_succ]
      omega

/-- **Exponentials dominate polynomials:** for all `K` and `C` there is `n ≥ 2` with
`C * (n + 2) ^ K < 2 ^ n`. -/
theorem exp_dominates_poly : ∀ K C : Nat, ∃ n : Nat, 2 ≤ n ∧ C * (n + 2) ^ K < 2 ^ n
  | 0, C => ⟨C + 2, by omega, by
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))⟩
  | K + 1, C => by
      obtain ⟨m, hm2, hm⟩ := exp_dominates_poly K (C * 2 ^ (K + 1))
      refine ⟨2 * m, by omega, ?_⟩
      have h₁ : (2 * m + 2) ^ (K + 1) ≤ 2 ^ (K + 1) * ((m + 2) ^ K * (m + 2)) := by
        have h : 2 * m + 2 ≤ 2 * (m + 2) := by omega
        calc (2 * m + 2) ^ (K + 1) ≤ (2 * (m + 2)) ^ (K + 1) := Nat.pow_le_pow_left h _
          _ = 2 ^ (K + 1) * (m + 2) ^ (K + 1) := Nat.mul_pow _ _ _
          _ = 2 ^ (K + 1) * ((m + 2) ^ K * (m + 2)) := by rw [Nat.pow_succ (m + 2) K]
      have h₂ := add_two_le_two_pow m hm2
      have h₃ : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [Nat.two_mul, Nat.pow_add]
      calc C * (2 * m + 2) ^ (K + 1)
          ≤ C * (2 ^ (K + 1) * ((m + 2) ^ K * (m + 2))) := Nat.mul_le_mul_left _ h₁
        _ = C * 2 ^ (K + 1) * (m + 2) ^ K * (m + 2) := by simp only [Nat.mul_assoc]
        _ ≤ C * 2 ^ (K + 1) * (m + 2) ^ K * 2 ^ m := Nat.mul_le_mul_left _ h₂
        _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide))
        _ = 2 ^ (2 * m) := h₃.symm

/-- Length bound for `flatMap` with uniformly bounded pieces. -/
theorem length_flatMap_le {α β : Type} (f : α → List β) (m : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ m) → (l.flatMap f).length ≤ l.length * m
  | [], _ => Nat.zero_le _
  | a :: l, h => by
      have ih := length_flatMap_le f m l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := h a List.mem_cons_self
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The pigeonhole CNF has size polynomial in `n`: at most `4 * (n + 2) ^ 3`. -/
theorem cnfSize_phpCNF_le (n : Nat) : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ 3 := by
  have hA : cnfSize ((List.finRange (n + 1)).map (phpTotalityClause n)) ≤ (n + 1) * (n + 1) := by
    have h := cnfSize_le (n + 1) ((List.finRange (n + 1)).map (phpTotalityClause n)) (fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rw [phpTotalityClause, List.length_map, List.length_finRange])
    rw [List.length_map, List.length_finRange] at h
    exact h
  have hBlen : ((List.finRange (n + 1)).flatMap (fun i₁ =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))).length ≤
      (n + 1) * ((n + 1) * n) := by
    have h := length_flatMap_le (fun i₁ : Fin (n + 1) =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j))) ((n + 1) * n)
      (List.finRange (n + 1)) (fun i₁ _ => by
        have h' := length_flatMap_le (fun i₂ : Fin (n + 1) =>
          (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)) n
          ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val)))
          (fun i₂ _ => Nat.le_of_eq (by rw [List.length_map, List.length_finRange]))
        have hf : ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).length ≤
            n + 1 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
        exact Nat.le_trans h' (Nat.mul_le_mul_right n hf))
    rw [List.length_finRange] at h
    exact h
  have hB := cnfSize_le 3 ((List.finRange (n + 1)).flatMap (fun i₁ =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))) (fun c hc => by
      obtain ⟨i₁, _, h⟩ := List.mem_flatMap.mp hc
      obtain ⟨i₂, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl 3)
  have hB' := Nat.le_trans hB (Nat.mul_le_mul_right 3 hBlen)
  have hZ : 1 ≤ n + 2 := by omega
  have h1 : PolyBd (n + 2) (n + 1) 1 1 := PolyBd.of_le (by omega) (PolyBd.self _)
  have h0 : PolyBd (n + 2) n 1 1 := PolyBd.of_le (by omega) (PolyBd.self _)
  have ha : PolyBd (n + 2) ((n + 1) * (n + 1)) 1 3 :=
    (h1.mul h1).weaken hZ (by decide) (by decide)
  have hb : PolyBd (n + 2) ((n + 1) * ((n + 1) * n) * 3) 3 3 :=
    ((h1.mul (h1.mul h0)).mul (PolyBd.const hZ 3 0)).weaken hZ (by decide) (by decide)
  have hsum : PolyBd (n + 2) ((n + 1) * (n + 1) + (n + 1) * ((n + 1) * n) * 3) 4 3 :=
    (ha.add hb).weaken hZ (by decide) (Nat.le_refl _)
  unfold phpCNF
  rw [cnfSize_append]
  exact Nat.le_trans (Nat.add_le_add hA hB') hsum

/-- **Any system `p`-simulating Frege refutes the pigeonhole principle in polynomial size:**
composing a `p`-simulation with Buss's refutations gives `S`-refutations of `phpCNF n` of size
at most `C * (n + 2) ^ K` for constants `C`, `K` depending only on the simulation. -/
theorem php_poly_of_p_simulates_frege {S : CNFProofSystem} (h : PSimulates S pkFregeSystem) :
    ∃ C K : Nat, ∀ n : Nat, ∃ π : S.Proof (phpCNF n), S.size π ≤ C * (n + 2) ^ K := by
  obtain ⟨c, k, hsim⟩ := h
  refine ⟨c * (2 ^ 50) ^ k, 19 * k, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := buss_frege_php_poly_proof n
  obtain ⟨π', hπ'⟩ := hsim (cnf := phpCNF n) π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  have hZ : 1 ≤ n + 2 := by omega
  have h1 : PolyBd (n + 2) (n + 1) 1 1 := PolyBd.of_le (by omega) (PolyBd.self _)
  have h0 : PolyBd (n + 2) n 1 1 := PolyBd.of_le (by omega) (PolyBd.self _)
  have hs : PolyBd (n + 2) (pkFregeSystem.size π) (2 ^ 49) 19 := hπ
  have hc : PolyBd (n + 2) (cnfSize (phpCNF n)) 4 3 := cnfSize_phpCNF_le n
  have hv : PolyBd (n + 2) ((n + 1) * n) 1 2 := (h1.mul h0).weaken hZ (by decide) (by decide)
  have hsum : PolyBd (n + 2) (pkFregeSystem.size π + cnfSize (phpCNF n) + (n + 1) * n + 2)
      (2 ^ 50) 19 :=
    (((hs.add_of hZ hc (by decide)).add_of hZ hv (by decide)).add_of hZ (PolyBd.const hZ 2 0)
      (by decide)).weaken hZ (by decide) (Nat.le_refl _)
  have hpow := hsum.pow k
  have hmul := (PolyBd.const hZ c 0).mul hpow
  unfold PolyBd at hmul
  rw [Nat.zero_add] at hmul
  exact hmul

/-- **Generic non-simulation criterion:** a proof system with a superpolynomial lower bound for
the pigeonhole CNFs does not `p`-simulate Frege. -/
theorem cannot_p_simulate_frege_of_php_lower_bound (S : CNFProofSystem)
    (hLB : ∀ K C : Nat, ∃ n : Nat, ∀ π : S.Proof (phpCNF n), C * (n + 2) ^ K < S.size π) :
    ¬ PSimulates S pkFregeSystem := by
  intro h
  obtain ⟨C, K, hpoly⟩ := php_poly_of_p_simulates_frege h
  obtain ⟨n, hn⟩ := hLB K C
  obtain ⟨π, hπ⟩ := hpoly n
  exact absurd hπ (Nat.not_le_of_lt (hn π))

/-- **Tree-like resolution does not `p`-simulate Frege (unconditional):** by the exponential
tree-resolution lower bound `2 ^ n` for `phpCNF n` against Buss's polynomial-size Frege
refutations. -/
theorem treeRes_cannot_p_simulate_frege : ¬ PSimulates treeResSystem pkFregeSystem := by
  refine cannot_p_simulate_frege_of_php_lower_bound treeResSystem (fun K C => ?_)
  obtain ⟨n, _, hn⟩ := exp_dominates_poly K C
  exact ⟨n, fun π => Nat.lt_of_lt_of_le hn
    (php_tree_resolution_exp_lower_bound n π.tree π.valid π.root_nil).2.2⟩

/-- **Frege is strictly stronger than tree-like resolution (unconditional):** Frege `p`-simulates
tree-like resolution, but not conversely. -/
theorem frege_strictly_stronger_than_treeRes :
    PSimulates pkFregeSystem treeResSystem ∧ ¬ PSimulates treeResSystem pkFregeSystem :=
  ⟨frege_p_simulates_treeRes, treeRes_cannot_p_simulate_frege⟩

/-- **Exponential separation of Frege from tree-like resolution on the pigeonhole principle
(unconditional):** `phpCNF n` has Frege refutations of size `2 ^ 49 * (n + 2) ^ 19`, while every
tree-like resolution refutation has size at least `2 ^ n`. -/
theorem frege_exponentially_separates_from_treeRes (n : Nat) :
    (∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) :=
  ⟨buss_frege_php_poly_proof n,
    fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2⟩

/-- **`AC⁰`-Frege does not `p`-simulate Frege, given a superpolynomial `AC⁰`-Frege lower bound for
the pigeonhole principle.** The hypothesis has exactly the shape of the Ajtai superpolynomial
depth-`d` lower bound for `phpCNF n`, so that bound discharges it directly. -/
theorem ac0_frege_cannot_p_simulate_frege_of_php_lower_bound (d : Nat)
    (hLB : ∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : AC0FregeRefutation (phpCNF n) d, C * (n + 2) ^ k < π.symbolSize) :
    ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem :=
  cannot_p_simulate_frege_of_php_lower_bound (ac0PKFregeSystem d) (fun K C => by
    obtain ⟨n, _, hn⟩ := hLB K C
    exact ⟨n, hn⟩)

/-- **Frege is strictly stronger than `AC⁰`-Frege of every depth, given superpolynomial
`AC⁰`-Frege lower bounds for the pigeonhole principle.** -/
theorem frege_strictly_stronger_than_ac0_frege_of_php_lower_bound
    (hLB : ∀ d k C : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : AC0FregeRefutation (phpCNF n) d, C * (n + 2) ^ k < π.symbolSize) (d : Nat) :
    PSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
    ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem :=
  ⟨frege_p_simulates_ac0_frege d, ac0_frege_cannot_p_simulate_frege_of_php_lower_bound d (hLB d)⟩

/-- **`AC⁰`-Frege does not `p`-simulate Frege (unconditional):** by the Ajtai superpolynomial
depth-`d` `AC⁰`-Frege lower bound for `phpCNF n` against Buss's polynomial-size Frege refutations.
This corollary inherits `Classical.choice` from the imported lower bound. -/
theorem ac0_frege_cannot_p_simulate_frege (d : Nat) :
    ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem :=
  ac0_frege_cannot_p_simulate_frege_of_php_lower_bound d
    (fun k C => PNP.AC0FregePHPLowerBound.ac0_frege_php_superpoly_lower_bound d k C)

/-- **Frege is strictly stronger than `AC⁰`-Frege of every depth (unconditional):** Frege
`p`-simulates depth-`d` `AC⁰`-Frege, but not conversely. This corollary inherits `Classical.choice`
from the imported `AC⁰`-Frege lower bound. -/
theorem frege_strictly_stronger_than_ac0_frege (d : Nat) :
    PSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
    ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem :=
  ⟨frege_p_simulates_ac0_frege d, ac0_frege_cannot_p_simulate_frege d⟩

/-- **Exponential separation of Frege from `AC⁰`-Frege on the pigeonhole principle
(unconditional):** for `n ≥ 4 ^ 5 ^ (d + 2)`, `phpCNF n` has Frege refutations of size
`2 ^ 49 * (n + 2) ^ 19`, while every depth-`d` `AC⁰`-Frege refutation has size at least
`2 ^ natRoot (5 ^ (d + 2)) n`. This corollary inherits `Classical.choice` from the imported
`AC⁰`-Frege lower bound. -/
theorem frege_exponentially_separates_from_ac0_frege (d n : Nat) (hn : 4 ^ 5 ^ (d + 2) ≤ n) :
    (∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    (∀ π : AC0FregeRefutation (phpCNF n) d,
      2 ^ PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d + 2)) n ≤ π.symbolSize) :=
  ⟨buss_frege_php_poly_proof n,
    fun π => (PNP.AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound d n hn π).2⟩

/-- **DAG resolution does not `p`-simulate Frege, given a superpolynomial DAG-resolution lower
bound for the pigeonhole principle** (Haken's theorem, taken here as a hypothesis). -/
theorem dagRes_cannot_p_simulate_frege_of_php_lower_bound
    (hLB : ∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ k < π.size) :
    ¬ PSimulates dagResSystem pkFregeSystem :=
  cannot_p_simulate_frege_of_php_lower_bound dagResSystem (fun K C => by
    obtain ⟨n, _, hn⟩ := hLB K C
    exact ⟨n, hn⟩)

/-- **Frege is strictly stronger than DAG resolution, given a superpolynomial DAG-resolution lower
bound for the pigeonhole principle.** -/
theorem frege_strictly_stronger_than_dagRes_of_php_lower_bound
    (hLB : ∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ k < π.size) :
    PSimulates pkFregeSystem dagResSystem ∧ ¬ PSimulates dagResSystem pkFregeSystem :=
  ⟨frege_p_simulates_dagRes, dagRes_cannot_p_simulate_frege_of_php_lower_bound hLB⟩

/-- **Grand synthesis (Buss 1987 and its consequences):**
1. `phpCNF n` has Frege refutations of symbol size at most `2 ^ 49 * (n + 2) ^ 19`;
2. Frege `p`-simulates `AC⁰`-Frege of every depth, DAG resolution, and tree-like resolution;
3. tree-like resolution does not `p`-simulate Frege (unconditionally);
4. any superpolynomial lower bound for `phpCNF n` in depth-`d` `AC⁰`-Frege, respectively in DAG
   resolution, implies that the respective system does not `p`-simulate Frege. -/
theorem buss_frege_php_and_separation_synthesis :
    (∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (ac0PKFregeSystem d)) ∧
    PSimulates pkFregeSystem dagResSystem ∧
    (PSimulates pkFregeSystem treeResSystem ∧ ¬ PSimulates treeResSystem pkFregeSystem) ∧
    (∀ d : Nat,
      (∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ π : AC0FregeRefutation (phpCNF n) d, C * (n + 2) ^ k < π.symbolSize) →
      ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem) ∧
    ((∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ k < π.size) →
      ¬ PSimulates dagResSystem pkFregeSystem) :=
  ⟨buss_frege_php_poly_proof, frege_p_simulates_ac0_frege, frege_p_simulates_dagRes,
    frege_strictly_stronger_than_treeRes, ac0_frege_cannot_p_simulate_frege_of_php_lower_bound,
    dagRes_cannot_p_simulate_frege_of_php_lower_bound⟩

/-- **Unconditional separation synthesis:** Buss's polynomial-size Frege refutations of `phpCNF n`
together with the unconditional strict separations of Frege from `AC⁰`-Frege of every depth and
from tree-like resolution, and the `p`-simulation of DAG resolution by Frege. The `AC⁰`-Frege
component inherits `Classical.choice` from the imported lower bound. -/
theorem buss_frege_php_unconditional_separation_synthesis :
    (∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem) ∧
    (PSimulates pkFregeSystem treeResSystem ∧ ¬ PSimulates treeResSystem pkFregeSystem) ∧
    PSimulates pkFregeSystem dagResSystem :=
  ⟨buss_frege_php_poly_proof, frege_strictly_stronger_than_ac0_frege,
    frege_strictly_stronger_than_treeRes, frege_p_simulates_dagRes⟩

end PNP.BussFregePHP
