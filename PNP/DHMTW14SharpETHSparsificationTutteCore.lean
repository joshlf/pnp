/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val79CountingReductionCore
import PNP.IPZSERFReductionsAndETHSETH

/-!
# `#ETH` Counting Sparsification, `#IS`/`#2-SAT`/`Perm`, and the Tutte Plane Dichotomy
Formalizes Dell–Husfeldt–Marx–Taslaman–Wahlén (2014), *"Exponential Time Complexity of the
Permanent and the Tutte Polynomial"*, *ACM Trans. Algorithms* 10(4):21 (`doi:10.1145/2635812`):
1. **§1 (`#ETH` & Counting Width Reduction):** `CountingSERF`, disjoint counting branching
   (`countSparsify`), and parsimonious Tseitin splitting `cnfTo3CNFPars` (`#d-SAT ≃ #3-SAT`).
2. **§2 (`#IS`/`#VC`/`#2-SAT`/`Perm`):** double-and-add gadget `weightGadget`, Lagrange grid
   interpolation `extractGridCoeffRat_eq`, `{0,1}`-Permanent hardness (`permSum_addDiamond01`).
3. **§3 (Tutte Plane Dichotomy):** computable `MultiGraph n m`, hyperbola collapse, `#3-Coloring`,
   exact Brylawski `k`-stretch/`k`-thickening, and `K_2/K_3/K_4` witnesses at `(2, 2) ↦ (4, 4/3)`.
Credits `https://github.com/google-deepmind/formal-papers` (`SharpThreeSAT.lean`), extending from
`#P`-completeness of `#3-SAT` to linear `#ETH` bounds, `#2-SAT`/`#IS`/Permanent, and Tutte.
-/
namespace PNP.DHMTW14SharpETHSparsificationTutteCore
open Finset
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH hiding add_pow_le_two_pow
open PNP.Val79CountingReductionCore
open PNP.ValiantPermanentSelfReduce
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet isIndSet_subset allIndSets)
private theorem add_pow_le_two_pow_nat (a b e : ℕ) : (a + b) ^ e ≤ 2 ^ e * (a ^ e + b ^ e) := by
  have hmax : a + b ≤ 2 * max a b := by omega
  have hpow : (a + b) ^ e ≤ (2 * max a b) ^ e := Nat.pow_le_pow_left hmax e; rw [mul_pow] at hpow
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at hpow
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · rw [max_eq_left hba] at hpow
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
private theorem mul_rearr4 (a b c d : ℕ) : a * b * (c * d) = (a * c) * (b * d) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm b c d, ← Nat.mul_assoc]
private theorem add_mul_comm_nat (a b c : ℕ) : a + b * c = c * b + a := by
  rw [Nat.add_comm, Nat.mul_comm]
private theorem mul_add_comm_nat (a b c : ℕ) : a * b + c = c + b * a := by
  rw [Nat.add_comm, Nat.mul_comm]
private theorem two_pos_nat : 0 < 2 := Nat.zero_lt_two
private theorem two_pow_pos_nat (k : ℕ) : 0 < 2 ^ k := Nat.one_le_two_pow
private theorem div_sub_one_eq_mul_inv (a s : ℚ) (hs : s ≠ 0) : (a + s - 1) / s - 1 = (a - 1) * s⁻¹ := by
  rw [sub_eq_add_neg (a + s) 1, add_right_comm a s (-1), add_div, div_self hs,
    add_sub_cancel_right, ← sub_eq_add_neg, div_eq_mul_inv]
/-! ## Section 1: `#ETH`, Disjoint Counting Branching, & Parsimonious Width Reduction -/
/-- Decidability of `clauseHolds σ C`. -/
instance instDecidableClauseHolds {n : ℕ} (σ : Fin n → Bool) (C : Clause n) : Decidable (clauseHolds σ C) := by
  unfold clauseHolds; infer_instance
/-- Decidability of `cnfHolds σ φ`. -/
instance instDecidableCnfHolds {n : ℕ} (σ : Fin n → Bool) (φ : CNF n) : Decidable (cnfHolds σ φ) := by
  unfold cnfHolds; infer_instance
/-- Exact number of satisfying assignments of `φ : CNF n`. -/
def satCountCNF {n : ℕ} (φ : CNF n) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter fun σ => cnfHolds σ φ).card
/-- Exact equivalence between `satCountCNF φ` and `List.filter` over `allAssignments n`. -/
theorem satCountCNF_eq_filter_allAssignments {n : ℕ} (φ : CNF n) :
    satCountCNF φ = ((PNP.IdealProofSystem.allAssignments n).filter fun σ => decide (cnfHolds σ φ)).length := by
  unfold satCountCNF
  have hmem : ∀ σ : Fin n → Bool, σ ∈ PNP.IdealProofSystem.allAssignments n := (mem_and_nodup_allAssignments n).1
  have hnd : (PNP.IdealProofSystem.allAssignments n).Nodup := (mem_and_nodup_allAssignments n).2
  have hperm : List.Perm
      ((PNP.IdealProofSystem.allAssignments n).filter fun σ => decide (cnfHolds σ φ))
      ((Finset.univ : Finset (Fin n → Bool)).filter fun σ => cnfHolds σ φ).toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) (Finset.nodup_toList _)]; intro σ; simp [hmem σ]
  rw [hperm.length_eq, Finset.length_toList]
/-- Parameterized counting problem: instance type, parameter, input size, and exact count. -/
structure CountParamProblem : Type 1 where
  -- Problem instance type.
  Inst : Type
  -- Complexity parameter `n` (such as variables or vertices).
  param : Inst → ℕ
  -- Bit/symbol input size `|x|`.
  size : Inst → ℕ
  -- Target counting function `#P(x) : ℕ`.
  count : Inst → ℕ
/-- Exponential bound `T x ^ b ≤ K * 2 ^ (a * P.param x) * (P.size x + 1) ^ c`. -/
def CountExpBound (P : CountParamProblem) (a b : ℕ) (T : P.Inst → ℕ) : Prop :=
  ∃ K c : ℕ, ∀ x : P.Inst, T x ^ b ≤ K * 2 ^ (a * P.param x) * (P.size x + 1) ^ c
/-- Parameterized counting model closed under monotone bounds, computable queries, and Turing aggregation. -/
structure CountTimeModel where
  -- Underlying `TimeModel` for list-valued preprocessing/reduction maps.
  base : TimeModel
  -- `Solves P T`: an algorithm computes `P.count x` on every `x` within `T x` steps.
  Solves : (P : CountParamProblem) → (P.Inst → ℕ) → Prop
  -- Weakening of running-time bounds.
  solves_mono : ∀ {P : CountParamProblem} {T T' : P.Inst → ℕ}, Solves P T → (∀ x, T x ≤ T' x) → Solves P T'
  -- Closure under oracle-assisted counting reduction whose oracle queries are bounded by `queries`
  -- with exact post-processing evaluator `eval` running in `evalTime` steps.
  oracle_reduce : ∀ {A B : CountParamProblem}
    {queries : A.Inst → List B.Inst} {eval : A.Inst → (B.Inst → ℕ) → ℕ}
    {U : A.Inst → ℕ} {T : B.Inst → ℕ} (evalTime : A.Inst → ℕ),
    base.Computes queries U →
    (∀ x : A.Inst, eval x B.count = A.count x) →
    (∀ x o₁ o₂, (∀ y ∈ queries x, o₁ y = o₂ y) → eval x o₁ = eval x o₂) →
    Solves B T →
    Solves A (fun x => U x + ((queries x).map T).sum + evalTime x)
/-- `P` is solvable in `M` within time `2 ^ ((a / b) n) poly(size)`. -/
def CountInTime (M : CountTimeModel) (P : CountParamProblem) (a b : ℕ) : Prop :=
  ∃ T : P.Inst → ℕ, CountExpBound P a b T ∧ M.Solves P T
/-- `P` is solvable in sub-exponential time `2 ^ (n / b) poly(size)` for all `b ≥ 1`. -/
def CountSubExp (M : CountTimeModel) (P : CountParamProblem) : Prop := ∀ b : ℕ, 1 ≤ b → CountInTime M P 1 b
/-- Counting version `#k-SAT` parameterized by the number of Boolean variables `n`. -/
noncomputable def sharpKSAT (k : ℕ) : CountParamProblem where
  Inst := (kSAT k).Inst; param x := x.1; size x := (kSAT k).size x; count x := satCountCNF x.2.1
/-- Linear-clause sparse `#k-SAT`: `k`-CNFs with at most `C * (n + 1)` clauses. -/
noncomputable def sharpSparseKSAT (k C : ℕ) : CountParamProblem where
  Inst := (sparseSAT k C).Inst; param x := x.1; size x := (sparseSAT k C).size x; count x := satCountCNF x.2.1
/-- Counting version `#3-SAT` using `Val79CountingReductionCore.ThreeCNF` (`probThreeSAT`). -/
def sharpThreeSAT : CountParamProblem where
  Inst := ThreeSATInst; param x := x.1; size x := threeSATSize x; count x := probThreeSAT x
/-- Linear-clause sparse `#3-SAT` (`ThreeCNF` with at most `C * (n + 1)` clauses). -/
def sharpSparseThreeSAT (C : ℕ) : CountParamProblem where
  Inst := { x : ThreeSATInst // x.2.length ≤ C * (x.1 + 1) }; param x := x.1.1; size x := threeSATSize x.1
  count x := probThreeSAT x.1
/-- **`#ETH` (`SharpETH`):** `#3-SAT` admits no `2^{o(n)}` counting algorithm in `M`. -/
def SharpETH (M : CountTimeModel) : Prop := ¬ CountSubExp M sharpThreeSAT
/-- **`CountingSERF`:** reduces `#A` to `B d` with `≤ O_d(2^{n/d})` queries of param `≤ blowup d * (n+1)`. -/
structure CountingSERF (A : CountParamProblem) (B : ℕ → CountParamProblem) where
  -- Query generator for `ε = 1 / d`.
  red : (d : ℕ) → A.Inst → List (B d).Inst
  -- Exact counting evaluator combining oracle answers.
  eval : (d : ℕ) → A.Inst → ((B d).Inst → ℕ) → ℕ
  -- Access locality: `eval d x` depends only on `red d x`.
  local_eval : ∀ d x o₁ o₂, (∀ y ∈ red d x, o₁ y = o₂ y) → eval d x o₁ = eval d x o₂
  -- Exact correctness when supplied with `(B d).count`.
  correct : ∀ d x, eval d x (B d).count = A.count x
  -- Query count bound `(red d x).length ^ d ≤ K * 2 ^ (A.param x)`.
  count_le : ∀ d, 1 ≤ d → ∃ K, ∀ x, (red d x).length ^ d ≤ K * 2 ^ A.param x
  -- Linear parameter blowup factor.
  blowup : ℕ → ℕ
  -- Parameter bound on all generated queries.
  param_le : ∀ d x, ∀ y ∈ red d x, (B d).param y ≤ blowup d * (A.param x + 1)
  -- Polynomial size bound on all generated queries.
  size_le : ∀ d, ∃ S e : ℕ, ∀ x, ∀ y ∈ red d x, (B d).size y + 1 ≤ S * (A.size x + 1) ^ e
/-- Efficiency of a `CountingSERF` in `M`: query generation and `eval` run in `2^{n/d} poly(size)`. -/
def CountingSERF.Efficient {A : CountParamProblem} {B : ℕ → CountParamProblem}
    (M : CountTimeModel) (R : CountingSERF A B) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ (U evalT : A.Inst → ℕ),
      CountExpBound A 1 d U ∧ CountExpBound A 1 d evalT ∧ M.base.Computes (R.red d) U
private def CountParamProblem.toDummyParam (P : CountParamProblem) : ParamProblem where
  Inst := P.Inst; param := P.param; size := P.size; Yes _ := True
/-- Counting SERF transfer: efficient `R` and `∀ d, CountSubExp M (B d)` imply `CountSubExp M A`. -/
theorem countSubExp_of_countingSERF {M : CountTimeModel} {A : CountParamProblem}
    {B : ℕ → CountParamProblem} (R : CountingSERF A B) (hR : R.Efficient M)
    (hB : ∀ d : ℕ, 1 ≤ d → CountSubExp M (B d)) : CountSubExp M A := by
  intro b hb; have hd : 1 ≤ 2 * b := by omega
  obtain ⟨U, evalT, hU, hEval, hcomp⟩ := hR (2 * b) hd; obtain ⟨K₂, hK₂⟩ := R.count_le (2 * b) hd
  let B' := 2 * b * (R.blowup (2 * b) + 1)
  have hB' : 1 ≤ B' := Nat.mul_pos hd (Nat.succ_pos _)
  obtain ⟨V, ⟨K₃, c₃, hV⟩, hsolV⟩ := hB (2 * b) hd B' hB'; obtain ⟨S, eS, hS⟩ := R.size_le (2 * b)
  let C := R.blowup (2 * b) + 1
  obtain ⟨K₄, c₄, hq⟩ : ∃ K₄ c₄ : ℕ, ∀ x : A.Inst, ∀ y ∈ R.red (2 * b) x,
      V y ^ (2 * b) ≤ K₄ * 2 ^ A.param x * (A.size x + 1) ^ c₄ :=
    ⟨2 * (K₃ * S ^ c₃ + 1), eS * c₃, fun x y hy => by
      set P := (A.size x + 1) ^ (eS * c₃); have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 : 2 ^ ((B (2 * b)).param y) ≤ (2 ^ (A.param x + 1)) ^ C := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos_nat
          ((R.param_le (2 * b) x y hy).trans ((Nat.mul_le_mul_right _ (by omega)).trans_eq (mul_comm _ _)))
      have h4₁ : V y ^ B' ≤ K₃ * (2 ^ (A.param x + 1)) ^ C * (S ^ c₃ * P) := by
        refine (hV y).trans ?_; rw [one_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2)
          ((Nat.pow_le_pow_left (hS x y hy) c₃).trans_eq (by rw [mul_pow, ← pow_mul]))
      have h4₂ : K₃ * (2 ^ (A.param x + 1)) ^ C * (S ^ c₃ * P) ≤
          (K₃ * S ^ c₃ + 1) * (2 ^ (A.param x + 1) * P) ^ C := by
        rw [mul_rearr4, mul_pow]
        exact Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) P))
      have h4 : (V y ^ (2 * b)) ^ C ≤ (K₃ * S ^ c₃ + 1) * (2 ^ (A.param x + 1) * P) ^ C := by
        rw [← pow_mul]; exact h4₁.trans h4₂
      exact (le_mul_of_pow_le (Nat.succ_pos _) h4).trans_eq
        (by rw [pow_succ', Nat.mul_assoc 2, Nat.mul_left_comm (K₃ * S ^ c₃ + 1) 2 _,
          ← Nat.mul_assoc, ← Nat.mul_assoc (2 * (K₃ * S ^ c₃ + 1))])⟩
  obtain ⟨K_or, c_or, hOr⟩ := expBound_oracle (A := A.toDummyParam) (B := (B (2 * b)).toDummyParam)
    (R.red (2 * b)) U V hb hU hK₂ hq
  obtain ⟨Kₑ, cₑ, hEv⟩ := hEval
  refine ⟨fun x => U x + ((R.red (2 * b) x).map V).sum + evalT x,
    ⟨2 ^ b * (K_or + Kₑ), c_or + cₑ, fun x => ?_⟩,
    M.oracle_reduce evalT hcomp (R.correct (2 * b)) (R.local_eval (2 * b)) hsolV⟩
  have h1 : (U x + ((R.red (2 * b) x).map V).sum) ^ b ≤ K_or * 2 ^ (1 * A.param x) * (A.size x + 1) ^ (c_or + cₑ) :=
    (hOr x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)))
  have h2 : evalT x ^ b ≤ Kₑ * 2 ^ (1 * A.param x) * (A.size x + 1) ^ (c_or + cₑ) :=
    (pow_le_pow_two_mul (evalT x) b hb).trans ((hEv x).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
  refine (add_pow_le_two_pow_nat _ _ _).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)).trans_eq ?_
  rw [← add_mul, ← add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
/-! ### Part 1B: Disjoint Counting Branching & `countSparsify` -/
/-- Disjoint petal branch: partitions `{ σ | cnfHolds σ F }` with `heartStep F H` via negated `H`-units. -/
def disjointPetalStep {n : ℕ} (F : CNF n) (c : ℕ) (H : Clause n) : CNF n :=
  petalStep F c H ∪ H.image fun l => ({⟨l.var, !l.val⟩} : Clause n)
/-- Heart branch equivalence: `cnfHolds σ (heartStep F H) ↔ cnfHolds σ F ∧ clauseHolds σ H`. -/
theorem cnfHolds_heartStep_iff {n : ℕ} (σ : Fin n → Bool) (F : CNF n) (H : Clause n) :
    cnfHolds σ (heartStep F H) ↔ cnfHolds σ F ∧ clauseHolds σ H := by
  constructor
  · intro h; refine ⟨fun E hE => ?_, h H (mem_heartStep.mpr (Or.inl rfl))⟩
    by_cases hHE : H ⊂ E
    · exact clauseHolds_mono hHE.subset (h H (mem_heartStep.mpr (Or.inl rfl)))
    · exact h E (mem_heartStep.mpr (Or.inr ⟨hE, hHE⟩))
  · rintro ⟨hF, hH⟩ E hE; rcases mem_heartStep.mp hE with rfl | ⟨hEF, _⟩
    · exact hH
    · exact hF E hEF
/-- Disjoint petal equivalence: `cnfHolds σ (disjointPetalStep F c H) ↔ cnfHolds σ F ∧ ¬clauseHolds σ H`. -/
theorem cnfHolds_disjointPetalStep_iff {n : ℕ} (σ : Fin n → Bool) (F : CNF n) (c : ℕ) (H : Clause n) :
    cnfHolds σ (disjointPetalStep F c H) ↔ cnfHolds σ F ∧ ¬ clauseHolds σ H := by
  refine ⟨fun h => ⟨fun E hE => ?_, fun ⟨l, hlH, hlval⟩ => by
      obtain ⟨l', hl', hl'val⟩ := h {⟨l.var, !l.val⟩}
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hlH, rfl⟩))
      rw [Finset.mem_singleton] at hl'; subst hl'; rw [hlval] at hl'val; cases l.val <;> simp at hl'val⟩,
    fun ⟨hF, hneg⟩ E hE => ?_⟩
  · by_cases hPE : ∃ P ∈ petals F c H, P ⊂ E
    · obtain ⟨P, hP, hsub⟩ := hPE
      exact clauseHolds_mono hsub.subset (h P (Finset.mem_union_left _ (mem_petalStep.mpr (Or.inl hP))))
    · exact h E (Finset.mem_union_left _ (mem_petalStep.mpr (Or.inr ⟨hE, fun P hP hlt => hPE ⟨P, hP, hlt⟩⟩)))
  · rcases Finset.mem_union.mp hE with hE | hE
    · rcases mem_petalStep.mp hE with hP | ⟨hEF, _⟩
      · obtain ⟨C, hC, rfl⟩ := mem_petals.mp hP; obtain ⟨l, hlC, hlval⟩ := hF C (flowerClauses_subset F c H hC)
        exact ⟨l, Finset.mem_sdiff.mpr ⟨hlC, fun hlH => hneg ⟨l, hlH, hlval⟩⟩, hlval⟩
      · exact hF E hEF
    · obtain ⟨l, hlH, rfl⟩ := Finset.mem_image.mp hE
      have hne : σ l.var ≠ l.val := fun heq => hneg ⟨l, hlH, heq⟩
      exact ⟨⟨l.var, !l.val⟩, Finset.mem_singleton_self _, by cases hv : l.val <;> cases hs : σ l.var <;> simp_all⟩
/-- Adding unit clauses keeps width `≤ k` whenever `1 ≤ k`. -/
theorem disjointPetalStep_kcnf {k n c : ℕ} (hk : 1 ≤ k) {F : CNF n} {H : Clause n}
    (hF : IsKCNF k F) : IsKCNF k (disjointPetalStep F c H) := by
  intro E hE; rw [disjointPetalStep, Finset.mem_union] at hE
  rcases hE with hE | hE
  · rcases mem_petalStep.mp hE with hP | ⟨hEF, _⟩
    · obtain ⟨C, hC, rfl⟩ := mem_petals.mp hP
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hF C (flowerClauses_subset F c H hC))
    · exact hF E hEF
  · rw [Finset.mem_image] at hE; obtain ⟨_, _, rfl⟩ := hE; simpa [Finset.card_singleton] using hk
/-- **Disjoint Branching Identity (`satCountCNF_branch_exact`):** `satCountCNF F` splits cleanly on `H`. -/
theorem satCountCNF_branch_exact {n : ℕ} (F : CNF n) (c : ℕ) (H : Clause n) :
    satCountCNF F = satCountCNF (heartStep F H) + satCountCNF (disjointPetalStep F c H) := by
  unfold satCountCNF
  rw [show (Finset.univ : Finset (Fin n → Bool)).filter (fun σ => cnfHolds σ F) =
      ((Finset.univ : Finset (Fin n → Bool)).filter fun σ => cnfHolds σ (heartStep F H)) ∪
      ((Finset.univ : Finset (Fin n → Bool)).filter fun σ => cnfHolds σ (disjointPetalStep F c H)) by
        ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          cnfHolds_heartStep_iff, cnfHolds_disjointPetalStep_iff]; tauto,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun σ h1 h2 =>
      ((cnfHolds_disjointPetalStep_iff σ F c H).mp (Finset.mem_filter.mp h2).2).2
        ((cnfHolds_heartStep_iff σ F H).mp (Finset.mem_filter.mp h1).2).2)]
/-- Exact disjoint recursive sparsification tree helper (`countSparsifyAux`). -/
def countSparsifyAux {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) : ℕ → CNF n → List (CNF n)
  | 0, F => [F]
  | fuel + 1, F => match select θ k F with
      | none => [F]
      | some (c, H) => countSparsifyAux θ k fuel (heartStep F H) ++
          countSparsifyAux θ k fuel (disjointPetalStep F c H)
/-- **Exact Counting Sparsification (`countSparsify`):** subsumption reduction followed by
disjoint flower branching. -/
def countSparsify {n : ℕ} (θ : ℕ → ℕ) (k fuel : ℕ) (φ : CNF n) : List (CNF n) := countSparsifyAux θ k fuel (reduce φ)
/-- Exact count conservation of `countSparsifyAux` (`satCountCNF_countSparsifyAux`). -/
theorem satCountCNF_countSparsifyAux {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (F : CNF n), satCountCNF F = ((countSparsifyAux θ k fuel F).map satCountCNF).sum
  | 0, F => by simp [countSparsifyAux]
  | fuel + 1, F => by
      dsimp only [countSparsifyAux]; cases select θ k F with
      | none => simp
      | some p => simp only [List.map_append, List.sum_append]
                  rw [satCountCNF_branch_exact F p.1 p.2, satCountCNF_countSparsifyAux θ k fuel (heartStep F p.2),
                    satCountCNF_countSparsifyAux θ k fuel (disjointPetalStep F p.1 p.2)]
/-- **Exact Counting Sparsification (`satCountCNF_countSparsify`):** `countSparsify` preserves `satCountCNF`. -/
theorem satCountCNF_countSparsify {n : ℕ} (θ : ℕ → ℕ) (k fuel : ℕ) (φ : CNF n) :
    satCountCNF φ = ((countSparsify θ k fuel φ).map satCountCNF).sum := by
  have hred : satCountCNF φ = satCountCNF (reduce φ) := by
    unfold satCountCNF; exact congrArg Finset.card (Finset.filter_congr fun σ _ => reduce_holds_iff σ φ |>.symm)
  rw [hred, countSparsify]; exact satCountCNF_countSparsifyAux θ k fuel (reduce φ)
/-- Width preservation of `countSparsifyAux` (`1 ≤ k`). -/
theorem countSparsifyAux_kcnf {k n : ℕ} (hk : 1 ≤ k) (θ : ℕ → ℕ) :
    ∀ (fuel : ℕ) (F : CNF n), IsKCNF k F → ∀ ψ ∈ countSparsifyAux θ k fuel F, IsKCNF k ψ
  | 0, F, hF, ψ, hψ => by rw [countSparsifyAux, List.mem_singleton] at hψ; exact hψ ▸ hF
  | fuel + 1, F, hF, ψ, hψ => by
      dsimp only [countSparsifyAux] at hψ; cases hsel : select θ k F with
      | none => simp only [hsel, List.mem_singleton] at hψ; exact hψ ▸ hF
      | some p =>
          have hspec := select_some_spec hsel; simp only [hsel, List.mem_append] at hψ
          rcases hψ with hψ | hψ
          · exact countSparsifyAux_kcnf hk θ fuel (heartStep F p.2) (fun E hE => (mem_heartStep.mp hE).elim
              (fun h => h ▸ (lt_of_lt_of_le hspec.adm.2.1 hspec.le_k).le) fun ⟨hEF, _⟩ => hF E hEF) ψ hψ
          · exact countSparsifyAux_kcnf hk θ fuel (disjointPetalStep F p.1 p.2) (disjointPetalStep_kcnf hk hF) ψ hψ
/-- Every leaf of `countSparsify θ k fuel φ` preserves `IsKCNF k` when `1 ≤ k`. -/
theorem countSparsify_kcnf {k n : ℕ} (hk : 1 ≤ k) (θ : ℕ → ℕ) (fuel : ℕ) {φ : CNF n}
    (hφ : IsKCNF k φ) : ∀ ψ ∈ countSparsify θ k fuel φ, IsKCNF k ψ :=
  countSparsifyAux_kcnf hk θ fuel (reduce φ) (reduce_kcnf hφ)
/-! ### Part 1C: Parsimonious Tseitin Width Reduction (`#d-SAT ≃ #3-SAT`) -/
/-- Variable count `n + m * k` for parsimonious Tseitin width reduction. -/
def parsVars (n m k : ℕ) : ℕ := n + m * k
/-- Embed an original variable `v : Fin n` into `Fin (parsVars n m k)`. -/
def parsOrigVar (m k : ℕ) {n : ℕ} (v : Fin n) : Fin (parsVars n m k) :=
  ⟨v.val, by unfold parsVars; omega⟩
/-- Auxiliary Tseitin gate variable `(i, t)` for clause `i : Fin m`, step `t : Fin k`. -/
def parsAuxVar (n m k : ℕ) (i : Fin m) (t : Fin k) : Fin (parsVars n m k) :=
  ⟨n + i.val * k + t.val, by
    unfold parsVars; have hi : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.isLt; rw [Nat.succ_mul] at hi
    omega⟩
private theorem parsOrigVar_val {n m k : ℕ} (v : Fin n) : (parsOrigVar m k v).val = v.val := rfl
private theorem parsAuxVar_val (n m k : ℕ) (i : Fin m) (t : Fin k) :
    (parsAuxVar n m k i t).val = n + i.val * k + t.val := rfl
private theorem parsOrigVar_inj {n m k : ℕ} : Function.Injective (parsOrigVar m k (n := n)) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (parsVars n m k) → ℕ) h)
private theorem parsAuxVar_inj {n m k : ℕ} :
    Function.Injective (fun p : Fin m × Fin k => parsAuxVar n m k p.1 p.2) := fun ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h => by
  have hv := congrArg Fin.val h; simp only [parsAuxVar_val] at hv
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
  have hdiv : (t₁.val + k * i₁.val) / k = (t₂.val + k * i₂.val) / k := by
    rw [add_mul_comm_nat, add_mul_comm_nat t₂.val, show i₁.val * k + t₁.val = i₂.val * k + t₂.val by omega]
  rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt] at hdiv
  have hi : i₁ = i₂ := Fin.ext (by omega); subst hi; exact congrArg (Prod.mk i₁) (Fin.ext (by omega))
private theorem parsOrigVar_ne_parsAuxVar {n m k : ℕ} (v : Fin n) (i : Fin m) (t : Fin k) :
    parsOrigVar m k v ≠ parsAuxVar n m k i t := fun h => by
  have hv := congrArg Fin.val h; simp only [parsOrigVar_val, parsAuxVar_val] at hv; have := v.isLt; omega
/-- Lift a literal `l : Lit n` into `Lit (parsVars n m k)`. -/
def parsLiftLit (m k : ℕ) {n : ℕ} (l : Lit n) : Lit (parsVars n m k) := ⟨parsOrigVar m k l.var, l.val⟩
/-- Complement literal `¬l`. -/
def negLit {N : ℕ} (l : Lit N) : Lit N := ⟨l.var, !l.val⟩
/-- Unused auxiliary unit clauses pinning `parsAuxVar n k i u` (`u ≥ t`) uniquely to `false`. -/
def unusedAuxClauses (n m k : ℕ) (i : Fin m) (t : ℕ) : CNF (parsVars n m k) :=
  ((Finset.univ : Finset (Fin k)).filter fun u => t ≤ u.val).image fun u =>
    ({⟨parsAuxVar n m k i u, false⟩} : Clause (parsVars n m k))
/-- Tseitin `3`-clause chain forcing `y = (a ∨ b)` per step while shortening `l` by `1`. -/
def parsChain (n m k : ℕ) (i : Fin m) : ℕ → List (Lit (parsVars n m k)) → CNF (parsVars n m k)
  | t, [] => insert ∅ (unusedAuxClauses n m k i t)
  | t, [a] => insert {a} (unusedAuxClauses n m k i t)
  | t, [a, b] => insert {a, b} (unusedAuxClauses n m k i t)
  | t, [a, b, c] => insert {a, b, c} (unusedAuxClauses n m k i t)
  | t, a :: b :: c :: d :: rest =>
      if ht : t < k then
        let y : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, true⟩
        let ny : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, false⟩
        insert {negLit a, y} (insert {negLit b, y} (insert {a, b, ny}
          (parsChain n m k i (t + 1) (y :: c :: d :: rest))))
      else {∅}
termination_by _ l => l.length
/-- Constructive extension updating auxiliary variables along `parsChain` for clause `i`. -/
def fillChainAux (n m k : ℕ) (i : Fin m) :
    ℕ → List (Lit (parsVars n m k)) → (Fin (parsVars n m k) → Bool) → (Fin (parsVars n m k) → Bool)
  | _, [], σ | _, [_], σ | _, [_, _], σ | _, [_, _, _], σ => σ
  | t, a :: b :: c :: d :: rest, σ =>
      if ht : t < k then
        let σ' := Function.update σ (parsAuxVar n m k i ⟨t, ht⟩) ((σ a.var == a.val) || (σ b.var == b.val))
        fillChainAux n m k i (t + 1) (⟨parsAuxVar n m k i ⟨t, ht⟩, true⟩ :: c :: d :: rest) σ'
      else σ
termination_by _ l _ => l.length
private theorem lit_eval_eq_or {N : ℕ} (σ : Fin N → Bool) (a b : Lit N) (y : Fin N)
    (h1 : clauseHolds σ {negLit a, ⟨y, true⟩}) (h2 : clauseHolds σ {negLit b, ⟨y, true⟩})
    (h3 : clauseHolds σ {a, b, ⟨y, false⟩}) : σ y = ((σ a.var == a.val) || (σ b.var == b.val)) := by
  have h12 : ∀ c : Lit N, clauseHolds σ {negLit c, ⟨y, true⟩} → σ c.var = c.val → σ y = true := fun c hc hs => by
    obtain ⟨l, hl, hval⟩ := hc; rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [negLit] at hval; rw [hs] at hval; cases c.val <;> simp at hval
    · rw [Finset.mem_singleton] at hl; rwa [hl] at hval
  have hno : σ a.var ≠ a.val → σ b.var ≠ b.val → σ y = false := fun hna hnb => by
    obtain ⟨l, hl, hval⟩ := h3; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl; exact absurd hval hna; exact absurd hval hnb; exact hval
  cases hsa : (σ a.var == a.val) <;> cases hsb : (σ b.var == b.val) <;> simp only [beq_eq_false_iff_ne,
    ne_eq, beq_iff_eq] at hsa hsb <;> first | simp [hno hsa hsb] | simp [h12 a h1 hsa] | simp [h12 b h2 hsb]
private theorem parsChain_base {n m k : ℕ} (i : Fin m) (t : ℕ) {l : List (Lit (parsVars n m k))} (hl : l.length ≤ 3) :
    parsChain n m k i t l = insert l.toFinset (unusedAuxClauses n m k i t) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp only [List.length_cons] at hl; omega)
  all_goals (rw [parsChain]; simp [List.toFinset_cons, List.toFinset_nil]; try rfl)
private theorem fillChainAux_base {n m k : ℕ} (i : Fin m) (t : ℕ) {l : List (Lit (parsVars n m k))}
    (σ : Fin (parsVars n m k) → Bool) (hl : l.length ≤ 3) : fillChainAux n m k i t l σ = σ := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    [rw [fillChainAux]; rw [fillChainAux]; rw [fillChainAux]; rw [fillChainAux];
      (simp only [List.length_cons] at hl; omega)]
private theorem fillChainAux_outside (n m k : ℕ) (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))) (σ : Fin (parsVars n m k) → Bool) (z : Fin (parsVars n m k)),
      l.length = len → (∀ u : Fin k, t ≤ u.val → z ≠ parsAuxVar n m k i u) → fillChainAux n m k i t l σ z = σ z := by
  intro len; induction len using Nat.strong_induction_on with | _ len ih =>
  intro t l σ z hlen hz; by_cases hl3 : l.length ≤ 3; rw [fillChainAux_base i t σ hl3]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
  simp only [List.length_cons] at hlen; rw [fillChainAux]; split_ifs with ht
  · rw [ih (rest.length + 3) (by omega) (t + 1) _ _ z (by simp) (fun u hu => hz u (by omega))]
    exact Function.update_of_ne (hz ⟨t, ht⟩ (le_refl _)) _ _
  · rfl
private theorem parsChain_kcnf {n m k : ℕ} (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))), l.length = len → IsKCNF 3 (parsChain n m k i t l) := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l hlen
    by_cases hl3 : l.length ≤ 3
    · rw [parsChain_base i t hl3]; intro C hC; rw [Finset.mem_insert] at hC
      rcases hC with rfl | hC; exact (List.toFinset_card_le l).trans hl3
      unfold unusedAuxClauses at hC; rw [Finset.mem_image] at hC; obtain ⟨u, _, rfl⟩ := hC; simp
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
      simp only [List.length_cons] at hlen; rw [parsChain]; split_ifs with ht
      · intro C hC; simp only [Finset.mem_insert] at hC; rcases hC with rfl | rfl | rfl | hC
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · exact (Finset.card_insert_le _ _).trans (by
            have := Finset.card_insert_le b ({⟨parsAuxVar n m k i ⟨t, ht⟩, false⟩} : Clause _)
            rw [Finset.card_singleton] at this; omega)
        · exact ih (rest.length + 3) (by omega) (t + 1) _ (by simp) C hC
      · intro C hC; rw [Finset.mem_singleton] at hC; subst hC; simp
private theorem parsChain_unique {n m k : ℕ} (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))) (σ₁ σ₂ : Fin (parsVars n m k) → Bool),
      l.length = len → t + l.length ≤ k → (∀ x ∈ l, σ₁ x.var = σ₂ x.var) →
      cnfHolds σ₁ (parsChain n m k i t l) → cnfHolds σ₂ (parsChain n m k i t l) →
      ∀ u : Fin k, t ≤ u.val → σ₁ (parsAuxVar n m k i u) = σ₂ (parsAuxVar n m k i u) := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l σ₁ σ₂ hll hlen hagree h1 h2 u hu
    by_cases hl3 : l.length ≤ 3
    · rw [parsChain_base i t hl3] at h1 h2
      have hm : ({⟨parsAuxVar n m k i u, false⟩} : Clause _) ∈ unusedAuxClauses n m k i t :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      obtain ⟨l₁, hl₁, hv₁⟩ := h1 _ (Finset.mem_insert_of_mem hm)
      obtain ⟨l₂, hl₂, hv₂⟩ := h2 _ (Finset.mem_insert_of_mem hm)
      rw [Finset.mem_singleton] at hl₁ hl₂; subst hl₁ hl₂; exact hv₁.trans hv₂.symm
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
      simp only [List.length_cons] at hll hlen; have ht : t < k := (by omega)
      rw [parsChain] at h1 h2; simp only [ht, ↓reduceDIte] at h1 h2; let yv := parsAuxVar n m k i ⟨t, ht⟩
      have hy_eq : σ₁ yv = σ₂ yv := by
        rw [lit_eval_eq_or σ₁ a b yv (h1 _ (Finset.mem_insert_self _ _))
            (h1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            (h1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
          lit_eval_eq_or σ₂ a b yv (h2 _ (Finset.mem_insert_self _ _))
            (h2 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            (h2 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
          hagree a (by simp), hagree b (by simp)]
      rcases eq_or_lt_of_le hu with htu | htu
      · rw [show u = ⟨t, ht⟩ from Fin.ext htu.symm]; exact hy_eq
      · refine ih (rest.length + 3) (by omega) (t + 1) _ σ₁ σ₂ (by simp) (by simp; omega) (fun x hx => ?_)
          (fun C hC => h1 C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC))))
          (fun C hC => h2 C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)))) u
            (by omega)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy_eq
        · exact hagree x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
private theorem parsChain_sound {n m k : ℕ} (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))) (σ : Fin (parsVars n m k) → Bool),
      l.length = len → t + l.length ≤ k → cnfHolds σ (parsChain n m k i t l) → listHolds σ l := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l σ hll hlen hc; by_cases hl3 : l.length ≤ 3
    · rw [parsChain_base i t hl3] at hc; obtain ⟨x, hx, hxv⟩ := hc l.toFinset (Finset.mem_insert_self _ _)
      exact ⟨x, List.mem_toFinset.mp hx, hxv⟩
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
      simp only [List.length_cons] at hll hlen; have ht : t < k := (by omega); rw [parsChain] at hc
      simp only [ht, ↓reduceDIte] at hc
      obtain ⟨x, hx, hxv⟩ := ih (rest.length + 3) (by omega) (t + 1) _ σ (by simp) (by simp; omega)
        fun C hC => hc C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)))
      rcases List.mem_cons.mp hx with rfl | hx
      · have hy_eq := lit_eval_eq_or σ a b (parsAuxVar n m k i ⟨t, ht⟩) (hc _ (Finset.mem_insert_self _ _))
          (hc _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          (hc _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        change σ (parsAuxVar n m k i ⟨t, ht⟩) = true at hxv
        rw [hy_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hxv
        exact hxv.elim (fun ha => ⟨a, List.mem_cons_self, ha⟩) fun hb =>
          ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
      · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), hxv⟩
private theorem parsChain_fill_iff {n m k : ℕ} (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))) (σ : Fin (parsVars n m k) → Bool),
      l.length = len → t + l.length ≤ k → (∀ x ∈ l, ∀ u : Fin k, t ≤ u.val → x.var ≠ parsAuxVar n m k i u) →
      (∀ u : Fin k, t ≤ u.val → σ (parsAuxVar n m k i u) = false) →
      (listHolds σ l ↔ cnfHolds (fillChainAux n m k i t l σ) (parsChain n m k i t l)) := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l σ hll hlen hfresh hzero
    have hun_sat : ∀ (σ' : Fin (parsVars n m k) → Bool),
        (∀ u : Fin k, t ≤ u.val → σ' (parsAuxVar n m k i u) = false) →
        cnfHolds σ' (unusedAuxClauses n m k i t) := fun σ' hz C hC => by
      unfold unusedAuxClauses at hC; rw [Finset.mem_image] at hC; obtain ⟨u, hu, rfl⟩ := hC
      rw [Finset.mem_filter] at hu; exact ⟨_, Finset.mem_singleton_self _, hz u hu.2⟩
    by_cases hl3 : l.length ≤ 3
    · rw [parsChain_base i t hl3, fillChainAux_base i t σ hl3]; constructor
      · intro hl C hC; rw [Finset.mem_insert] at hC; rcases hC with rfl | hC
        · obtain ⟨x, hx, hxv⟩ := hl; exact ⟨x, List.mem_toFinset.mpr hx, hxv⟩
        · exact hun_sat σ hzero C hC
      · intro hc; obtain ⟨x, hx, hxv⟩ := hc l.toFinset (Finset.mem_insert_self _ _)
        exact ⟨x, List.mem_toFinset.mp hx, hxv⟩
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
      simp only [List.length_cons] at hll hlen; have ht : t < k := (by omega)
      let y : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, true⟩
      let ny : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, false⟩
      let yv := (σ a.var == a.val) || (σ b.var == b.val)
      let σ' := Function.update σ (parsAuxVar n m k i ⟨t, ht⟩) yv
      let σf := fillChainAux n m k i (t + 1) (y :: c :: d :: rest) σ'
      have hfill_eq : fillChainAux n m k i t (a :: b :: c :: d :: rest) σ = σf := by
        rw [fillChainAux]; simp only [ht, ↓reduceDIte]; rfl
      have hσf_same : ∀ x ∈ a :: b :: c :: d :: rest, σf x.var = σ x.var := fun x hx => by
        dsimp only [σf]; rw [fillChainAux_outside n m k i _ (t + 1) (y :: c :: d :: rest) σ' x.var rfl
          (fun u hu => hfresh x hx u (by omega))]
        exact Function.update_of_ne (hfresh x hx ⟨t, ht⟩ (le_refl _)) _ _
      have hσf_y : σf (parsAuxVar n m k i ⟨t, ht⟩) = yv := by
        dsimp only [σf]
        rw [fillChainAux_outside n m k i _ (t + 1) (y :: c :: d :: rest) σ' (parsAuxVar n m k i ⟨t, ht⟩) rfl
          (fun u hu h => by
            obtain ⟨_, heq⟩ := Prod.mk.inj (parsAuxVar_inj h); have hv := congrArg Fin.val heq; simp at hv; omega)]
        exact Function.update_self _ _ _
      have ih_sub := ih (rest.length + 3) (by omega) (t + 1) (y :: c :: d :: rest) σ' (by simp) (by simp; omega)
        (fun x hx u hu => by
          rcases List.mem_cons.mp hx with rfl | hx
          · intro h; obtain ⟨_, heq⟩ := Prod.mk.inj (parsAuxVar_inj h)
            have hv := congrArg Fin.val heq; simp at hv; omega
          · exact hfresh x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) u (by omega))
        (fun u hu => by
          have hne : parsAuxVar n m k i u ≠ parsAuxVar n m k i ⟨t, ht⟩ := fun h => by
            obtain ⟨_, heq⟩ := Prod.mk.inj (parsAuxVar_inj h); have hv := congrArg Fin.val heq; simp at hv; omega
          dsimp only [σ']; rw [Function.update_of_ne hne]; exact hzero u (by omega))
      have hlist_eq : listHolds σ (a :: b :: c :: d :: rest) ↔ listHolds σ' (y :: c :: d :: rest) := by
        have hy_σ' : σ' (parsAuxVar n m k i ⟨t, ht⟩) = yv := Function.update_self _ _ _
        have hrest_σ' : ∀ x ∈ c :: d :: rest, σ' x.var = σ x.var := fun x hx =>
          Function.update_of_ne (hfresh x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ⟨t, ht⟩ (le_refl _)) _ _
        refine ⟨fun ⟨x, hx, hxv⟩ => ?_, fun ⟨x, hx, hxv⟩ => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨y, List.mem_cons_self, by change σ' _ = true; rw [hy_σ']; simp [yv, hxv]⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨y, List.mem_cons_self, by change σ' _ = true; rw [hy_σ']; simp [yv, hxv]⟩
            · exact ⟨x, List.mem_cons_of_mem _ hx, (hrest_σ' x hx).trans hxv⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · change σ' _ = true at hxv; rw [hy_σ'] at hxv; simp only [yv, Bool.or_eq_true, beq_iff_eq] at hxv
            exact hxv.elim (fun ha => ⟨a, List.mem_cons_self, ha⟩) fun hb =>
              ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
          · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), (hrest_σ' x hx).symm.trans hxv⟩
      have ht12 : ∀ x ∈ [a, b], x ∈ a :: b :: c :: d :: rest → clauseHolds σf {negLit x, y} := fun x hxm hx => by
        by_cases hsat : σ x.var = x.val
        · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by
            change σf _ = true; rw [hσf_y]
            rcases (by simpa using hxm : x = a ∨ x = b) with rfl | rfl <;> simp [yv, hsat]⟩
        · refine ⟨negLit x, Finset.mem_insert_self _ _, ?_⟩; change σf x.var = !x.val; rw [hσf_same x hx]
          cases hv : x.val <;> cases hs : σ x.var <;> first | exact absurd (hs.trans hv.symm) hsat | rfl
      have ht1 := ht12 a (by simp) List.mem_cons_self
      have ht2 := ht12 b (by simp) (List.mem_cons_of_mem _ List.mem_cons_self)
      have ht3 : clauseHolds σf {a, b, ny} := by
        by_cases ha : σ a.var = a.val; exact ⟨a, Finset.mem_insert_self _ _, (hσf_same a List.mem_cons_self).trans ha⟩
        by_cases hb : σ b.var = b.val
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            (hσf_same b (List.mem_cons_of_mem _ List.mem_cons_self)).trans hb⟩
        · exact ⟨ny, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            by change σf _ = false; rw [hσf_y]; simp [yv, ha, hb]⟩
      rw [hfill_eq]; constructor
      · intro hl C hC; rw [parsChain] at hC; simp only [ht, ↓reduceDIte, Finset.mem_insert] at hC
        rcases hC with rfl | rfl | rfl | hC; exact ht1; exact ht2; exact ht3; exact (ih_sub.mp (hlist_eq.mp hl)) C hC
      · intro hc; rw [parsChain] at hc; simp only [ht, ↓reduceDIte] at hc
        exact hlist_eq.mpr (ih_sub.mpr fun C hC =>
          hc C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC))))
/-- Parsimonious `k`-CNF `→` `3`-CNF reduction (`parsCNF k φ`) on `n + m * k` variables. -/
def parsCNF {n : ℕ} (k : ℕ) (φ : CNF n) : CNF (parsVars n (clauseList φ).length k) :=
  let cs := clauseList φ
  (Finset.univ : Finset (Fin cs.length)).biUnion fun i =>
    parsChain n cs.length k i 0 ((cs[i.val]).sort.map (parsLiftLit cs.length k))
private theorem parsChain_vars_subset {n m k : ℕ} (i : Fin m) :
    ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))), l.length = len →
      ∀ (C : Clause (parsVars n m k)), C ∈ parsChain n m k i t l →
      ∀ x ∈ C, (∃ y ∈ l, x.var = y.var) ∨ ∃ u : Fin k, x.var = parsAuxVar n m k i u := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l hll C hC x hx
    have hun : ∀ D ∈ unusedAuxClauses n m k i t, ∀ z ∈ D, ∃ u : Fin k, z.var = parsAuxVar n m k i u :=
      fun D hD z hz => by
        unfold unusedAuxClauses at hD; rw [Finset.mem_image] at hD; obtain ⟨u, _, rfl⟩ := hD
        rw [Finset.mem_singleton] at hz; subst hz; exact ⟨u, rfl⟩
    by_cases hl3 : l.length ≤ 3
    · rw [parsChain_base i t hl3, Finset.mem_insert] at hC; rcases hC with rfl | hC
      · exact Or.inl ⟨x, List.mem_toFinset.mp hx, rfl⟩
      · exact Or.inr (hun C hC x hx)
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (exfalso; simp at hl3; done)
      simp only [List.length_cons] at hll; rw [parsChain] at hC; split_ifs at hC with ht
      · simp only [Finset.mem_insert] at hC; rcases hC with rfl | rfl | rfl | hC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with h1 | h2
          · exact Or.inl ⟨a, List.mem_cons_self, h1 ▸ (rfl : (negLit a).var = a.var)⟩
          · exact Or.inr ⟨⟨t, ht⟩, congrArg Lit.var h2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with h1 | h2
          · exact Or.inl ⟨b, by simp, h1 ▸ (rfl : (negLit b).var = b.var)⟩
          · exact Or.inr ⟨⟨t, ht⟩, congrArg Lit.var h2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with h1 | h2 | h3
          · exact Or.inl ⟨a, List.mem_cons_self, congrArg Lit.var h1⟩
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, congrArg Lit.var h2⟩
          · exact Or.inr ⟨⟨t, ht⟩, congrArg Lit.var h3⟩
        · rcases ih (rest.length + 3) (by omega) (t + 1) _ (by simp) C hC x hx with ⟨y, hy, hxy⟩ | haux
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr ⟨⟨t, ht⟩, hxy⟩
            · exact Or.inl ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hxy⟩
          · exact Or.inr haux
      · rw [Finset.mem_singleton] at hC; subst hC; cases hx
/-- Every clause of `parsCNF k φ` has width at most `3`. -/
theorem parsCNF_kcnf {n k : ℕ} (φ : CNF n) : IsKCNF 3 (parsCNF k φ) := by
  intro C hC; unfold parsCNF at hC; rw [Finset.mem_biUnion] at hC
  obtain ⟨i, _, hCi⟩ := hC; exact parsChain_kcnf i _ 0 _ rfl C hCi
private def parsEmbed {n : ℕ} (m k : ℕ) (σ : Fin n → Bool) : Fin (parsVars n m k) → Bool :=
  fun v => if h : v.val < n then σ ⟨v.val, h⟩ else false

private def parsChainFill {n k : ℕ} (φ : CNF n) (σ : Fin n → Bool) (i : Fin (clauseList φ).length) :
    Fin (parsVars n (clauseList φ).length k) → Bool :=
  let cs := clauseList φ
  fillChainAux n cs.length k i 0 (cs[i.val].sort.map (parsLiftLit cs.length k)) (parsEmbed cs.length k σ)

private def parsExtFn {n k : ℕ} (φ : CNF n) (σ : Fin n → Bool)
    (z : Fin (parsVars n (clauseList φ).length k)) : Bool :=
  if h : z.val < n then σ ⟨z.val, h⟩
  else if hk : 0 < k then
    parsChainFill φ σ ⟨(z.val - n) / k, Nat.div_lt_of_lt_mul (by
      have h0 : z.val < n + (clauseList φ).length * k := z.isLt
      have hlt : z.val < n + k * (clauseList φ).length := lt_of_lt_of_eq h0 (by rw [Nat.mul_comm])
      omega)⟩ z
  else false

private theorem parsExtFn_orig {n k : ℕ} (φ : CNF n) (σ : Fin n → Bool) (v : Fin n) :
    parsExtFn φ σ (parsOrigVar (clauseList φ).length k v) = σ v := by
  simp [parsExtFn, parsOrigVar, v.isLt]

private theorem parsExtFn_aux {n k : ℕ} (φ : CNF n) (σ : Fin n → Bool)
    (i : Fin (clauseList φ).length) (u : Fin k) :
    parsExtFn φ σ (parsAuxVar n (clauseList φ).length k i u) =
      parsChainFill φ σ i (parsAuxVar n (clauseList φ).length k i u) := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hnot : ¬ (parsAuxVar n (clauseList φ).length k i u).val < n := by simp [parsAuxVar_val]; omega
  have hieq : (⟨((parsAuxVar n (clauseList φ).length k i u).val - n) / k, Nat.div_lt_of_lt_mul (by
      have h0 : (parsAuxVar n (clauseList φ).length k i u).val < n + (clauseList φ).length * k :=
        (parsAuxVar n (clauseList φ).length k i u).isLt
      have hlt : (parsAuxVar n (clauseList φ).length k i u).val < n + k * (clauseList φ).length :=
        lt_of_lt_of_eq h0 (by rw [Nat.mul_comm])
      omega)⟩ : Fin (clauseList φ).length) = i :=
    Fin.ext (by
      simp only [parsAuxVar_val]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm (i.val * k) u.val,
        Nat.mul_comm i.val k, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt u.isLt, Nat.zero_add])
  dsimp only [parsExtFn]; simp only [hnot, ↓reduceDIte, hk, hieq]

private theorem parsChainFill_orig {n k : ℕ} (φ : CNF n) (σ : Fin n → Bool)
    (i : Fin (clauseList φ).length) (v : Fin n) :
    parsChainFill φ σ i (parsOrigVar (clauseList φ).length k v) = σ v := by
  dsimp only [parsChainFill]
  rw [fillChainAux_outside n (clauseList φ).length k i _ 0 _ _ _ rfl
    (fun u _ => parsOrigVar_ne_parsAuxVar v i u)]
  simp [parsEmbed, parsOrigVar, v.isLt]

private theorem parsExtFn_sat {n k : ℕ} (φ : CNF n) (hφ : IsKCNF k φ) (σ : Fin n → Bool)
    (hsat : cnfHolds σ φ) : cnfHolds (parsExtFn (k := k) φ σ) (parsCNF k φ) := by
  intro C hC; unfold parsCNF at hC; rw [Finset.mem_biUnion] at hC; rcases hC with ⟨i, _, hCi⟩
  let cs := clauseList φ; let m := cs.length
  let l := (cs[i.val].sort).map (parsLiftLit m k)
  have hl_len : 0 + l.length ≤ k := by
    simp only [zero_add, l, List.length_map, Finset.length_sort]
    exact hφ _ (mem_clauseList.mp (List.getElem_mem i.isLt))
  have hfresh : ∀ x ∈ l, ∀ u : Fin k, 0 ≤ u.val → x.var ≠ parsAuxVar n m k i u := fun x hx u _ => by
    rw [List.mem_map] at hx; rcases hx with ⟨lx, _, rfl⟩; exact parsOrigVar_ne_parsAuxVar lx.var i u
  have hzero : ∀ u : Fin k, 0 ≤ u.val → parsEmbed m k σ (parsAuxVar n m k i u) = false := fun u _ => by
    simp [parsEmbed, show ¬ (parsAuxVar n m k i u).val < n by simp [parsAuxVar_val]; omega]
  have hl_holds : listHolds (parsEmbed m k σ) l :=
    let ⟨lx, hlx, hlxv⟩ := hsat _ (mem_clauseList.mp (List.getElem_mem i.isLt))
    ⟨parsLiftLit m k lx, List.mem_map.mpr ⟨lx, (Finset.mem_sort _).mpr hlx, rfl⟩,
      by simpa [parsEmbed, parsLiftLit, parsOrigVar, lx.var.isLt] using hlxv⟩
  rcases (parsChain_fill_iff i _ 0 l (parsEmbed m k σ) rfl hl_len hfresh hzero).mp hl_holds C hCi with
    ⟨x, hx, hxv⟩
  refine ⟨x, hx, ?_⟩
  rcases parsChain_vars_subset i _ 0 l rfl C hCi x hx with ⟨y, hy, hxy⟩ | ⟨u, hu⟩
  · rcases List.mem_map.mp hy with ⟨ly, _, rfl⟩
    rw [hxy] at hxv ⊢; dsimp only [parsLiftLit] at hxv ⊢
    rw [parsExtFn_orig]
    change parsChainFill φ σ i (parsOrigVar m k ly.var) = x.val at hxv
    rwa [parsChainFill_orig] at hxv
  · rw [hu, parsExtFn_aux]; change parsChainFill φ σ i (parsAuxVar n m k i u) = x.val; rwa [← hu]

private theorem parsCNF_inv_sat {n k : ℕ} (φ : CNF n) (hφ : IsKCNF k φ)
    (σ' : Fin (parsVars n (clauseList φ).length k) → Bool) (hsat : cnfHolds σ' (parsCNF k φ)) :
    cnfHolds (fun v => σ' (parsOrigVar (clauseList φ).length k v)) φ := by
  intro C hC
  rcases List.mem_iff_getElem.mp (mem_clauseList.mpr hC) with ⟨k0, hk0, hCk⟩
  let cs := clauseList φ; let i : Fin cs.length := ⟨k0, hk0⟩
  have hl_len : 0 + ((cs[i.val].sort).map (parsLiftLit cs.length k)).length ≤ k := by
    simp only [zero_add, List.length_map, Finset.length_sort]
    exact hφ _ (mem_clauseList.mp (List.getElem_mem hk0))
  have hsub : cnfHolds σ' (parsChain n cs.length k i 0 ((cs[i.val].sort).map (parsLiftLit cs.length k))) :=
    fun D hD => hsat D (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hD⟩)
  rcases parsChain_sound i _ 0 _ σ' rfl hl_len hsub with ⟨x, hx, hxv⟩
  rcases List.mem_map.mp hx with ⟨lx, hlx, rfl⟩
  rw [← hCk]; exact ⟨lx, (Finset.mem_sort _).mp hlx, hxv⟩

/-- **Exact `#d-SAT ≃ #3-SAT` Bijection (`parsCNF_equiv`):** `sat(φ) ≃ sat(parsCNF k φ)`. -/
def parsCNF_equiv {n k : ℕ} (φ : CNF n) (hφ : IsKCNF k φ) : { σ : Fin n → Bool // cnfHolds σ φ } ≃
      { σ' : Fin (parsVars n (clauseList φ).length k) → Bool // cnfHolds σ' (parsCNF k φ) } where
  toFun σ := ⟨parsExtFn φ σ.1, parsExtFn_sat φ hφ σ.1 σ.2⟩
  invFun σ' := ⟨fun v => σ'.1 (parsOrigVar (clauseList φ).length k v), parsCNF_inv_sat φ hφ σ'.1 σ'.2⟩
  left_inv σ := Subtype.ext (funext (parsExtFn_orig φ σ.1))
  right_inv σ' := Subtype.ext (funext fun z => by
    by_cases hz : z.val < n
    · rw [show z = parsOrigVar (clauseList φ).length k ⟨z.val, hz⟩ from Fin.ext rfl]
      exact parsExtFn_orig φ _ ⟨z.val, hz⟩
    · have hnot : ¬ parsVars n (clauseList φ).length k ≤ z.val := not_le.mpr z.isLt
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; simp [parsVars] at hnot; omega
      let cs := clauseList φ; let m := cs.length
      let i : Fin m := ⟨(z.val - n) / k, Nat.div_lt_of_lt_mul (by
        have h0 : z.val < n + m * k := z.isLt
        have hlt : z.val < n + k * m := lt_of_lt_of_eq h0 (by rw [Nat.mul_comm])
        omega)⟩
      let u : Fin k := ⟨(z.val - n) % k, Nat.mod_lt _ hk⟩
      have hzu : z = parsAuxVar n m k i u := Fin.ext (by
        simp only [parsAuxVar_val, i, u]; have hdm := Nat.div_add_mod (z.val - n) k; rw [mul_comm] at hdm; omega)
      rw [hzu]
      let σ0 : Fin n → Bool := fun v => σ'.1 (parsOrigVar m k v)
      have hext_all : cnfHolds (parsExtFn (k := k) φ σ0) (parsCNF k φ) :=
        parsExtFn_sat φ hφ σ0 (parsCNF_inv_sat φ hφ σ'.1 σ'.2)
      let l := (cs[i.val].sort).map (parsLiftLit m k)
      have hl_len : 0 + l.length ≤ k := by
        simp only [zero_add, l, List.length_map, Finset.length_sort]
        exact hφ _ (mem_clauseList.mp (List.getElem_mem i.isLt))
      have hagree : ∀ x ∈ l, (parsExtFn (k := k) φ σ0) x.var = σ'.1 x.var := fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨lx, _, rfl⟩; exact parsExtFn_orig φ σ0 lx.var
      exact parsChain_unique i _ 0 l (parsExtFn (k := k) φ σ0) σ'.1 rfl hl_len hagree
        (fun D hD => hext_all D (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hD⟩))
        (fun D hD => σ'.2 D (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hD⟩)) u (Nat.zero_le _))
/-- Exact count equality `satCountCNF φ = satCountCNF (parsCNF k φ)` when `IsKCNF k φ`. -/
theorem satCountCNF_parsCNF {n k : ℕ} (φ : CNF n) (hφ : IsKCNF k φ) : satCountCNF φ = satCountCNF (parsCNF k φ) := by
  unfold satCountCNF
  let e1 : { σ : Fin n → Bool // σ ∈ (Finset.univ : Finset (Fin n → Bool)).filter (cnfHolds · φ) } ≃
      { σ : Fin n → Bool // cnfHolds σ φ } :=
    ⟨fun ⟨σ, h⟩ => ⟨σ, (Finset.mem_filter.mp h).2⟩, fun ⟨σ, h⟩ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
  let e2 : { σ' : Fin (parsVars n (clauseList φ).length k) → Bool // cnfHolds σ' (parsCNF k φ) } ≃
      { σ' // σ' ∈ (Finset.univ : Finset (Fin (parsVars n (clauseList φ).length k) → Bool)).filter
          (cnfHolds · (parsCNF k φ)) } :=
    ⟨fun ⟨σ', h⟩ => ⟨σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
        fun ⟨σ', h⟩ => ⟨σ', (Finset.mem_filter.mp h).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr ((e1.trans (parsCNF_equiv φ hφ)).trans e2)
/-- Convert a width-`≤ 3` `Clause N` (`N > 0`) into a non-empty list of exact `Clause3 N` entries. -/
def clauseToClause3List {N : ℕ} (hN : 0 < N) (C : Clause N) : ThreeCNF N :=
  match C.sort with
  | [] => let z : Fin N := ⟨0, hN⟩; [((z, false), (z, false), (z, false)), ((z, true), (z, true), (z, true))]
  | [a] => [((a.var, a.val), (a.var, a.val), (a.var, a.val))]
  | [a, b] => [((a.var, a.val), (b.var, b.val), (b.var, b.val))]
  | a :: b :: c :: _ => [((a.var, a.val), (b.var, b.val), (c.var, c.val))]
private theorem evalClause3List_iff {N : ℕ} (hN : 0 < N) (C : Clause N) (hC : C.card ≤ 3) (σ : Fin N → Bool) :
    ((clauseToClause3List hN C).all fun c => evalClause3 c σ) = true ↔ clauseHolds σ C := by
  have hsort_len : C.sort.length ≤ 3 := by simpa [Finset.length_sort] using hC
  cases hs : C.sort with
  | nil =>
      have hC_empty : C = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
        have hm := (Finset.mem_sort (· ≤ ·)).mpr hl; rw [hs] at hm; cases hm
      dsimp only [clauseToClause3List]; rw [hs]; subst hC_empty
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        evalClause3, evalLit3, Bool.or_self, beq_iff_eq]
      exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), fun ⟨_, hl, _⟩ => (by cases hl)⟩
  | cons a rest =>
    cases rest with
    | nil =>
      dsimp only [clauseToClause3List]; rw [hs]
      simp only [List.all_cons, List.all_nil, Bool.and_true, evalClause3, evalLit3, Bool.or_self, beq_iff_eq]
      exact ⟨fun ha => ⟨a, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), ha⟩, fun ⟨l, hl, hlval⟩ => by
        have hm := (Finset.mem_sort (· ≤ ·)).mpr hl; rw [hs, List.mem_singleton] at hm; rwa [hm] at hlval⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        dsimp only [clauseToClause3List]; rw [hs]
        simp only [List.all_cons, List.all_nil, Bool.and_true, evalClause3, evalLit3, Bool.or_assoc,
          Bool.or_self, Bool.or_eq_true, beq_iff_eq]
        exact ⟨by rintro (ha | hb)
                  · exact ⟨a, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), ha⟩
                  · exact ⟨b, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), hb⟩,
          fun ⟨l, hl, hlval⟩ => by
            have hm := (Finset.mem_sort (· ≤ ·)).mpr hl; rw [hs, List.mem_cons, List.mem_singleton] at hm
            rcases hm with rfl | rfl <;> simp [hlval]⟩
      | cons c rest3 =>
        have hlen0 : rest3 = [] := by
          rw [hs] at hsort_len; simp only [List.length_cons] at hsort_len
          cases rest3 with | nil => rfl | cons _ _ => simp only [List.length_cons] at hsort_len; omega
        subst hlen0; dsimp only [clauseToClause3List]; rw [hs]
        simp only [List.all_cons, List.all_nil, Bool.and_true, evalClause3, evalLit3, Bool.or_eq_true, beq_iff_eq]
        exact ⟨by rintro ((ha | hb) | hc)
                  · exact ⟨a, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), ha⟩
                  · exact ⟨b, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), hb⟩
                  · exact ⟨c, (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp), hc⟩,
          fun ⟨l, hl, hlval⟩ => by
            have hm := (Finset.mem_sort (· ≤ ·)).mpr hl; rw [hs] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> simp [hlval]⟩
/-- Parsimonious conversion from any `3`-CNF `ψ : CNF N` to `Val79CountingReductionCore.ThreeSATInst`. -/
def cnf3ToThreeSATInst {N : ℕ} (ψ : CNF N) : ThreeSATInst :=
  if hN : 0 < N then ⟨N, (clauseList ψ).flatMap (clauseToClause3List hN)⟩
  else
    let z : Fin 1 := 0
    if ∅ ∈ ψ then ⟨1, [((z, false), (z, false), (z, false)), ((z, true), (z, true), (z, true))]⟩
    else ⟨1, [((z, true), (z, true), (z, true))]⟩
/-- Exact count equality `satCountCNF ψ = probThreeSAT (cnf3ToThreeSATInst ψ)` for `3`-CNFs. -/
theorem satCountCNF_eq_probThreeSAT {N : ℕ} (ψ : CNF N) (h3 : IsKCNF 3 ψ) :
    satCountCNF ψ = probThreeSAT (cnf3ToThreeSATInst ψ) := by
  by_cases hN : 0 < N
  · rw [show cnf3ToThreeSATInst ψ = ⟨N, (clauseList ψ).flatMap (clauseToClause3List hN)⟩ by
      dsimp only [cnf3ToThreeSATInst]; simp [hN], probThreeSAT]
    dsimp only [satCount3]; rw [satCountCNF_eq_filter_allAssignments]; refine congrArg List.length ?_
    refine List.filter_congr fun σ _ => Bool.eq_iff_iff.mpr ?_; rw [evalThreeCNF, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun hsat c hc => let ⟨C, hCm, hcc⟩ := List.mem_flatMap.mp hc; List.all_eq_true.mp
        ((evalClause3List_iff hN C (h3 C (mem_clauseList.mp hCm)) σ).mpr (hsat C (mem_clauseList.mp hCm))) c hcc,
      fun hall C hC => (evalClause3List_iff hN C (h3 C hC) σ).mp
        (List.all_eq_true.mpr fun c hc => hall c (List.mem_flatMap.mpr ⟨C, mem_clauseList.mpr hC, hc⟩))⟩
  · have hN0 : N = 0 := (by omega); subst hN0; by_cases hempty : ∅ ∈ ψ
    · rw [show cnf3ToThreeSATInst ψ =
        ⟨1, [((0, false), (0, false), (0, false)), ((0, true), (0, true), (0, true))]⟩ by
          dsimp only [cnf3ToThreeSATInst]; simp [hempty], probThreeSAT]
      refine (show satCountCNF ψ = 0 by
        unfold satCountCNF; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ hsat; obtain ⟨l, hl, _⟩ := hsat ∅ hempty; cases hl).trans (Eq.symm (by
        rw [satCount3_eq_zero_iff]; intro a; cases ha : a 0 <;> simp [evalThreeCNF, evalClause3, evalLit3, ha]))
    · rw [show cnf3ToThreeSATInst ψ = ⟨1, [(((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true))]⟩ by
        dsimp only [cnf3ToThreeSATInst]; simp [hempty], probThreeSAT]
      have hψ_empty : ψ = ∅ := Finset.eq_empty_of_forall_notMem fun C hC => by
        by_cases hc0 : C = ∅; exact hempty (hc0 ▸ hC)
        obtain ⟨l, _⟩ := Finset.nonempty_iff_ne_empty.mpr hc0; exact absurd l.var.isLt (Nat.not_lt_zero _)
      subst hψ_empty
      have h1_l : satCountCNF (∅ : CNF 0) = 1 := by
        unfold satCountCNF; rw [show (Finset.univ : Finset (Fin 0 → Bool)).filter (fun σ => cnfHolds σ ∅) =
          Finset.univ by ext σ; simp [cnfHolds], Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      exact h1_l.trans (by decide)
private theorem parsChain_card_le {n m k : ℕ} (i : Fin m) : ∀ (len t : ℕ) (l : List (Lit (parsVars n m k))),
        l.length = len → (parsChain n m k i t l).card ≤ 3 * (k - t) + k + 1 := by
  intro len; induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro t l hll
    have hun_le : (unusedAuxClauses n m k i t).card ≤ k :=
        (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
    match l with
    | [] | [_] | [_, _] | [_, _, _] => rw [parsChain]; exact (Finset.card_insert_le _ _).trans (by omega)
    | a :: b :: c :: d :: rest =>
        simp only [List.length_cons] at hll; rw [parsChain]; split_ifs with ht
        · let y : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, true⟩
          let ny : Lit (parsVars n m k) := ⟨parsAuxVar n m k i ⟨t, ht⟩, false⟩
          let restC := parsChain n m k i (t + 1) (y :: c :: d :: rest)
          have ih' := ih (rest.length + 3) (by omega) (t + 1) (y :: c :: d :: rest) (by simp only [List.length_cons])
          have hc1 := Finset.card_insert_le {negLit a, y} (insert {negLit b, y} (insert {a, b, ny} restC))
          have hc2 := Finset.card_insert_le {negLit b, y} (insert {a, b, ny} restC)
          have hc3 := Finset.card_insert_le {a, b, ny} restC; dsimp only [restC] at hc1 hc2 hc3 ih'
          change (insert {negLit a, y} (insert {negLit b, y} (insert {a, b,
                      ny} (parsChain n m k i (t + 1) (y :: c :: d :: rest))))).card ≤ 3 * (k - t) + k + 1; omega
        · rw [Finset.card_singleton]; omega
/-- Linear size bound `parsCNF_size_le` in `φ.card * k + n`. -/
theorem parsCNF_vars_and_size_le {n k : ℕ} (φ : CNF n) : parsVars n (clauseList φ).length k ≤ n + φ.card * k ∧
    (parsCNF k φ).card ≤ (clauseList φ).length * (4 * k + 1) := by
  have hlen : (clauseList φ).length = φ.card := length_clauseList φ
  refine ⟨by unfold parsVars; rw [hlen], (Finset.card_biUnion_le).trans ?_⟩
  refine (Finset.sum_le_sum fun i _ =>
    (parsChain_card_le i _ 0 _ rfl).trans (show 3 * (k - 0) + k + 1 ≤ 4 * k + 1 by omega)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
/-! ### Part 1D: IPZ-Tight Counting Sparsification & `#3-SAT → Sparse #3-SAT` -/
open PNP.IPZSparsificationLemmaBounds (ipzThresholds ipzFuel ipzClauseConst
  ipzSparsify ipz_sparsify_leaf ipz_sparsify_length)
private def unitFalseClauses {n : ℕ} (B : Clause n) : CNF n :=
  B.image fun l => ({negLit l} : Clause n)
private theorem cnfHolds_unitFalseClauses_iff {n : ℕ} (σ : Fin n → Bool) (B : Clause n) :
    cnfHolds σ (unitFalseClauses B) ↔ ∀ l ∈ B, σ l.var ≠ l.val := by
  unfold unitFalseClauses
  simp only [cnfHolds, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; constructor
  · intro h l hl hbad
    obtain ⟨x, hx, hxv⟩ := h l hl; rw [Finset.mem_singleton] at hx; subst hx
    simp only [negLit] at hxv; rw [hbad] at hxv; cases l.val <;> simp at hxv
  · intro h l hl
    refine ⟨negLit l, Finset.mem_singleton_self _, ?_⟩; have hne := h l hl
    simp only [negLit]; cases hv : l.val <;> cases hs : σ l.var <;> simp_all
private theorem unitFalseClauses_kcnf {n k : ℕ} (hk : 1 ≤ k) (B : Clause n) : IsKCNF k (unitFalseClauses B) := by
  intro C hC; unfold unitFalseClauses at hC; rw [Finset.mem_image] at hC
  obtain ⟨l, _, rfl⟩ := hC; simpa [Finset.card_singleton] using hk
private theorem unitFalseClauses_card_le {n : ℕ} (B : Clause n) : (unitFalseClauses B).card ≤ 2 * n := by
  unfold unitFalseClauses; refine Finset.card_image_le.trans ?_
  have hle : B.card ≤ (Finset.univ : Finset (Lit n)).card := Finset.card_le_univ B
  have hcard : (Finset.univ : Finset (Lit n)).card = 2 * n := by
    let e : Lit n ≃ Fin n × Bool :=
      ⟨fun l => (l.var, l.val), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  omega
/-- Auxiliary disjoint-branching recursion tracking `F` identically to `ipzSparsify`. -/
def countSparsifyPairAux {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) : ℕ → CNF n → Clause n → List (CNF n)
  | 0, F, B => [F ∪ unitFalseClauses B]
  | fuel + 1, F, B =>
      match select θ k F with
      | none => [F ∪ unitFalseClauses B]
      | some (c, H) =>
          countSparsifyPairAux θ k fuel (heartStep F H) B ++ countSparsifyPairAux θ k fuel (petalStep F c H) (B ∪ H)
/-- IPZ-tight disjoint counting sparsification of `φ`. -/
noncomputable def countSparsifyIPZ (k d : ℕ) {n : ℕ} (φ : CNF n) : List (CNF n) :=
  countSparsifyPairAux (ipzThresholds k d) k (ipzFuel k d n) (reduce φ) ∅
private theorem satCountCNF_pair_branch {n : ℕ} (F : CNF n) (B : Clause n) (c : ℕ) (H : Clause n) :
    satCountCNF (F ∪ unitFalseClauses B) = satCountCNF (heartStep F H ∪ unitFalseClauses B) +
      satCountCNF (petalStep F c H ∪ unitFalseClauses (B ∪ H)) := by
  have h_and : ∀ (σ : Fin n → Bool) (X Y : CNF n), cnfHolds σ (X ∪ Y) ↔ cnfHolds σ X ∧ cnfHolds σ Y := fun σ X Y =>
    ⟨fun h => ⟨fun C hC => h C (Finset.mem_union_left _ hC), fun C hC => h C (Finset.mem_union_right _ hC)⟩,
     fun ⟨hX, hY⟩ C hC => (Finset.mem_union.mp hC).elim (hX C) (hY C)⟩
  have h1 : ∀ σ, cnfHolds σ (heartStep F H ∪ unitFalseClauses B) ↔
      cnfHolds σ (F ∪ unitFalseClauses B) ∧ clauseHolds σ H := fun σ => by
    rw [h_and, h_and, cnfHolds_heartStep_iff]; tauto
  have h2 : ∀ σ, cnfHolds σ (petalStep F c H ∪ unitFalseClauses (B ∪ H)) ↔
      cnfHolds σ (F ∪ unitFalseClauses B) ∧ ¬ clauseHolds σ H := fun σ => by
    rw [h_and, h_and, cnfHolds_unitFalseClauses_iff, cnfHolds_unitFalseClauses_iff]; constructor
    · rintro ⟨hP, hBH⟩
      refine ⟨⟨fun E hE => by
        by_cases hPE : ∃ P ∈ petals F c H, P ⊂ E
        · obtain ⟨P, hP', hsub⟩ := hPE; exact clauseHolds_mono hsub.subset (hP P (mem_petalStep.mpr (Or.inl hP')))
        · exact hP E (mem_petalStep.mpr (Or.inr ⟨hE, fun P hP' hlt => hPE ⟨P, hP', hlt⟩⟩)),
        fun l hl => hBH l (Finset.mem_union_left _ hl)⟩,
          fun ⟨l, hlH, hlval⟩ => hBH l (Finset.mem_union_right _ hlH) hlval⟩
    · rintro ⟨⟨hF, hB⟩, hHneg⟩; refine ⟨fun E hE => ?_, fun l hl => ?_⟩
      · rcases mem_petalStep.mp hE with hP | ⟨hEF, _⟩
        · obtain ⟨C, hC, rfl⟩ := mem_petals.mp hP; obtain ⟨l, hlC, hlval⟩ := hF C (flowerClauses_subset F c H hC)
          exact ⟨l, Finset.mem_sdiff.mpr ⟨hlC, fun hlH => hHneg ⟨l, hlH, hlval⟩⟩, hlval⟩
        · exact hF E hEF
      · rcases Finset.mem_union.mp hl with hlB | hlH
        · exact hB l hlB
        · exact fun heq => hHneg ⟨l, hlH, heq⟩
  unfold satCountCNF
  rw [show Finset.univ.filter (fun σ => cnfHolds σ (F ∪ unitFalseClauses B)) =
      (Finset.univ.filter fun σ => cnfHolds σ (heartStep F H ∪ unitFalseClauses B)) ∪
      (Finset.univ.filter fun σ => cnfHolds σ (petalStep F c H ∪ unitFalseClauses (B ∪ H))) by
        ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2]
        by_cases hH : clauseHolds σ H <;> simp [hH],
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun σ ha hb =>
      ((h2 σ).mp (Finset.mem_filter.mp hb).2).2 ((h1 σ).mp (Finset.mem_filter.mp ha).2).2)]
private theorem satCountCNF_countSparsifyPairAux {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (F : CNF n) (B : Clause n),
      satCountCNF (F ∪ unitFalseClauses B) = ((countSparsifyPairAux θ k fuel F B).map satCountCNF).sum
  | 0, F, B => by simp [countSparsifyPairAux]
  | fuel + 1, F, B => by
      dsimp only [countSparsifyPairAux]; cases hsel : select θ k F with
      | none => simp
      | some p =>
          simp only [List.map_append, List.sum_append]
          rw [satCountCNF_pair_branch F B p.1 p.2, satCountCNF_countSparsifyPairAux θ k fuel (heartStep F p.2) B,
            satCountCNF_countSparsifyPairAux θ k fuel (petalStep F p.1 p.2) (B ∪ p.2)]
private theorem countSparsifyPairAux_length {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) : ∀ (fuel : ℕ) (F : CNF n) (B : Clause n),
      (countSparsifyPairAux θ k fuel F B).length = (sparsifyAux θ k fuel F).length
  | 0, _, _ => rfl
  | fuel + 1, F, B => by
      dsimp only [countSparsifyPairAux, sparsifyAux]; cases select θ k F with
      | none => rfl
      | some p =>
          simp only [List.length_append]
          rw [countSparsifyPairAux_length θ k fuel (heartStep F p.2) B,
            countSparsifyPairAux_length θ k fuel (petalStep F p.1 p.2) (B ∪ p.2)]
private theorem countSparsifyPairAux_mem {n : ℕ} (θ : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (F : CNF n) (B : Clause n) (ψ : CNF n),
      ψ ∈ countSparsifyPairAux θ k fuel F B →
        ∃ F' ∈ sparsifyAux θ k fuel F, ∃ B' : Clause n, ψ = F' ∪ unitFalseClauses B'
  | 0, F, B, ψ, hψ =>
      by rw [countSparsifyPairAux, List.mem_singleton] at hψ; exact ⟨F, List.mem_singleton_self _, B, hψ⟩
  | fuel + 1, F, B, ψ, hψ => by
      dsimp only [countSparsifyPairAux] at hψ; cases hsel : select θ k F with
      | none => simp only [hsel, List.mem_singleton] at hψ; exact ⟨F, by simp [sparsifyAux, hsel], B, hψ⟩
      | some p =>
          simp only [hsel, List.mem_append] at hψ; rcases hψ with hψ | hψ
          · obtain ⟨F', hF', B', rfl⟩ := countSparsifyPairAux_mem θ k fuel (heartStep F p.2) B ψ hψ
            exact ⟨F', by simp [sparsifyAux, hsel, hF'], B', rfl⟩
          · obtain ⟨F', hF', B', rfl⟩ := countSparsifyPairAux_mem θ k fuel (petalStep F p.1 p.2) (B ∪ p.2) ψ hψ
            exact ⟨F', by simp [sparsifyAux, hsel, hF'], B', rfl⟩
/-- **Exact IPZ Counting Sparsification Theorem (`countSparsifyIPZ_spec`):**
for `1 ≤ k`, `1 ≤ d`, and `IsKCNF k φ`, `countSparsifyIPZ k d φ` produces at most `2^{n/d}` leaves,
each a `k`-CNF with at most `(ipzClauseConst k d + 2) * n + 1` clauses, whose `satCountCNF` sum
equals `satCountCNF φ`. -/
theorem countSparsifyIPZ_spec {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {φ : CNF n} (hφ : IsKCNF k φ) :
    (countSparsifyIPZ k d φ).length ^ d ≤ 2 ^ n ∧
    (∀ ψ ∈ countSparsifyIPZ k d φ, IsKCNF k ψ ∧ ψ.card ≤ (ipzClauseConst k d + 2) * n + 1) ∧
    satCountCNF φ = ((countSparsifyIPZ k d φ).map satCountCNF).sum := by
  refine ⟨?_, ?_, ?_⟩
  · unfold countSparsifyIPZ; rw [countSparsifyPairAux_length]; exact ipz_sparsify_length k d hd φ hφ
  · intro ψ hψ; obtain ⟨F', hF', B', rfl⟩ := countSparsifyPairAux_mem _ _ _ _ _ ψ hψ
    obtain ⟨hFk, hFc⟩ := ipz_sparsify_leaf k d φ hφ F' hF'
    refine ⟨fun C hC => (Finset.mem_union.mp hC).elim (hFk C) (unitFalseClauses_kcnf hk B' C), ?_⟩
    have hu := Finset.card_union_le F' (unitFalseClauses B'); have hb := unitFalseClauses_card_le B'
    exact hu.trans ((Nat.add_le_add hFc hb).trans (by rw [Nat.add_mul]; omega))
  · have hred : satCountCNF φ = satCountCNF (reduce φ ∪ unitFalseClauses (∅ : Clause n)) := by
      have hu : unitFalseClauses (∅ : Clause n) = ∅ := by simp [unitFalseClauses]
      rw [hu, Finset.union_empty]; unfold satCountCNF
      exact congrArg Finset.card (Finset.filter_congr fun σ _ => (reduce_holds_iff σ φ).symm)
    exact hred.trans (satCountCNF_countSparsifyPairAux _ _ _ _ _)
/-- Convert a `Val79CountingReductionCore.ThreeCNF n` to `IPZSparsificationCore.CNF n`. -/
def threeCNFToCNF {n : ℕ} (Φ : ThreeCNF n) : CNF n :=
  (Φ.map fun c => ({⟨c.1.1, c.1.2⟩, ⟨c.2.1.1, c.2.1.2⟩, ⟨c.2.2.1, c.2.2.2⟩} : Clause n)).toFinset
/-- `threeCNFToCNF Φ` is always a `3`-CNF. -/
theorem threeCNFToCNF_kcnf {n : ℕ} (Φ : ThreeCNF n) : IsKCNF 3 (threeCNFToCNF Φ) := by
  intro C hC; unfold threeCNFToCNF at hC; rw [List.mem_toFinset, List.mem_map] at hC; obtain ⟨c, _, rfl⟩ := hC
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_insert_le (⟨c.2.1.1, c.2.1.2⟩ : Lit n) ({⟨c.2.2.1, c.2.2.2⟩} : Clause n)
  rw [Finset.card_singleton] at this; omega
/-- Exact count equality `satCountCNF (threeCNFToCNF Φ) = satCount3 Φ`. -/
theorem satCountCNF_threeCNFToCNF {n : ℕ} (Φ : ThreeCNF n) : satCountCNF (threeCNFToCNF Φ) = satCount3 Φ := by
  rw [satCountCNF_eq_filter_allAssignments, satCount3]; refine congrArg List.length ?_
  refine List.filter_congr fun σ _ => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq, evalThreeCNF, List.all_eq_true]; unfold cnfHolds threeCNFToCNF
  simp only [List.mem_toFinset, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h c hc => ?_, fun h c hc => ?_⟩
  · obtain ⟨l, hl, hlv⟩ := h c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [evalClause3, evalLit3, hlv]
  · have hc' := h c hc; simp only [evalClause3, evalLit3, Bool.or_eq_true, beq_iff_eq] at hc'
    rcases hc' with (h1 | h2) | h3
    · exact ⟨⟨c.1.1, c.1.2⟩, by simp, h1⟩
    · exact ⟨⟨c.2.1.1, c.2.1.2⟩, by simp, h2⟩
    · exact ⟨⟨c.2.2.1, c.2.2.2⟩, by simp, h3⟩
/-- Clause-count constant `2 * (ipzClauseConst 3 (max d 1) + 2) + 2` for sparsified `#3-SAT`. -/
def sparseThreeConst (d : ℕ) : ℕ := 2 * (ipzClauseConst 3 (max d 1) + 2) + 2
private theorem length_cnf3ToThreeSATInst_le {N : ℕ} (ψ : CNF N) :
    (cnf3ToThreeSATInst ψ).2.length ≤ 2 * ψ.card + 2 ∧ (cnf3ToThreeSATInst ψ).1 ≤ N + 1 := by
  by_cases hN : 0 < N
  · rw [show cnf3ToThreeSATInst ψ = ⟨N, (clauseList ψ).flatMap (clauseToClause3List hN)⟩ by
      dsimp only [cnf3ToThreeSATInst]; simp [hN]]
    have hsm := List.sum_le_length_nsmul ((clauseList ψ).map fun C => (clauseToClause3List hN C).length) 2
      (fun k hk => by obtain ⟨C, _, rfl⟩ := List.mem_map.mp hk; dsimp only [clauseToClause3List]; split <;> simp)
    rw [List.length_map, length_clauseList] at hsm; dsimp only; rw [List.length_flatMap]
    simp only [smul_eq_mul] at hsm; exact ⟨by omega, by omega⟩
  · have hN0 : N = 0 := (by omega); subst hN0; dsimp only [cnf3ToThreeSATInst]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl 0))]
    by_cases hmem : (∅ : Clause 0) ∈ ψ
    · rw [ite_eq_left_iff.mpr fun h => absurd hmem h]; simp only [List.length_cons, List.length_nil]; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmem]; simp only [List.length_cons, List.length_nil]; omega
private theorem sparseThree_mul_bound {n d c : ℕ} (hcard : c ≤ (ipzClauseConst 3 (max d 1) + 2) * n + 1) :
    2 * c + 2 ≤ sparseThreeConst d * (n + 1) := by
  have h1 : 2 * c + 2 ≤ 2 * ((ipzClauseConst 3 (max d 1) + 2) * n + 1) + 2 := by omega
  refine h1.trans ?_; dsimp only [sparseThreeConst]
  rw [Nat.add_mul (2 * (ipzClauseConst 3 (max d 1) + 2)) 2, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
  omega
private theorem cnf3ToThreeSATInst_sparse_bound {n d : ℕ} {ψ : CNF n}
    (hcard : ψ.card ≤ (ipzClauseConst 3 (max d 1) + 2) * n + 1) :
    (cnf3ToThreeSATInst ψ).2.length ≤ sparseThreeConst d * ((cnf3ToThreeSATInst ψ).1 + 1) := by
  have hlen := length_cnf3ToThreeSATInst_le ψ
  by_cases hN : 0 < n
  · have h1 : (cnf3ToThreeSATInst ψ).1 = n := by dsimp only [cnf3ToThreeSATInst]; simp [hN]
    exact hlen.1.trans ((sparseThree_mul_bound hcard).trans_eq
      (congrArg (fun t => sparseThreeConst d * (t + 1)) h1.symm))
  · have hn0 : n = 0 := by omega
    have hcard0 : ψ.card ≤ 1 := by simpa [hn0] using hcard
    have hge : 6 ≤ sparseThreeConst d := by unfold sparseThreeConst; omega
    have hlen1 : (cnf3ToThreeSATInst ψ).2.length ≤ 4 := by omega
    have hpos : 1 ≤ (cnf3ToThreeSATInst ψ).1 + 1 := Nat.succ_pos _
    exact hlen1.trans (Nat.le_trans (by omega) (Nat.mul_le_mul hge hpos))
private noncomputable def sparseThreeLeaves (d : ℕ) (x : ThreeSATInst) :
    List { y : ThreeSATInst // y.2.length ≤ sparseThreeConst d * (y.1 + 1) } :=
  (countSparsifyIPZ 3 (max d 1) (threeCNFToCNF x.2)).attach.map fun ψ =>
    ⟨cnf3ToThreeSATInst ψ.1, cnf3ToThreeSATInst_sparse_bound
      ((countSparsifyIPZ_spec (n := x.1) (k := 3) (d := max d 1)
        (by omega) (le_max_right _ _) (threeCNFToCNF_kcnf x.2)).2.1 ψ.1 ψ.2).2⟩
private theorem sparseThreeLeaves_count_le (d : ℕ) (hd : 1 ≤ d) (x : ThreeSATInst) :
    (sparseThreeLeaves d x).length ^ d ≤ 1 * 2 ^ x.1 := by
  unfold sparseThreeLeaves; rw [List.length_map, List.length_attach, one_mul]
  simpa [Nat.max_eq_left hd] using (countSparsifyIPZ_spec (n := x.1) (k := 3) (d := d)
    (by omega) hd (threeCNFToCNF_kcnf x.2)).1
private theorem sparseThreeLeaves_param_le (d : ℕ) (x : ThreeSATInst)
    {y : { y : ThreeSATInst // y.2.length ≤ sparseThreeConst d * (y.1 + 1) }}
    (hy : y ∈ sparseThreeLeaves d x) : y.1.1 ≤ 1 * (x.1 + 1) := by
  unfold sparseThreeLeaves at hy; rw [List.mem_map] at hy; obtain ⟨ψ, _, rfl⟩ := hy
  rw [one_mul]; exact (length_cnf3ToThreeSATInst_le ψ.1).2
private theorem sparseThreeLeaves_size_le (d : ℕ) (x : ThreeSATInst)
    {y : { y : ThreeSATInst // y.2.length ≤ sparseThreeConst d * (y.1 + 1) }} (hy : y ∈ sparseThreeLeaves d x) :
    threeSATSize y.1 + 1 ≤ (sparseThreeConst d + 3) * (threeSATSize x + 1) ^ 1 := by
  unfold sparseThreeLeaves at hy; rw [List.mem_map] at hy; obtain ⟨ψ, _, rfl⟩ := hy
  have hlen := length_cnf3ToThreeSATInst_le ψ.1
  have hspec := (countSparsifyIPZ_spec (n := x.1) (k := 3) (d := max d 1)
    (by omega) (le_max_right _ _) (threeCNFToCNF_kcnf x.2)).2.1 ψ.1 ψ.2
  dsimp only [threeSATSize]; rw [pow_one]
  have h1 : (cnf3ToThreeSATInst ψ.1).2.length ≤ sparseThreeConst d * (x.1 + 1) :=
    hlen.1.trans (sparseThree_mul_bound hspec.2)
  have h2 : (cnf3ToThreeSATInst ψ.1).1 ≤ x.1 + 1 := hlen.2
  have h3 : (cnf3ToThreeSATInst ψ.1).1 + (cnf3ToThreeSATInst ψ.1).2.length + 1 ≤
      (x.1 + 1) + sparseThreeConst d * (x.1 + 1) + 1 := by omega
  have h4 : (x.1 + 1) + sparseThreeConst d * (x.1 + 1) + 1 ≤ (sparseThreeConst d + 3) * (x.1 + 1) := by
    rw [Nat.add_mul (sparseThreeConst d) 3]; omega
  exact h3.trans (h4.trans (Nat.mul_le_mul_left _ (by omega)))
/-- **Counting Sparsification SERF:** `#3-SAT` reduces to `sharpSparseThreeSAT (sparseThreeConst d)`. -/
noncomputable def sharpThreeSAT_to_sparse_serf :
    CountingSERF sharpThreeSAT (fun d => sharpSparseThreeSAT (sparseThreeConst d)) where
  red d x := sparseThreeLeaves d x; eval d x o := ((sparseThreeLeaves d x).map o).sum
  local_eval d x o₁ o₂ heq := congrArg List.sum (List.map_congr_left heq)
  correct d x := by
    rcases x with ⟨nx, ψx⟩
    have hsp := countSparsifyIPZ_spec (n := nx) (k := 3) (d := max d 1)
      (by omega) (le_max_right _ _) (threeCNFToCNF_kcnf ψx)
    change ((sparseThreeLeaves d ⟨nx, ψx⟩).map (sharpSparseThreeSAT (sparseThreeConst d)).count).sum =
      probThreeSAT ⟨nx, ψx⟩
    dsimp only [probThreeSAT]; rw [← satCountCNF_threeCNFToCNF ψx, hsp.2.2]
    dsimp only [sparseThreeLeaves, sharpSparseThreeSAT]; rw [List.map_map]
    refine congrArg List.sum ((List.map_congr_left fun ψ _ =>
      (satCountCNF_eq_probThreeSAT ψ.1 (hsp.2.1 ψ.1 ψ.2).1).symm).trans (by simp))
  count_le d hd := ⟨1, fun x => sparseThreeLeaves_count_le d hd x⟩; blowup _ := 1
  param_le d x _ hy := sparseThreeLeaves_param_le d x hy
  size_le d := ⟨sparseThreeConst d + 3, 1, fun x _ hy => sparseThreeLeaves_size_le d x hy⟩
/-- Under `#ETH`, linear-clause `#3-SAT` (`sharpSparseThreeSAT C`) has no `2^{o(n)}` algorithm. -/
theorem exists_not_countSubExp_sparseThreeSAT_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M) :
    ∃ C : ℕ, ¬ CountSubExp M (sharpSparseThreeSAT C) := by
  by_contra hall; push Not at hall
  exact heth (countSubExp_of_countingSERF sharpThreeSAT_to_sparse_serf hsp (fun d _ => hall _))
/-! ## Section 2: Binary-Weight Gadget, Grid Interpolation, & `#2-SAT`/`#IS`/`Perm` Hardness -/
/-! ### Part 2A: Double-and-Add Binary-Weight Simple-Graph Gadget (`weightGadget`) -/
/-- Empty simple graph on `0` vertices (`countIndSet = 1`). -/
def emptySimpleGraph0 : SimpleGraphSpec 0 where
  adj u _ := u.elim0; symm u _ := u.elim0; irrefl u := u.elim0
/-- Attach new vertex `Fin.last n` adjacent exactly to `{ u | p u = true }`. -/
def addStarVertex {n : ℕ} (G : SimpleGraphSpec n) (p : Fin n → Bool) : SimpleGraphSpec (n + 1) where
  adj u v := if hu : u.val < n then if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else p ⟨u.val, hu⟩
    else if hv : v.val < n then p ⟨v.val, hv⟩ else false
  symm u v := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n <;> simp [hu, hv]; exact G.symm _ _
  irrefl u := by by_cases hu : u.val < n <;> simp [hu]; exact G.irrefl _
/-- Disjoint isolated vertex addition (`2 * countIndSet G`). -/
def addIsoVertex {n : ℕ} (G : SimpleGraphSpec n) : SimpleGraphSpec (n + 1) := addStarVertex G (fun _ => false)
/-- Universal apex vertex addition (`countIndSet G + 1`). -/
def coneSimpleGraph {n : ℕ} (G : SimpleGraphSpec n) : SimpleGraphSpec (n + 1) := addStarVertex G (fun _ => true)
/-- `countIndSet emptySimpleGraph0 = 1`. -/
theorem countIndSet_emptySimpleGraph0 : countIndSet emptySimpleGraph0 = 1 := by decide
private theorem liftFinset_injective (n : ℕ) :
    Function.Injective (fun S : Finset (Fin n) => S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
  intro S₁ S₂ h; ext v; have hm := congrArg (Fin.castSucc v ∈ ·) h
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hm
  have h1 : (∃ a ∈ S₁, Fin.castSucc a = Fin.castSucc v) ↔ v ∈ S₁ :=
    ⟨fun ⟨a, ha, he⟩ => Fin.castSucc_injective n he ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
  have h2 : (∃ a ∈ S₂, Fin.castSucc a = Fin.castSucc v) ↔ v ∈ S₂ :=
    ⟨fun ⟨a, ha, he⟩ => Fin.castSucc_injective n he ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
  exact iff_of_eq (by rw [← h1, ← h2, hm])
private def restrictStarFinset {n : ℕ} (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => Fin.castSucc x ∈ T
private theorem sum_allIndSets_addStarVertex {n : ℕ} (G : SimpleGraphSpec n) (p : Fin n → Bool)
    (w : Finset (Fin n) → ℕ) : (∑ T ∈ allIndSets (addStarVertex G p), w (restrictStarFinset T)) =
      ∑ S ∈ allIndSets G, w S * (if ∀ x ∈ S, p x = false then 2 else 1) := by
  let emb : Fin n → Fin (n + 1) := Fin.castSucc; let top : Fin (n + 1) := Fin.last n
  let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun S => S.map ⟨emb, Fin.castSucc_injective n⟩
  have hlast_not_lift : ∀ S, top ∉ lift S := fun S hm => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm; have hv := congrArg Fin.val ha; simp [emb, top] at hv; omega
  have hres_lift : ∀ S, restrictStarFinset (lift S) = S := fun S => by
    ext x; simp only [restrictStarFinset, lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, he⟩ => Fin.castSucc_injective n he ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  have hres_ins : ∀ S, restrictStarFinset (insert top (lift S)) = S := fun S => by
    ext x; simp only [restrictStarFinset, lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun h => h.elim (fun h0 => absurd (by simpa [top] using congrArg Fin.val h0) (by omega))
        fun ⟨a, ha, he⟩ => Fin.castSucc_injective n he ▸ ha,
      fun hx => Or.inr ⟨x, hx, rfl⟩⟩
  have h_is_lift : ∀ S, IsIndSet (addStarVertex G p) (lift S) ↔ IsIndSet G S := fun S =>
    ⟨fun h u hu v hv => (by
       simpa [addStarVertex, emb, u.isLt, v.isLt] using
         h (emb u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (emb v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)),
     fun h u hu v hv => (by
       obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
       simpa [addStarVertex, emb, a.isLt, b.isLt] using h a ha b hb)⟩
  have h_is_ins : ∀ S, IsIndSet (addStarVertex G p) (insert top (lift S)) ↔
      IsIndSet G S ∧ ∀ x ∈ S, p x = false := fun S =>
    ⟨fun h => ⟨(h_is_lift S).mp (isIndSet_subset (Finset.subset_insert _ _) h), fun x hx => by
       simpa [addStarVertex, emb, top, x.isLt] using h (emb x)
         (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩)) top (Finset.mem_insert_self _ _)⟩,
     fun ⟨hS, hp⟩ u hu v hv => by
       rw [Finset.mem_insert] at hu hv; rcases hu with rfl | hu <;> rcases hv with rfl | hv
       · exact (addStarVertex G p).irrefl top
       · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv; simpa [addStarVertex, emb, top, b.isLt] using hp b hb
       · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu; simpa [addStarVertex, emb, top, a.isLt] using hp a ha
       · exact (h_is_lift S).mpr hS u hu v hv⟩
  let G0 := (allIndSets G).image lift
  let G1 := ((allIndSets G).filter fun S => ∀ x ∈ S, p x = false).image (fun S => insert top (lift S))
  have hpart : allIndSets (addStarVertex G p) = G0 ∪ G1 := by
    ext T; simp only [allIndSets, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      G0, G1]; constructor
    · intro hT; let S := restrictStarFinset T
      have hT_res : ∀ x ∈ S, emb x ∈ T := fun x hx => (Finset.mem_filter.mp hx).2
      have hS : IsIndSet G S := (h_is_lift S).mp (isIndSet_subset (fun z hz => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz; exact hT_res a ha) hT)
      have heq_sub : ∀ z : Fin (n + 1), z ∈ lift S ↔ z ∈ T ∧ z ≠ top := fun z => by
        rw [Finset.mem_map]; by_cases hzn : z.val < n
        · let a : Fin n := ⟨z.val, hzn⟩; have haz : emb a = z := Fin.ext rfl
          have hne : z ≠ top := fun h => by have hv := congrArg Fin.val h; simp [top] at hv; omega
          exact ⟨fun ⟨x, hx, he⟩ => ⟨he ▸ hT_res x hx, hne⟩, fun ⟨hzT, _⟩ => ⟨a, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by change emb a ∈ T; rw [haz]; exact hzT⟩, haz⟩⟩
        · have hzt : z = top := Fin.ext (by have := z.isLt; simp [top]; omega); subst hzt
          exact ⟨fun ⟨_, _, ha⟩ => absurd (by simpa [emb, top] using congrArg Fin.val ha) (by omega),
            fun ⟨_, hne⟩ => absurd rfl hne⟩
      by_cases htop : top ∈ T
      · right; refine ⟨S, ⟨hS, fun x hx => ((h_is_ins S).mp (isIndSet_subset (fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz; exact htop; exact ((heq_sub z).mp hz).1) hT)).2 x hx⟩, ?_⟩
        ext z; rw [Finset.mem_insert, heq_sub z]; by_cases hzt : z = top <;> simp [hzt, htop]
      · left; refine ⟨S, hS, ?_⟩; ext z; rw [heq_sub z]
        exact ⟨fun ⟨hzT, _⟩ => hzT, fun hzT => ⟨hzT, fun h => htop (h ▸ hzT)⟩⟩
    · rintro (⟨S, hS, rfl⟩ | ⟨S, ⟨hS, hp⟩, rfl⟩); exact (h_is_lift S).mpr hS; exact (h_is_ins S).mpr ⟨hS, hp⟩
  have hdisj : Disjoint G0 G1 := Finset.disjoint_left.mpr fun T h0 h1 => by
    obtain ⟨S0, _, rfl⟩ := Finset.mem_image.mp h0; obtain ⟨S1, _, heq⟩ := Finset.mem_image.mp h1
    exact hlast_not_lift S0 (heq ▸ Finset.mem_insert_self _ _)
  have hlift_inj := liftFinset_injective n
  have hins_inj : Function.Injective (fun S : Finset (Fin n) => insert top (lift S)) := fun S₁ S₂ h =>
    hlift_inj (by have he := congrArg (·.erase top) h
                  rwa [Finset.erase_insert (hlast_not_lift S₁), Finset.erase_insert (hlast_not_lift S₂)] at he)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hlift_inj h),
    Finset.sum_image (fun _ _ _ _ h => hins_inj h),
    Finset.sum_congr rfl (fun S _ => by rw [hres_lift S]),
    show (∑ S ∈ (allIndSets G).filter (fun S => ∀ x ∈ S, p x = false),
        w (restrictStarFinset (insert top (lift S)))) =
        ∑ S ∈ allIndSets G, (if ∀ x ∈ S, p x = false then w S else 0) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp [hres_ins S],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by split_ifs <;> omega
/-- `countIndSet (addIsoVertex G) = 2 * countIndSet G`. -/
theorem countIndSet_addIsoVertex {n : ℕ} (G : SimpleGraphSpec n) :
    countIndSet (addIsoVertex G) = 2 * countIndSet G := by
  have h := sum_allIndSets_addStarVertex G (fun _ => false) (fun _ => 1)
  change (∑ _ ∈ allIndSets (addIsoVertex G), 1) = _ at h; rw [Finset.sum_const, smul_eq_mul, mul_one] at h
  have hr : (∑ S ∈ allIndSets G, (1 : ℕ) * (if ∀ x ∈ S, (false : Bool) = false then 2 else 1)) =
      2 * (allIndSets G).card := by
    have h2 : ∀ S ∈ allIndSets G, (1 : ℕ) * (if ∀ x ∈ S, (false : Bool) = false then 2 else 1) = 2 := fun _ _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hr] at h; unfold countIndSet; exact h
/-- `countIndSet (coneSimpleGraph G) = countIndSet G + 1`. -/
theorem countIndSet_coneSimpleGraph {n : ℕ} (G : SimpleGraphSpec n) :
    countIndSet (coneSimpleGraph G) = countIndSet G + 1 := by
  have h := sum_allIndSets_addStarVertex G (fun _ => true) (fun _ => 1)
  change (∑ _ ∈ allIndSets (coneSimpleGraph G), 1) = _ at h; rw [Finset.sum_const, smul_eq_mul, mul_one] at h
  have hempty : ∅ ∈ allIndSets G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  have hr : (∑ S ∈ allIndSets G, (1 : ℕ) * (if ∀ x ∈ S, (true : Bool) = false then 2 else 1)) =
      (allIndSets G).card + 1 := by
    have h1 : ∀ S ∈ allIndSets G, (1 : ℕ) * (if ∀ x ∈ S, (true : Bool) = false then 2 else 1) =
        1 + (if S = ∅ then 1 else 0) := fun S _ => by
      by_cases he : S = ∅; · subst he; simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he; simp only [he, ↓reduceIte, add_zero, one_mul]
        exact ite_eq_right_iff.mpr fun hp => absurd (hp x hx) (by decide)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp [hempty]
  rw [hr] at h; unfold countIndSet; exact h
/-- Double-and-add binary-weight simple graph gadget over `Fin N` (`1 ≤ w ≤ fuel`). -/
def weightGadgetAux : ℕ → ℕ → (N : ℕ) × SimpleGraphSpec N
  | 0, _ | _ + 1, 0 | _ + 1, 1 => ⟨0, emptySimpleGraph0⟩
  | fuel + 1, w + 2 =>
      let r := weightGadgetAux fuel ((w + 2) / 2)
      if (w + 2) % 2 = 0 then ⟨r.1 + 1, addIsoVertex r.2⟩
      else ⟨r.1 + 2, coneSimpleGraph (addIsoVertex r.2)⟩
/-- Double-and-add gadget `weightGadget w` with `≤ 2 * Nat.log2 w` vertices and `countIndSet = w`. -/
def weightGadget (w : ℕ) : (N : ℕ) × SimpleGraphSpec N := weightGadgetAux w w
private theorem weightGadgetAux_even {fuel w : ℕ} (heven : (w + 2) % 2 = 0) : weightGadgetAux (fuel + 1) (w + 2) =
      ⟨(weightGadgetAux fuel ((w + 2) / 2)).1 + 1, addIsoVertex (weightGadgetAux fuel ((w + 2) / 2)).2⟩ := by
  simp [weightGadgetAux, heven]
private theorem weightGadgetAux_odd {fuel w : ℕ} (hodd : (w + 2) % 2 ≠ 0) : weightGadgetAux (fuel + 1) (w + 2) =
      ⟨(weightGadgetAux fuel ((w + 2) / 2)).1 + 2,
          coneSimpleGraph (addIsoVertex (weightGadgetAux fuel ((w + 2) / 2)).2)⟩ := by
  rw [weightGadgetAux]; split_ifs with h; exact absurd h hodd; rfl
private theorem weightGadgetAux_spec : ∀ (fuel w : ℕ), 1 ≤ w → w ≤ fuel →
      countIndSet (weightGadgetAux fuel w).2 = w ∧ (weightGadgetAux fuel w).1 ≤ 2 * Nat.log2 w
  | 0, _, _, _ | _ + 1, 0, _, _ => by omega
  | _ + 1, 1, _, _ => by dsimp only [weightGadgetAux]; rw [countIndSet_emptySimpleGraph0]; simp
  | fuel + 1, w + 2, _, hle => by
      have ih := weightGadgetAux_spec fuel ((w + 2) / 2) (by omega) (by omega)
      have hlog : Nat.log2 (w + 2) = Nat.log2 ((w + 2) / 2) + 1 := by rw [Nat.log2_def]; simp [show 2 ≤ w + 2 by omega]
      by_cases heven : (w + 2) % 2 = 0
      · rw [weightGadgetAux_even heven]; dsimp only; rw [countIndSet_addIsoVertex, ih.1]
        refine ⟨by omega, ?_⟩; rw [hlog]; omega
      · rw [weightGadgetAux_odd heven]; dsimp only; rw [countIndSet_coneSimpleGraph, countIndSet_addIsoVertex, ih.1]
        refine ⟨by omega, ?_⟩; rw [hlog]; omega
/-- **`weightGadget_spec`:** `countIndSet (weightGadget w).2 = w` and vertices `≤ 2 * Nat.log2 w`. -/
theorem weightGadget_spec (w : ℕ) (hw : 1 ≤ w) :
    countIndSet (weightGadget w).2 = w ∧ (weightGadget w).1 ≤ 2 * Nat.log2 w :=
  weightGadgetAux_spec w w hw (le_refl w)
/-- Pure-kernel `decide` verification for `weightGadget 5` (`3` vertices, exact `countIndSet = 5`). -/
theorem weightGadget_five_decide : (weightGadget 5).1 = 3 ∧ countIndSet (weightGadget 5).2 = 5 := by decide
/-! ### Part 2B: Multi-Dimensional Rational Lagrange Grid Interpolation -/
/-- `k`-dimensional Lagrange evaluation at `(z, ..., z)` on injective nodes `pts`. -/
def evalGridRat : (k b : ℕ) → (Fin (b + 1) → ℚ) → ℚ → ((Fin k → Fin (b + 1)) → ℚ) → ℚ
  | 0, _, _, _, vals => vals Fin.elim0
  | k + 1, b, pts, z, vals =>
      let sliceVals : Fin (b + 1) → ℚ := fun i => evalGridRat k b pts z (fun v => vals (Fin.cons i v))
      ((List.range (b + 1)).map fun r => solveInterpCoeffRat pts sliceVals r * z ^ r).sum
/-- `k`-dimensional Lagrange coefficient extractor returning `c target` from `pts`. -/
def extractGridCoeffRat : (k b : ℕ) → (Fin (b + 1) → ℚ) → (Fin k → Fin (b + 1)) → ((Fin k → Fin (b + 1)) → ℚ) → ℚ
  | 0, _, _, _, vals => vals Fin.elim0
  | k + 1, b, pts, target, vals =>
      let sliceVals : Fin (b + 1) → ℚ := fun i =>
        extractGridCoeffRat k b pts (Fin.tail target) (fun v => vals (Fin.cons i v))
      solveInterpCoeffRat pts sliceVals (target 0).val
private def finConsEquiv (k b : ℕ) : (Fin (b + 1) × (Fin k → Fin (b + 1))) ≃ (Fin (k + 1) → Fin (b + 1)) where
  toFun p := Fin.cons p.1 p.2; invFun e := (e 0, Fin.tail e)
  left_inv p := by rcases p with ⟨a, c⟩; ext <;> simp
  right_inv e := Fin.cons_self_tail e
private theorem sum_finFun_succ {k b : ℕ} (f : (Fin (k + 1) → Fin (b + 1)) → ℚ) :
    (∑ e : Fin (k + 1) → Fin (b + 1), f e) = ∑ j : Fin (b + 1), ∑ e' : Fin k → Fin (b + 1), f (Fin.cons j e') := by
  rw [← Fintype.sum_equiv (finConsEquiv k b) (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl), Fintype.sum_prod_type]
private theorem list_range_sum_eq_fin_sum {m : ℕ} (f : ℕ → ℚ) : ((List.range m).map f).sum = ∑ r : Fin m, f r.val := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih,
          Fin.sum_univ_castSucc]; simp
private theorem sum_grid_slice {k b : ℕ} (pts : Fin (b + 1) → ℚ)
    (c : (Fin (k + 1) → Fin (b + 1)) → ℚ) (vals : (Fin (k + 1) → Fin (b + 1)) → ℚ)
    (hvals : ∀ w : Fin (k + 1) → Fin (b + 1),
      vals w = ∑ e : Fin (k + 1) → Fin (b + 1), c e * ∏ g : Fin (k + 1), (pts (w g)) ^ (e g).val)
    (i : Fin (b + 1)) (v : Fin k → Fin (b + 1)) :
    vals (Fin.cons i v) = ∑ e' : Fin k → Fin (b + 1),
      (∑ j : Fin (b + 1), c (Fin.cons j e') * (pts i) ^ j.val) * ∏ g : Fin k, (pts (v g)) ^ (e' g).val := by
  rw [hvals (Fin.cons i v), sum_finFun_succ, Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← mul_assoc]
/-- **`evalGridRat_eq`:** recovers `∑ e, c e * ∏ g, z ^ (e g)` from grid evaluations at `pts`. -/
theorem evalGridRat_eq : ∀ (k b : ℕ) (pts : Fin (b + 1) → ℚ) (_hpts : Function.Injective pts) (z : ℚ)
      (c : (Fin k → Fin (b + 1)) → ℚ) (vals : (Fin k → Fin (b + 1)) → ℚ), (∀ w : Fin k → Fin (b + 1),
        vals w = ∑ e : Fin k → Fin (b + 1), c e * ∏ g : Fin k, (pts (w g)) ^ (e g).val) →
      evalGridRat k b pts z vals = ∑ e : Fin k → Fin (b + 1), c e * ∏ g : Fin k, z ^ (e g).val
  | 0, _, _, _, _, _, vals, hvals => by dsimp only [evalGridRat]; rw [hvals Fin.elim0, Fintype.sum_unique]; simp
  | k + 1, b, pts, hpts, z, c, vals, hvals => by
      dsimp only [evalGridRat]
      let sliceVals : Fin (b + 1) → ℚ := fun i => evalGridRat k b pts z (fun v => vals (Fin.cons i v))
      let sliceC : Fin (b + 1) → ℚ :=
          fun j => ∑ e' : Fin k → Fin (b + 1), c (Fin.cons j e') * ∏ g : Fin k, z ^ (e' g).val
      have hslice : ∀ i : Fin (b + 1), sliceVals i = ∑ j : Fin (b + 1), sliceC j * (pts i) ^ j.val := fun i => by
        have ih := evalGridRat_eq k b pts hpts z (fun e' => ∑ j : Fin (b + 1), c (Fin.cons j e') * (pts i) ^ j.val)
          (fun v => vals (Fin.cons i v)) (sum_grid_slice pts c vals hvals i)
        dsimp only [sliceVals]; rw [ih]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [sliceC]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e' _ => by
          rw [mul_right_comm]
      rw [list_range_sum_eq_fin_sum]
      have hrw : ∀ r : Fin (b + 1), solveInterpCoeffRat pts sliceVals r.val * z ^ r.val = sliceC r * z ^ r.val :=
        fun r => by rw [solveInterpCoeffRat_eq hpts hslice r]
      rw [Finset.sum_congr rfl (fun r _ => hrw r), sum_finFun_succ]
      refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [sliceC]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc, mul_comm (∏ g, z ^ (e' g).val) (z ^ j.val)]
/-- **`extractGridCoeffRat_eq`:** extracts `c target` from grid evaluations on `pts`. -/
theorem extractGridCoeffRat_eq : ∀ (k b : ℕ) (pts : Fin (b + 1) → ℚ) (_hpts : Function.Injective pts)
      (target : Fin k → Fin (b + 1)) (c vals : (Fin k → Fin (b + 1)) → ℚ), (∀ w : Fin k → Fin (b + 1),
        vals w = ∑ e : Fin k → Fin (b + 1), c e * ∏ g : Fin k, (pts (w g)) ^ (e g).val) →
      extractGridCoeffRat k b pts target vals = c target
  | 0, _, _, _, _, c, vals, hvals => by
      dsimp only [extractGridCoeffRat]; rw [hvals Fin.elim0, Fintype.sum_unique]
      simp only [Fin.prod_univ_zero, mul_one]; exact congrArg c (Subsingleton.elim _ _)
  | k + 1, b, pts, hpts, target, c, vals, hvals => by
      dsimp only [extractGridCoeffRat]
      let sliceVals : Fin (b + 1) → ℚ := fun i =>
        extractGridCoeffRat k b pts (Fin.tail target) (fun v => vals (Fin.cons i v))
      have hslice : ∀ i : Fin (b + 1),
          sliceVals i = ∑ j : Fin (b + 1), c (Fin.cons j (Fin.tail target)) * (pts i) ^ j.val :=
        fun i => extractGridCoeffRat_eq k b pts hpts (Fin.tail target)
          (fun e' => ∑ j : Fin (b + 1), c (Fin.cons j e') * (pts i) ^ j.val)
          (fun v => vals (Fin.cons i v)) (sum_grid_slice pts c vals hvals i)
      simpa only [Fin.cons_self_tail] using solveInterpCoeffRat_eq hpts hslice (target 0)
/-! ### Part 2C: Bucketed `#ETH` Hardness for `#2-SAT`, `#IS`, `#VC`, and `{0,1}`-Permanent -/
/-- Parameterized `#2-SAT` counting problem. -/
def sharpTwoSAT : CountParamProblem where
  Inst := TwoSATInst; param x := x.1; size x := twoSATSize x; count x := probTwoSAT x
/-- Sparse `#2-SAT` with at most `C * (n + 1)` clauses. -/
def sharpSparseTwoSAT (C : ℕ) : CountParamProblem where
  Inst := { x : TwoSATInst // x.2.length ≤ C * (x.1 + 1) }
  param x := x.1.1; size x := twoSATSize x.1; count x := probTwoSAT x.1
/-- Parameterized `#IS` (`#INDEPENDENT-SET`) counting problem. -/
def sharpIndSet : CountParamProblem where
  Inst := GraphInst; param x := x.1; size x := graphSize x; count x := probIndSet x
/-- Parameterized `#VC` (`#VERTEX-COVER`) counting problem. -/
def sharpVertexCover : CountParamProblem where
  Inst := GraphInst; param x := x.1; size x := graphSize x; count x := probVertexCover x
/-- Parameterized `{0,1}`-Permanent (`#01-PERM`) counting problem. -/
def sharpPerm01 : CountParamProblem where
  Inst := Matrix01Inst; param x := x.1; size x := matrix01Size x; count x := probPerm01 x
/-- Constructive enumeration of all grid index vectors `Fin k → Fin (b + 1)`. -/
def allFinFuns : (k b : ℕ) → List (Fin k → Fin (b + 1))
  | 0, _ => [Fin.elim0]
  | k + 1, b => (List.finRange (b + 1)).flatMap fun a => (allFinFuns k b).map fun f => Fin.cons a f
private theorem length_allFinFuns (k b : ℕ) : (allFinFuns k b).length = (b + 1) ^ k := by
  induction k with
  | zero => simp [allFinFuns]
  | succ k ih =>
      have hc : ∀ (xs : List (Fin (b + 1))) (c : ℕ), (xs.map fun _ => c).sum = xs.length * c := fun xs c => by
        induction xs with
        | nil => simp
        | cons _ t iht => rw [List.map_cons, List.sum_cons, iht, List.length_cons, Nat.succ_mul, Nat.add_comm]
      rw [allFinFuns, List.length_flatMap]; simp_rw [List.length_map, ih]; rw [hc, List.length_finRange, pow_succ']
private theorem mem_allFinFuns : ∀ (k b : ℕ) (f : Fin k → Fin (b + 1)), f ∈ allFinFuns k b
  | 0, _, f => by rw [allFinFuns, List.mem_singleton]; exact Subsingleton.elim f Fin.elim0
  | k + 1, b, f => by
      rw [allFinFuns, List.mem_flatMap]
      exact ⟨f 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail f, mem_allFinFuns k b _, Fin.cons_self_tail f⟩⟩
private theorem four_mul_le_two_pow : ∀ t : ℕ, 1 ≤ t → t * (4 * t + 1) ≤ 2 ^ (4 * t)
  | 0, _ => by omega
  | 1, _ => by decide
  | t + 2, _ => by
      have ih := four_mul_le_two_pow (t + 1) (by omega)
      have h1 : t + 2 ≤ 2 * (t + 1) := by omega
      have h2 : 4 * (t + 2) + 1 ≤ 4 * (4 * (t + 1) + 1) := by omega
      have h3 : (t + 2) * (4 * (t + 2) + 1) ≤ 16 * ((t + 1) * (4 * (t + 1) + 1)) := by
        refine (Nat.mul_le_mul h1 h2).trans ?_
        rw [Nat.mul_assoc, Nat.mul_left_comm (t + 1) 4 _, ← Nat.mul_assoc 2 4 _,
          show (2 * 4) * ((t + 1) * (4 * (t + 1) + 1)) = 8 * ((t + 1) * (4 * (t + 1) + 1)) from rfl]
        exact Nat.mul_le_mul_right _ (by decide)
      refine h3.trans ((Nat.mul_le_mul_left 16 ih).trans_eq ?_)
      rw [show 4 * (t + 2) = 4 * (t + 1) + 4 by omega, pow_add, show (2 : ℕ) ^ 4 = 16 from rfl, Nat.mul_comm]
private theorem bucket_exp_bound (C D m n : ℕ) (_hD : 1 ≤ D) (hm : m ≤ C * (n + 1)) :
    let b := 2 ^ (4 * (C * D + 1))
    ((b + 1) ^ (m / b + 1)) ^ D ≤ (2 * (b + 1) ^ D) * 2 ^ n := by
  intro b; rcases Nat.eq_zero_or_pos C with rfl | hC
  · have hm0 : m = 0 := by omega
    subst hm0; simp only [Nat.zero_div, zero_add, pow_one]
    have h2 : 1 ≤ 2 * 2 ^ n := Nat.mul_pos two_pos_nat (two_pow_pos_nat n)
    refine (Nat.mul_le_mul_left ((b + 1) ^ D) h2).trans_eq' (Nat.mul_one _) |>.trans_eq ?_
    rw [← Nat.mul_assoc, Nat.mul_comm ((b + 1) ^ D) 2]
  · set T := C * D + 1; set u := 4 * T
    have h4 := four_mul_le_two_pow T (Nat.succ_pos _)
    have hCD : C * D * (u + 1) ≤ b :=
      (Nat.mul_le_mul_right (4 * T + 1) (Nat.le_succ (C * D))).trans h4
    have hmul : C * (D * (u + 1) * (m / b)) ≤ C * (n + 1) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right (m / b) hCD).trans ((Nat.mul_div_le m b).trans hm)
    have hexp : D * (u + 1) * (m / b) ≤ n + 1 := Nat.le_of_mul_le_mul_left hmul hC
    have hbu : b + 1 ≤ 2 ^ (u + 1) := by
      change 2 ^ u + 1 ≤ 2 ^ (u + 1); rw [pow_succ', two_mul]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    have hq : ((b + 1) ^ (m / b)) ^ D ≤ 2 * 2 ^ n := by
      rw [← pow_mul, mul_comm (m / b) D]
      refine (Nat.pow_le_pow_left hbu _).trans ?_
      rw [← pow_mul, ← Nat.mul_assoc, Nat.mul_comm (u + 1) D]
      exact (Nat.pow_le_pow_right two_pos_nat hexp).trans_eq (pow_succ' 2 n)
    rw [pow_succ', mul_pow]
    refine (Nat.mul_le_mul_left ((b + 1) ^ D) hq).trans_eq ?_
    rw [← Nat.mul_assoc, Nat.mul_comm ((b + 1) ^ D) 2]
private theorem sum_grid_group {α : Type} [Fintype α] {k b : ℕ} (deg : α → Fin k → Fin (b + 1)) (pts : Fin k → ℚ) :
    (∑ a : α, ∏ s : Fin k, (pts s) ^ (deg a s).val : ℚ) =
      ∑ e : Fin k → Fin (b + 1),
        (((Finset.univ : Finset α).filter fun a => deg a = e).card : ℚ) * ∏ s : Fin k, (pts s) ^ (e s).val := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset α) deg (fun a => ∏ s : Fin k, (pts s) ^ (deg a s).val)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcon : ∑ x ∈ Finset.univ.filter (fun a => deg a = e), (∏ s : Fin k, (pts s) ^ (deg x s).val) =
      ∑ _ ∈ Finset.univ.filter (fun a => deg a = e), (∏ s : Fin k, (pts s) ^ (e s).val) :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [hcon, Finset.sum_const, nsmul_eq_mul]
private theorem satCount2_eq_card {N : ℕ} (Ψ : TwoCNF N) :
    satCount2 Ψ = Fintype.card { τ : Fin N → Bool // evalTwoCNF Ψ τ = true } := by
  unfold satCount2; have hmem := (mem_and_nodup_allAssignments N).1; have hnd := (mem_and_nodup_allAssignments N).2
  have hperm : List.Perm ((PNP.IdealProofSystem.allAssignments N).filter fun a => evalTwoCNF Ψ a)
      ((Finset.univ : Finset (Fin N → Bool)).filter fun a => evalTwoCNF Ψ a = true).toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) (Finset.nodup_toList _)]; intro a; simp [hmem a]
  rw [hperm.length_eq, Finset.length_toList, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun ⟨a, h⟩ => ⟨a, (Finset.mem_filter.mp h).2⟩,
    fun ⟨a, h⟩ => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, fun _ => rfl, fun _ => rfl⟩
/-! #### Bucketed `#3-SAT → Sparse #2-SAT` (`#ETH` Hardness for `#2-SAT`) -/
private def lit3ToNegLit2 {n m b : ℕ} (l : Lit3 n) : Lit2 (n + m * b) := (⟨l.1.val, by omega⟩, !l.2)
private def auxVarTwoSAT (n m b : ℕ) (i : Fin m) (r : Fin b) : Fin (n + m * b) :=
  ⟨n + i.val * b + r.val, by have hi := Nat.mul_le_mul_right b i.isLt; rw [Nat.succ_mul] at hi; omega⟩
private def ttPiece {n m : ℕ} (b : ℕ) (i : Fin m) (c : Clause3 n) (t : ℕ) (r : Fin b) : TwoCNF (n + m * b) :=
  let z : Lit2 (n + m * b) := (auxVarTwoSAT n m b i r, true)
  if r.val < t then [(lit3ToNegLit2 c.1, z), (lit3ToNegLit2 c.2.1, z), (lit3ToNegLit2 c.2.2, z)]
  else [(z, z)]
private def threeToTwoClause {n m : ℕ} (b : ℕ) (i : Fin m) (c : Clause3 n) (t : ℕ) : TwoCNF (n + m * b) :=
  (List.finRange b).flatMap (ttPiece b i c t)
private def threeToTwoFormula {n : ℕ} (Φ : ThreeCNF n) (b : ℕ)
    (w : Fin (Φ.length / b + 1) → Fin (b + 1)) : TwoCNF (n + Φ.length * b) :=
  (List.finRange Φ.length).flatMap fun i =>
    threeToTwoClause b i Φ[i.val] (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val
private theorem threeToTwoClause_len {n m : ℕ} (b : ℕ) (i : Fin m) (c : Clause3 n) (t : ℕ) :
    (threeToTwoClause b i c t).length ≤ 3 * b := by
  unfold threeToTwoClause; rw [List.length_flatMap]
  have hsm := List.sum_le_length_nsmul ((List.finRange b).map fun r => (ttPiece b i c t r).length) 3
    (fun k hk => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk; unfold ttPiece; split_ifs <;> simp)
  simpa [mul_comm] using hsm
private theorem threeToTwoFormula_length_le {n : ℕ} (Φ : ThreeCNF n) (b : ℕ)
    (w : Fin (Φ.length / b + 1) → Fin (b + 1)) : (threeToTwoFormula Φ b w).length ≤ 3 * Φ.length * b := by
  unfold threeToTwoFormula; rw [List.length_flatMap]
  have hsm := List.sum_le_length_nsmul ((List.finRange Φ.length).map fun i =>
      (threeToTwoClause b i Φ[i.val] (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val).length)
    (3 * b) (fun k hk => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; exact threeToTwoClause_len b _ _ _)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at hsm
  exact hsm.trans_eq (by rw [Nat.mul_left_comm, Nat.mul_assoc])
private def splitTwoSATAssign (n m b : ℕ) : (Fin (n + m * b) → Bool) ≃ ((Fin n → Bool) × (Fin m → Fin b → Bool)) where
  toFun τ := (fun v => τ ⟨v.val, by omega⟩, fun i r => τ (auxVarTwoSAT n m b i r))
  invFun p z := if hz : z.val < n then p.1 ⟨z.val, hz⟩
    else if hb : 0 < b then
      p.2 ⟨(z.val - n) / b, Nat.div_lt_of_lt_mul (by
          have hm : m * b = b * m := mul_comm m b; have hlt : z.val < n + b * m := hm ▸ z.isLt; omega)⟩
        ⟨(z.val - n) % b, Nat.mod_lt _ hb⟩
    else false
  left_inv p := funext fun z => by
    by_cases hz : z.val < n
    · simp [hz]
    · have hb : 0 < b := by
        have hzlt := z.isLt; rcases Nat.eq_zero_or_pos b with rfl | hbp
        · simp only [Nat.mul_zero, Nat.add_zero] at hzlt; omega
        · exact hbp
      simp only [hz, ↓reduceDIte, hb]; refine congrArg p (Fin.ext ?_)
      simp only [auxVarTwoSAT]; have hdm := Nat.div_add_mod (z.val - n) b; rw [mul_comm] at hdm; omega
  right_inv p := by
    rcases p with ⟨σ, aux⟩; ext1
    · funext v; simp [v.isLt]
    · funext i r
      have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) r.isLt; have hn : ¬ n + i.val * b + r.val < n := (by omega)
      dsimp only [auxVarTwoSAT]; simp only [hn, ↓reduceDIte, hb]
      have hsub : n + i.val * b + r.val - n = r.val + b * i.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
      have hi : (⟨(n + i.val * b + r.val - n) / b, Nat.div_lt_of_lt_mul (by
          have hm : m * b = b * m := mul_comm m b; have hlt := (auxVarTwoSAT n m b i r).isLt
          dsimp only [auxVarTwoSAT] at hlt; have hlt' : n + i.val * b + r.val < n + b * m :=
              hm ▸ hlt; omega)⟩ : Fin m) = i :=
        Fin.ext (by dsimp only; rw [hsub, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
      have hr : (⟨(n + i.val * b + r.val - n) % b, Nat.mod_lt _ hb⟩ : Fin b) = r :=
        Fin.ext (by dsimp only; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
      rw [hi, hr]
private theorem prod_pow_bool_choices (t b : ℕ) (ht : t ≤ b) (sat : Bool) :
    (∏ r : Fin b, Fintype.card { bit : Bool // (if r.val < t then !sat || bit else bit) = true }) =
      (if sat then 1 else 2) ^ t := by
  have hterm : ∀ r : Fin b, Fintype.card { bit : Bool // (if r.val < t then !sat || bit else bit) = true } =
      if r.val < t then (if sat then 1 else 2) else 1 := fun r => by
    by_cases hr : r.val < t; simp only [hr, ↓reduceIte]; cases sat <;> decide; simp only [hr, ↓reduceIte]; decide
  simp_rw [hterm]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  refine congrArg ((if sat then 1 else 2) ^ ·) ?_
  have hflt : (Finset.univ.filter fun r : Fin b => r.val < t) =
      (Finset.univ : Finset (Fin t)).map ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt ht⟩,
          fun _ _ h => Fin.ext (Fin.mk.inj h)⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hr => ⟨⟨r.val, hr⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩
  rw [hflt, Finset.card_map, Finset.card_fin]
private theorem bool_or3_imp (a b c d : Bool) :
    (((!a || d) = true ∧ (!b || d) = true ∧ (!c || d) = true) ↔ (!(a || b || c) || d) = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
private theorem threeToTwoClause_holds_iff {n m b : ℕ} (i : Fin m) (c : Clause3 n) (t : ℕ)
    (σ : Fin n → Bool) (aux : Fin m → Fin b → Bool) :
    ((threeToTwoClause b i c t).all fun cl => evalClause2 cl ((splitTwoSATAssign n m b).symm (σ, aux))) = true ↔
      ∀ r : Fin b, (if r.val < t then !evalClause3 c σ || aux i r else aux i r) = true := by
  unfold threeToTwoClause; rw [List.all_eq_true]; simp only [List.mem_flatMap, List.mem_finRange, true_and]
  have h1 : ∀ l : Lit3 n, evalLit2 (lit3ToNegLit2 l) ((splitTwoSATAssign n m b).symm (σ, aux)) = !evalLit3 l σ :=
    fun l => by
      have heq : (splitTwoSATAssign n m b).symm (σ, aux) ⟨l.1.val, by omega⟩ = σ l.1 :=
        (by dsimp only [splitTwoSATAssign]; simp [l.1.isLt])
      simp only [evalLit2, lit3ToNegLit2, evalLit3, heq]; cases σ l.1 <;> cases l.2 <;> decide
  have h2 : ∀ r : Fin b, evalLit2 (auxVarTwoSAT n m b i r, true) ((splitTwoSATAssign n m b).symm (σ, aux)) = aux i r :=
    fun r => by
      have hinv : (splitTwoSATAssign n m b).symm (σ, aux) (auxVarTwoSAT n m b i r) = aux i r :=
        congrFun (congrFun (congrArg Prod.snd ((splitTwoSATAssign n m b).right_inv (σ, aux))) i) r
      rw [evalLit2, hinv]; cases aux i r <;> rfl
  refine ⟨fun h r => ?_, fun h cl ⟨r, hcl⟩ => ?_⟩
  · by_cases hr : r.val < t
    · have hc1 := h (lit3ToNegLit2 c.1, (auxVarTwoSAT n m b i r, true)) ⟨r, by unfold ttPiece; simp [hr]⟩
      have hc2 := h (lit3ToNegLit2 c.2.1, (auxVarTwoSAT n m b i r, true)) ⟨r, by unfold ttPiece; simp [hr]⟩
      have hc3 := h (lit3ToNegLit2 c.2.2, (auxVarTwoSAT n m b i r, true)) ⟨r, by unfold ttPiece; simp [hr]⟩
      simp only [evalClause2, h1, h2] at hc1 hc2 hc3
      simp only [hr, ↓reduceIte, evalClause3]
      exact (bool_or3_imp _ _ _ _).mp ⟨hc1, hc2, hc3⟩
    · have ha := h ((auxVarTwoSAT n m b i r, true), (auxVarTwoSAT n m b i r, true)) ⟨r, by unfold ttPiece; simp [hr]⟩
      simp only [hr, ↓reduceIte, evalClause2, h2] at ha ⊢; simpa using ha
  · have hrr := h r; by_cases hr : r.val < t
    · simp only [ttPiece, hr, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrr hcl
      simp only [evalClause3] at hrr
      have h3 := (bool_or3_imp (evalLit3 c.1 σ) (evalLit3 c.2.1 σ) (evalLit3 c.2.2 σ) (aux i r)).mpr hrr
      rcases hcl with rfl | rfl | rfl <;> simp only [evalClause2, h1, h2]
      · exact h3.1
      · exact h3.2.1
      · exact h3.2.2
    · simp only [ttPiece, hr, ↓reduceIte, List.mem_singleton] at hrr hcl; subst hcl; simp [evalClause2, h2, hrr]
private def unsatInBucket {n : ℕ} (Φ : ThreeCNF n) (b : ℕ) (s : Fin (Φ.length / b + 1)) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin Φ.length => i.val / b = s.val ∧ evalClause3 Φ[i.val] σ = false).card
private theorem unsatInBucket_le {n : ℕ} (Φ : ThreeCNF n) {b : ℕ} (hb : 0 < b)
    (s : Fin (Φ.length / b + 1)) (σ : Fin n → Bool) : unsatInBucket Φ b s σ ≤ b := by
  unfold unsatInBucket
  have hinj : Set.InjOn (fun i : Fin Φ.length => i.val % b)
      (Finset.univ.filter fun i : Fin Φ.length => i.val / b = s.val ∧ evalClause3 Φ[i.val] σ = false) := by
    intro i hi j hj hmod; apply Fin.ext; dsimp only at hmod
    have d1 := Nat.div_add_mod i.val b; have d2 := Nat.div_add_mod j.val b
    rw [(Finset.mem_filter.mp hi).2.1, hmod] at d1; rw [(Finset.mem_filter.mp hj).2.1] at d2; omega
  have hcard : ((Finset.univ.filter fun i : Fin Φ.length => i.val / b = s.val ∧ evalClause3 Φ[i.val] σ = false).image
      fun i : Fin Φ.length => (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b)).card = unsatInBucket Φ b s σ :=
    Finset.card_image_of_injOn fun i hi j hj h => hinj hi hj (congrArg Fin.val h)
  exact hcard.symm.trans_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin b))
private theorem satCount3_eq_card {n : ℕ} (Φ : ThreeCNF n) :
    satCount3 Φ = Fintype.card { σ : Fin n → Bool // evalThreeCNF Φ σ = true } := by
  unfold satCount3; have hmem := (mem_and_nodup_allAssignments n).1; have hnd := (mem_and_nodup_allAssignments n).2
  have hperm : List.Perm ((PNP.IdealProofSystem.allAssignments n).filter fun σ => evalThreeCNF Φ σ)
      ((Finset.univ : Finset (Fin n → Bool)).filter fun σ => evalThreeCNF Φ σ = true).toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) (Finset.nodup_toList _)]; intro σ; simp [hmem σ]
  rw [hperm.length_eq, Finset.length_toList, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun ⟨σ, h⟩ => ⟨σ, (Finset.mem_filter.mp h).2⟩,
    fun ⟨σ, h⟩ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, fun _ => rfl, fun _ => rfl⟩
private def unsatVec {n : ℕ} (Φ : ThreeCNF n) {b : ℕ} (hb : 0 < b) (σ : Fin n → Bool)
    (s : Fin (Φ.length / b + 1)) : Fin (b + 1) :=
  ⟨unsatInBucket Φ b s σ, Nat.lt_succ_of_le (unsatInBucket_le Φ hb s σ)⟩
private theorem unsatVec_eq_zero_iff {n : ℕ} (Φ : ThreeCNF n) {b : ℕ} (hb : 0 < b) (σ : Fin n → Bool) :
    unsatVec Φ hb σ = (fun _ => 0) ↔ evalThreeCNF Φ σ = true := by
  refine ⟨fun h => ?_, fun h => funext fun s => Fin.ext (by
    simp only [unsatVec, Fin.val_zero, unsatInBucket, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, not_and]
    intro i _; unfold evalThreeCNF at h; rw [List.all_eq_true.mp h Φ[i.val] (List.getElem_mem i.isLt)]; simp)⟩
  unfold evalThreeCNF; rw [List.all_eq_true]; intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  by_contra hf; let s : Fin (Φ.length / b + 1) := ⟨i / b, Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)⟩
  have hs0 := congrArg Fin.val (congrFun h s); change unsatInBucket Φ b s σ = 0 at hs0; unfold unsatInBucket at hs0
  have hpos : 0 <
      (Finset.univ.filter fun j : Fin Φ.length => j.val / b = s.val ∧ evalClause3 Φ[j.val] σ = false).card :=
    Finset.card_pos.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Bool.eq_false_iff.mpr hf⟩⟩; omega
private theorem satCount2_threeToTwoFormula {n : ℕ} (Φ : ThreeCNF n) {b : ℕ} (hb : 0 < b)
    (w : Fin (Φ.length / b + 1) → Fin (b + 1)) : (satCount2 (threeToTwoFormula Φ b w) : ℚ) =
      ∑ e : Fin (Φ.length / b + 1) → Fin (b + 1),
        (((Finset.univ : Finset (Fin n → Bool)).filter fun σ => unsatVec Φ hb σ = e).card : ℚ) *
          ∏ s : Fin (Φ.length / b + 1), ((2 : ℚ) ^ (w s).val) ^ (e s).val := by
  rw [satCount2_eq_card]
  let P := fun (σ : Fin n → Bool) (i : Fin Φ.length) (r : Fin b) (bit : Bool) =>
    (if r.val < (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val
     then !evalClause3 Φ[i.val] σ || bit else bit) = true
  have hheq : ∀ (σ₁ σ₂ : Fin n → Bool) (hσ : σ₁ = σ₂)
      (g₁ : ∀ i r, { bit // P σ₁ i r bit }) (g₂ : ∀ i r, { bit // P σ₂ i r bit }),
      (∀ i r, (g₁ i r).1 = (g₂ i r).1) → HEq g₁ g₂ := fun σ₁ σ₂ hσ g₁ g₂ hg => by
    subst hσ; exact heq_of_eq (funext fun i => funext fun r => Subtype.ext (hg i r))
  let eqv : { τ : Fin (n + Φ.length * b) → Bool // evalTwoCNF (threeToTwoFormula Φ b w) τ = true } ≃
      Σ σ : Fin n → Bool, ∀ i : Fin Φ.length, ∀ r : Fin b, { bit : Bool // P σ i r bit } :=
    ⟨fun ⟨τ, hτ⟩ => let p := splitTwoSATAssign n Φ.length b τ
        ⟨p.1, fun i r => ⟨p.2 i r, by
          have hτ' : evalTwoCNF (threeToTwoFormula Φ b w) ((splitTwoSATAssign n Φ.length b).symm p) = true := by
            simpa [p] using hτ
          unfold evalTwoCNF threeToTwoFormula at hτ'; rw [List.all_eq_true] at hτ'
          exact (threeToTwoClause_holds_iff i Φ[i.val] _ p.1 p.2).mp
            (List.all_eq_true.mpr fun cl hcl => hτ' cl (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hcl⟩)) r⟩⟩,
      fun ⟨σ, f⟩ => ⟨(splitTwoSATAssign n Φ.length b).symm (σ, fun i r => (f i r).1), by
        unfold evalTwoCNF threeToTwoFormula; rw [List.all_eq_true]; intro cl hcl
        obtain ⟨i, _, hcl⟩ := List.mem_flatMap.mp hcl
        exact List.all_eq_true.mp ((threeToTwoClause_holds_iff i Φ[i.val] _ σ _).mpr fun r => (f i r).2) cl hcl⟩,
      fun ⟨τ, _⟩ => Subtype.ext ((splitTwoSATAssign n Φ.length b).left_inv τ),
      fun ⟨σ, f⟩ => let hp := (splitTwoSATAssign n Φ.length b).right_inv (σ, fun i r => (f i r).1)
        Sigma.ext (congrArg Prod.fst hp)
          (hheq _ _ (congrArg Prod.fst hp) _ _ fun i r => congrFun (congrFun (congrArg Prod.snd hp) i) r)⟩
  have hcard_eq : Fintype.card { τ // evalTwoCNF (threeToTwoFormula Φ b w) τ = true } =
      ∑ σ : Fin n → Bool, ∏ i : Fin Φ.length, (if evalClause3 Φ[i.val] σ then 1 else 2) ^
        (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val := by
    rw [Fintype.card_congr eqv, Fintype.card_sigma]; exact Finset.sum_congr rfl fun σ _ => by
      rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ =>
        by rw [Fintype.card_pi]; exact prod_pow_bool_choices _ b (Nat.le_of_lt_succ (w _).isLt) _
  rw [hcard_eq]; simp_rw [show ∀ σ : Fin n → Bool,
      (∏ i : Fin Φ.length, (if evalClause3 Φ[i.val] σ then 1 else 2) ^
        (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val) =
      ∏ s : Fin (Φ.length / b + 1), (2 ^ (w s).val) ^ (unsatVec Φ hb σ s).val from fun σ => by
    let bkt : Fin Φ.length → Fin (Φ.length / b + 1) :=
      fun i => ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin Φ.length)) bkt]; refine Finset.prod_congr rfl fun s _ => ?_
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin Φ.length => bkt i = s),
        (if evalClause3 Φ[i.val] σ then 1 else 2) ^ (w (bkt i)).val =
          (if evalClause3 Φ[i.val] σ = false then 2 ^ (w s).val else 1) :=
      fun i hi => by rw [(Finset.mem_filter.mp hi).2]; cases evalClause3 Φ[i.val] σ <;> simp
    rw [Finset.prod_congr rfl hcon, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    refine congrArg ((2 ^ (w s).val) ^ ·) ?_
    simp only [Finset.filter_filter, unsatVec, unsatInBucket, bkt, Fin.ext_iff]]
  push_cast; exact sum_grid_group (unsatVec Φ hb) (fun s => (2 : ℚ) ^ (w s).val)
private def threeToTwoBucket (C d : ℕ) : ℕ := 2 ^ (4 * (C * max d 1 + 1))
private def sparseTwoConstFromThree (C d : ℕ) : ℕ := 3 * threeToTwoBucket C d + 3
private theorem threeToTwoFormula_sparse {C d : ℕ} (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    (w : Fin (x.1.2.length / threeToTwoBucket C d + 1) → Fin (threeToTwoBucket C d + 1)) :
    (threeToTwoFormula x.1.2 (threeToTwoBucket C d) w).length ≤
      sparseTwoConstFromThree C d * (x.1.1 + x.1.2.length * threeToTwoBucket C d + 1) := by
  have hb := threeToTwoFormula_length_le x.1.2 (threeToTwoBucket C d) w
  have hxb : x.1.2.length ≤ x.1.1 + x.1.2.length * threeToTwoBucket C d + 1 := by
    have hmul : x.1.2.length ≤ x.1.2.length * threeToTwoBucket C d :=
      Nat.le_mul_of_pos_right _ (two_pow_pos_nat _)
    omega
  have hle : 3 * x.1.2.length * threeToTwoBucket C d ≤
      3 * threeToTwoBucket C d * (x.1.1 + x.1.2.length * threeToTwoBucket C d + 1) := by
    conv_lhs => rw [Nat.mul_assoc 3, Nat.mul_comm x.1.2.length, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hxb
  refine hb.trans (hle.trans ?_); dsimp only [sparseTwoConstFromThree]
  rw [Nat.add_mul]; exact Nat.le_add_right _ _
private def threeToTwoRed (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) }) :
    List { y : TwoSATInst // y.2.length ≤ sparseTwoConstFromThree C d * (y.1 + 1) } :=
  (allFinFuns (x.1.2.length / threeToTwoBucket C d + 1) (threeToTwoBucket C d)).map fun w =>
    ⟨⟨x.1.1 + x.1.2.length * threeToTwoBucket C d, threeToTwoFormula x.1.2 (threeToTwoBucket C d) w⟩,
        threeToTwoFormula_sparse x w⟩
private def threeToTwoEval (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    (o : { y : TwoSATInst // y.2.length ≤ sparseTwoConstFromThree C d * (y.1 + 1) } → ℕ) : ℕ :=
  (extractGridCoeffRat (x.1.2.length / threeToTwoBucket C d + 1) (threeToTwoBucket C d)
    (fun r => (2 : ℚ) ^ r.val) (fun _ => 0) fun w =>
      (o ⟨⟨x.1.1 + x.1.2.length * threeToTwoBucket C d, threeToTwoFormula x.1.2 (threeToTwoBucket C d) w⟩,
        threeToTwoFormula_sparse x w⟩ : ℚ)).num.toNat
private theorem threeToTwoEval_local (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    (o₁ o₂ : { y : TwoSATInst // y.2.length ≤ sparseTwoConstFromThree C d * (y.1 + 1) } → ℕ)
    (heq : ∀ y ∈ threeToTwoRed C d x, o₁ y = o₂ y) : threeToTwoEval C d x o₁ = threeToTwoEval C d x o₂ :=
  congrArg (fun f => (extractGridCoeffRat (x.1.2.length / threeToTwoBucket C d + 1) (threeToTwoBucket C d)
      (fun r => (2 : ℚ) ^ r.val) (fun _ => 0) f).num.toNat)
    (funext fun w => congrArg (Nat.cast : ℕ → ℚ) (heq _ (List.mem_map.mpr ⟨w, mem_allFinFuns _ _ w, rfl⟩)))
private theorem threeToTwoEval_correct (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) }) :
    threeToTwoEval C d x (fun y => satCount2 y.1.2) = satCount3 x.1.2 := by
  have hb_pos : 0 < threeToTwoBucket C d := two_pow_pos_nat _
  unfold threeToTwoEval; change (extractGridCoeffRat _ _ _ _ _).num.toNat = satCount3 x.1.2
  rw [extractGridCoeffRat_eq (x.1.2.length / threeToTwoBucket C d + 1) (threeToTwoBucket C d)
    (fun r => (2 : ℚ) ^ r.val) (strictMono_fin_inj two_pow_rat_strictMono) (fun _ => 0)
    (fun e => (((Finset.univ : Finset (Fin x.1.1 → Bool)).filter fun σ => unsatVec x.1.2 hb_pos σ = e).card : ℚ))
    (fun w => ((satCount2 (threeToTwoFormula x.1.2 (threeToTwoBucket C d) w) : ℕ) : ℚ))
    (fun w => satCount2_threeToTwoFormula x.1.2 hb_pos w),
    show ((Finset.univ : Finset (Fin x.1.1 → Bool)).filter fun σ => unsatVec x.1.2 hb_pos σ = (fun _ => 0)).card =
      satCount3 x.1.2 by
      rw [satCount3_eq_card, ← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun ⟨σ, h⟩ => ⟨σ, (unsatVec_eq_zero_iff x.1.2 hb_pos σ).mp (Finset.mem_filter.mp h).2⟩,
         fun ⟨σ, h⟩ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (unsatVec_eq_zero_iff x.1.2 hb_pos σ).mpr h⟩⟩,
         fun _ => rfl, fun _ => rfl⟩]; simp
private theorem threeToTwoRed_count_le (C d : ℕ) (hd : 1 ≤ d) : ∃ K : ℕ,
    ∀ x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) }, (threeToTwoRed C d x).length ^ d ≤ K * 2 ^ x.1.1 :=
  ⟨2 * (threeToTwoBucket C d + 1) ^ d, fun x => by
    rw [threeToTwoRed, List.length_map, length_allFinFuns]
    simpa [threeToTwoBucket, Nat.max_eq_left hd] using bucket_exp_bound C d x.1.2.length x.1.1 hd x.2⟩
private theorem threeToTwoRed_map_count_le (C d : ℕ) (hd : 1 ≤ d) : ∃ K : ℕ,
    ∀ x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) },
      ((threeToTwoRed C d x).map Subtype.val).length ^ d ≤ K * 2 ^ x.1.1 :=
  let ⟨K, hK⟩ := threeToTwoRed_count_le C d hd; ⟨K, fun x => by rw [List.length_map]; exact hK x⟩
private theorem threeToTwoRed_param_bound {C d : ℕ} (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) }) :
    x.1.1 + x.1.2.length * threeToTwoBucket C d + 1 ≤ (C * threeToTwoBucket C d + 1) * (x.1.1 + 1) := by
  have h1 : x.1.2.length * threeToTwoBucket C d ≤ C * (x.1.1 + 1) * threeToTwoBucket C d :=
    Nat.mul_le_mul_right _ x.2
  rw [Nat.mul_right_comm C (x.1.1 + 1)] at h1
  rw [Nat.add_mul (C * threeToTwoBucket C d) 1, Nat.one_mul]; omega
private theorem threeToTwoRed_param_le (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    {y : { y : TwoSATInst // y.2.length ≤ sparseTwoConstFromThree C d * (y.1 + 1) }} (hy : y ∈ threeToTwoRed C d x) :
    y.1.1 ≤ (C * threeToTwoBucket C d + 1) * (x.1.1 + 1) := by
  rw [threeToTwoRed, List.mem_map] at hy; obtain ⟨w, _, rfl⟩ := hy
  exact Nat.le_trans (Nat.le_succ _) (threeToTwoRed_param_bound (d := d) x)
private theorem threeToTwoRed_size_le (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    {y : { y : TwoSATInst // y.2.length ≤ sparseTwoConstFromThree C d * (y.1 + 1) }} (hy : y ∈ threeToTwoRed C d x) :
    twoSATSize y.1 + 1 ≤ ((1 + sparseTwoConstFromThree C d) * (C * threeToTwoBucket C d + 1)) *
        (threeSATSize x.1 + 1) ^ 1 := by
  rw [threeToTwoRed, List.mem_map] at hy; obtain ⟨w, _, rfl⟩ := hy
  have h1 := threeToTwoRed_param_bound (d := d) x
  have hsp := threeToTwoFormula_sparse x w
  have h2 : twoSATSize ⟨x.1.1 + x.1.2.length * threeToTwoBucket C d,
      threeToTwoFormula x.1.2 (threeToTwoBucket C d) w⟩ + 1 ≤
      (1 + sparseTwoConstFromThree C d) * (x.1.1 + x.1.2.length * threeToTwoBucket C d + 1) := by
    dsimp only [twoSATSize]; rw [Nat.add_mul, Nat.one_mul]; omega
  refine h2.trans ((Nat.mul_le_mul_left _ h1).trans ?_)
  dsimp only [threeSATSize]; rw [pow_one, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
private theorem threeToTwoRed_map_param_le (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    {y : TwoSATInst} (hy : y ∈ (threeToTwoRed C d x).map Subtype.val) :
    y.1 ≤ (C * threeToTwoBucket C d + 1) * (x.1.1 + 1) := by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy; exact threeToTwoRed_param_le C d x hy'
private theorem threeToTwoRed_map_size_le (C d : ℕ) (x : { y : ThreeSATInst // y.2.length ≤ C * (y.1 + 1) })
    {y : TwoSATInst} (hy : y ∈ (threeToTwoRed C d x).map Subtype.val) :
    twoSATSize y + 1 ≤ ((1 + sparseTwoConstFromThree C d) * (C * threeToTwoBucket C d + 1)) *
        (threeSATSize x.1 + 1) ^ 1 := by
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy; exact threeToTwoRed_size_le C d x hy'
/-- **`#3-SAT → Sparse #2-SAT` SERF (`sparseThreeSAT_to_sparseTwoSAT_serf`):** `≤ O_{C,d}(2^{n/d})` linear queries. -/
def sparseThreeSAT_to_sparseTwoSAT_serf (C : ℕ) :
    CountingSERF (sharpSparseThreeSAT C) (fun d => sharpSparseTwoSAT (sparseTwoConstFromThree C d)) where
  red := threeToTwoRed C; eval := threeToTwoEval C; local_eval := threeToTwoEval_local C; correct :=
      threeToTwoEval_correct C
  count_le d hd := threeToTwoRed_count_le C d hd; blowup d := C * threeToTwoBucket C d + 1
  param_le d x _ hy := threeToTwoRed_param_le C d x hy; size_le d :=
      ⟨(1 + sparseTwoConstFromThree C d) * (C * threeToTwoBucket C d + 1), 1,
          fun x _ hy => threeToTwoRed_size_le C d x hy⟩
/-- Bucketed `#3-SAT → #2-SAT` reduction (`sharpTwoSAT` target without sparsity wrapper). -/
def sparseThreeSAT_to_twoSAT_serf (C : ℕ) : CountingSERF (sharpSparseThreeSAT C) (fun _ => sharpTwoSAT) where
  red d x := (threeToTwoRed C d x).map Subtype.val; eval d x o := threeToTwoEval C d x (fun y => o y.1)
  local_eval d x o₁ o₂ heq :=
      threeToTwoEval_local C d x (fun y => o₁ y.1) (fun y => o₂ y.1) fun y hy => heq y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)
  correct d x := threeToTwoEval_correct C d x; count_le d hd := threeToTwoRed_map_count_le C d hd
  blowup d := C * threeToTwoBucket C d + 1; param_le d x _ hy := threeToTwoRed_map_param_le C d x hy; size_le d :=
      ⟨(1 + sparseTwoConstFromThree C d) * (C * threeToTwoBucket C d + 1), 1,
          fun x _ hy => threeToTwoRed_map_size_le C d x hy⟩
/-- Under `#ETH`, `sharpSparseTwoSAT C₂` admits no `2^{o(n)}` counting algorithm. -/
theorem exists_not_countSubExp_sparseTwoSAT_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M) :
    ∃ C₂ : ℕ, ¬ CountSubExp M (sharpSparseTwoSAT C₂) := by
  obtain ⟨C, hnotC⟩ := exists_not_countSubExp_sparseThreeSAT_of_sharpETH M heth hsp; by_contra hall; push Not at hall
  exact hnotC (countSubExp_of_countingSERF (sparseThreeSAT_to_sparseTwoSAT_serf C) (h2 C) fun _ _ => hall _)
/-- Under `#ETH`, general `#2-SAT` (`sharpTwoSAT`) admits no `2^{o(n)}` counting algorithm. -/
theorem not_countSubExp_twoSAT_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_twoSAT_serf C).Efficient M) : ¬ CountSubExp M sharpTwoSAT := fun hsub =>
  let ⟨C, hnotC⟩ := exists_not_countSubExp_sparseThreeSAT_of_sharpETH M heth hsp
  hnotC (countSubExp_of_countingSERF (sparseThreeSAT_to_twoSAT_serf C) (h2 C) fun _ _ => hsub)
/-! #### Bucketed `#2-SAT → #IS` and `#VC` (`#ETH` Hardness for `#IS` / `#VC`) -/
private def expandUnitTwoCNF {n : ℕ} (Ψ : TwoCNF n) : TwoCNF (n + 1) :=
  Ψ.flatMap fun c =>
    let l₁ : Lit2 (n + 1) := (c.1.1.castSucc, c.1.2); let l₂ : Lit2 (n + 1) := (c.2.1.castSucc, c.2.2)
    if c.1.1 = c.2.1 then if c.1.2 = c.2.2 then [(l₁, (Fin.last n, true)), (l₁, (Fin.last n, false))] else []
    else [(l₁, l₂)]
private theorem expandUnitTwoCNF_distinct {n : ℕ} (Ψ : TwoCNF n) : ∀ c ∈ expandUnitTwoCNF Ψ, c.1.1 ≠ c.2.1 := by
  intro c hc; obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hc; by_cases heq : d.1.1 = d.2.1
  · simp only [heq, ↓reduceIte] at hd; by_cases hval : d.1.2 = d.2.2
    · simp only [hval, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hd; rcases hd with rfl | rfl <;>
        exact Fin.castSucc_ne_last _
    · simp [hval] at hd
  · simp only [heq, ↓reduceIte, List.mem_singleton] at hd; subst hd; exact fun h => heq (Fin.castSucc_injective n h)
private theorem expandUnitTwoCNF_satCount2 {n : ℕ} (Ψ : TwoCNF n) : satCount2 (expandUnitTwoCNF Ψ) = 2 *
    satCount2 Ψ := by
  rw [satCount2_eq_card, satCount2_eq_card]
  have hev : ∀ (σ : Fin n → Bool) (u : Bool), evalTwoCNF (expandUnitTwoCNF Ψ) (Fin.snoc σ u) = evalTwoCNF Ψ σ :=
      fun σ u => by
    apply Bool.eq_iff_iff.mpr; unfold evalTwoCNF expandUnitTwoCNF; simp only [List.all_eq_true, List.mem_flatMap]
    have hlit : ∀ l : Lit2 n, evalLit2 (l.1.castSucc, l.2) (Fin.snoc σ u) = evalLit2 l σ :=
        fun l => by simp [evalLit2, Fin.snoc_castSucc]
    have hlast : (Fin.snoc σ u : Fin (n + 1) → Bool) (Fin.last n) = u := (by simp); constructor
    · intro h c hc; by_cases heq : c.1.1 = c.2.1
      · by_cases hval : c.1.2 = c.2.2
        · have h1' : (evalLit2 c.1 σ || u) = true := by
            simpa [evalClause2, hlit, evalLit2, hlast] using h ((c.1.1.castSucc, c.1.2), Fin.last n, true) ⟨c, hc,
                by simp [heq, hval]⟩
          have h2' : (evalLit2 c.1 σ || !u) = true := by
            simpa [evalClause2, hlit, evalLit2, hlast] using h ((c.1.1.castSucc, c.1.2), Fin.last n, false) ⟨c, hc,
                by simp [heq, hval]⟩
          have hc1 : evalLit2 c.1 σ = true := by
            cases hu : u <;> simp only [hu, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at h1' h2' <;>
              assumption
          unfold evalClause2; rw [hc1, Bool.true_or]
        · have hb : c.2.2 = !c.1.2 := by revert hval; cases c.1.2 <;> cases c.2.2 <;> decide
          unfold evalClause2 evalLit2; rw [heq, hb]; cases σ c.2.1 <;> cases c.1.2 <;> simp
      · simpa only [evalClause2, hlit] using h ((c.1.1.castSucc, c.1.2), c.2.1.castSucc, c.2.2) ⟨c, hc, by simp [heq]⟩
    · intro h cl ⟨c, hc, hcl⟩; have hc' := h c hc; by_cases heq : c.1.1 = c.2.1
      · simp only [heq, ↓reduceIte] at hcl; by_cases hval : c.1.2 = c.2.2
        · simp only [hval, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hcl
          have hc2 : evalLit2 c.2 σ = true := by
            unfold evalClause2 at hc'; rw [show c.1 = c.2 from Prod.ext heq hval, Bool.or_self] at hc'; exact hc'
          rcases hcl with rfl | rfl <;>
            (unfold evalClause2; rw [hlit (c.2.1, c.2.2), show evalLit2 (c.2.1, c.2.2) σ = true from hc2, Bool.true_or])
        · simp [hval] at hcl
      · simp only [heq, ↓reduceIte, List.mem_singleton] at hcl; subst hcl; simpa [evalClause2, hlit] using hc'
  let eqv : { τ : Fin (n + 1) → Bool // evalTwoCNF (expandUnitTwoCNF Ψ) τ = true } ≃
      { σ : Fin n → Bool // evalTwoCNF Ψ σ = true } × Bool :=
    ⟨fun ⟨τ, hτ⟩ => (⟨fun i => τ i.castSucc, by
        have hs := hev (fun i => τ i.castSucc) (τ (Fin.last n))
        have hsn : Fin.snoc (fun i => τ i.castSucc) (τ (Fin.last n)) = τ :=
          funext (Fin.lastCases (by simp) (fun _ => by simp))
        rw [hsn] at hs; exact hs.symm.trans hτ⟩, τ (Fin.last n)),
     fun ⟨⟨σ, hσ⟩, u⟩ => ⟨Fin.snoc σ u, (hev σ u).trans hσ⟩,
     fun ⟨τ, _⟩ => Subtype.ext (funext (Fin.lastCases (by simp) (fun _ => by simp))),
     fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Subtype.ext (funext fun _ => by simp)) (by simp)⟩
  rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
private def varVtx {n : ℕ} (i : Fin n) (b : Bool) : Fin (2 * n) :=
  ⟨2 * i.val + if b then 0 else 1, by have := i.isLt; cases b <;> dsimp <;> omega⟩
private theorem varVtx_eq_iff {n : ℕ} {i₁ i₂ : Fin n} {b₁ b₂ : Bool} : varVtx i₁ b₁ = varVtx i₂ b₂ → i₁ = i₂ ∧ b₁ =
    b₂ := by
  intro h; have hv :=
      congrArg Fin.val h; cases b₁ <;> cases b₂ <;> simp only [varVtx, ↓reduceIte, Bool.false_eq_true] at hv
  exact ⟨Fin.ext (by omega), rfl⟩; omega; omega; exact ⟨Fin.ext (by omega), rfl⟩
private theorem varVtx_inj {n : ℕ} : Function.Injective (fun p : Fin n × Bool => varVtx p.1 p.2) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => let ⟨hi, hb⟩ := varVtx_eq_iff h; Prod.ext hi hb
private def baseTwoGraph {n : ℕ} (Ψ : TwoCNF n) (hd : ∀ c ∈ Ψ, c.1.1 ≠ c.2.1) : SimpleGraphSpec (2 * n) where
  adj u v :=
    (List.finRange n).any (fun i => (u == varVtx i true && v == varVtx i false) ||
        (u == varVtx i false && v == varVtx i true)) ||
    Ψ.any fun c =>
        (u == varVtx c.1.1 (!c.1.2) && v == varVtx c.2.1 (!c.2.2)) ||
            (u == varVtx c.2.1 (!c.2.2) && v == varVtx c.1.1 (!c.1.2))
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor <;> · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      first | exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩ | exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩ |
        exact Or.inr ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩ | exact Or.inr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
  irrefl u := by
    by_contra h; have ht := Bool.eq_true_of_not_eq_false h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases (varVtx_eq_iff (h1.symm.trans h2)).2
    · cases (varVtx_eq_iff (h1.symm.trans h2)).2
    · exact absurd (varVtx_eq_iff (h1.symm.trans h2)).1 (hd c hc)
    · exact absurd (varVtx_eq_iff (h1.symm.trans h2)).1.symm (hd c hc)
private def restrictTo (N₀ N : ℕ) (S : Finset (Fin N)) : Finset (Fin N₀) :=
  Finset.univ.filter fun x : Fin N₀ => ∃ h : x.val < N, ⟨x.val, h⟩ ∈ S
private theorem restrictTo_self (N : ℕ) (S : Finset (Fin N)) : restrictTo N N S = S := by
  ext x; simp only [restrictTo, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.isLt, h⟩⟩
private theorem restrictTo_restrictStar {N₀ N : ℕ} (hN : N₀ ≤ N) (T : Finset (Fin (N + 1))) :
    restrictTo N₀ N (restrictStarFinset T) = restrictTo N₀ (N + 1) T := by
  ext x; have h1 : x.val < N := lt_of_lt_of_le x.isLt hN
  simp only [restrictTo, restrictStarFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => ⟨Nat.lt_succ_of_lt h1, h⟩, fun ⟨_, h⟩ => ⟨h1, h⟩⟩
private def addTwinPendants {N₀ : ℕ} (u v : Fin N₀) :
    (k : ℕ) → (N : ℕ) × (SimpleGraphSpec N ×' N₀ ≤ N) → (M : ℕ) × (SimpleGraphSpec M ×' N₀ ≤ M)
  | 0, s => s
  | k + 1, ⟨N, G, hle⟩ =>
      addTwinPendants u v k ⟨N + 1, addStarVertex G (fun x => x.val == u.val || x.val == v.val), Nat.le_succ_of_le hle⟩
private theorem sum_allIndSets_addTwinPendants {N₀ : ℕ} (u v : Fin N₀) (w : Finset (Fin N₀) → ℕ) :
    ∀ (k : ℕ) (s : (N : ℕ) × (SimpleGraphSpec N ×' N₀ ≤ N)),
      let r := addTwinPendants u v k s
      (∑ T ∈ allIndSets r.2.1, w (restrictTo N₀ r.1 T)) =
        ∑ S ∈ allIndSets s.2.1,
            w (restrictTo N₀ s.1 S) * (if u ∉ restrictTo N₀ s.1 S ∧ v ∉ restrictTo N₀ s.1 S then 2 ^ k else 1)
  | 0, ⟨N, G, hle⟩ => by simp [addTwinPendants]
  | k + 1, ⟨N, G, hle⟩ => by
      have ih := sum_allIndSets_addTwinPendants u v w k ⟨N + 1,
          addStarVertex G (fun x => x.val == u.val || x.val == v.val), Nat.le_succ_of_le hle⟩
      dsimp only [addTwinPendants] at ih ⊢; rw [ih]
      let w' : Finset (Fin N) → ℕ :=
          fun S => w (restrictTo N₀ N S) * (if u ∉ restrictTo N₀ N S ∧ v ∉ restrictTo N₀ N S then 2 ^ k else 1)
      have hlhs : (∑ T ∈ allIndSets (addStarVertex G (fun x => x.val == u.val || x.val == v.val)),
          w (restrictTo N₀ (N + 1) T) *
              (if u ∉ restrictTo N₀ (N + 1) T ∧ v ∉ restrictTo N₀ (N + 1) T then 2 ^ k else 1)) =
          ∑ T ∈ allIndSets (addStarVertex G (fun x => x.val == u.val || x.val == v.val)), w' (restrictStarFinset T) :=
        Finset.sum_congr rfl fun T _ => by simp only [w', (restrictTo_restrictStar hle T).symm]
      rw [hlhs, sum_allIndSets_addStarVertex]; refine Finset.sum_congr rfl fun S _ => ?_
      have hiff : (∀ x ∈ S,
          (x.val == u.val || x.val == v.val) = false) ↔ (u ∉ restrictTo N₀ N S ∧ v ∉ restrictTo N₀ N S) := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, restrictTo, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists, ne_eq]
        exact ⟨fun h => ⟨fun hu hm => absurd rfl (h ⟨u.val, hu⟩ hm).1, fun hv hm => absurd rfl (h ⟨v.val, hv⟩ hm).2⟩,
          fun ⟨hu, hv⟩ x hx =>
              ⟨fun h => hu (lt_of_eq_of_lt h.symm x.isLt)
                  (by rwa [show (⟨u.val, lt_of_eq_of_lt h.symm x.isLt⟩ : Fin N) = x from Fin.ext h.symm]),
            fun h => hv (lt_of_eq_of_lt h.symm x.isLt) (by rwa [show (⟨v.val,
                lt_of_eq_of_lt h.symm x.isLt⟩ : Fin N) = x from Fin.ext h.symm])⟩⟩
      dsimp only [w']; by_cases hc : u ∉ restrictTo N₀ N S ∧ v ∉ restrictTo N₀ N S
      · split_ifs with hp; rw [pow_succ, mul_assoc]; exact absurd (hiff.mpr hc) hp
      · split_ifs with hp; exact absurd (hiff.mp hp) hc; exact Nat.mul_one _
private def foldTwinPendants {N₀ : ℕ} : List (Fin N₀ × Fin N₀ × ℕ) → (N : ℕ) × (SimpleGraphSpec N ×' N₀ ≤ N) →
    (M : ℕ) × (SimpleGraphSpec M ×' N₀ ≤ M)
  | [], s => s | (u, v, t) :: rest, s => foldTwinPendants rest (addTwinPendants u v t s)
private theorem foldTwinPendants_verts {N₀ : ℕ} (L : List (Fin N₀ × Fin N₀ × ℕ))
    (s : (N : ℕ) × (SimpleGraphSpec N ×' N₀ ≤ N)) :
    (foldTwinPendants L s).1 = s.1 + (L.map fun p => p.2.2).sum := by
  induction L generalizing s with
  | nil => simp [foldTwinPendants]
  | cons p rest ih =>
      have h1 : ∀ u v : Fin N₀, ∀ t s', (addTwinPendants u v t s').1 = s'.1 + t := fun u v t => by
        induction t with | zero => intro s'; simp [addTwinPendants] | succ t iht =>
            intro ⟨N, G, hle⟩; simp [addTwinPendants, iht]; omega
      rcases p with ⟨u, v, t⟩; rw [foldTwinPendants, List.map_cons, List.sum_cons, ih, h1]; dsimp only; omega
private theorem countIndSet_foldTwinPendants {N₀ : ℕ} (L : List (Fin N₀ × Fin N₀ × ℕ)) (G₀ : SimpleGraphSpec N₀) :
    countIndSet (foldTwinPendants L ⟨N₀, G₀, le_refl _⟩).2.1 =
      ∑ S ∈ allIndSets G₀, (L.map fun p => if p.1 ∉ S ∧ p.2.1 ∉ S then 2 ^ p.2.2 else 1).prod := by
  have hgen : ∀ (L : List (Fin N₀ × Fin N₀ × ℕ)) (s : (N : ℕ) × (SimpleGraphSpec N ×' N₀ ≤ N)),
      countIndSet (foldTwinPendants L s).2.1 = ∑ S ∈ allIndSets s.2.1,
        (L.map fun p => if p.1 ∉ restrictTo N₀ s.1 S ∧ p.2.1 ∉ restrictTo N₀ s.1 S then 2 ^ p.2.2 else 1).prod :=
            fun L => by
    induction L with
    | nil => intro s; simp [foldTwinPendants, countIndSet]
    | cons p rest ih =>
        intro s; rcases p with ⟨u, v, t⟩; dsimp only [foldTwinPendants]
        rw [ih, sum_allIndSets_addTwinPendants u v
            (fun S₀ => (rest.map fun q => if q.1 ∉ S₀ ∧ q.2.1 ∉ S₀ then 2 ^ q.2.2 else 1).prod)]
        exact Finset.sum_congr rfl fun S _ => by simp [List.prod_cons, mul_comm]
  rw [hgen L ⟨N₀, G₀, le_refl _⟩]; exact Finset.sum_congr rfl fun S _ => by simp [restrictTo_self]
private def indSetSkipBucket {n : ℕ} (b : ℕ) (s : Fin (n / b + 1)) (S : Finset (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val / b = s.val ∧ varVtx i true ∉ S ∧ varVtx i false ∉ S).card
private theorem indSetSkipBucket_le {n : ℕ} {b : ℕ} (hb : 0 < b) (s : Fin (n / b + 1)) (S : Finset (Fin (2 * n))) :
    indSetSkipBucket b s S ≤ b := by
  unfold indSetSkipBucket
  have hinj : Set.InjOn (fun i : Fin n => i.val % b)
      (Finset.univ.filter fun i : Fin n => i.val / b = s.val ∧ varVtx i true ∉ S ∧ varVtx i false ∉ S) := by
    intro i hi j hj hmod; apply Fin.ext; dsimp only at hmod
    have d1 := Nat.div_add_mod i.val b; have d2 := Nat.div_add_mod j.val b
    rw [(Finset.mem_filter.mp hi).2.1, hmod] at d1; rw [(Finset.mem_filter.mp hj).2.1] at d2; omega
  have hcard : ((Finset.univ.filter fun i : Fin n => i.val / b = s.val ∧ varVtx i true ∉ S ∧ varVtx i false ∉ S).image
      fun i : Fin n => (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b)).card = indSetSkipBucket b s S :=
    Finset.card_image_of_injOn fun i hi j hj h => hinj hi hj (congrArg Fin.val h)
  exact hcard.symm.trans_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin b))
private def twoSATIndGraph {n : ℕ} (Ψ : TwoCNF n) (b : ℕ) (w : Fin ((n + 1) / b + 1) → Fin (b + 1)) : GraphInst :=
  let pairs := (List.finRange (n + 1)).map fun i =>
    (varVtx i true, varVtx i false, (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val)
  let res := foldTwinPendants pairs ⟨2 * (n + 1), baseTwoGraph _ (expandUnitTwoCNF_distinct Ψ), le_refl _⟩
  ⟨res.1, res.2.1⟩
private theorem list_prod_map_nodup {α : Type} [DecidableEq α] (g : α → ℕ) :
    ∀ (l : List α), l.Nodup → (l.map g).prod = ∏ i ∈ l.toFinset, g i
  | [], _ => by simp
  | a :: t, hnd => by
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [Finset.prod_insert (by simpa using hnd.1), list_prod_map_nodup g t hnd.2]
private def indSkipVec {n : ℕ} {b : ℕ} (hb : 0 < b) (S : Finset (Fin (2 * n))) (s : Fin (n / b + 1)) : Fin (b + 1) :=
  ⟨indSetSkipBucket b s S, Nat.lt_succ_of_le (indSetSkipBucket_le hb s S)⟩
private theorem baseTwoGraph_no_skip_card {n : ℕ} (Ψ : TwoCNF n) (hd : ∀ c ∈ Ψ, c.1.1 ≠ c.2.1) {b : ℕ} (hb : 0 < b) :
    ((allIndSets (baseTwoGraph Ψ hd)).filter fun S => indSkipVec hb S = (fun _ => 0)).card = satCount2 Ψ := by
  rw [satCount2_eq_card, ← Fintype.card_coe]
  have hcov_of : ∀ S, indSkipVec hb S = (fun _ => 0) → ∀ i : Fin n, varVtx i true ∈ S ∨ varVtx i false ∈ S :=
    fun S hzero i => by
      by_contra hnone; rw [not_or] at hnone
      let s : Fin (n / b + 1) := ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
      have hs0 :=
          congrArg Fin.val (congrFun hzero s); change indSetSkipBucket b s S = 0 at hs0; unfold indSetSkipBucket at hs0
      have hpos : 0 <
          (Finset.univ.filter fun j : Fin n => j.val / b = s.val ∧ varVtx j true ∉ S ∧ varVtx j false ∉ S).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hnone⟩⟩; omega
  have hdisj_of : ∀ S ∈ allIndSets (baseTwoGraph Ψ hd), ∀ i : Fin n, ¬ (varVtx i true ∈ S ∧ varVtx i false ∈ S) :=
    fun S hS i ⟨ht, hf⟩ => by
      have hadj := (Finset.mem_filter.mp hS).2 (varVtx i true) ht (varVtx i false) hf
      simp only [baseTwoGraph, Bool.or_eq_false_iff, List.any_eq_false, List.mem_finRange, true_implies] at hadj
      have hi := hadj.1 i; simp at hi
  exact Fintype.card_congr (α := { S : Finset (Fin (2 * n)) // S ∈ (allIndSets (baseTwoGraph Ψ hd)).filter
      fun S => indSkipVec hb S = (fun _ => 0) }) (β := { a : Fin n → Bool // evalTwoCNF Ψ a = true })
    ⟨fun ⟨S, hS⟩ => ⟨fun i => decide (varVtx i true ∈ S), by
      obtain ⟨hInd, hzero⟩ := Finset.mem_filter.mp hS; have hIS := (Finset.mem_filter.mp hInd).2
      have hlit : ∀ (i : Fin n) (val : Bool), varVtx i val ∈ S ↔ decide (varVtx i true ∈ S) = val := fun i val => by
        cases val
        · simp only [decide_eq_false_iff_not]
          exact ⟨fun hf ht => hdisj_of S hInd i ⟨ht, hf⟩, fun hnt => (hcov_of S hzero i).resolve_left hnt⟩
        · simp only [decide_eq_true_eq]
      unfold evalTwoCNF; rw [List.all_eq_true]; intro c hc; by_contra hf
      have hc' := Bool.or_eq_false_iff.mp (by simpa [evalClause2] using Bool.eq_false_of_not_eq_true hf)
      have h1 : decide (varVtx c.1.1 true ∈ S) = !c.1.2 := by
        have hv := hc'.1; cases hv1 : c.1.2 <;> simp [evalLit2, hv1] at hv ⊢ <;> exact hv
      have h2 : decide (varVtx c.2.1 true ∈ S) = !c.2.2 := by
        have hv := hc'.2; cases hv2 : c.2.2 <;> simp [evalLit2, hv2] at hv ⊢ <;> exact hv
      have hadj := hIS _ ((hlit _ _).mpr h1) _ ((hlit _ _).mpr h2)
      simp only [baseTwoGraph, Bool.or_eq_false_iff, List.any_eq_false] at hadj; have hcd := hadj.2 c hc; simp at hcd⟩,
     fun ⟨a, ha⟩ => ⟨Finset.univ.filter fun u => ∃ i : Fin n, u = varVtx i (a i), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv => by
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hu).2; obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hv).2; by_contra hadj
        have ht := Bool.eq_true_of_not_eq_false hadj
        simp only [baseTwoGraph, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
        rcases ht with ⟨k, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
          (obtain ⟨rfl, hb1⟩ := varVtx_eq_iff h1; obtain ⟨rfl, hb2⟩ := varVtx_eq_iff h2)
        · rw [hb1] at hb2; cases hb2
        · rw [hb1] at hb2; cases hb2
        · have hcl := List.all_eq_true.mp ha c hc; simp [evalClause2, evalLit2, hb1, hb2] at hcl
        · have hcl := List.all_eq_true.mp ha c hc; simp [evalClause2, evalLit2, hb1, hb2] at hcl⟩,
       by funext s; apply Fin.ext (by
        simp only [indSkipVec, Fin.val_zero, indSetSkipBucket, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          Finset.mem_univ, true_implies, not_and]
        intro i _ hnt hnf; cases hai : a i
        · exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, by simp [hai]⟩⟩)
        · exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, by simp [hai]⟩⟩))⟩⟩,
     fun ⟨S, hS⟩ => Subtype.ext (by
      obtain ⟨hInd, hzero⟩ := Finset.mem_filter.mp hS
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨i, rfl⟩; by_cases ht : varVtx i true ∈ S; simp [ht]
        rw [decide_eq_false ht]; exact (hcov_of S hzero i).resolve_left ht
      · intro hu; let i : Fin n := ⟨u.val / 2, by omega⟩; refine ⟨i, ?_⟩; by_cases hmod : u.val % 2 = 0
        · have hut : u = varVtx i true := Fin.ext (by dsimp [varVtx, i]; omega); rw [hut] at hu ⊢; simp [hu]
        · have huf : u = varVtx i false := Fin.ext (by dsimp [varVtx, i]; omega)
          rw [huf] at hu ⊢; rw [decide_eq_false fun ht => hdisj_of S hInd i ⟨ht, hu⟩]),
     fun ⟨a, _⟩ => Subtype.ext (funext fun i => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => by rcases varVtx_eq_iff hj with ⟨rfl, hb'⟩; exact hb'.symm,
        fun hai => ⟨i, by rw [hai]⟩⟩))⟩
private theorem twoSATIndGraph_count {n : ℕ} (Ψ : TwoCNF n) {b : ℕ} (hb : 0 < b)
    (w : Fin ((n + 1) / b + 1) → Fin (b + 1)) : (countIndSet (twoSATIndGraph Ψ b w).2 : ℚ) =
      ∑ e : Fin ((n + 1) / b + 1) → Fin (b + 1),
        (((allIndSets (baseTwoGraph (expandUnitTwoCNF Ψ) (expandUnitTwoCNF_distinct Ψ))).filter
            fun S => indSkipVec hb S = e).card : ℚ) *
          ∏ s : Fin ((n + 1) / b + 1), ((2 : ℚ) ^ (w s).val) ^ (e s).val := by
  dsimp only [twoSATIndGraph]; rw [countIndSet_foldTwinPendants]; simp only [List.map_map, Function.comp_def]
  let G₀ := baseTwoGraph (expandUnitTwoCNF Ψ) (expandUnitTwoCNF_distinct Ψ)
  have hprod : ∀ S ∈ allIndSets G₀,
      ((List.finRange (n + 1)).map fun i => if varVtx i true ∉ S ∧ varVtx i false ∉ S
        then 2 ^ (w ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val else 1).prod =
      ∏ s : Fin ((n + 1) / b + 1), (2 ^ (w s).val) ^ (indSkipVec hb S s).val := fun S _ => by
    rw [list_prod_map_nodup _ _ (List.nodup_finRange (n + 1)),
        show (List.finRange (n + 1)).toFinset = Finset.univ from by ext x; simp]
    let bkt : Fin (n + 1) → Fin ((n + 1) / b + 1) :=
        fun i => ⟨i.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin (n + 1))) bkt]; refine Finset.prod_congr rfl fun s _ => ?_
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => bkt i = s),
        (if varVtx i true ∉ S ∧ varVtx i false ∉ S then 2 ^ (w (bkt i)).val else 1) =
          (if varVtx i true ∉ S ∧ varVtx i false ∉ S then 2 ^ (w s).val else 1) :=
              fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hcon, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    refine congrArg ((2 ^ (w s).val) ^ ·) ?_
    simp only [Finset.filter_filter, indSkipVec, indSetSkipBucket, bkt, Fin.ext_iff]
  rw [Finset.sum_congr rfl hprod, ← Finset.sum_coe_sort (allIndSets G₀)]; push_cast
  rw [sum_grid_group (fun S : { S // S ∈ allIndSets G₀ } => indSkipVec hb S.1) (fun s => (2 : ℚ) ^ (w s).val)]
  refine Finset.sum_congr rfl fun e _ => congrArg (fun x : ℕ => (x : ℚ) * _) ?_
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun ⟨⟨S, hS⟩, he⟩ => ⟨S, Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp he).2⟩⟩,
    fun ⟨S, h⟩ =>
        ⟨⟨S, (Finset.mem_filter.mp h).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩,
    fun _ => rfl, fun _ => rfl⟩
private def indBucket (d : ℕ) : ℕ := 2 ^ (4 * (max d 1 + 1))
private theorem sum_indBucketWeights_le (n d : ℕ) (w : Fin ((n + 1) / indBucket d + 1) → Fin (indBucket d + 1)) :
    ((List.finRange (n + 1)).map fun i => (w ⟨i.val / indBucket d,
        Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val).sum ≤
      (n + 1) * indBucket d := by
  have h1 : ∀ k ∈ (List.finRange (n + 1)).map fun i : Fin (n + 1) =>
      (w ⟨i.val / indBucket d, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩).val, k ≤ indBucket d :=
    fun k hk => by obtain ⟨i, _, heq⟩ := List.mem_map.mp hk; rw [← heq]; exact Nat.le_of_lt_succ (w _).isLt
  simpa using List.sum_le_length_nsmul _ (indBucket d) h1
private def twoToIndRed (d : ℕ) (x : TwoSATInst) : List GraphInst :=
  (allFinFuns ((x.1 + 1) / indBucket d + 1) (indBucket d)).map (twoSATIndGraph x.2 (indBucket d))
private def twoToIndEval (d : ℕ) (x : TwoSATInst) (o : GraphInst → ℕ) : ℕ :=
  (extractGridCoeffRat ((x.1 + 1) / indBucket d + 1) (indBucket d) (fun r => (2 : ℚ) ^ r.val) (fun _ => 0)
    fun w => (o (twoSATIndGraph x.2 (indBucket d) w) : ℚ)).num.toNat / 2
private theorem twoToIndEval_local (d : ℕ) (x : TwoSATInst) (o₁ o₂ : GraphInst → ℕ)
    (heq : ∀ y ∈ twoToIndRed d x, o₁ y = o₂ y) : twoToIndEval d x o₁ = twoToIndEval d x o₂ :=
  congrArg (fun f => (extractGridCoeffRat ((x.1 + 1) / indBucket d + 1) (indBucket d)
      (fun r => (2 : ℚ) ^ r.val) (fun _ => 0) f).num.toNat / 2)
    (funext fun w => congrArg (Nat.cast : ℕ → ℚ) (heq _ (List.mem_map.mpr ⟨w, mem_allFinFuns _ _ w, rfl⟩)))
private theorem twoToIndEval_correct (d : ℕ) (x : TwoSATInst) :
    twoToIndEval d x (fun G => countIndSet G.2) = satCount2 x.2 := by
  have hb_pos : 0 < indBucket d := two_pow_pos_nat _
  unfold twoToIndEval; change (extractGridCoeffRat _ _ _ _ _).num.toNat / 2 = satCount2 x.2
  rw [extractGridCoeffRat_eq ((x.1 + 1) / indBucket d + 1) (indBucket d)
    (fun r => (2 : ℚ) ^ r.val) (strictMono_fin_inj two_pow_rat_strictMono) (fun _ => 0)
    (fun e => (((allIndSets (baseTwoGraph (expandUnitTwoCNF x.2) (expandUnitTwoCNF_distinct x.2))).filter
        fun S => indSkipVec hb_pos S = e).card : ℚ))
    (fun w => ((countIndSet (twoSATIndGraph x.2 (indBucket d) w).2 : ℕ) : ℚ))
    (fun w => twoSATIndGraph_count x.2 hb_pos w),
    baseTwoGraph_no_skip_card, expandUnitTwoCNF_satCount2,
    show (↑(2 * satCount2 x.2) : ℚ) = ((2 * satCount2 x.2 : ℕ) : ℚ) by rfl, Rat.num_natCast,
    Int.toNat_natCast, Nat.mul_div_right _ (by decide)]
private theorem twoToIndRed_count_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℕ, ∀ x : TwoSATInst, (twoToIndRed d x).length ^ d ≤ K * 2 ^ x.1 :=
  ⟨2 * (indBucket d + 1) ^ d, fun x => by
    dsimp only [twoToIndRed]; rw [List.length_map, length_allFinFuns]
    simpa [indBucket, Nat.max_eq_left hd] using bucket_exp_bound 1 d (x.1 + 1) x.1 hd (by omega)⟩
private theorem twoToIndRed_param_le (d : ℕ) (x : TwoSATInst) {y : GraphInst}
    (hy : y ∈ twoToIndRed d x) : y.1 ≤ (3 + indBucket d) * (x.1 + 1) := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy; dsimp only [twoSATIndGraph]; rw [foldTwinPendants_verts]
  have hsm := sum_indBucketWeights_le x.1 d w; simp only [List.map_map, Function.comp_def] at hsm ⊢
  rw [Nat.add_mul 3, Nat.mul_comm (indBucket d)]
  omega
private theorem twoToIndRed_size_le (d : ℕ) (x : TwoSATInst) {y : GraphInst}
    (hy : y ∈ twoToIndRed d x) : graphSize y + 1 ≤ (3 + indBucket d) * (twoSATSize x + 1) ^ 1 := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy; dsimp only [twoSATIndGraph, graphSize, twoSATSize]
  rw [foldTwinPendants_verts, pow_one]; have hsm := sum_indBucketWeights_le x.1 d w
  simp only [List.map_map, Function.comp_def] at hsm ⊢
  have h3 : (x.1 + 1) * indBucket d ≤ (x.1 + x.2.length + 1) * indBucket d := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul 3, Nat.mul_comm (indBucket d)]; omega
/-- **`Sparse #2-SAT → #IS` SERF:** `≤ O_d(2^{n/d})` linear-vertex `#IS` queries. -/
def sparseTwoSAT_to_indSet_serf (C : ℕ) : CountingSERF (sharpSparseTwoSAT C) (fun _ => sharpIndSet) where
  red d x := twoToIndRed d x.1; eval d x o := twoToIndEval d x.1 o
  local_eval d x o₁ o₂ heq := twoToIndEval_local d x.1 o₁ o₂ heq; correct d x := twoToIndEval_correct d x.1
  count_le d hd := let ⟨K, hK⟩ := twoToIndRed_count_le d hd; ⟨K, fun x => hK x.1⟩
  blowup d := 3 + indBucket d; param_le d x _ hy := twoToIndRed_param_le d x.1 hy
  size_le d := ⟨3 + indBucket d, 1, fun x _ hy => twoToIndRed_size_le d x.1 hy⟩
private theorem indVC_count_le (d : ℕ) : ∃ K : ℕ, ∀ x : GraphInst, ([x] : List GraphInst).length ^ d ≤ K * 2 ^ x.1 :=
  ⟨1, fun _ => by rw [List.length_singleton, one_pow, one_mul]; exact Nat.one_le_two_pow⟩
private theorem indVC_param_le (x y : GraphInst) (hy : y ∈ ([x] : List GraphInst)) : y.1 ≤ 1 * (x.1 + 1) := by
  rcases List.mem_singleton.mp hy with rfl; omega
private theorem indVC_size_le (x y : GraphInst) (hy : y ∈ ([x] : List GraphInst)) :
    graphSize y + 1 ≤ 1 * (graphSize x + 1) ^ 1 := by rcases List.mem_singleton.mp hy with rfl; simp
/-- Direct counting SERF equivalence `sharpIndSet → sharpVertexCover` via `countVertexCover_eq_countIndSet`. -/
def indSet_to_vertexCover_serf : CountingSERF sharpIndSet (fun _ => sharpVertexCover) where
  red _ x := [x]; eval _ x o := o x; local_eval _ x _o₁ _o₂ heq := heq x List.mem_cons_self
  correct _ x := countVertexCover_eq_countIndSet x.2; count_le d _ := indVC_count_le d; blowup _ := 1
  param_le _ x _ hy := indVC_param_le x _ hy; size_le _ := ⟨1, 1, fun x _ hy => indVC_size_le x _ hy⟩
/-- Under `#ETH`, `#INDEPENDENT-SET` (`sharpIndSet`) admits no `2^{o(n)}` counting algorithm. -/
theorem not_countSubExp_indSet_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M)
    (his : ∀ C : ℕ, (sparseTwoSAT_to_indSet_serf C).Efficient M) : ¬ CountSubExp M sharpIndSet := fun hsub =>
  let ⟨C₂, hnot⟩ := exists_not_countSubExp_sparseTwoSAT_of_sharpETH M heth hsp h2
  hnot (countSubExp_of_countingSERF (sparseTwoSAT_to_indSet_serf C₂) (his C₂) fun _ _ => hsub)
/-- Under `#ETH`, `#VERTEX-COVER` (`sharpVertexCover`) admits no `2^{o(n)}` counting algorithm. -/
theorem not_countSubExp_vertexCover_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M)
    (his : ∀ C : ℕ, (sparseTwoSAT_to_indSet_serf C).Efficient M)
    (hvc : indSet_to_vertexCover_serf.Efficient M) : ¬ CountSubExp M sharpVertexCover := fun hsub =>
  not_countSubExp_indSet_of_sharpETH M heth hsp h2 his (countSubExp_of_countingSERF _ hvc fun _ _ => hsub)
/-! #### Linear `#2-SAT → {-1,0,1,2,3}-Perm` (`2^{o(n)}`) & `{0,1}-Perm` (`2^{o(N / log N)}`) -/
/-- Matrix instance with entries in `{-1, 0, 1, 2, 3}`. -/
abbrev SignedMat3Inst := (N : ℕ) × { M : Fin N → Fin N → ℤ // ∀ i j, (M i j).natAbs ≤ 3 }
/-- Parameterized `#SIGNED-PERMANENT-3`: `(permMat N M).natAbs` parameterized by matrix dimension `N`. -/
noncomputable def sharpSignedPerm3 : CountParamProblem where
  Inst := SignedMat3Inst; param x := x.1; size x := x.1 * x.1; count x := (permMat x.1 x.2.1).natAbs
private def padTwoCNF {n : ℕ} (Ψ : TwoCNF n) : TwoCNF n :=
  Ψ ++ (List.finRange n).map fun i => ((i, true), (i, false))
private theorem padTwoCNF_length {n : ℕ} (Ψ : TwoCNF n) : (padTwoCNF Ψ).length = Ψ.length + n := by simp [padTwoCNF]
private theorem satCount2_padTwoCNF {n : ℕ} (Ψ : TwoCNF n) : satCount2 (padTwoCNF Ψ) = satCount2 Ψ := by
  unfold satCount2; refine congrArg List.length (List.filter_congr fun a _ => Bool.eq_iff_iff.mpr ?_)
  simp only [padTwoCNF, evalTwoCNF, List.all_append, List.all_map, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => by
    simp only [Function.comp_def, evalClause2, evalLit2]; cases a i <;> decide⟩⟩
private def occLit {n : ℕ} (Ψp : TwoCNF n) (occ : Fin (2 * Ψp.length)) : Lit2 n :=
  let cl := Ψp[occ.val / 2]'(Nat.div_lt_of_lt_mul (by omega))
  if occ.val % 2 = 0 then cl.1 else cl.2
private def varOccs {n : ℕ} (Ψp : TwoCNF n) (i : Fin n) : List (Fin (2 * Ψp.length)) :=
  (List.finRange (2 * Ψp.length)).filter fun occ => (occLit Ψp occ).1 == i
private def listCycleNext {α : Type} [DecidableEq α] (xs : List α) (a : α) : α :=
  if h : xs.length = 0 then a else xs[(xs.idxOf a + 1) % xs.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
private theorem listCycleNext_mem {α : Type} [DecidableEq α] {xs : List α} {a : α} (ha : a ∈ xs) :
    listCycleNext xs a ∈ xs := by
  have hne : xs.length ≠ 0 := List.length_pos_of_mem ha |>.ne'
  simp only [listCycleNext, hne, ↓reduceDIte]; exact List.getElem_mem _
private theorem listCycleNext_ne {α : Type} [DecidableEq α] {xs : List α} {a : α}
    (hnd : xs.Nodup) (hl : 2 ≤ xs.length) (ha : a ∈ xs) : listCycleNext xs a ≠ a := by
  simp only [listCycleNext, show xs.length ≠ 0 by omega, ↓reduceDIte]
  intro heq; have hi := List.idxOf_lt_length_of_mem ha
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans (List.getElem_idxOf hi).symm)
  rcases Nat.lt_or_ge (xs.idxOf a + 1) xs.length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
  · rw [show xs.idxOf a + 1 = xs.length by omega, Nat.mod_self] at hidx; omega
private theorem listCycleNext_injOn {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup) :
    Set.InjOn (listCycleNext xs) {a | a ∈ xs} := fun a ha b hb heq => by
  have hne : xs.length ≠ 0 := (List.length_pos_of_mem ha).ne'
  simp only [listCycleNext, hne, ↓reduceDIte] at heq; have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  have hia := List.idxOf_lt_length_of_mem ha; have hib := List.idxOf_lt_length_of_mem hb
  have hij : xs.idxOf a = xs.idxOf b := by
    by_cases ha1 : xs.idxOf a + 1 < xs.length <;> by_cases hb1 : xs.idxOf b + 1 < xs.length
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hidx; omega
    · rw [Nat.mod_eq_of_lt ha1, show xs.idxOf b + 1 = xs.length by omega, Nat.mod_self] at hidx; omega
    · rw [show xs.idxOf a + 1 = xs.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hidx; omega
    · omega
  exact Option.some.inj ((congrArg some (List.getElem_idxOf hia)).symm.trans
    ((List.getElem?_eq_getElem hia).symm.trans
      (by rw [hij, List.getElem?_eq_getElem hib]; exact congrArg some (List.getElem_idxOf hib))))
private def twoCycleNext {n : ℕ} (Ψ : TwoCNF n) (occ : Fin (2 * (padTwoCNF Ψ).length)) :
    Fin (2 * (padTwoCNF Ψ).length) :=
  listCycleNext (varOccs (padTwoCNF Ψ) (occLit (padTwoCNF Ψ) occ).1) occ
private theorem twoCycleNext_var {n : ℕ} (Ψ : TwoCNF n) (occ : Fin (2 * (padTwoCNF Ψ).length)) :
    (occLit (padTwoCNF Ψ) (twoCycleNext Ψ occ)).1 = (occLit (padTwoCNF Ψ) occ).1 := by
  have hm : occ ∈ varOccs (padTwoCNF Ψ) (occLit (padTwoCNF Ψ) occ).1 :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
  have hm' := List.mem_filter.mp (listCycleNext_mem hm); exact of_decide_eq_true hm'.2
private theorem twoCycleNext_ne {n : ℕ} (Ψ : TwoCNF n) (occ : Fin (2 * (padTwoCNF Ψ).length)) :
    twoCycleNext Ψ occ ≠ occ := by
  let Ψp := padTwoCNF Ψ; let i := (occLit Ψp occ).1
  have hnd : (varOccs Ψp i).Nodup := (List.nodup_finRange _).filter _
  have hm : occ ∈ varOccs Ψp i := List.mem_filter.mpr ⟨List.mem_finRange _, by simp only [i, beq_self_eq_true]⟩
  have hp1 : 2 * (Ψ.length + i.val) < 2 * Ψp.length := (by rw [padTwoCNF_length]; have := i.isLt; omega)
  let o₁ : Fin (2 * Ψp.length) := ⟨2 * (Ψ.length + i.val), hp1⟩
  let o₂ : Fin (2 * Ψp.length) := ⟨2 * (Ψ.length + i.val) + 1, by omega⟩
  have hpad : Ψp[Ψ.length + i.val]'(by rw [padTwoCNF_length]; omega) = ((i, true), (i, false)) := by
    simp only [Ψp, padTwoCNF, List.getElem_append_right (by omega : Ψ.length ≤ Ψ.length + i.val),
      Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange]
    exact Prod.ext (Prod.ext (Fin.ext rfl) rfl) (Prod.ext (Fin.ext rfl) rfl)
  have h1m : o₁ ∈ varOccs Ψp i := List.mem_filter.mpr ⟨List.mem_finRange _, by
    simp only [occLit, o₁, show (2 * (Ψ.length + i.val)) / 2 = Ψ.length + i.val by omega,
      show (2 * (Ψ.length + i.val)) % 2 = 0 by omega, ↓reduceIte, hpad, beq_self_eq_true]⟩
  have h2m : o₂ ∈ varOccs Ψp i := List.mem_filter.mpr ⟨List.mem_finRange _, by
    simp only [occLit, o₂, show (2 * (Ψ.length + i.val) + 1) / 2 = Ψ.length + i.val by omega,
      show (2 * (Ψ.length + i.val) + 1) % 2 ≠ 0 by omega, ↓reduceIte, hpad, beq_self_eq_true]⟩
  have hs : ({o₁, o₂} : Finset _).card ≤ (varOccs Ψp i).toFinset.card := Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr h1m,
      Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr h2m)⟩)
  rw [Finset.card_pair (fun h => by have hv := congrArg Fin.val h; simp [o₁, o₂] at hv),
    List.toFinset_card_of_nodup hnd] at hs
  exact listCycleNext_ne hnd hs hm
private theorem twoCycleNext_inj {n : ℕ} (Ψ : TwoCNF n) : Function.Injective (twoCycleNext Ψ) := fun o₁ o₂ h => by
  have hvar : (occLit (padTwoCNF Ψ) o₁).1 = (occLit (padTwoCNF Ψ) o₂).1 := by
    rw [← twoCycleNext_var Ψ o₁, h, twoCycleNext_var Ψ o₂]
  have hm1 : o₁ ∈ varOccs (padTwoCNF Ψ) (occLit (padTwoCNF Ψ) o₁).1 :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
  have hm2 : o₂ ∈ varOccs (padTwoCNF Ψ) (occLit (padTwoCNF Ψ) o₁).1 :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hvar]⟩
  exact listCycleNext_injOn (xs := varOccs (padTwoCNF Ψ) (occLit (padTwoCNF Ψ) o₁).1)
    ((List.nodup_finRange _).filter _) hm1 hm2 (by simpa only [twoCycleNext, hvar] using h)
private noncomputable def twoCyclePerm {n : ℕ} (Ψ : TwoCNF n) : Equiv.Perm (Fin (2 * (padTwoCNF Ψ).length)) :=
  Equiv.ofBijective (twoCycleNext Ψ) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨twoCycleNext_inj Ψ, rfl⟩)
private theorem permSum_cyclePin {N : ℕ} (π : Equiv.Perm (Fin N)) (hne : ∀ x, π x ≠ x) (pin : Fin N → Bool) :
    permSum (applyPinZero (fun x y : Fin N => if y = π x then (1 : ℤ) else 0) pin (fun x => !pin x)) =
      if (∀ x, pin (π x) = pin x) then 1 else 0 := by
  let M : Fin N → Fin N → ℤ := fun x y => if y = π x then 1 else 0; let M' := applyPinZero M pin (fun x => !pin x)
  change permSum M' = _; by_cases hcon : ∀ x, pin (π x) = pin x
  · rw [ite_eq_left_iff.mpr fun h => absurd hcon h]; unfold permSum
    let τf : Fin N → Fin N := fun x => if pin x then x else π x
    have hτ_inj : Function.Injective τf := fun x y h => by
      dsimp only [τf] at h; by_cases hx : pin x = true <;> by_cases hy : pin y = true <;>
        simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
      · exact h
      · rw [h, hcon y] at hx; exact absurd hx (by simp [hy])
      · rw [← h, hcon x] at hy; exact absurd hy (by simp [hx])
      · exact π.injective h
    let τ : Equiv.Perm (Fin N) :=
      Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, rfl⟩)
    have hprod_eq : ∀ σ : Equiv.Perm (Fin N), (∏ x : Fin N, M' x (σ x)) = if σ = τ then 1 else 0 := fun σ => by
      by_cases hσ : σ = τ
      · subst hσ; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]; refine Finset.prod_eq_one fun x _ => ?_
        dsimp only [M', applyPinZero, M, τ, Equiv.coe_ofBijective, τf]; by_cases hx : pin x = true; simp [hx]
        have hpx : pin x = false := Bool.eq_false_iff.mpr hx
        have hnx : pin (π x) = false := (by rw [hcon x]; exact hpx); simp [hpx, hnx, (hne x).symm]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hσ]
        have hex : ∃ x, σ x ≠ τ x := (by by_contra hno; push Not at hno; exact hσ (Equiv.ext hno))
        obtain ⟨x, hx⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        dsimp only [M', applyPinZero, M, τ, Equiv.coe_ofBijective, τf] at hx ⊢; by_cases hpx : pin x = true
        · simp only [hpx, Bool.true_or, ↓reduceIte] at hx ⊢; exact ite_eq_right_iff.mpr fun heq => absurd heq.symm hx
        · have hpf : pin x = false := Bool.eq_false_iff.mpr hpx; simp only [hpf, Bool.false_or, Bool.not_false]
          by_cases hpy : pin (σ x) = true
          · simp only [hpy, ↓reduceIte]; exact ite_eq_right_iff.mpr fun heq => by rw [← heq, hpf] at hpy; cases hpy
          · have hpyf : pin (σ x) = false := Bool.eq_false_iff.mpr hpy; simp only [hpyf, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : x = σ x; rw [← heq]; simp
            split_ifs with hcond hπ; exact absurd (of_decide_eq_true (Bool.and_elim_left hcond)) heq
            simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hx; exact absurd hπ hx; rfl
    simp only [hprod_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcon]
    have hex : ∃ x₀, pin x₀ = false ∧ pin (π x₀) = true := by
      by_contra hno; push Not at hno
      have hsub : Finset.univ.filter (fun x => pin (π x) = true) ⊆ Finset.univ.filter (fun x => pin x = true) :=
        fun x hx => by by_contra hf; exact hno x (Bool.eq_false_iff.mpr (by simpa using hf)) (Finset.mem_filter.mp hx).2
      have hcard : (Finset.univ.filter (fun x => pin (π x) = true)).card =
          (Finset.univ.filter (fun x => pin x = true)).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun ⟨x, hx⟩ => ⟨π x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩,
           fun ⟨y, hy⟩ => ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
             simpa using (Finset.mem_filter.mp hy).2⟩⟩,
           fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
      have heqs := Finset.eq_of_subset_of_card_le hsub hcard.ge
      apply hcon; intro x; apply Bool.eq_iff_iff.mpr; simpa using congrArg (x ∈ ·) heqs
    obtain ⟨x₀, hx0, hx1⟩ := hex
    unfold permSum; refine Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    dsimp only [M', applyPinZero, M]; by_cases hpy : pin (σ x₀) = true
    · simp [hx0, hpy]; intro h; rw [← h, hx0] at hpy; cases hpy
    · have hpyf : pin (σ x₀) = false := Bool.eq_false_iff.mpr hpy
      have hne_π : σ x₀ ≠ π x₀ := (fun h => by rw [h, hx1] at hpyf; cases hpyf)
      simp only [hx0, hpyf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
      by_cases hcond : (decide (x₀ = σ x₀)) = true <;> simp [hcond, hne_π]
private def clause2Mat (pos1 pos2 : Bool) : Fin 3 → Fin 3 → ℤ := fun r c => match pos1, pos2, r.val, c.val with
  | true, true, 0, 1 | true, true, 0, 2 | true, true, 1, 2 | true, true, 2, 0 | true, true, 2, 1 => 1
  | false, false, 0, 2 | false, false, 1, 2 | false, false, 2, 0 | false, false, 2, 1 | false, false, 2, 2 => 1
  | true, false, 0, 1 | true, false, 0, 2 | true, false, 1, 0 | true, false, 2, 0 | true, false, 2, 2 => 1
  | false, true, 0, 1 | false, true, 1, 0 | false, true, 1, 2 | false, true, 2, 1 | false, true, 2, 2 => 1
  | _, _, _, _ => 0
private theorem clause2Mat_natAbs_le_all :
    ∀ (pos1 pos2 : Bool) (r c : Fin 3), (clause2Mat pos1 pos2 r c).natAbs ≤ 1 := by decide
private theorem clause2Mat_natAbs_le (pos1 pos2 : Bool) (r c : Fin 3) : (clause2Mat pos1 pos2 r c).natAbs ≤ 1 :=
  clause2Mat_natAbs_le_all pos1 pos2 r c
private def fin3AtFn (k : Fin 6) (x : Fin 3) : Fin 3 := match k.val, x.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2 | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2 | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1 | _, 0 => 2 | _, 1 => 1 | _, _ => 0
private def fin3AtInv (k : Fin 6) (x : Fin 3) : Fin 3 := match k.val, x.val with
  | 3, 0 => 2 | 3, 1 => 0 | 3, _ => 1 | 4, 0 => 1 | 4, 1 => 2 | 4, _ => 0 | _, _ => fin3AtFn k x
private theorem fin3At_left_inv_all : ∀ (k : Fin 6) (x : Fin 3), fin3AtInv k (fin3AtFn k x) = x := by decide
private theorem fin3At_right_inv_all : ∀ (k : Fin 6) (x : Fin 3), fin3AtFn k (fin3AtInv k x) = x := by decide
private def fin3At (k : Fin 6) : Equiv.Perm (Fin 3) :=
  { toFun := fin3AtFn k
    invFun := fin3AtInv k
    left_inv := fin3At_left_inv_all k
    right_inv := fin3At_right_inv_all k }
private theorem fin3Perm_recover :
    ∀ (a b c x : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      fin3AtFn (match a.val, b.val with
        | 0, 1 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | _, 0 => 4 | _, _ => 5) x =
        if x = 0 then a else if x = 1 then b else c := by decide
private theorem fin3Perm_right_all :
    ∀ k : Fin 6, (match (fin3AtFn k 0).val, (fin3AtFn k 1).val with
      | 0, 1 => (0 : Fin 6) | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | _, 0 => 4 | _, _ => 5) = k := by decide
private def fin3PermEquiv : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  { toFun := fun σ => match (σ 0).val, (σ 1).val with
      | 0, 1 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | _, 0 => 4 | _, _ => 5
    invFun := fin3At
    left_inv := fun σ => Equiv.ext fun x => by
      have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
      have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
      change fin3AtFn _ x = σ x
      rw [fin3Perm_recover (σ 0) (σ 1) (σ 2) x h01 h02 h12]
      match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    right_inv := fin3Perm_right_all }
private theorem permSum_clause2_all : ∀ pos1 pos2 p0 p1 : Bool,
    (∑ k : Fin 6, ∏ i : Fin 3, applyPinZero (clause2Mat pos1 pos2)
      (fun i : Fin 3 => if i.val = 0 then p0 else if i.val = 1 then p1 else false)
      (fun i : Fin 3 => if i.val = 0 then !p0 else if i.val = 1 then !p1 else false)
      i (fin3AtFn k i)) =
      if ((p0 == pos1) && (p1 == pos2)) then 0 else 1 := by
  intro pos1 pos2 p0 p1; simp only [Fin.sum_univ_six, Fin.prod_univ_three]
  revert pos1 pos2 p0 p1; decide
private theorem permSum_clause2 (pos1 pos2 p0 p1 : Bool) : permSum (applyPinZero (clause2Mat pos1 pos2)
      (fun i : Fin 3 => if i.val = 0 then p0 else if i.val = 1 then p1 else false)
      (fun i : Fin 3 => if i.val = 0 then !p0 else if i.val = 1 then !p1 else false)) =
      if ((p0 == pos1) && (p1 == pos2)) then 0 else 1 := by
  unfold permSum; rw [← Equiv.sum_comp fin3PermEquiv.symm]
  exact permSum_clause2_all pos1 pos2 p0 p1
private theorem const_on_listCycleNext {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (f : α → Bool) (hstep : ∀ a ∈ xs, f (listCycleNext xs a) = f a) : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b := by
  have hbase : ∀ (k : ℕ) (hk : k < xs.length), f (xs[k]) = f (xs[0]'(Nat.zero_lt_of_lt hk)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk; have hk0 : k < xs.length := Nat.lt_of_succ_lt hk; have hmem : xs[k] ∈ xs := List.getElem_mem hk0
        have heq : listCycleNext xs xs[k] = xs[k + 1] := by
          have hne : xs.length ≠ 0 := by omega
          simp only [listCycleNext, hne, ↓reduceDIte, hnd.idxOf_getElem k hk0, Nat.mod_eq_of_lt hk]
        rw [← heq, hstep _ hmem, ih hk0]
  intro a ha b hb; obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb; exact (hbase ia hia).trans (hbase ib hib).symm
private theorem permSum_finProd3 {m : ℕ} (B : Fin m → Fin 3 → Fin 3 → ℤ) :
    permSum (fun x y : Fin m × Fin 3 => if x.1 = y.1 then B x.1 x.2 y.2 else 0) = ∏ c : Fin m, permMat 3 (B c) := by
  induction m with
  | zero =>
      rw [Fin.prod_univ_zero]; unfold permSum; rw [Fintype.sum_unique]; simp
  | succ m ih =>
      let e : (Fin m × Fin 3) ⊕ Fin 3 ≃ Fin (m + 1) × Fin 3 :=
        { toFun := fun z => z.elim (fun p => (p.1.castSucc, p.2)) (fun s => (Fin.last m, s))
          invFun := fun p => if h : p.1.val < m then .inl (⟨p.1.val, h⟩, p.2) else .inr p.2
          left_inv := fun z => by cases z with
            | inl p => simp [p.1.isLt]
            | inr s => simp [Fin.val_last]
          right_inv := fun p => by
            by_cases h : p.1.val < m
            · simp [h]
            · have hm : p.1 = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := p.1.isLt; omega)
              simp only [h, ↓reduceDIte]; exact Prod.ext hm.symm rfl }
      rw [← permSum_equiv e]
      have htri := permSum_sum_blockLowerTri
        (fun x y : (Fin m × Fin 3) ⊕ Fin 3 => if (e x).1 = (e y).1 then B (e x).1 (e x).2 (e y).2 else 0)
        fun a b => by dsimp only [e]; simp [Fin.castSucc_ne_last]
      rw [htri, Fin.prod_univ_castSucc, ← ih (fun c => B c.castSucc), ← permMat_eq_permSum]
      refine congrArg₂ (· * ·) (congrArg permSum ?_) (congrArg (permMat 3) ?_)
      · funext x y; dsimp only [e]; simp [Fin.castSucc_inj]
      · funext x y; exact ite_eq_left_iff.mpr fun h => absurd rfl h
private theorem stageDim_eq' (B₀ r : ℕ) : stageDim B₀ r = B₀ + 4 * r := by
  induction r with
  | zero => simp [stageDim]
  | succ r ih => simp [stageDim, ih]; omega
private def twoSATVtxEquiv (m : ℕ) : (Fin (2 * m) ⊕ (Fin m × Fin 3)) ⊕ Fin 1 ≃ Fin (5 * m + 1) :=
  (((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega : (2 * m + m * 3) + 1 = 5 * m + 1)))
private noncomputable def twoSATBaseMat {n : ℕ} (Ψ : TwoCNF n) :
    Fin (5 * (padTwoCNF Ψ).length + 1) → Fin (5 * (padTwoCNF Ψ).length + 1) → ℤ :=
  fun i j =>
    match (twoSATVtxEquiv (padTwoCNF Ψ).length).symm i,
        (twoSATVtxEquiv (padTwoCNF Ψ).length).symm j with
    | .inl (.inl r), .inl (.inl c) => if c = twoCyclePerm Ψ r then 1 else 0
    | .inl (.inr (k₁, s₁)), .inl (.inr (k₂, s₂)) =>
        if k₁ = k₂ then
          let cl := (padTwoCNF Ψ).get k₁
          clause2Mat cl.1.2 cl.2.2 s₁ s₂
        else 0
    | .inr _, .inr _ => 1
    | _, _ => 0
private theorem twoSATBaseMat_natAbs_le {n : ℕ} (Ψ : TwoCNF n) (a b) : (twoSATBaseMat Ψ a b).natAbs ≤ 1 := by
  dsimp only [twoSATBaseMat]
  generalize (twoSATVtxEquiv (padTwoCNF Ψ).length).symm a = sa
  generalize (twoSATVtxEquiv (padTwoCNF Ψ).length).symm b = sb
  rcases sa with (r | ⟨k₁, s₁⟩) | _ <;> rcases sb with (c | ⟨k₂, s₂⟩) | _ <;>
    dsimp only <;> (try split_ifs) <;> first | exact clause2Mat_natAbs_le _ _ _ _ | decide
private def twoSATVarIdx {n : ℕ} (Ψ : TwoCNF n) (occ : Fin (2 * (padTwoCNF Ψ).length)) :
    Fin (5 * (padTwoCNF Ψ).length + 1) :=
  twoSATVtxEquiv (padTwoCNF Ψ).length (.inl (.inl occ))
private def twoSATClIdx {n : ℕ} (Ψ : TwoCNF n) (occ : Fin (2 * (padTwoCNF Ψ).length)) :
    Fin (5 * (padTwoCNF Ψ).length + 1) :=
  twoSATVtxEquiv (padTwoCNF Ψ).length (.inl (.inr (⟨occ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩,
    if occ.val % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)))
private def twoSATUFn {n : ℕ} (Ψ : TwoCNF n) (k : ℕ) : Fin (5 * (padTwoCNF Ψ).length + 1) :=
  if hk : k < 2 * (padTwoCNF Ψ).length then twoSATVarIdx Ψ ⟨k, hk⟩ else ⟨0, Nat.succ_pos _⟩
private def twoSATCFn {n : ℕ} (Ψ : TwoCNF n) (k : ℕ) : Fin (5 * (padTwoCNF Ψ).length + 1) :=
  if hk : k < 2 * (padTwoCNF Ψ).length then twoSATClIdx Ψ ⟨k, hk⟩ else ⟨0, Nat.succ_pos _⟩
private noncomputable def twoSATPermMat {n : ℕ} (Ψ : TwoCNF n) :
    Fin (13 * (padTwoCNF Ψ).length + 1) → Fin (13 * (padTwoCNF Ψ).length + 1) → ℤ :=
  fun i j => splicePrefix (5 * (padTwoCNF Ψ).length + 1) (twoSATBaseMat Ψ)
    (twoSATUFn Ψ) (twoSATCFn Ψ) (2 * (padTwoCNF Ψ).length)
    (Fin.cast (by rw [stageDim_eq']; omega) i) (Fin.cast (by rw [stageDim_eq']; omega) j)
private theorem twoSATPermMat_natAbs_le_three {n : ℕ} (Ψ : TwoCNF n) (i j) :
    (twoSATPermMat Ψ i j).natAbs ≤ 3 :=
  splicePrefix_natAbs_le_three (fun a b => (twoSATBaseMat_natAbs_le Ψ a b).trans (by decide)) _ _ _ _ _
private theorem twoSAT_var_cl_disjoint {n : ℕ} (Ψ : TwoCNF n) : (∀ i j, i < j → j < 2 * (padTwoCNF Ψ).length →
      twoSATUFn Ψ i ≠ twoSATUFn Ψ j ∧ twoSATUFn Ψ i ≠ twoSATCFn Ψ j ∧
      twoSATCFn Ψ i ≠ twoSATUFn Ψ j ∧ twoSATCFn Ψ i ≠ twoSATCFn Ψ j) ∧
    (∀ k < 2 * (padTwoCNF Ψ).length, twoSATUFn Ψ k ≠ twoSATCFn Ψ k) := by
  have hvc : ∀ o₁ o₂ : Fin (2 * (padTwoCNF Ψ).length), twoSATVarIdx Ψ o₁ ≠ twoSATClIdx Ψ o₂ := fun o₁ o₂ h => by
    have hs := (twoSATVtxEquiv (padTwoCNF Ψ).length).injective h; cases hs
  have hv_inj : Function.Injective (twoSATVarIdx Ψ) := fun o₁ o₂ h => by
    have hs := (twoSATVtxEquiv (padTwoCNF Ψ).length).injective h; cases hs; rfl
  have hc_inj : Function.Injective (twoSATClIdx Ψ) := fun o₁ o₂ h => by
    have hs := (twoSATVtxEquiv (padTwoCNF Ψ).length).injective h; simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Fin.ext_iff] at hs; apply Fin.ext
    have h1 := hs.1; have h2 := hs.2; by_cases m1 : o₁.val % 2 = 0 <;> by_cases m2 : o₂.val % 2 = 0
    · omega
    · simp [m1, m2] at h2
    · simp [m1, m2] at h2
    · omega
  refine ⟨fun i j hij hj => ?_, fun k hk => ?_⟩
  · have hi : i < 2 * (padTwoCNF Ψ).length := by omega
    have hne : (⟨i, hi⟩ : Fin (2 * (padTwoCNF Ψ).length)) ≠ ⟨j, hj⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    dsimp only [twoSATUFn, twoSATCFn]; simp only [hi, hj, ↓reduceDIte]
    exact ⟨fun h => hne (hv_inj h), hvc _ _, (hvc _ _).symm, fun h => hne (hc_inj h)⟩
  · dsimp only [twoSATUFn, twoSATCFn]; simp only [hk, ↓reduceDIte]; exact hvc _ _
private theorem bool_neg_beq_and_false (b1 p1 b2 p2 : Bool) :
    (((!b1) == p1) && ((!b2) == p2)) = false ↔ (b1 == p1 || b2 == p2) = true := by
  cases b1 <;> cases p1 <;> cases b2 <;> cases p2 <;> decide
private theorem fin3_cases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide

private theorem twoSATPermMat_pin_term {n : ℕ} (Ψ : TwoCNF n)
    (b : Fin (2 * (padTwoCNF Ψ).length) → Bool)
    (hdisj : ∀ i j, i < j → j < 2 * (padTwoCNF Ψ).length →
      twoSATUFn Ψ i ≠ twoSATUFn Ψ j ∧ twoSATUFn Ψ i ≠ twoSATCFn Ψ j ∧
      twoSATCFn Ψ i ≠ twoSATUFn Ψ j ∧ twoSATCFn Ψ i ≠ twoSATCFn Ψ j)
    (hneq : ∀ k, k < 2 * (padTwoCNF Ψ).length → twoSATUFn Ψ k ≠ twoSATCFn Ψ k) :
    let Ψp := padTwoCNF Ψ; let m := Ψp.length; let B₀ := 5 * m + 1; let r := 2 * m
    let j0 : Fin m → Fin r := fun k => ⟨2 * k.val, by have := k.isLt; omega⟩
    let j1 : Fin m → Fin r := fun k => ⟨2 * k.val + 1, by have := k.isLt; omega⟩
    permMat B₀ (pinMany B₀ (twoSATBaseMat Ψ) (twoSATUFn Ψ) (twoSATCFn Ψ) r b) =
      if ((∀ occ, b (twoCyclePerm Ψ occ) = b occ) ∧
        ∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false)
      then 1 else 0 := by
  intro Ψp m B₀ r j0 j1
  let E := twoSATVtxEquiv m
  have hvc_ne : ∀ occ k : Fin r, twoSATVarIdx Ψ occ ≠ twoSATClIdx Ψ k := fun _ _ h => by
    cases E.injective h
  have hv_inj : ∀ o₁ o₂ : Fin r, twoSATVarIdx Ψ o₁ = twoSATVarIdx Ψ o₂ ↔ o₁ = o₂ := fun o₁ o₂ =>
    ⟨fun h => by cases E.injective h; rfl, fun h => by rw [h]⟩
  have hci : ∀ occ k : Fin r, twoSATClIdx Ψ occ = twoSATClIdx Ψ k → k = occ := fun occ k h => by
    have hs := E.injective h
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hs; apply Fin.ext
    by_cases m1 : occ.val % 2 = 0 <;> by_cases m2 : k.val % 2 = 0 <;> simp [m1, m2] at hs <;> omega
  rw [pinMany_eq_applyPinZero (twoSATBaseMat Ψ) (twoSATUFn Ψ) (twoSATCFn Ψ) r b hdisj hneq,
    permMat_eq_permSum, ← permSum_equiv E]
  let mkAt := fun (sw : Bool) (idx : Fin B₀) => (List.finRange r).any fun k =>
    if xor sw (b k) then idx == twoSATCFn Ψ k.val else idx == twoSATUFn Ψ k.val
  let pinAt := fun idx : Fin B₀ => (List.finRange r).any fun k =>
    if b k then idx == twoSATUFn Ψ k.val else idx == twoSATCFn Ψ k.val
  let zeroAt := fun idx : Fin B₀ => (List.finRange r).any fun k =>
    if b k then idx == twoSATCFn Ψ k.val else idx == twoSATUFn Ψ k.val
  have hpin_mk : pinAt = mkAt true := by
    ext i; exact congrArg (List.any (List.finRange r)) (funext fun k => by cases b k <;> rfl)
  have hzero_mk : zeroAt = mkAt false := by
    ext i; exact congrArg (List.any (List.finRange r)) (funext fun k => by cases b k <;> rfl)
  have hmk_spec : ∀ (sw isCl : Bool) (occ : Fin r),
      mkAt sw (if isCl then twoSATClIdx Ψ occ else twoSATVarIdx Ψ occ) = xor (!sw) (xor isCl (b occ)) := by
    intro sw isCl occ; apply Bool.eq_iff_iff.mpr
    simp only [mkAt, List.any_eq_true, List.mem_finRange, true_and]; constructor
    · rintro ⟨k, hk⟩; have hlt : k.val < 2 * (padTwoCNF Ψ).length := k.isLt
      dsimp only [twoSATUFn, twoSATCFn] at hk; simp only [hlt, ↓reduceDIte] at hk
      cases isCl
      · by_cases hxk : xor sw (b k) = true
        · simp only [hxk, ↓reduceIte, beq_iff_eq] at hk; exact absurd hk (hvc_ne occ k)
        · simp only [hxk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk; rcases (hv_inj occ k).mp hk with rfl
          cases sw <;> cases hbk : b occ <;>
            simp only [hbk, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true] at hxk ⊢ <;> exact absurd hxk (by decide)
      · by_cases hxk : xor sw (b k) = true
        · simp only [hxk, ↓reduceIte, beq_iff_eq] at hk; rcases hci occ k hk
          cases sw <;> cases hbk : b occ <;>
            simp only [hbk, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true] at hxk ⊢
        · simp only [hxk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk; exact absurd hk.symm (hvc_ne k occ)
    · intro h; refine ⟨occ, ?_⟩; have hlt : occ.val < 2 * (padTwoCNF Ψ).length := occ.isLt
      dsimp only [twoSATUFn, twoSATCFn]; simp only [hlt, ↓reduceDIte]
      cases isCl <;> cases sw <;> cases hbo : b occ <;>
        simp only [hbo, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        first | exact absurd h (by decide) | exact beq_self_eq_true _
  have hvar_eval (o : Fin r) : pinAt (twoSATVarIdx Ψ o) = b o := by
    rw [hpin_mk]; simpa using hmk_spec true false o
  have hvar_zero (o : Fin r) : zeroAt (twoSATVarIdx Ψ o) = !b o := by
    rw [hzero_mk]; simpa using hmk_spec false false o
  have hcl_eval (o : Fin r) : pinAt (twoSATClIdx Ψ o) = !b o := by
    rw [hpin_mk]; simpa using hmk_spec true true o
  have hcl_zero (o : Fin r) : zeroAt (twoSATClIdx Ψ o) = b o := by
    rw [hzero_mk]; simpa using hmk_spec false true o
  have hpz_none : ∀ x : Fin B₀, (∀ occ : Fin r, x ≠ twoSATVarIdx Ψ occ ∧ x ≠ twoSATClIdx Ψ occ) →
      pinAt x = false ∧ zeroAt x = false := fun x hx => by
    have hmk : ∀ sw, mkAt sw x = false := fun sw => Bool.eq_false_iff.mpr fun ht => by
      rcases List.any_eq_true.mp ht with ⟨k, _, hk⟩; have hlt : k.val < 2 * (padTwoCNF Ψ).length := k.isLt
      dsimp only [twoSATUFn, twoSATCFn] at hk; simp only [hlt, ↓reduceDIte] at hk
      split_ifs at hk <;> simp only [beq_iff_eq] at hk <;> first | exact (hx k).1 hk | exact (hx k).2 hk
    exact ⟨hpin_mk ▸ hmk true, hzero_mk ▸ hmk false⟩
  have h1_none := hpz_none (E (.inr 0)) fun occ =>
    ⟨(fun h => by cases E.injective h), (fun h => by cases E.injective h)⟩
  have htri1 := permSum_sum_blockLowerTri (fun x y : (Fin r ⊕ Fin m × Fin 3) ⊕ Fin 1 =>
      applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt (E x) (E y)) fun a b0 => by
    rw [Subsingleton.elim b0 0]; dsimp only [applyPinZero]
    have hne : E (.inl a) ≠ E (.inr 0) := (fun h => by cases E.injective h)
    by_cases hp : pinAt (E (.inl a)) = true
    · simp only [hp, Bool.true_or, ↓reduceIte, hne]
    · have hpf := Bool.eq_false_iff.mpr hp; simp only [hpf, h1_none.1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0
      · exact absurd (of_decide_eq_true (Bool.and_elim_left h0)) hne
      · dsimp only [twoSATBaseMat, m, Ψp, E]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; cases a <;> rfl
  have hunit1 : permSum (fun x y : Fin 1 =>
      applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt (E (.inr x)) (E (.inr y))) = 1 := by
    unfold permSum; rw [Fintype.sum_unique, Fin.prod_univ_one, Subsingleton.elim ((default : Equiv.Perm (Fin 1)) 0) 0]
    dsimp only [applyPinZero]
    simp only [h1_none.1, h1_none.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
    dsimp only [twoSATBaseMat, m, Ψp, E]; rw [Equiv.symm_apply_apply]
  have htri2 := permSum_sum_blockLowerTri (fun x y : Fin r ⊕ Fin m × Fin 3 =>
      applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt (E (.inl x)) (E (.inl y))) fun a ⟨k₂, s₂⟩ => by
    dsimp only [applyPinZero]
    have hne : E (.inl (.inl a)) ≠ E (.inl (.inr (k₂, s₂))) := (fun h => by cases E.injective h)
    by_cases hp : (pinAt (E (.inl (.inl a))) || pinAt (E (.inl (.inr (k₂, s₂))))) = true
    · simp only [hp, ↓reduceIte, hne]
    · have hpf := Bool.eq_false_iff.mpr hp; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0
      · exact absurd (of_decide_eq_true (Bool.and_elim_left h0)) hne
      · dsimp only [twoSATBaseMat, m, Ψp, E]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [htri1, hunit1, mul_one, htri2]
  have hleft : permSum (fun x y : Fin r => applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt
      (E (.inl (.inl x))) (E (.inl (.inl y)))) = if (∀ occ, b (twoCyclePerm Ψ occ) = b occ) then 1 else 0 := by
    have heq : (fun x y : Fin r => applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt
        (E (.inl (.inl x))) (E (.inl (.inl y)))) =
        applyPinZero (fun x y : Fin r => if y = twoCyclePerm Ψ x then 1 else 0) b (fun x => !b x) := by
      funext x y; change applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt (twoSATVarIdx Ψ x) (twoSATVarIdx Ψ y) = _
      dsimp only [applyPinZero]; simp only [hvar_eval x, hvar_eval y, hvar_zero x, hv_inj]
      by_cases hp : (b x || b y) = true
      · simp only [hp, ↓reduceIte]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (decide (x = y) && !b x) = true
        · simp only [h0, ↓reduceIte]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]; dsimp only [twoSATBaseMat, twoSATVarIdx]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [heq]; exact permSum_cyclePin (twoCyclePerm Ψ) (twoCycleNext_ne Ψ) b
  have hright : permSum (fun x y : Fin m × Fin 3 => applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt
      (E (.inl (.inr x))) (E (.inl (.inr y)))) =
      if (∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false) then 1
      else 0 := by
    let Bp : Fin m → Fin 3 → Fin 3 → ℤ := fun k => applyPinZero (clause2Mat Ψp[k.val].1.2 Ψp[k.val].2.2)
      (fun i => if i.val = 0 then !b (j0 k) else if i.val = 1 then !b (j1 k) else false)
      (fun i => if i.val = 0 then !(!b (j0 k)) else if i.val = 1 then !(!b (j1 k)) else false)
    have hps : ∀ (k : Fin m) (s : Fin 3),
        pinAt (E (.inl (.inr (k, s)))) = (if s.val = 0 then !b (j0 k) else if s.val = 1 then !b (j1 k) else false) ∧
        zeroAt (E (.inl (.inr (k, s)))) =
          (if s.val = 0 then b (j0 k) else if s.val = 1 then b (j1 k) else false) := fun k s => by
      rcases fin3_cases s with rfl | rfl | rfl
      · have hidx : E (.inl (.inr (k, (0 : Fin 3)))) = twoSATClIdx Ψ (j0 k) :=
          congrArg (fun p => E (.inl (.inr p)))
            (Prod.ext (Fin.ext (by simp [m, Ψp, j0])) (by simp [j0, Nat.mul_mod_right]))
        dsimp only [Fin.val_zero, ↓reduceIte]; rw [hidx]; exact ⟨hcl_eval _, hcl_zero _⟩
      · have hidx : E (.inl (.inr (k, (1 : Fin 3)))) = twoSATClIdx Ψ (j1 k) :=
          congrArg (fun p => E (.inl (.inr p))) (Prod.ext (Fin.ext (by simp [m, Ψp, j1]; omega)) (by simp [j1]))
        dsimp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; rw [hidx]; exact ⟨hcl_eval _, hcl_zero _⟩
      · refine hpz_none _ fun occ => ⟨(fun h => by cases E.injective h), (fun h => by
          have hs := E.injective h; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hs
          split_ifs at hs <;> simp at hs)⟩
    have heq : (fun x y : Fin m × Fin 3 => applyPinZero (twoSATBaseMat Ψ) pinAt zeroAt
        (E (.inl (.inr x))) (E (.inl (.inr y)))) = fun x y => if x.1 = y.1 then Bp x.1 x.2 y.2 else 0 := by
      funext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩; by_cases hk : k₁ = k₂
      · subst hk; simp only [↓reduceIte, Bp, applyPinZero]; have h1 := hps k₁ s₁; have h2 := hps k₁ s₂
        have hinj : (E (.inl (.inr (k₁, s₁))) = E (.inl (.inr (k₁, s₂)))) ↔ s₁ = s₂ :=
          ⟨fun h => by have := E.injective h; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
                       exact this.2, fun h => by rw [h]⟩
        have hmat : twoSATBaseMat Ψ (E (.inl (.inr (k₁, s₁)))) (E (.inl (.inr (k₁, s₂)))) =
            clause2Mat Ψp[k₁.val].1.2 Ψp[k₁.val].2.2 s₁ s₂ := by
          dsimp only [twoSATBaseMat, m, Ψp, E]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp only [↓reduceIte, List.get_eq_getElem]
        simp only [h1.1, h2.1, h1.2, hinj, hmat, Bool.not_not]
      · have hne : E (.inl (.inr (k₁, s₁))) ≠ E (.inl (.inr (k₂, s₂))) :=
          fun h => hk (by have := E.injective h; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
                          exact this.1)
        simp only [hk, ↓reduceIte, applyPinZero]
        by_cases hp : (pinAt (E (.inl (.inr (k₁, s₁)))) || pinAt (E (.inl (.inr (k₂, s₂))))) = true
        · simp only [hp, ↓reduceIte, hne]
        · have hpf := Bool.eq_false_iff.mpr hp; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h0
          · exact absurd (of_decide_eq_true (Bool.and_elim_left h0)) hne
          · dsimp only [twoSATBaseMat, m, Ψp, E]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            simp only [hk, ↓reduceIte]
    rw [heq, permSum_finProd3 Bp]; simp_rw [permMat_eq_permSum]; dsimp only [Bp]; simp_rw [permSum_clause2]
    by_cases hall : ∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false
    · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
      exact Finset.prod_eq_one fun k _ => ite_eq_right_iff.mpr fun h => absurd (h.symm.trans (hall k)) (by decide)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]; push Not at hall; rcases hall with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k)
        (ite_eq_left_iff.mpr fun h => absurd (Bool.eq_true_of_not_eq_false hk) h)
  rw [hleft, hright]
  by_cases h1 : ∀ occ, b (twoCyclePerm Ψ occ) = b occ <;>
    by_cases h2 : ∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false <;>
    simp [h1, h2]

private theorem twoSATPermMat_eq_count {n : ℕ} (Ψ : TwoCNF n) :
    permMat (13 * (padTwoCNF Ψ).length + 1) (twoSATPermMat Ψ) =
      4 ^ (2 * (padTwoCNF Ψ).length) * (satCount2 Ψ : ℤ) := by
  let Ψp := padTwoCNF Ψ; let m := Ψp.length; let B₀ := 5 * m + 1; let r := 2 * m
  let j0 : Fin m → Fin r := fun k => ⟨2 * k.val, by have := k.isLt; omega⟩
  let j1 : Fin m → Fin r := fun k => ⟨2 * k.val + 1, by have := k.isLt; omega⟩
  let good : (Fin r → Bool) → Prop := fun b =>
    (∀ occ, b (twoCyclePerm Ψ occ) = b occ) ∧
      ∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false
  have heq_dim : stageDim B₀ r = 13 * m + 1 := (by rw [stageDim_eq']; dsimp [B₀, r]; omega)
  rw [show permMat (13 * m + 1) (twoSATPermMat Ψ) = permMat (stageDim B₀ r)
      (splicePrefix B₀ (twoSATBaseMat Ψ) (twoSATUFn Ψ) (twoSATCFn Ψ) r) by
    rw [permMat_eq_permSum, permMat_eq_permSum]; exact permSum_equiv (finCongr heq_dim.symm) _]
  rcases twoSAT_var_cl_disjoint Ψ with ⟨hdisj, hneq⟩
  rw [permMat_splicePrefix (twoSATBaseMat Ψ) (twoSATUFn Ψ) (twoSATCFn Ψ) r hdisj hneq]
  refine congrArg (4 ^ (2 * m) * ·) ?_
  have hsum_all : ((PNP.IdealProofSystem.allAssignments r).map fun b => permMat B₀ (pinMany B₀ (twoSATBaseMat Ψ)
      (twoSATUFn Ψ) (twoSATCFn Ψ) r b)).sum =
      ∑ b : Fin r → Bool, permMat B₀ (pinMany B₀ (twoSATBaseMat Ψ) (twoSATUFn Ψ) (twoSATCFn Ψ) r b) := by
    rw [← List.sum_toFinset _ (mem_and_nodup_allAssignments r).2,
      show (PNP.IdealProofSystem.allAssignments r).toFinset = Finset.univ by
        ext b; simp [(mem_and_nodup_allAssignments r).1 b]]
  rw [hsum_all, Finset.sum_congr rfl fun b _ => twoSATPermMat_pin_term Ψ b hdisj hneq]
  let k0 : Fin n → Fin r := fun i => ⟨2 * (Ψ.length + i.val), by
    dsimp [r, m, Ψp]; rw [padTwoCNF_length]; have := i.isLt; omega⟩
  let assignToOcc : (Fin n → Bool) → (Fin r → Bool) := fun σ occ => σ (occLit Ψp occ).1
  have hpad_get : ∀ i : Fin n, Ψp[(Ψ.length + i.val)]'(by rw [padTwoCNF_length]; omega) =
      ((i, true), (i, false)) := fun i => by
    simp only [Ψp, padTwoCNF, List.getElem_append_right (by omega : Ψ.length ≤ Ψ.length + i.val),
      Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange]
    exact Prod.ext (Prod.ext (Fin.ext rfl) rfl) (Prod.ext (Fin.ext rfl) rfl)
  have hk0_lit : ∀ i : Fin n, occLit Ψp (k0 i) = (i, true) := fun i => by
    simp [occLit, k0, show (2 * (Ψ.length + i.val)) / 2 = Ψ.length + i.val by omega, hpad_get i]
  have hinj_a : Function.Injective assignToOcc := fun σ₁ σ₂ h => funext fun i => by
    simpa [assignToOcc, hk0_lit i] using congrFun h (k0 i)
  have hchar : ∀ b : Fin r → Bool, good b ↔
      ∃ σ : Fin n → Bool, evalTwoCNF Ψp σ = true ∧ assignToOcc σ = b := fun b => by
    have hl_occ (k : Fin m) : occLit Ψp (j0 k) = Ψp[k.val].1 ∧ occLit Ψp (j1 k) = Ψp[k.val].2 :=
      ⟨by simp [occLit, j0, show (2 * k.val) / 2 = k.val by omega],
       by simp [occLit, j1, show (2 * k.val + 1) / 2 = k.val by omega]⟩
    constructor
    · rintro ⟨hc, hcl⟩; let σ : Fin n → Bool := fun i => b (k0 i)
      have hpv : ∀ occ : Fin r, b occ = σ (occLit Ψp occ).1 := fun occ => by
        let i := (occLit Ψp occ).1
        exact const_on_listCycleNext (varOccs Ψp i) ((List.nodup_finRange _).filter _) b (fun x hx => by
            have hvarx : (occLit Ψp x).1 = i := of_decide_eq_true (List.mem_filter.mp hx).2
            have hcx := hc x; dsimp only [twoCyclePerm, Equiv.coe_ofBijective, twoCycleNext] at hcx; rwa [hvarx] at hcx)
          occ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [i]⟩)
          (k0 i) (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hk0_lit i]⟩)
      have hab : assignToOcc σ = b := funext fun occ => (hpv occ).symm; refine ⟨σ, ?_, hab⟩
      unfold evalTwoCNF; rw [List.all_eq_true]; intro c hc_mem
      rcases List.mem_iff_getElem.mp hc_mem with ⟨k, hk_lt, rfl⟩; have hk := hcl ⟨k, hk_lt⟩
      have hb1 : b (j0 ⟨k, hk_lt⟩) = σ Ψp[k].1.1 := (by rw [← hab]; simp [assignToOcc, (hl_occ ⟨k, hk_lt⟩).1])
      have hb2 : b (j1 ⟨k, hk_lt⟩) = σ Ψp[k].2.1 := (by rw [← hab]; simp [assignToOcc, (hl_occ ⟨k, hk_lt⟩).2])
      rw [hb1, hb2] at hk; unfold evalClause2 evalLit2
      exact (bool_neg_beq_and_false (σ Ψp[k].1.1) Ψp[k].1.2 (σ Ψp[k].2.1) Ψp[k].2.2).mp hk
    · rintro ⟨σ, hsat, rfl⟩; refine ⟨fun occ => ?_, fun k => ?_⟩
      · dsimp only [assignToOcc, twoCyclePerm, Equiv.coe_ofBijective]; rw [twoCycleNext_var]
      · have hcl := List.all_eq_true.mp hsat Ψp[k.val] (List.getElem_mem k.isLt)
        simp only [assignToOcc, (hl_occ k).1, (hl_occ k).2]; unfold evalClause2 evalLit2 at hcl
        exact (bool_neg_beq_and_false (σ Ψp[k.val].1.1) Ψp[k.val].1.2 (σ Ψp[k.val].2.1) Ψp[k.val].2.2).mpr hcl
  dsimp only [good] at hchar
  rw [← satCount2_padTwoCNF Ψ, satCount2_eq_card, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have eFin : { b : Fin r → Bool // b ∈ Finset.univ.filter fun b : Fin r → Bool =>
      (∀ occ, b (twoCyclePerm Ψ occ) = b occ) ∧
        ∀ k : Fin m, (((!b (j0 k)) == Ψp[k.val].1.2) && ((!b (j1 k)) == Ψp[k.val].2.2)) = false } ≃
      { σ : Fin n → Bool // evalTwoCNF Ψp σ = true } :=
    { toFun := fun ⟨b, hb⟩ => ⟨Classical.choose ((hchar b).mp (Finset.mem_filter.mp hb).2),
        (Classical.choose_spec ((hchar b).mp (Finset.mem_filter.mp hb).2)).1⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨assignToOcc σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar _).mpr ⟨σ, hσ, rfl⟩⟩⟩
      left_inv := fun ⟨b, hb⟩ => Subtype.ext (Classical.choose_spec ((hchar b).mp (Finset.mem_filter.mp hb).2)).2
      right_inv := fun ⟨σ, hσ⟩ =>
        Subtype.ext (hinj_a (Classical.choose_spec ((hchar _).mp ((hchar _).mpr ⟨σ, hσ, rfl⟩))).2) }
  rw [← Fintype.card_coe]; exact congrArg Nat.cast (Fintype.card_congr eFin)
/-- **`#2-SAT → Signed Permanent` SERF (`sparseTwoSAT_to_signedPerm3_serf`):** 1-query linear reduction. -/
noncomputable def sparseTwoSAT_to_signedPerm3_serf (C : ℕ) :
    CountingSERF (sharpSparseTwoSAT C) (fun _ => sharpSignedPerm3) where
  red _ x := [⟨13 * (padTwoCNF x.1.2).length + 1, twoSATPermMat x.1.2, twoSATPermMat_natAbs_le_three x.1.2⟩]
  eval _ x o := o ⟨13 * (padTwoCNF x.1.2).length + 1, twoSATPermMat x.1.2,
    twoSATPermMat_natAbs_le_three x.1.2⟩ / 4 ^ (2 * (padTwoCNF x.1.2).length)
  local_eval _ x _o₁ _o₂ heq := by rw [heq _ List.mem_cons_self]
  correct _ x := by
    dsimp only [sharpSignedPerm3, sharpSparseTwoSAT, probTwoSAT]; rw [twoSATPermMat_eq_count]
    rw [show (4 ^ (2 * (padTwoCNF x.1.2).length) * (satCount2 x.1.2 : ℤ)) =
        ((4 ^ (2 * (padTwoCNF x.1.2).length) * satCount2 x.1.2 : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast, Nat.mul_div_right _ (Nat.pow_pos (by decide : 0 < 4))]
  count_le d _ := ⟨1, fun x => by
    dsimp only [sharpSparseTwoSAT, probTwoSAT]; change (1 : ℕ) ^ d ≤ 1 * 2 ^ x.1.1
    simp only [one_pow, one_mul]; exact Nat.one_le_two_pow⟩
  blowup _ := 13 * (C + 1) + 1
  param_le _ x y hy := by
    rcases List.mem_singleton.mp hy with rfl; dsimp only [sharpSparseTwoSAT, sharpSignedPerm3, probTwoSAT] at *
    have hl : (padTwoCNF x.1.2).length ≤ (C + 1) * (x.1.1 + 1) := by
      rw [padTwoCNF_length, Nat.add_mul, Nat.one_mul]; have := x.2; omega
    have h13 : 13 * (padTwoCNF x.1.2).length ≤ 13 * ((C + 1) * (x.1.1 + 1)) := Nat.mul_le_mul_left 13 hl
    show 13 * (padTwoCNF x.1.2).length + 1 ≤ (13 * (C + 1) + 1) * (x.1.1 + 1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  size_le _ := ⟨(13 * (C + 1) + 1) ^ 2 + 1, 2, fun x y hy => by
    rcases List.mem_singleton.mp hy with rfl
    dsimp only [sharpSparseTwoSAT, sharpSignedPerm3, probTwoSAT, twoSATSize] at *
    have hl : (padTwoCNF x.1.2).length ≤ (C + 1) * (x.1.1 + 1) := by
      rw [padTwoCNF_length, Nat.add_mul, Nat.one_mul]; have := x.2; omega
    let N := 13 * (padTwoCNF x.1.2).length + 1
    have hN1 : N ≤ (13 * (C + 1) + 1) * (x.1.1 + x.1.2.length + 1) := by
      have h13 : 13 * (padTwoCNF x.1.2).length ≤ 13 * ((C + 1) * (x.1.1 + x.1.2.length + 1)) :=
        Nat.mul_le_mul_left 13 (hl.trans (Nat.mul_le_mul_left _ (by omega)))
      dsimp only [N]; rw [Nat.add_mul (13 * (C + 1)) 1, Nat.one_mul, Nat.mul_assoc]; omega
    have hN2 : N * N ≤ (13 * (C + 1) + 1) ^ 2 * (x.1.1 + x.1.2.length + 1) ^ 2 := by
      rw [← pow_two, ← mul_pow]; exact Nat.pow_le_pow_left hN1 2
    have h1 : 1 ≤ (x.1.1 + x.1.2.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [N] at hN2
    conv_rhs => rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hN2 h1⟩
/-- Under `#ETH`, `#{-1,0,1,2,3}-PERMANENT` (`sharpSignedPerm3`) admits no `2^{o(N)}` algorithm. -/
theorem not_countSubExp_signedPerm3_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M)
    (hp : ∀ C : ℕ, (sparseTwoSAT_to_signedPerm3_serf C).Efficient M) : ¬ CountSubExp M sharpSignedPerm3 :=
  fun hsub => let ⟨C₂, hnot⟩ := exists_not_countSubExp_sparseTwoSAT_of_sharpETH M heth hsp h2
  hnot (countSubExp_of_countingSERF (sparseTwoSAT_to_signedPerm3_serf C₂) (hp C₂) fun _ _ => hsub)
/-- Explicit `2`-vertex `{0,1}` diamond edge-weight gadget adding `+2` to entry `(u, v)` (`permSum` exact!). -/
def addDiamond01 {N : ℕ} (A : Fin N → Fin N → ℤ) (u v : Fin N) : (Fin N ⊕ Fin 2) → (Fin N ⊕ Fin 2) → ℤ
  | .inl i, .inl j => A i j
  | .inl i, .inr _ => if i = u then 1 else 0
  | .inr _, .inl j => if j = v then 1 else 0
  | .inr a, .inr b => if a = b then 1 else 0
private theorem fin2_eq_or_flip :
    ∀ c d : Fin 2, d = c ∨ d = ⟨1 - c.val, Nat.lt_succ_of_le (Nat.sub_le 1 c.val)⟩ := by decide
private theorem fin2_flip_ne :
    ∀ c : Fin 2, (⟨1 - c.val, Nat.lt_succ_of_le (Nat.sub_le 1 c.val)⟩ : Fin 2) ≠ c := by decide
private theorem fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide

private theorem addDiamond01_fix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin 2))
    (h0 : σ (.inr 0) = .inr 0) (h1 : σ (.inr 1) = .inr 1) :
    ∃ τ : Equiv.Perm (Fin N), σ = Equiv.sumCongr τ (Equiv.refl (Fin 2)) := by
  have hfix : ∀ b : Fin 2, σ (.inr b) = .inr b := fun b => by
    rcases fin2_cases b with rfl | rfl <;> assumption
  have hL (i : Fin N) : ∃ j : Fin N, σ (.inl i) = .inl j := by
    rcases hs : σ (.inl i) with j | b; exact ⟨j, rfl⟩
    exact absurd (σ.injective (hs.trans (hfix b).symm)) Sum.inl_ne_inr
  have hR (j : Fin N) : ∃ i : Fin N, σ.symm (.inl j) = .inl i := by
    rcases hs : σ.symm (.inl j) with i | b; exact ⟨i, rfl⟩
    have h := (congrArg σ hs).trans (hfix b); rw [σ.apply_symm_apply] at h; exact absurd h Sum.inl_ne_inr
  exact ⟨⟨fun i => Classical.choose (hL i), fun j => Classical.choose (hR j),
    fun i => by have := congrArg σ.symm (Classical.choose_spec (hL i))
                rw [σ.symm_apply_apply, Classical.choose_spec (hR _)] at this; exact Sum.inl.inj this.symm,
    fun j => by have := congrArg σ (Classical.choose_spec (hR j))
                rw [σ.apply_symm_apply, Classical.choose_spec (hL _)] at this; exact (Sum.inl.inj this).symm⟩,
    Equiv.ext fun z => by cases z with | inl i => exact Classical.choose_spec (hL i) | inr b => exact hfix b⟩

private theorem addDiamond01_other {N : ℕ} (A : Fin N → Fin N → ℤ) (u v : Fin N)
    (σ : Equiv.Perm (Fin N ⊕ Fin 2)) (hnz : ∀ z, addDiamond01 A u v z (σ z) ≠ 0)
    (c d : Fin 2) (hdc : d ≠ c) (hc : σ (.inr c) = .inl v) (hd : σ (.inr d) = .inr d) :
    ∃ τ : Equiv.Perm (Fin N), τ u = v ∧ σ = Equiv.swap (.inl v) (.inr c) * Equiv.sumCongr τ (Equiv.refl (Fin 2)) := by
  let sw := Equiv.swap (Sum.inl v : Fin N ⊕ Fin 2) (.inr c)
  have hsw_swap : ∀ e : Fin 2, (sw * σ) (.inr e) = .inr e := fun e => by
    rcases eq_or_ne e c with rfl | hne
    · simp [sw, Equiv.Perm.mul_apply, hc]
    · have hed : e = d := by
        rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
          rcases fin2_cases d with rfl | rfl <;> first | exact absurd rfl hne | exact absurd rfl hdc | rfl
      subst hed; simp only [sw, Equiv.Perm.mul_apply, hd]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => by cases h) (fun h => hdc (Sum.inr.inj h))
  rcases addDiamond01_fix (sw * σ) (hsw_swap 0) (hsw_swap 1) with ⟨τ, hτ⟩
  have hsuc : σ (.inl u) = .inr c := by
    rcases hs : σ (.inl u) with j | b
    · exfalso; rcases σ.surjective (.inr c) with ⟨x, hx⟩; cases x with
      | inl a => by_cases hau : a = u
                 · subst hau; rw [hs] at hx; cases hx
                 · exact hnz (.inl a) (by rw [hx]; simp [addDiamond01, hau])
      | inr e => by_cases hec : e = c
                 · subst hec; rw [hx] at hc; cases hc
                 · have hed : e = d := by
                     rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
                       rcases fin2_cases d with rfl | rfl <;> first | exact absurd rfl hec | exact absurd rfl hdc | rfl
                   subst hed; rw [hd] at hx; exact hec (Sum.inr.inj hx)
    · by_cases hbc : b = c
      · rw [hbc]
      · have hbd : b = d := by
          rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
            rcases fin2_cases d with rfl | rfl <;> first | exact absurd rfl hbc | exact absurd rfl hdc | rfl
        subst hbd; exact absurd (σ.injective (hs.trans hd.symm)) Sum.inl_ne_inr
  have htu : τ u = v := Sum.inl.inj (by
    have happ := congrArg (fun e : Equiv.Perm (Fin N ⊕ Fin 2) => e (.inl u)) hτ
    simp only [sw, Equiv.Perm.mul_apply, hsuc, Equiv.swap_apply_right, Equiv.sumCongr_apply, Sum.map_inl] at happ
    exact happ.symm)
  exact ⟨τ, htu, by dsimp only [sw] at hτ; rw [← hτ, ← mul_assoc, Equiv.swap_mul_self, one_mul]⟩

private theorem addDiamond01_prod_off {N : ℕ} (A : Fin N → Fin N → ℤ) (u v : Fin N)
    (σ : Equiv.Perm (Fin N ⊕ Fin 2)) (τ : Equiv.Perm (Fin N)) (c d : Fin 2) (hdc : d ≠ c)
    (hsu : σ (.inl u) = .inr c) (hsc : σ (.inr c) = .inl v) (hso : σ (.inr d) = .inr d)
    (hsi : ∀ i ≠ u, σ (.inl i) = .inl (τ i)) :
    (∏ z : Fin N ⊕ Fin 2, addDiamond01 A u v z (σ z)) = ∏ i ∈ Finset.univ.erase u, A i (τ i) := by
  rw [Fintype.prod_sum_type]
  rw [show (∏ i : Fin N, addDiamond01 A u v (.inl i) (σ (.inl i))) = ∏ i ∈ Finset.univ.erase u, A i (τ i) by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => addDiamond01 A u v (.inl i) (σ (.inl i))) (Finset.mem_univ u),
      hsu]
    simp only [addDiamond01, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun i hi => by rw [hsi i (Finset.mem_erase.mp hi).1],
    show (∏ b : Fin 2, addDiamond01 A u v (.inr b) (σ (.inr b))) = 1 by
      rw [Fin.prod_univ_two]
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
        first | exact absurd rfl hdc | (rw [hsc, hso]; simp [addDiamond01]), mul_one]

/-- **Weight-Doubling Gadget (`permSum_addDiamond01`):** `addDiamond01 A u v` adds `2` to entry `(u, v)`. -/
theorem permSum_addDiamond01 {N : ℕ} (A : Fin N → Fin N → ℤ) (u v : Fin N) :
    permSum (addDiamond01 A u v) = permSum (fun i j => if i = u ∧ j = v then A i j + 2 else A i j) := by
  let B := addDiamond01 A u v; let A' := fun i j => if i = u ∧ j = v then A i j + 2 else A i j
  let lift0 : Equiv.Perm (Fin N) → Equiv.Perm (Fin N ⊕ Fin 2) := fun τ => Equiv.sumCongr τ (Equiv.refl (Fin 2))
  let lift1 : Equiv.Perm (Fin N) → Equiv.Perm (Fin N ⊕ Fin 2) := fun τ => Equiv.swap (.inl v) (.inr 0) * lift0 τ
  let lift2 : Equiv.Perm (Fin N) → Equiv.Perm (Fin N ⊕ Fin 2) := fun τ => Equiv.swap (.inl v) (.inr 1) * lift0 τ
  have hl0_inj : Function.Injective lift0 := fun _ _ h => Equiv.ext fun i =>
    Sum.inl.inj (congrArg (fun e : Equiv.Perm (Fin N ⊕ Fin 2) => e (.inl i)) h)
  have hl1_inj : Function.Injective lift1 := fun _ _ h => hl0_inj (mul_left_cancel h)
  have hl2_inj : Function.Injective lift2 := fun _ _ h => hl0_inj (mul_left_cancel h)
  let F := Finset.univ.filter fun τ : Equiv.Perm (Fin N) => τ u = v
  let S0 := Finset.univ.image lift0; let S1 := F.image lift1; let S2 := F.image lift2
  have h01_ne : (Sum.inr 0 : Fin N ⊕ Fin 2) ≠ Sum.inr 1 := fun h => by cases h
  have hinr0_v : (Sum.inr 0 : Fin N ⊕ Fin 2) ≠ Sum.inl v := fun h => by cases h
  have hS01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun _ h0 h1 => by
    rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
    have h0' := congrArg (fun e : Equiv.Perm (Fin N ⊕ Fin 2) => e (.inr 0)) heq
    simp [lift0, lift1, Equiv.Perm.mul_apply] at h0'
  have hS02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun _ h0 h2 => by
    rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    have h1' := congrArg (fun e : Equiv.Perm (Fin N ⊕ Fin 2) => e (.inr 1)) heq
    simp [lift0, lift2, Equiv.Perm.mul_apply] at h1'
  have hS12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨τ1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨τ2, _, heq⟩
    have h0' := congrArg (fun e : Equiv.Perm (Fin N ⊕ Fin 2) => e (.inr 0)) heq
    rw [show lift1 τ1 (.inr 0) = .inl v by simp [lift1, lift0, Equiv.Perm.mul_apply],
      show lift2 τ2 (.inr 0) = .inr 0 by
        simp [lift2, lift0, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hinr0_v h01_ne]] at h0'; cases h0'
  have hrest : ∀ σ : Equiv.Perm (Fin N ⊕ Fin 2), σ ∉ S0 ∪ (S1 ∪ S2) → (∏ z, B z (σ z)) = 0 := fun σ hnot => by
    by_contra hne0; have hnz : ∀ z, B z (σ z) ≠ 0 := fun z hz => hne0 (Finset.prod_eq_zero (Finset.mem_univ z) hz)
    have h_inr : ∀ c : Fin 2, σ (.inr c) = .inr c ∨ σ (.inr c) = .inl v := fun c => by
      have h := hnz (.inr c); rcases hs : σ (.inr c) with j | b <;> rw [hs] at h
      · exact Or.inr (congrArg Sum.inl (by by_contra hne; exact h (ite_eq_right_iff.mpr fun hm => absurd hm hne)))
      · by_cases hbc : b = c
        · exact Or.inl (congrArg Sum.inr hbc)
        · exact absurd (by simp [B, addDiamond01, Ne.symm hbc] : B (.inr c) (.inr b) = 0) h
    rcases h_inr 0 with h0 | h0 <;> rcases h_inr 1 with h1 | h1
    · rcases addDiamond01_fix σ h0 h1 with ⟨τ, rfl⟩
      exact hnot (Finset.mem_union_left (S1 ∪ S2) (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩))
    · rcases addDiamond01_other A u v σ hnz 1 0 (by decide) h1 h0 with ⟨τ, htu, rfl⟩
      exact hnot (Finset.mem_union_right S0 (Finset.mem_union_right S1
        (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu⟩, rfl⟩)))
    · rcases addDiamond01_other A u v σ hnz 0 1 (by decide) h0 h1 with ⟨τ, htu, rfl⟩
      exact hnot (Finset.mem_union_right S0 (Finset.mem_union_left S2
        (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu⟩, rfl⟩)))
    · exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (σ.injective (h0.trans h1.symm)))
  unfold permSum
  rw [← Finset.sum_subset (Finset.subset_univ (S0 ∪ (S1 ∪ S2))) (fun σ _ hn => hrest σ hn),
    Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS01, hS02⟩), Finset.sum_union hS12,
    Finset.sum_image (fun _ _ _ _ h => hl0_inj h), Finset.sum_image (fun _ _ _ _ h => hl1_inj h),
    Finset.sum_image (fun _ _ _ _ h => hl2_inj h)]
  have hsum0 : (∑ τ : Equiv.Perm (Fin N), ∏ z, B z (lift0 τ z)) = ∑ τ : Equiv.Perm (Fin N), ∏ i, A i (τ i) :=
    Finset.sum_congr rfl fun τ _ => by rw [Fintype.prod_sum_type, Fin.prod_univ_two]; simp [B, addDiamond01, lift0]
  have hsum_c : ∀ (c : Fin 2), (∑ τ ∈ F, ∏ z, B z ((Equiv.swap (Sum.inl v : Fin N ⊕ Fin 2) (.inr c) * lift0 τ) z)) =
      ∑ τ ∈ F, ∏ i ∈ Finset.univ.erase u, A i (τ i) := fun c => Finset.sum_congr rfl fun τ hτ => by
    have htu : τ u = v := (Finset.mem_filter.mp hτ).2
    have ho_v : (Sum.inr ⟨1 - c.val, by omega⟩ : Fin N ⊕ Fin 2) ≠ Sum.inl v := fun h => by cases h
    have ho_c : (Sum.inr ⟨1 - c.val, by omega⟩ : Fin N ⊕ Fin 2) ≠ Sum.inr c :=
      fun h => fin2_flip_ne c (Sum.inr.inj h)
    refine addDiamond01_prod_off A u v (Equiv.swap (Sum.inl v : Fin N ⊕ Fin 2) (.inr c) * lift0 τ) τ c
      ⟨1 - c.val, by omega⟩ (fin2_flip_ne c)
      (by simp [lift0, Equiv.Perm.mul_apply, htu]) (by simp [lift0, Equiv.Perm.mul_apply])
      (by simp [lift0, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ho_v ho_c]) fun i hi => by
        have hne : τ i ≠ v := fun heq => hi (τ.injective (heq.trans htu.symm))
        simp [lift0, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h => hne (Sum.inl.inj h)) Sum.inl_ne_inr]
  rw [hsum0]; change _ + ((∑ τ ∈ F, ∏ z, B z (lift1 τ z)) + (∑ τ ∈ F, ∏ z, B z (lift2 τ z))) = _
  dsimp only [lift1, lift2]; rw [hsum_c 0, hsum_c 1, Finset.sum_filter]
  have hrhs : ∀ τ : Equiv.Perm (Fin N), (∏ i : Fin N, A' i (τ i)) = (∏ i : Fin N, A i (τ i)) +
      ((if τ u = v then ∏ i ∈ Finset.univ.erase u, A i (τ i) else 0) +
       (if τ u = v then ∏ i ∈ Finset.univ.erase u, A i (τ i) else 0)) := fun τ => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => A' i (τ i)) (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ (fun i => A i (τ i)) (Finset.mem_univ u),
      Finset.prod_congr rfl fun i hi => show A' i (τ i) = A i (τ i) from
        ite_eq_right_iff.mpr fun h => absurd h.1 (Finset.mem_erase.mp hi).1]
    dsimp only [A']; by_cases htu : τ u = v <;> simp [htu, add_mul, two_mul]
  change _ = ∑ τ : Equiv.Perm (Fin N), ∏ i : Fin N, A' i (τ i); simp_rw [hrhs, Finset.sum_add_distrib]
/-- Sub-exponential `{N / log N}` time bound `T x ^ b ≤ K * 2 ^ (a * (P.param x / Nat.log2 (P.param x + 4))) * ...`. -/
def CountExpBoundDivLog (P : CountParamProblem) (a b : ℕ) (T : P.Inst → ℕ) : Prop :=
  ∃ K c : ℕ, ∀ x : P.Inst, T x ^ b ≤ K * 2 ^ (a * (P.param x / Nat.log2 (P.param x + 4))) * (P.size x + 1) ^ c
/-- `2^{o(N / log N)}` solvability in `M`. -/
def CountSubExpDivLog (M : CountTimeModel) (P : CountParamProblem) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ T : P.Inst → ℕ, CountExpBoundDivLog P 1 b T ∧ M.Solves P T
/-- **`{0, 1}`-Permanent `2^{o(N / log N)}` `#ETH` Lower Bound (`not_countSubExpDivLog_perm01_of_sharpETH`):**
if CRT/binary `{0, 1}` reductions map `sharpSparseTwoSAT C` to `sharpPerm01` with dimension
`N ≤ D_C * n * (Nat.log2 (n + 4) + 1)` and `2^{o(n)}` query count, then under `#ETH`, `sharpPerm01`
admits no `2^{o(N / log N)}` counting algorithm. -/
theorem not_countSubExpDivLog_perm01_of_sharpETH (M : CountTimeModel)
    (heth : SharpETH M) (hsp : sharpThreeSAT_to_sparse_serf.Efficient M)
    (h2 : ∀ C : ℕ, (sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M)
    (hcrt : ∀ C b : ℕ, 1 ≤ b → CountSubExpDivLog M sharpPerm01 → CountInTime M (sharpSparseTwoSAT C) 1 b) :
    ¬ CountSubExpDivLog M sharpPerm01 := by
  obtain ⟨C₂, hnot⟩ := exists_not_countSubExp_sparseTwoSAT_of_sharpETH M heth hsp h2
  intro hsub; exact hnot (fun b hb => hcrt C₂ b hb hsub)
/-! ## Section 3: Tutte Polynomial, Hyperbola Collapse, `#3-Coloring`, & Brylawski `k`-Stretch / `k`-Thickening -/
/-- Brylawski `k`-stretch polynomial factor `S_k(x) := ∑ j < k, x ^ j`. -/
def stretchFactor (k : ℕ) (x : ℚ) : ℚ := ∑ j ∈ Finset.range k, x ^ j
/-- Geometric telescope `(x - 1) * S_k(x) = x ^ k - 1`. -/
theorem stretchFactor_mul_sub (k : ℕ) (x : ℚ) : (x - 1) * stretchFactor k x = x ^ k - 1 := by
  induction k with | zero => simp [stretchFactor] | succ k ih =>
  rw [stretchFactor, Finset.sum_range_succ, mul_add, ← stretchFactor, ih, pow_succ]
  rw [sub_mul, one_mul, mul_comm x (x ^ k), add_comm (x ^ k - 1), sub_add_sub_cancel]
/-- Computable multigraph on `n` vertices and `m` indexed edges (allowing loops and parallel edges). -/
structure MultiGraph (n m : ℕ) : Type where
  -- Ordered endpoint pair `(u, v)` for edge `e : Fin m`.
  endpoints : Fin m → Fin n × Fin n
/-- Symmetric Boolean adjacency predicate induced by multigraph edge subset `E : Finset (Fin m)`. -/
def mgAdj {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u v : Fin n) : Bool :=
  (List.finRange m).any fun e => decide (e ∈ E) &&
    (((G.endpoints e).1 == u && (G.endpoints e).2 == v) || ((G.endpoints e).2 == u && (G.endpoints e).1 == v))
/-- Computable BFS reachability in `(G, E)` via `Val79CountingReductionCore.bfsReach`. -/
def mgReach {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u v : Fin n) : Bool := bfsReach (mgAdj G E) u v
/-- Canonical component-root indicator: `u` is the smallest vertex in its `(G, E)`-component. -/
def isCompRoot {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u : Fin n) : Bool :=
  decide (∀ w : Fin n, w < u → mgReach G E u w = false)
/-- Number of connected components of `(G, E)`. -/
def numComps {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun u => isCompRoot G E u = true).card
/-- Spanning-forest rank `r(E) := n - c(E)` of edge subset `E`. -/
def graphRank {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) : ℕ := n - numComps G E
/-- Circuit nullity `|E| - r(E)` of edge subset `E`. -/
def nullity {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) : ℕ := E.card - graphRank G E
/-- Bivariate Tutte polynomial `∑ E ⊆ [m], (x - 1) ^ (r(G) - r(E)) * (y - 1) ^ (|E| - r(E))`. -/
def tuttePoly {n m : ℕ} (G : MultiGraph n m) (x y : ℚ) : ℚ :=
  ∑ E : Finset (Fin m), (x - 1) ^ (graphRank G Finset.univ - graphRank G E) * (y - 1) ^ nullity G E
private theorem mgAdj_eq_true_iff {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u v : Fin n) :
    mgAdj G E u v = true ↔
      ∃ e ∈ E, ((G.endpoints e).1 = u ∧ (G.endpoints e).2 = v) ∨ ((G.endpoints e).1 = v ∧ (G.endpoints e).2 = u) := by
  simp only [mgAdj, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, h.elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩⟩
private theorem mgAdj_symm {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u v : Fin n) :
    mgAdj G E u v = mgAdj G E v u := Bool.eq_iff_iff.mpr (by
  simp only [mgAdj_eq_true_iff]; exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩)
private theorem mgReach_refl {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u : Fin n) :
    mgReach G E u u = true := (bfsReach_iff_reflTransGen (mgAdj G E) u u).mpr Relation.ReflTransGen.refl
private theorem mgReach_symm {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) {u v : Fin n}
    (h : mgReach G E u v = true) : mgReach G E v u = true := by
  rw [mgReach, bfsReach_iff_reflTransGen] at h ⊢
  induction h with | refl => exact .refl | tail _ hs ih => exact .head (by rwa [mgAdj_symm]) ih
private theorem mgReach_trans {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) {u v w : Fin n}
    (h1 : mgReach G E u v = true) (h2 : mgReach G E v w = true) : mgReach G E u w = true := by
  rw [mgReach, bfsReach_iff_reflTransGen] at h1 h2 ⊢; exact h1.trans h2
private theorem mgReach_mono {n m : ℕ} (G : MultiGraph n m) {E₁ E₂ : Finset (Fin m)} (hsub : E₁ ⊆ E₂)
    {u v : Fin n} (h : mgReach G E₁ u v = true) : mgReach G E₂ u v = true := by
  rw [mgReach, bfsReach_iff_reflTransGen] at h ⊢
  induction h with | refl => exact .refl | tail _ hs ih =>
  rw [mgAdj_eq_true_iff] at hs; obtain ⟨e, he, huv⟩ := hs
  exact Relation.ReflTransGen.tail ih ((mgAdj_eq_true_iff _ _ _ _).mpr ⟨e, hsub he, huv⟩)
private def compRoot {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u : Fin n) : Fin n :=
  (Finset.univ.filter fun w => mgReach G E u w = true).min'
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mgReach_refl G E u⟩⟩
private theorem compRoot_reach {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u : Fin n) :
    mgReach G E u (compRoot G E u) = true :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun w => mgReach G E u w = true) _)).2
private theorem compRoot_le {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) {u w : Fin n}
    (h : mgReach G E u w = true) : compRoot G E u ≤ w :=
  Finset.min'_le _ w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
private theorem compRoot_eq_of_reach {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) {u v : Fin n}
    (h : mgReach G E u v = true) : compRoot G E u = compRoot G E v :=
  le_antisymm (compRoot_le G E (mgReach_trans G E h (compRoot_reach G E v)))
    (compRoot_le G E (mgReach_trans G E (mgReach_symm G E h) (compRoot_reach G E u)))
private theorem isCompRoot_compRoot {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (u : Fin n) :
    isCompRoot G E (compRoot G E u) = true := by
  rw [isCompRoot, decide_eq_true_eq]; intro w hw
  exact Bool.eq_false_iff.mpr fun hr =>
    absurd (compRoot_le G E (mgReach_trans G E (compRoot_reach G E u) hr)) (not_le.mpr hw)
private theorem isCompRoot_iff_compRoot_eq {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (r : Fin n) :
    isCompRoot G E r = true ↔ compRoot G E r = r :=
  ⟨fun hr => le_antisymm (compRoot_le G E (mgReach_refl G E r)) (by
      by_contra hlt; exact absurd (decide_eq_true_eq.mp hr _ (not_le.mp hlt)) (by simp [compRoot_reach])),
    fun hr => hr ▸ isCompRoot_compRoot G E r⟩
private theorem numComps_le {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) : numComps G E ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)
private theorem card_sub_filter {α : Type} [Fintype α] [DecidableEq α] (p : α → Bool) :
    Fintype.card { x : α // p x = true } = (Finset.univ.filter fun x => p x = true).card := by
  rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
private theorem numComps_mono {n m : ℕ} (G : MultiGraph n m) {E₁ E₂ : Finset (Fin m)} (h : E₁ ⊆ E₂) :
    numComps G E₂ ≤ numComps G E₁ := Finset.card_le_card fun r hr => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCompRoot, decide_eq_true_eq] at hr ⊢
  exact fun w hw => Bool.eq_false_iff.mpr fun h1 => absurd ((hr w hw).symm.trans (mgReach_mono G h h1)) (by decide)
/-- Spanning rank `graphRank` is monotone under edge inclusion `E₁ ⊆ E₂`. -/
theorem graphRank_mono {n m : ℕ} (G : MultiGraph n m) {E₁ E₂ : Finset (Fin m)} (h : E₁ ⊆ E₂) :
    graphRank G E₁ ≤ graphRank G E₂ := Nat.sub_le_sub_left (numComps_mono G h) n
private theorem mgReach_insert_endpoints {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) (e : Fin m)
    {a b : Fin n} (hins : mgReach G (insert e E) a b = true) (hnot : mgReach G E a b = false) :
    (mgReach G E a (G.endpoints e).1 = true ∨ mgReach G E a (G.endpoints e).2 = true) ∧
      (mgReach G E b (G.endpoints e).1 = true ∨ mgReach G E b (G.endpoints e).2 = true) := by
  have h1 : ∀ {x y : Fin n}, mgReach G (insert e E) x y = true →
      mgReach G E x y = true ∨ mgReach G E x (G.endpoints e).1 = true ∨ mgReach G E x (G.endpoints e).2 = true := by
    intro x y hxy; rw [mgReach, bfsReach_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact Or.inl (mgReach_refl G E x)
    | @tail u v _ huv ih =>
      rcases ih with hxu | h1' | h2'
      · rw [mgAdj_eq_true_iff] at huv; obtain ⟨e', he', hev⟩ := huv; rcases Finset.mem_insert.mp he' with rfl | heE
        · exact hev.elim (fun ⟨h, _⟩ => Or.inr (Or.inl (h ▸ hxu))) (fun ⟨_, h⟩ => Or.inr (Or.inr (h ▸ hxu)))
        · exact Or.inl (mgReach_trans G E hxu ((bfsReach_iff_reflTransGen _ _ _).mpr
            (Relation.ReflTransGen.single ((mgAdj_eq_true_iff G E _ _).mpr ⟨e', heE, hev⟩))))
      · exact Or.inr (Or.inl h1')
      · exact Or.inr (Or.inr h2')
  rcases h1 hins with hab | ha12; exact absurd (hnot.symm.trans hab) (by decide)
  rcases h1 (mgReach_symm G (insert e E) hins) with hba | hb12
  · exact absurd (hnot.symm.trans (mgReach_symm G E hba)) (by decide)
  · exact ⟨ha12, hb12⟩
private theorem graphRank_le_card {n m : ℕ} (G : MultiGraph n m) (E : Finset (Fin m)) : graphRank G E ≤ E.card := by
  suffices h : n ≤ numComps G E + E.card by unfold graphRank; omega
  induction E using Finset.induction with
  | empty =>
    have hem : numComps G ∅ = n := by
      unfold numComps
      rw [show (Finset.univ.filter fun u : Fin n => isCompRoot G ∅ u = true) = Finset.univ by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCompRoot, decide_eq_true_eq]
        refine ⟨fun _ => trivial, fun _ w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
        rw [mgReach, bfsReach_iff_reflTransGen] at hr; rcases hr with _ | ⟨_, hs⟩; exact lt_irrefl _ hw
        rw [mgAdj_eq_true_iff] at hs; exact Finset.notMem_empty _ hs.choose_spec.1,
        Finset.card_univ, Fintype.card_fin]
    omega
  | @insert e E he ih =>
    have hstep : numComps G E ≤ numComps G (insert e E) + 1 := by
      let ru := compRoot G E (G.endpoints e).1; let rv := compRoot G E (G.endpoints e).2
      have hsub : (Finset.univ.filter fun r => isCompRoot G E r = true) ⊆
          insert (max ru rv) (Finset.univ.filter fun r => isCompRoot G (insert e E) r = true) := fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hr ⊢
        by_cases hrm : r = max ru rv; exact Or.inl hrm
        right; refine decide_eq_true fun w hw => Bool.eq_false_iff.mpr fun hreach => ?_
        obtain ⟨ha, hb⟩ := mgReach_insert_endpoints G E e hreach (decide_eq_true_eq.mp hr w hw)
        have hrc := (isCompRoot_iff_compRoot_eq G E r).mp hr
        have hmem_r : r = ru ∨ r = rv :=
          ha.elim (fun h => Or.inl (hrc.symm.trans (compRoot_eq_of_reach G E h)))
            (fun h => Or.inr (hrc.symm.trans (compRoot_eq_of_reach G E h)))
        have hm : min ru rv ≤ compRoot G E w := by
          rcases hb with h | h <;> rw [compRoot_eq_of_reach G E h]
          · exact min_le_left _ _
          · exact min_le_right _ _
        have hw_lt : min ru rv ≤ w := hm.trans (compRoot_le G E (mgReach_refl G E w))
        have hr_min : r = min ru rv := by
          rcases le_total ru rv with h | h <;>
            simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h] at hrm ⊢
          · exact hmem_r.elim id (fun h' => absurd h' hrm)
          · exact hmem_r.elim (fun h' => absurd h' hrm) id
        exact absurd hw_lt (not_le.mpr (hr_min ▸ hw))
      have hc := Finset.card_le_card hsub
      have hi := Finset.card_insert_le (max ru rv) (Finset.univ.filter fun r => isCompRoot G (insert e E) r = true)
      unfold numComps; omega
    rw [Finset.card_insert_of_notMem he]; omega
/-- At `(2, 2)`, the Tutte polynomial counts all edge subsets: `T(G; 2, 2) = 2 ^ m`. -/
theorem tuttePoly_eval_two_two {n m : ℕ} (G : MultiGraph n m) : tuttePoly G 2 2 = (2 : ℚ) ^ m := by
  have h21 : (2 : ℚ) - 1 = 1 := by exact_mod_cast (by decide : (2 : ℤ) - 1 = 1)
  simp [tuttePoly, h21]
private theorem potts_rearr (A u v w z : ℚ) : A * (u * v) * (w * z) = A * (w * u) * (v * z) := by
  rw [mul_assoc A (u * v), mul_assoc u v (w * z), mul_left_comm v w z,
    ← mul_assoc u w (v * z), mul_comm u w, ← mul_assoc A]
/-- Potts-Tutte partition function identity valid unconditionally for all `(x, y) : ℚ × ℚ`. -/
theorem tuttePoly_potts {n m : ℕ} (G : MultiGraph n m) (x y : ℚ) :
    ((x - 1) * (y - 1)) ^ numComps G Finset.univ * (y - 1) ^ graphRank G Finset.univ * tuttePoly G x y =
      ∑ E : Finset (Fin m), ((x - 1) * (y - 1)) ^ numComps G E * (y - 1) ^ E.card := by
  rw [tuttePoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ => ?_
  have h1 := numComps_mono G (Finset.subset_univ E); have h2 := graphRank_le_card G E
  have hnc := numComps_le G Finset.univ; have hnc2 := numComps_le G E
  have hnc_eq : numComps G E = numComps G Finset.univ + (graphRank G Finset.univ - graphRank G E) := by
    unfold graphRank; omega
  have hgr : graphRank G Finset.univ = (graphRank G Finset.univ - graphRank G E) + graphRank G E := by
    unfold graphRank; omega
  have he_card : E.card = graphRank G E + nullity G E := by unfold nullity; omega
  rw [show (y - 1) ^ graphRank G Finset.univ =
      (y - 1) ^ (graphRank G Finset.univ - graphRank G E) * (y - 1) ^ graphRank G E by rw [← pow_add, ← hgr]]
  set A := (x - 1) * (y - 1)
  set cU := numComps G Finset.univ
  set dr := graphRank G Finset.univ - graphRank G E
  set rE := graphRank G E
  set nu := nullity G E
  rw [hnc_eq, he_card, pow_add A cU dr, pow_add (y - 1) rE nu, mul_pow (x - 1) (y - 1) dr]
  exact potts_rearr (A ^ cU) ((y - 1) ^ dr) ((y - 1) ^ rE) ((x - 1) ^ dr) ((y - 1) ^ nu)
private theorem sum_pow_finset_card_aux (k : ℕ) (z : ℚ) : (∑ S : Finset (Fin k), z ^ (k - S.card)) = (z + 1) ^ k := by
  let f : Fin k → Bool → ℚ := fun _ b => if b then 1 else z
  have hp : (z + 1) ^ k = ∑ b : Fin k → Bool, ∏ i : Fin k, f i (b i) := by
    rw [← Fintype.prod_sum f]; simp [f, add_comm]
  let eqv : Finset (Fin k) ≃ (Fin k → Bool) :=
    ⟨fun S i => decide (i ∈ S), fun b => Finset.univ.filter fun i => b i = true,
     fun S => by ext i; simp, fun b => by funext i; simp⟩
  rw [hp, ← Fintype.sum_equiv eqv _ (fun b => ∏ i : Fin k, f i (b i)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : (Finset.univ.filter fun i : Fin k => i ∉ S).card = k - S.card := by
    rw [show (Finset.univ.filter fun i : Fin k => i ∉ S) = Sᶜ by ext i; simp, Finset.card_compl, Fintype.card_fin]
  simp [f, eqv, Finset.prod_ite, hc]
/-- **Hyperbola Collapse (`tuttePoly_hyperbola`):** `(y - 1) ^ r(G) * T(G; x, y) = y ^ m` on `(x-1)(y-1)=1`. -/
theorem tuttePoly_hyperbola {n m : ℕ} (G : MultiGraph n m) {x y : ℚ} (hxy : (x - 1) * (y - 1) = 1) :
    (y - 1) ^ graphRank G Finset.univ * tuttePoly G x y = y ^ m := by
  have hp := tuttePoly_potts G x y; simp only [hxy, one_pow, one_mul] at hp
  rw [hp]; conv_rhs => rw [show y = (y - 1) + 1 from (sub_add_cancel y 1).symm, ← sum_pow_finset_card_aux m (y - 1)]
  refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun E => ?_
  have hle : E.card ≤ m := (Finset.card_le_univ E).trans (by simp)
  change _ = (y - 1) ^ (m - Eᶜ.card); rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self hle]
/-- Number of proper `3`-colorings `χ : Fin n → Fin 3` of multigraph `G`. -/
def properThreeColoringCount {n m : ℕ} (G : MultiGraph n m) : ℕ :=
  (Finset.univ.filter fun χ : Fin n → Fin 3 => ∀ e : Fin m, χ (G.endpoints e).1 ≠ χ (G.endpoints e).2).card
/-- **`#3-Coloring` Specialization:** `#3-Colorings(G) = (-1)^r(G) * 3^c(G) * T(G; -2, 0)`. -/
theorem tuttePoly_threeColoring {n m : ℕ} (G : MultiGraph n m) : (properThreeColoringCount G : ℚ) =
      (-1 : ℚ) ^ graphRank G Finset.univ * (3 : ℚ) ^ numComps G Finset.univ * tuttePoly G (-2) 0 := by
  have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext s; simp
  have hsum : (properThreeColoringCount G : ℚ) =
      ∑ χ : Fin n → Fin 3, ∏ e : Fin m, (1 + if χ (G.endpoints e).1 = χ (G.endpoints e).2 then (-1 : ℚ) else 0) := by
    unfold properThreeColoringCount; rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases hp : ∀ e : Fin m, χ (G.endpoints e).1 ≠ χ (G.endpoints e).2
    · rw [ite_eq_left_iff.mpr fun h => absurd hp h]; exact (Finset.prod_eq_one fun e _ => by simp [hp e]).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hp]; push Not at hp; obtain ⟨e, he⟩ := hp
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])).symm
  rw [hsum]; simp_rw [Finset.prod_one_add, hpow]; rw [Finset.sum_comm]
  have hterm : ∀ E : Finset (Fin m),
      (∑ χ : Fin n → Fin 3, ∏ e ∈ E, (if χ (G.endpoints e).1 = χ (G.endpoints e).2 then (-1 : ℚ) else 0)) =
        (3 : ℚ) ^ numComps G E * (-1 : ℚ) ^ E.card := fun E => by
    have hχ : ∀ χ : Fin n → Fin 3,
        (∏ e ∈ E, if χ (G.endpoints e).1 = χ (G.endpoints e).2 then (-1 : ℚ) else 0) =
          if ∀ e ∈ E, χ (G.endpoints e).1 = χ (G.endpoints e).2 then (-1 : ℚ) ^ E.card else 0 := fun χ => by
      by_cases hall : ∀ e ∈ E, χ (G.endpoints e).1 = χ (G.endpoints e).2
      · rw [ite_eq_left_iff.mpr fun h => absurd hall h,
          Finset.prod_congr rfl fun e he => ite_eq_left_iff.mpr fun h => absurd (hall e he) h, Finset.prod_const]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hall]; push Not at hall
        obtain ⟨e, he, hne⟩ := hall; exact Finset.prod_eq_zero he (ite_eq_right_iff.mpr fun h => absurd h hne)
    simp_rw [hχ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; refine congrArg (· * (-1 : ℚ) ^ E.card) ?_
    let R := Finset.univ.filter fun r : Fin n => isCompRoot G E r = true
    let eqv : { χ : Fin n → Fin 3 // χ ∈ Finset.univ.filter fun χ : Fin n → Fin 3 =>
        ∀ e ∈ E, χ (G.endpoints e).1 = χ (G.endpoints e).2 } ≃ (R → Fin 3) :=
      ⟨fun ⟨χ, _⟩ r => χ r.1,
       fun f => ⟨fun u => f ⟨compRoot G E u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCompRoot_compRoot G E u⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => congrArg f (Subtype.ext (compRoot_eq_of_reach G E
           ((bfsReach_iff_reflTransGen _ _ _).mpr
             (Relation.ReflTransGen.single ((mgAdj_eq_true_iff G E _ _).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)))))⟩⟩,
       fun ⟨χ, hχ⟩ => Subtype.ext (funext fun u => by
         have hall := (Finset.mem_filter.mp hχ).2
         have hinv : ∀ v w : Fin n, mgReach G E v w = true → χ v = χ w := fun v w hr => by
           rw [mgReach, bfsReach_iff_reflTransGen] at hr; induction hr with
           | refl => rfl
           | tail _ hxy ih =>
             rw [mgAdj_eq_true_iff] at hxy; obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
             · exact ih.trans (hall e he)
             · exact ih.trans (hall e he).symm
         exact (hinv u (compRoot G E u) (compRoot_reach G E u)).symm),
       fun f => funext fun ⟨r, hr⟩ =>
         congrArg f (Subtype.ext ((isCompRoot_iff_compRoot_eq G E r).mp (Finset.mem_filter.mp hr).2))⟩
    rw [show (Finset.univ.filter fun χ : Fin n → Fin 3 => ∀ e ∈ E, χ (G.endpoints e).1 = χ (G.endpoints e).2).card =
        3 ^ numComps G E by
      rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]; rfl]
    norm_cast
  simp_rw [hterm]; have hp := tuttePoly_potts G (-2) 0
  have h3 : ((-2 : ℚ) - 1) * ((0 : ℚ) - 1) = 3 := by exact_mod_cast (by decide : ((-2 : ℤ) - 1) * (0 - 1) = 3)
  have hm1 : ((0 : ℚ) - 1) = -1 := zero_sub 1
  rw [h3, hm1] at hp
  rw [← hp, mul_comm ((-1 : ℚ) ^ graphRank G Finset.univ) ((3 : ℚ) ^ numComps G Finset.univ)]
private abbrev stretchVtx {n m k : ℕ} : Fin n ⊕ (Fin m × Fin (k - 1)) ≃ Fin (n + m * (k - 1)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv
private abbrev stretchEdge {m k : ℕ} : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv
private def edgeNode {n m k : ℕ} (G : MultiGraph n m) (e : Fin m) (i : Fin (k + 1)) : Fin (n + m * (k - 1)) :=
  if h0 : i.val = 0 then stretchVtx (.inl (G.endpoints e).1)
  else if hk : i.val = k then stretchVtx (.inl (G.endpoints e).2)
  else stretchVtx (.inr (e, ⟨i.val - 1, by have := i.isLt; omega⟩))
/-- `k`-stretch `G^(k)` replacing each edge by a length-`k` series path. -/
def stretchGraph {n m : ℕ} (G : MultiGraph n m) (k : ℕ) : MultiGraph (n + m * (k - 1)) (m * k) where
  endpoints ed := let p := stretchEdge.symm ed; (edgeNode G p.1 p.2.castSucc, edgeNode G p.1 p.2.succ)
private theorem stretchVtx_lt_iff {n m k : ℕ} {e : Fin m} {t₁ t₂ : Fin (k - 1)} :
    stretchVtx (n := n) (.inr (e, t₁)) < stretchVtx (n := n) (.inr (e, t₂)) ↔ t₁ < t₂ := by
  simp only [stretchVtx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, finProdFinEquiv, Equiv.coe_fn_mk, Fin.lt_def, Fin.val_natAdd]
  omega
private theorem stretchVtx_inl_lt_inr {n m k : ℕ} (u : Fin n) (p : Fin m × Fin (k - 1)) :
    stretchVtx (.inl u) < stretchVtx (.inr p) := by
  simp only [stretchVtx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
private theorem edgeNode_path {n m k : ℕ} (G : MultiGraph n m) (E' : Finset (Fin (m * k))) (e : Fin m)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) (h : ∀ j : Fin k, a ≤ j.val → j.val < b → stretchEdge (e, j) ∈ E') :
    Relation.ReflTransGen (fun x y => mgAdj (stretchGraph G k) E' x y = true)
      (edgeNode G e ⟨a, by omega⟩) (edgeNode G e ⟨b, by omega⟩) := by
  induction b with
  | zero => have ha0 : a = 0 := (by omega); subst ha0; exact Relation.ReflTransGen.refl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.tail (ih (by omega) (by omega) fun j h1 h2 => h j h1 (by omega)) ?_
      rw [mgAdj_eq_true_iff]
      refine ⟨stretchEdge (e, ⟨b, by omega⟩), h ⟨b, by omega⟩
        (show a ≤ b from by omega) (show b < b + 1 from by omega), ?_⟩
      dsimp only [stretchGraph]; rw [Equiv.symm_apply_apply]; exact Or.inl ⟨rfl, rfl⟩
private theorem stretchGraph_reach_inl {n m k : ℕ} (G : MultiGraph n m) (hk : 1 ≤ k) (E' : Finset (Fin (m * k))) :
    let baseE : Finset (Fin m) := Finset.univ.filter fun e => ∀ j : Fin k, stretchEdge (e, j) ∈ E'
    ∀ u v : Fin n, mgReach (stretchGraph G k) E' (stretchVtx (.inl u)) (stretchVtx (.inl v)) = true ↔
      mgReach G baseE u v = true := by
  intro baseE u v
  let Pre (e : Fin m) (i : ℕ) :=
    (∀ j : Fin k, j.val < i → stretchEdge (e, j) ∈ E') ∧ mgReach G baseE u (G.endpoints e).1 = true
  let Suf (e : Fin m) (i : ℕ) :=
    (∀ j : Fin k, i ≤ j.val → stretchEdge (e, j) ∈ E') ∧ mgReach G baseE u (G.endpoints e).2 = true
  let Inv : Fin (n + m * (k - 1)) → Prop := fun z => match stretchVtx.symm z with
    | .inl w => mgReach G baseE u w = true | .inr (e, t) => Pre e (t.val + 1) ∨ Suf e (t.val + 1)
  have hedge_add : ∀ e, (∀ j : Fin k, stretchEdge (e, j) ∈ E') → e ∈ baseE := fun e h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hsingle : ∀ e ∈ baseE, mgReach G baseE (G.endpoints e).1 (G.endpoints e).2 = true := fun e he =>
    (bfsReach_iff_reflTransGen _ _ _).mpr (Relation.ReflTransGen.single
      ((mgAdj_eq_true_iff G baseE _ _).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))
  have hnode_iff : ∀ (e : Fin m) (i : Fin (k + 1)), Inv (edgeNode G e i) ↔ Pre e i.val ∨ Suf e i.val := fun e i => by
    by_cases h0 : i.val = 0
    · simp only [edgeNode, h0, ↓reduceDIte, Inv, Equiv.symm_apply_apply]
      exact ⟨fun h => Or.inl ⟨fun j hj => absurd hj (by omega), h⟩,
        fun h => h.elim (fun ⟨_, h⟩ => h) fun ⟨hs, h⟩ =>
          mgReach_trans G baseE h (mgReach_symm G baseE (hsingle e (hedge_add e fun j => hs j (Nat.zero_le _))))⟩
    · by_cases hk0 : i.val = k
      · simp only [edgeNode, hk0, show k ≠ 0 by omega, ↓reduceDIte, Inv, Equiv.symm_apply_apply]
        exact ⟨fun h => Or.inr ⟨fun j hj => absurd (hj.trans_lt j.isLt) (Nat.lt_irrefl _), h⟩,
          fun h => h.elim (fun ⟨hp, h⟩ => mgReach_trans G baseE h (hsingle e (hedge_add e fun j => hp j j.isLt)))
            fun ⟨_, h⟩ => h⟩
      · simp only [edgeNode, h0, hk0, ↓reduceDIte, Inv, Equiv.symm_apply_apply,
          show i.val - 1 + 1 = i.val by have := i.isLt; omega]
  constructor
  · intro hr; rw [mgReach, bfsReach_iff_reflTransGen] at hr
    have hinv : ∀ z, Relation.ReflTransGen (fun a b => mgAdj (stretchGraph G k) E' a b = true)
        (stretchVtx (.inl u)) z → Inv z := fun z hz => by
      induction hz with
      | refl => simpa [Inv] using mgReach_refl G baseE u
      | @tail a b _ hab ih =>
        rw [mgAdj_eq_true_iff] at hab; obtain ⟨ed, hed, huv⟩ := hab; obtain ⟨⟨e, j⟩, rfl⟩ := stretchEdge.surjective ed
        dsimp only [stretchGraph] at huv; rw [Equiv.symm_apply_apply] at huv; dsimp only at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (hnode_iff e j.castSucc).mp ih with ⟨hp, h1⟩ | ⟨hs, h2⟩
          · refine (hnode_iff e j.succ).mpr (Or.inl ⟨fun j0 hj0 => ?_, h1⟩); simp only [Fin.val_succ] at hj0
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj0) with hlt | heq
            · exact hp j0 hlt
            · exact (Fin.ext heq) ▸ hed
          · exact (hnode_iff e j.succ).mpr (Or.inr ⟨fun j0 hj0 =>
              hs j0 (by simp only [Fin.val_succ, Fin.val_castSucc] at hj0 ⊢; omega), h2⟩)
        · rcases (hnode_iff e j.succ).mp ih with ⟨hp, h1⟩ | ⟨hs, h2⟩
          · exact (hnode_iff e j.castSucc).mpr
              (Or.inl ⟨fun j0 hj0 => hp j0 (by simp only [Fin.val_castSucc, Fin.val_succ] at hj0 ⊢; omega), h1⟩)
          · refine (hnode_iff e j.castSucc).mpr (Or.inr ⟨fun j0 hj0 => ?_, h2⟩); simp only [Fin.val_castSucc] at hj0
            rcases Nat.eq_or_lt_of_le hj0 with heq | hlt <;> [exact (Fin.ext heq.symm) ▸ hed; exact hs j0 hlt]
    simpa [Inv] using hinv (stretchVtx (.inl v)) hr
  · intro hr; rw [mgReach, bfsReach_iff_reflTransGen] at hr ⊢
    have hsym : ∀ x y, Relation.ReflTransGen (fun a b => mgAdj (stretchGraph G k) E' a b = true) x y →
        Relation.ReflTransGen (fun a b => mgAdj (stretchGraph G k) E' a b = true) y x := fun x y hxy => by
      induction hxy with | refl => exact Relation.ReflTransGen.refl | tail _ hs ih =>
        exact Relation.ReflTransGen.head (by rw [mgAdj_symm]; exact hs) ih
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      rw [mgAdj_eq_true_iff] at hab; obtain ⟨e, he, ha⟩ := hab
      have h12 := edgeNode_path G E' e 0 k (Nat.zero_le k) (le_refl k) fun j _ _ => (Finset.mem_filter.mp he).2 j
      rw [show edgeNode G e ⟨0, Nat.zero_lt_succ k⟩ = stretchVtx (.inl (G.endpoints e).1) from rfl,
        show edgeNode G e ⟨k, Nat.lt_succ_self k⟩ = stretchVtx (.inl (G.endpoints e).2) by
          simp [edgeNode, show k ≠ 0 by omega]] at h12
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ih.trans h12; exact ih.trans (hsym _ _ h12)]
private theorem stretchGraph_isCompRoot_inl {n m k : ℕ} (G : MultiGraph n m) (hk : 1 ≤ k)
    (E' : Finset (Fin (m * k))) (u : Fin n) :
    isCompRoot (stretchGraph G k) E' (stretchVtx (.inl u)) =
      isCompRoot G (Finset.univ.filter fun e => Finset.univ.filter (fun j => stretchEdge (e, j) ∈ E') = Finset.univ)
        u := by
  let baseE := Finset.univ.filter fun e => Finset.univ.filter (fun j => stretchEdge (e, j) ∈ E') = Finset.univ
  have hbase_eq : baseE = Finset.univ.filter fun e => ∀ j : Fin k, stretchEdge (e, j) ∈ E' := by
    ext e; simp [baseE, Finset.eq_univ_iff_forall]
  apply Bool.eq_iff_iff.mpr; simp only [isCompRoot, decide_eq_true_eq]; constructor
  · intro h w hw; exact Bool.eq_false_iff.mpr fun hr => absurd ((h _ (by
      simp only [stretchVtx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
        Fin.lt_def, Fin.val_castAdd]; exact hw)).symm.trans
      ((stretchGraph_reach_inl G hk E' u w).mpr (hbase_eq ▸ hr))) (by decide)
  · intro h z hz; rcases hzs : stretchVtx.symm z with w | ⟨e, t⟩
    · have hze : z = stretchVtx (.inl w) := (by rw [← hzs, Equiv.apply_symm_apply])
      subst hze; exact Bool.eq_false_iff.mpr fun hr => absurd ((h w (by
        simpa only [stretchVtx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
          finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hz)).symm.trans
        (hbase_eq ▸ (stretchGraph_reach_inl G hk E' u w).mp hr)) (by decide)
    · exact absurd ((by rw [← hzs, Equiv.apply_symm_apply] : z = stretchVtx (.inr (e, t))) ▸ hz)
        (lt_asymm (stretchVtx_inl_lt_inr u (e, t)))

private theorem stretchGraph_isCompRoot_inr {n m k : ℕ} (G : MultiGraph n m) (E' : Finset (Fin (m * k)))
    (e : Fin m) (t : Fin (k - 1)) :
    isCompRoot (stretchGraph G k) E' (stretchVtx (.inr (e, t))) = true ↔
      stretchEdge (e, ⟨t.val, by omega⟩) ∉ E' ∧ ∃ j : Fin k, t.val < j.val ∧ stretchEdge (e, j) ∉ E' := by
  simp only [isCompRoot, decide_eq_true_eq]
  have hnt : stretchVtx (.inr (e, t)) = edgeNode G e ⟨t.val + 1, by have := t.isLt; omega⟩ := by
    dsimp only [edgeNode]; simp only [Nat.succ_ne_zero, show t.val + 1 ≠ k by have := t.isLt; omega, ↓reduceDIte]; rfl
  constructor
  · refine fun hroot => ⟨fun hed => ?_, ?_⟩
    · have ht_lt : t.val < k + 1 := (by have := t.isLt; omega)
      have htk : t.val < k := (by have := t.isLt; omega); let prev := edgeNode G e ⟨t.val, ht_lt⟩
      have hadj : mgAdj (stretchGraph G k) E' (stretchVtx (.inr (e, t))) prev = true := by
        rw [mgAdj_eq_true_iff, hnt]; refine ⟨stretchEdge (e, ⟨t.val, htk⟩), hed, ?_⟩
        dsimp only [stretchGraph]; rw [Equiv.symm_apply_apply]; exact Or.inr ⟨rfl, rfl⟩
      have hlt : prev < stretchVtx (.inr (e, t)) := by
        simp only [prev, edgeNode, show t.val ≠ k by omega, ↓reduceDIte]; split_ifs
        · exact stretchVtx_inl_lt_inr _ _
        · exact stretchVtx_lt_iff.mpr (by simp [Fin.lt_def]; omega)
      exact absurd ((hroot prev hlt).symm.trans ((bfsReach_iff_reflTransGen _ _ _).mpr
        (Relation.ReflTransGen.single hadj))) (by decide)
    · by_contra hall; push Not at hall
      have hf := edgeNode_path G E' e (t.val + 1) k
        (by have := t.isLt; omega) (le_refl k) fun j hj _ => hall j (by omega)
      rw [← hnt, show edgeNode G e ⟨k, Nat.lt_succ_self k⟩ = stretchVtx (.inl (G.endpoints e).2) by
        have hk0 : k ≠ 0 := by have := t.isLt; omega
        simp [edgeNode, hk0]] at hf
      exact absurd ((hroot _ (stretchVtx_inl_lt_inr _ _)).symm.trans
        ((bfsReach_iff_reflTransGen _ _ _).mpr hf)) (by decide)
  · rintro ⟨ht_not, j₀, hj0_lt, hj0_not⟩ z hz; refine Bool.eq_false_iff.mpr fun hr => ?_
    rw [mgReach, bfsReach_iff_reflTransGen] at hr
    have htrap : ∀ x, Relation.ReflTransGen (fun a b => mgAdj (stretchGraph G k) E' a b = true)
          (stretchVtx (.inr (e, t))) x →
        ∃ t' : Fin (k - 1), x = stretchVtx (.inr (e, t')) ∧ t.val ≤ t'.val ∧ t'.val < j₀.val := fun x hx => by
      induction hx with
      | refl => exact ⟨t, rfl, le_refl _, hj0_lt⟩
      | @tail a b _ hab ih =>
        rcases ih with ⟨t', rfl, ht'1, ht'2⟩
        have hnt' : stretchVtx (.inr (e, t')) = edgeNode G e ⟨t'.val + 1, by have := t'.isLt; omega⟩ := by
          dsimp only [edgeNode]
          simp only [Nat.succ_ne_zero, show t'.val + 1 ≠ k by have := t'.isLt; omega, ↓reduceDIte]; rfl
        rw [mgAdj_eq_true_iff, hnt'] at hab; rcases hab with ⟨ed, hed, huv⟩
        rcases stretchEdge.surjective ed with ⟨⟨e₁, j₁⟩, rfl⟩
        dsimp only [stretchGraph] at huv; rw [Equiv.symm_apply_apply] at huv; dsimp only at huv
        have hed_inj : ∀ i₁ i₂ : Fin (k + 1), 0 < i₁.val → i₁.val < k →
            edgeNode G e i₁ = edgeNode G e₁ i₂ → e = e₁ ∧ i₁.val = i₂.val := fun i₁ i₂ hpos hlt heq => by
          dsimp only [edgeNode] at heq
          simp only [show i₁.val ≠ 0 by omega, show i₁.val ≠ k by omega, ↓reduceDIte] at heq
          split_ifs at heq <;> first | exact absurd (stretchVtx.injective heq) Sum.inl_ne_inr.symm |
            (have hs := stretchVtx.injective heq; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hs
             exact ⟨Fin.ext hs.1, by omega⟩)
        rcases huv with ⟨ha, rfl⟩ | ⟨rfl, hb⟩
        · have ht1 : t'.val + 1 < k := (by have := t'.isLt; omega)
          rcases hed_inj ⟨t'.val + 1, Nat.lt_succ_of_lt ht1⟩ j₁.castSucc (Nat.succ_pos _) ht1 ha.symm with ⟨rfl, hjeq⟩
          have hne : j₁ ≠ j₀ := fun h => hj0_not (h ▸ hed)
          have hjv : j₁.val = t'.val + 1 := (by simpa using hjeq.symm); have hlt' : j₁.val < j₀.val := (by omega)
          have hjl1 : j₁.val + 1 ≠ 0 := Nat.succ_ne_zero _; have hjl2 : j₁.val + 1 ≠ k := (by omega)
          exact ⟨⟨j₁.val, lt_of_lt_of_le hlt' (Nat.le_pred_of_lt j₀.isLt)⟩,
            by simp only [edgeNode, Fin.val_succ, hjl1, hjl2, ↓reduceDIte]; rfl, show t.val ≤ j₁.val from by omega,
              hlt'⟩
        · have ht1 : t'.val + 1 < k := (by have := t'.isLt; omega)
          rcases hed_inj ⟨t'.val + 1, Nat.lt_succ_of_lt ht1⟩ j₁.succ (Nat.succ_pos _) ht1 hb.symm with ⟨rfl, hjeq⟩
          have hjv : j₁.val = t'.val := (by simp only [Fin.val_succ] at hjeq; omega)
          have hne_t : t'.val ≠ t.val := fun h => ht_not (by
            have heq : (⟨t.val, by have := t.isLt; omega⟩ : Fin k) = j₁ := Fin.ext (show t.val = j₁.val by omega)
            rwa [heq])
          have hjl1 : j₁.val ≠ 0 := (by omega); have hjl2 : j₁.val ≠ k := (by omega)
          exact ⟨⟨j₁.val - 1, by have := j₁.isLt; omega⟩,
            by simp only [edgeNode, Fin.val_castSucc, hjl1, hjl2, ↓reduceDIte],
            show t.val ≤ j₁.val - 1 from by omega, show j₁.val - 1 < j₀.val from by omega⟩
    rcases htrap z hr with ⟨t', rfl, ht', _⟩; exact absurd (stretchVtx_lt_iff.mp hz) (not_lt.mpr (Fin.le_def.mp ht'))

private theorem stretchGraph_numComps {n m k : ℕ} (G : MultiGraph n m) (hk : 1 ≤ k) (E' : Finset (Fin (m * k))) :
    let S : Fin m → Finset (Fin k) := fun e => Finset.univ.filter fun j => stretchEdge (e, j) ∈ E'
    let baseE : Finset (Fin m) := Finset.univ.filter fun e => S e = Finset.univ
    numComps (stretchGraph G k) E' = numComps G baseE + ∑ e ∈ baseEᶜ, (k - 1 - (S e).card) := by
  intro S baseE
  have hinl : ∀ u : Fin n, isCompRoot (stretchGraph G k) E' (stretchVtx (.inl u)) = isCompRoot G baseE u :=
    fun u => stretchGraph_isCompRoot_inl G hk E' u
  have hinr : ∀ (e : Fin m) (t : Fin (k - 1)), isCompRoot (stretchGraph G k) E' (stretchVtx (.inr (e, t))) = true ↔
      ⟨t.val, by omega⟩ ∉ S e ∧ ∃ j : Fin k, t.val < j.val ∧ j ∉ S e := fun e t => by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using stretchGraph_isCompRoot_inr G E' e t
  unfold numComps; rw [← Fintype.card_coe]
  let toSum : ∀ q, isCompRoot (stretchGraph G k) E' (stretchVtx q) = true →
      { u : Fin n // isCompRoot G baseE u = true } ⊕
      { p : Fin m × Fin (k - 1) // isCompRoot (stretchGraph G k) E' (stretchVtx (.inr p)) = true }
    | .inl u, h => .inl ⟨u, (hinl u) ▸ h⟩ | .inr p, h => .inr ⟨p, h⟩
  let fromSum : { u : Fin n // isCompRoot G baseE u = true } ⊕
      { p : Fin m × Fin (k - 1) // isCompRoot (stretchGraph G k) E' (stretchVtx (.inr p)) = true } →
      { z : Fin (n + m * (k - 1)) // isCompRoot (stretchGraph G k) E' z = true }
    | .inl ⟨u, hu⟩ => ⟨stretchVtx (.inl u), (hinl u).symm ▸ hu⟩ | .inr ⟨p, hp⟩ => ⟨stretchVtx (.inr p), hp⟩
  let eSplit : { z : Fin (n + m * (k - 1)) // isCompRoot (stretchGraph G k) E' z = true } ≃
      { u : Fin n // isCompRoot G baseE u = true } ⊕
      { p : Fin m × Fin (k - 1) // isCompRoot (stretchGraph G k) E' (stretchVtx (.inr p)) = true } :=
    ⟨fun ⟨z, hz⟩ => toSum (stretchVtx.symm z) (by simpa [Equiv.apply_symm_apply] using hz), fromSum,
     fun ⟨z, _⟩ => Subtype.ext ((show ∀ q h, (fromSum (toSum q h)).1 = stretchVtx q by rintro (u | p) h <;> rfl)
       _ _ |>.trans (Equiv.apply_symm_apply stretchVtx z)),
     by rintro (⟨u, hu⟩ | ⟨p, hp⟩) <;> dsimp only [fromSum]
        · have h := (stretchVtx (n := n) (m := m) (k := k)).symm_apply_apply (.inl u)
          change toSum (stretchVtx.symm (stretchVtx (.inl u))) _ = Sum.inl ⟨u, hu⟩
          generalize_proofs hp1; revert hp1; rw [h]; intro; rfl
        · have h := (stretchVtx (n := n) (m := m) (k := k)).symm_apply_apply (.inr p)
          change toSum (stretchVtx.symm (stretchVtx (.inr p))) _ = Sum.inr ⟨p, hp⟩
          generalize_proofs hp1; revert hp1; rw [h]; intro; rfl⟩
  rw [Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans eSplit), Fintype.card_sum, card_sub_filter]
  refine congrArg (numComps G baseE + ·) ?_
  have hsum_e : Fintype.card { p : Fin m × Fin (k - 1) //
        isCompRoot (stretchGraph G k) E' (stretchVtx (.inr p)) = true } =
      ∑ e : Fin m, (Finset.univ.filter fun t : Fin (k - 1) =>
        isCompRoot (stretchGraph G k) E' (stretchVtx (.inr (e, t))) = true).card := by
    rw [card_sub_filter, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
  rw [hsum_e, ← Finset.sum_add_sum_compl baseE]
  have hz : (∑ e ∈ baseE, (Finset.univ.filter fun t : Fin (k - 1) =>
      isCompRoot (stretchGraph G k) E' (stretchVtx (.inr (e, t))) = true).card) = 0 :=
    Finset.sum_eq_zero fun e he => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ => by
      rw [hinr]; rintro ⟨_, j, _, hj⟩; exact hj ((Finset.mem_filter.mp he).2 ▸ Finset.mem_univ j))
  rw [hz, zero_add]; refine Finset.sum_congr rfl fun e he => ?_
  have hne : (Finset.univ \ S e).Nonempty := Finset.sdiff_nonempty.mpr fun hsub => (Finset.mem_compl.mp he)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun j => hsub (Finset.mem_univ j)⟩)
  let M := (Finset.univ \ S e).max' hne; have hM_mem : M ∈ Finset.univ \ S e := Finset.max'_mem _ hne
  let eqv_e : { t : Fin (k - 1) // isCompRoot (stretchGraph G k) E' (stretchVtx (.inr (e, t))) = true } ≃
      { j : Fin k // j ∈ (Finset.univ \ S e).erase M } :=
    { toFun := fun ⟨t, ht⟩ =>
        let h := (hinr e t).mp (by simpa using ht)
        have ht_k : t.val < k := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le k 1)
        ⟨⟨t.val, ht_k⟩, Finset.mem_erase.mpr ⟨fun heq => by
          obtain ⟨j, hj1, hj2⟩ := h.2
          have hlt : t.val < M.val := lt_of_lt_of_le hj1
            (Finset.le_max' _ j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj2⟩))
          have htm : t.val = M.val := congrArg Fin.val heq; omega,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩⟩⟩
      invFun := fun ⟨j, hj⟩ => have he := Finset.mem_erase.mp hj
        have hlt : j.val < M.val := lt_of_le_of_ne (Finset.le_max' _ j he.2) (fun h => he.1 (Fin.ext h))
        have hj_lt : j.val < k - 1 := by have := M.isLt; omega
        ⟨⟨j.val, hj_lt⟩, (hinr e ⟨j.val, hj_lt⟩).mpr
          ⟨(Finset.mem_sdiff.mp he.2).2, M, hlt, (Finset.mem_sdiff.mp hM_mem).2⟩⟩
      left_inv := fun ⟨_, _⟩ => by ext; rfl, right_inv := fun ⟨_, _⟩ => by ext; rfl }
  rw [← card_sub_filter, Fintype.card_congr eqv_e, Fintype.card_coe, Finset.card_erase_of_mem hM_mem]
  have hs_le : (S e).card ≤ k := (Finset.card_le_univ (S e)).trans (by simp)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
private theorem sum_nonempty_pow_eq_stretchFactor (k : ℕ) (hk : 1 ≤ k) (y : ℚ) :
    (∑ S ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin k))), (y - 1) ^ (S.card - 1)) = stretchFactor k y := by
  have _ : 0 < k := hk; by_cases hy1 : y = 1
  · subst hy1; let P1 := (Finset.univ : Finset (Fin k)).powersetCard 1
    have hsub : P1 ⊆ Finset.univ.filter (· ≠ (∅ : Finset (Fin k))) := fun S hS =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega))⟩
    rw [← Finset.sum_subset hsub fun S hS hn => by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hS).2)
        have hne1 : S.card ≠ 1 := fun h1 => hn (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩)
        simp [zero_pow (by omega : S.card - 1 ≠ 0)]]
    have hP1 : (∑ S ∈ P1, ((1 : ℚ) - 1) ^ (S.card - 1)) = ∑ _ ∈ P1, (1 : ℚ) :=
      Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]; simp
    rw [hP1, Finset.sum_const, nsmul_eq_mul]; simp [P1, Finset.card_powersetCard, stretchFactor]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr hy1) ?_
    have hs : (∑ S : Finset (Fin k), (y - 1) ^ S.card) = y ^ k := by
      conv_rhs => rw [show y = (y - 1) + 1 from (sub_add_cancel y 1).symm, ← sum_pow_finset_card_aux k (y - 1)]
      refine (Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun S => ?_).symm
      have hcc : ({ toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl } :
          Finset (Fin k) ≃ Finset (Fin k)) S = Sᶜ := rfl
      rw [hcc, Finset.card_compl, Fintype.card_fin]
    rw [← Finset.add_sum_erase Finset.univ (fun S : Finset (Fin k) => (y - 1) ^ S.card) (Finset.mem_univ ∅),
      Finset.card_empty, pow_zero] at hs
    rw [Finset.mul_sum, show (Finset.univ.filter (· ≠ (∅ : Finset (Fin k)))) = Finset.univ.erase ∅ by
        ext S; simp [and_comm],
      Finset.sum_congr rfl fun S hS => by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
        rw [← pow_succ', show S.card - 1 + 1 = S.card by omega], stretchFactor_mul_sub]
    exact eq_sub_of_add_eq' hs
private def edgeBlocks (m k : ℕ) : Finset (Fin (m * k)) ≃ (Fin m → Finset (Fin k)) where
  toFun E' e := Finset.univ.filter fun j => stretchEdge (e, j) ∈ E'
  invFun f := Finset.univ.filter fun ed => (stretchEdge.symm ed).2 ∈ f (stretchEdge.symm ed).1
  left_inv E' := by
    ext ed; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv f := by ext e j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
private theorem edgeBlocks_card {m k : ℕ} (f : Fin m → Finset (Fin k)) :
    ((edgeBlocks m k).symm f).card = ∑ e : Fin m, (f e).card := by
  have hp : ((edgeBlocks m k).symm f).card = (Finset.univ.filter fun p : Fin m × Fin k => p.2 ∈ f p.1).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr
      { toFun := fun ⟨ed, hed⟩ => ⟨stretchEdge.symm ed,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hed).2⟩⟩
        invFun := fun ⟨p, hp⟩ => ⟨stretchEdge p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hp).2⟩⟩
        left_inv := fun ⟨ed, _⟩ => Subtype.ext (stretchEdge.apply_symm_apply ed)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (stretchEdge.symm_apply_apply p) }
  rw [hp, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => by
    dsimp only; rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
private theorem tutte_block_factor {m k : ℕ} (P : Finset (Fin k) → Prop) [DecidablePred P]
    (w : Finset (Fin k) → ℚ) (C : Finset (Fin m) → ℚ) (val : ℚ)
    (hu : (∑ S : Finset (Fin k), if P S then (1 : ℚ) else 0) = 1)
    (hsum : (∑ S : Finset (Fin k), if P S then 0 else w S) = val) :
    (∑ f : Fin m → Finset (Fin k), let E := Finset.univ.filter fun e => P (f e); C E * ∏ e ∈ Eᶜ, w (f e)) =
      ∑ E : Finset (Fin m), C E * val ^ (m - E.card) := by
  let W : Finset (Fin m) → Fin m → Finset (Fin k) → ℚ := fun E e S =>
    if e ∈ E then (if P S then 1 else 0) else (if P S then 0 else w S)
  have hrhs_prod : ∀ E : Finset (Fin m),
    (∑ f : Fin m → Finset (Fin k), ∏ e : Fin m, W E e (f e)) = val ^ (m - E.card) := fun E => by
    rw [← Fintype.prod_sum (W E)]
    have hfac : ∀ e : Fin m, (∑ S : Finset (Fin k), W E e S) = if e ∈ E then 1 else val := fun e => by
      by_cases he : e ∈ E <;> simp [W, he, hu, hsum]
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hc : (Finset.univ.filter fun e : Fin m => e ∉ E).card = m - E.card := by
      rw [show (Finset.univ.filter fun e : Fin m => e ∉ E) = Eᶜ by ext e; simp, Finset.card_compl, Fintype.card_fin]
    rw [hc]
  simp_rw [← hrhs_prod, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
  let Ef := Finset.univ.filter fun e => P (f e)
  have hW : ∀ E : Finset (Fin m), (∏ e : Fin m, W E e (f e)) = if E = Ef then ∏ e ∈ Efᶜ, w (f e) else 0 := fun E => by
    by_cases hEq : E = Ef
    · subst hEq; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ← Finset.prod_mul_prod_compl Ef]
      rw [Finset.prod_eq_one fun e he => by simp [W, he, (Finset.mem_filter.mp he).2], one_mul]
      exact Finset.prod_congr rfl fun e he => by
        simp [W, Finset.mem_compl.mp he, (by simpa [Ef] using Finset.mem_compl.mp he : ¬ P (f e))]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hEq)]
      have hdiff : ∃ e, (e ∈ E ∧ ¬ P (f e)) ∨ (e ∉ E ∧ P (f e)) := by
        by_contra hall
        exact hEq (Finset.ext fun e =>
          ⟨fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by by_contra hp; exact hall ⟨e, Or.inl ⟨he, hp⟩⟩⟩,
           fun he => by by_contra hn; exact hall ⟨e, Or.inr ⟨hn, (Finset.mem_filter.mp he).2⟩⟩⟩)
      obtain ⟨e, ⟨he, hnp⟩ | ⟨hne, hp⟩⟩ := hdiff
      · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [W, he, hnp])
      · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [W, hne, hp])
  rw [Finset.sum_congr rfl fun E _ => by rw [hW, mul_ite, mul_zero], Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h]
private theorem mul_rearr_5 (a b c u v : ℚ) : u * v * (a * b * c) = a * (u * b * (v * c)) := by
  rw [mul_assoc a b c, mul_left_comm (u * v) a (b * c), mul_assoc u v (b * c),
    mul_left_comm v b c, ← mul_assoc u b (v * c)]
/-- Exact Brylawski `k`-stretch: `T(G^(k); x, y) = S_k(x)^(m-r(G)) * T(G; x^k, (y + S_k(x) - 1)/S_k(x))`. -/
theorem tutte_kStretch {n m : ℕ} (G : MultiGraph n m) {k : ℕ} (hk : 1 ≤ k) {x y : ℚ} (hx : stretchFactor k x ≠ 0) :
    tuttePoly (stretchGraph G k) x y =
      stretchFactor k x ^ (m - graphRank G Finset.univ) *
        tuttePoly G (x ^ k) ((y + stretchFactor k x - 1) / stretchFactor k x) := by
  have hsum_prop : (∑ S : Finset (Fin k),
      if S = Finset.univ then (0 : ℚ) else (x - 1) ^ (k - 1 - S.card)) = stretchFactor k x := by
    rw [← sum_nonempty_pow_eq_stretchFactor k hk x, Finset.sum_filter]
    let eqvC : Finset (Fin k) ≃ Finset (Fin k) := ⟨compl, compl, compl_compl, compl_compl⟩
    refine Fintype.sum_equiv eqvC _ _ fun S => ?_; dsimp only [eqvC]; by_cases hu : S = Finset.univ
    · subst hu; simp
    · have hne : Sᶜ ≠ ∅ := fun h => hu (compl_compl S ▸ h.symm ▸ compl_empty)
      have hc : (Sᶜ).card = k - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      simp [hu, hne, hc, show k - S.card - 1 = k - 1 - S.card by omega]
  rw [tuttePoly, ← Fintype.sum_equiv (edgeBlocks m k).symm (fun f =>
      (x - 1) ^ (graphRank (stretchGraph G k) Finset.univ - graphRank (stretchGraph G k) ((edgeBlocks m k).symm f)) *
      (y - 1) ^ nullity (stretchGraph G k) ((edgeBlocks m k).symm f)) _ (fun _ => rfl)]
  have huniv_base : (Finset.univ.filter fun e : Fin m =>
      (Finset.univ.filter fun j : Fin k => stretchEdge (e, j) ∈ (Finset.univ : Finset (Fin (m * k)))) =
        Finset.univ) = Finset.univ := by ext e; simp
  have hrank_univ : graphRank (stretchGraph G k) Finset.univ = graphRank G Finset.univ + m * (k - 1) := by
    have hnc := stretchGraph_numComps G hk Finset.univ
    dsimp only at hnc; rw [huniv_base, Finset.compl_univ, Finset.sum_empty, add_zero] at hnc
    have := numComps_le G Finset.univ; unfold graphRank; rw [hnc]; omega
  have hterm : ∀ f : Fin m → Finset (Fin k),
      (x - 1) ^ (graphRank (stretchGraph G k) Finset.univ - graphRank (stretchGraph G k) ((edgeBlocks m k).symm f)) *
      (y - 1) ^ nullity (stretchGraph G k) ((edgeBlocks m k).symm f) =
        let E := Finset.univ.filter fun e => f e = Finset.univ
        (x - 1) ^ (graphRank G Finset.univ - graphRank G E) * (y - 1) ^ nullity G E *
          ∏ e ∈ Eᶜ, (x - 1) ^ (k - 1 - (f e).card) := fun f => by
    let E' := (edgeBlocks m k).symm f; let E := Finset.univ.filter fun e => f e = Finset.univ
    have hnc := stretchGraph_numComps G hk E'
    simp only [show ∀ e, (Finset.univ.filter fun j => stretchEdge (e, j) ∈ E') = f e from
      fun e => congrFun ((edgeBlocks m k).apply_symm_apply f) e] at hnc
    change numComps (stretchGraph G k) E' = numComps G E + ∑ e ∈ Eᶜ, (k - 1 - (f e).card) at hnc
    have hcard_E' : E'.card = k * E.card + ∑ e ∈ Eᶜ, (f e).card := by
      rw [edgeBlocks_card f, ← Finset.sum_add_sum_compl E]
      refine congrArg (· + ∑ e ∈ Eᶜ, (f e).card) ?_
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2, Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hr1 := graphRank_mono G (Finset.subset_univ E); have hr2 := graphRank_le_card G E
    have hncE := numComps_le G E; have hncU := numComps_le G Finset.univ
    have hnc_st := numComps_le (stretchGraph G k) E'; have hmE : E.card ≤ m := (Finset.card_le_univ E).trans (by simp)
    have hce : Eᶜ.card + E.card = m := (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    have hm_mul : m * (k - 1) = Eᶜ.card * (k - 1) + (k - 1) * E.card :=
      (congrArg (· * (k - 1)) hce.symm).trans (by rw [Nat.add_mul, Nat.mul_comm (k - 1) E.card])
    have hsum_b : (∑ e ∈ Eᶜ, (k - 1 - (f e).card)) ≤ m * (k - 1) := by
      have hs := Finset.sum_le_sum fun (e : Fin m) (_ : e ∈ Eᶜ) => show k - 1 - (f e).card ≤ k - 1 by omega
      have hc : Eᶜ.card ≤ m := (by omega); simp only [Finset.sum_const, smul_eq_mul] at hs
      exact hs.trans (Nat.mul_le_mul_right _ hc)
    have hs2 : (∑ e ∈ Eᶜ, (f e).card) + (∑ e ∈ Eᶜ, (k - 1 - (f e).card)) = Eᶜ.card * (k - 1) := by
      rw [← Finset.sum_add_distrib, show Eᶜ.card * (k - 1) = ∑ _ ∈ Eᶜ, (k - 1) by rw [Finset.sum_const, smul_eq_mul]]
      refine Finset.sum_congr rfl fun e he => ?_
      have hlt : (f e).card < (Finset.univ : Finset (Fin k)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (by simpa [E] using Finset.mem_compl.mp he))
      simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
    have hgr_e : graphRank (stretchGraph G k) E' = graphRank G E + (k - 1) * E.card + ∑ e ∈ Eᶜ, (f e).card := by
      unfold graphRank at *; rw [hnc]; omega
    rw [show graphRank (stretchGraph G k) Finset.univ - graphRank (stretchGraph G k) E' =
        (graphRank G Finset.univ - graphRank G E) + ∑ e ∈ Eᶜ, (k - 1 - (f e).card) by rw [hrank_univ, hgr_e]; omega,
      show nullity (stretchGraph G k) E' = nullity G E by
        have hkE : k * E.card = E.card + (k - 1) * E.card := by
          conv_lhs => rw [show k = 1 + (k - 1) from by omega, add_mul, one_mul]
        unfold nullity; rw [hcard_E', hgr_e]; omega, pow_add, ← Finset.prod_pow_eq_pow_sum]
    dsimp only; rw [mul_right_comm]
  simp_rw [hterm]
  rw [tutte_block_factor (fun S => S = Finset.univ) (fun S => (x - 1) ^ (k - 1 - S.card))
    (fun E => (x - 1) ^ (graphRank G Finset.univ - graphRank G E) * (y - 1) ^ nullity G E)
    (stretchFactor k x) (by simp) hsum_prop, tuttePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hr1 := graphRank_mono G (Finset.subset_univ E); have hr2 := graphRank_le_card G E
  have hmU : graphRank G Finset.univ ≤ m := (graphRank_le_card G Finset.univ).trans (by simp)
  have hmE : E.card ≤ m := (Finset.card_le_univ E).trans (by simp)
  rw [show x ^ k - 1 = (x - 1) * stretchFactor k x from (stretchFactor_mul_sub k x).symm,
    div_sub_one_eq_mul_inv y (stretchFactor k x) hx, mul_pow, mul_pow]
  have hp1 : stretchFactor k x ^ (m - graphRank G Finset.univ) *
      stretchFactor k x ^ (graphRank G Finset.univ - graphRank G E) * (stretchFactor k x)⁻¹ ^ nullity G E =
        stretchFactor k x ^ (m - E.card) := by
    have ha : m - graphRank G Finset.univ + (graphRank G Finset.univ - graphRank G E) =
        (m - E.card) + nullity G E := (by unfold nullity; omega)
    rw [← pow_add, ha, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  rw [← hp1]; exact mul_rearr_5 _ _ _ _ _
/-- `k`-thickening of `G`: replaces every edge `e` by `k` parallel copies. -/
def thickenGraph {n m : ℕ} (G : MultiGraph n m) (k : ℕ) : MultiGraph n (m * k) where
  endpoints ed := G.endpoints (stretchEdge.symm ed).1
/-- Dual Brylawski `k`-thickening: `T(G_k; x, y) = S_k(y)^r(G) * T(G; (x + S_k(y) - 1)/S_k(y), y^k)`. -/
theorem tutte_kThicken {n m : ℕ} (G : MultiGraph n m) {k : ℕ} (hk : 1 ≤ k) {x y : ℚ} (hy : stretchFactor k y ≠ 0) :
    tuttePoly (thickenGraph G k) x y =
      stretchFactor k y ^ graphRank G Finset.univ *
        tuttePoly G ((x + stretchFactor k y - 1) / stretchFactor k y) (y ^ k) := by
  have hsum_ne : (∑ S : Finset (Fin k), if S = ∅ then (0 : ℚ) else (y - 1) ^ (S.card - 1)) = stretchFactor k y := by
    rw [← sum_nonempty_pow_eq_stretchFactor k hk y, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by by_cases h : S = ∅ <;> simp [h]
  have hadj_eq : ∀ f : Fin m → Finset (Fin k),
      mgAdj (thickenGraph G k) ((edgeBlocks m k).symm f) = mgAdj G (Finset.univ.filter fun e => (f e).Nonempty) :=
    fun f => by
      funext u v; apply Bool.eq_iff_iff.mpr; simp only [mgAdj_eq_true_iff]
      refine ⟨fun ⟨ed, hed, huv⟩ => ?_, fun ⟨e, he, huv⟩ => ?_⟩
      · obtain ⟨⟨e, j⟩, rfl⟩ := stretchEdge.surjective ed; dsimp only [thickenGraph] at huv
        rw [Equiv.symm_apply_apply] at huv; dsimp only at huv
        have hed' := (Finset.mem_filter.mp hed).2; rw [Equiv.symm_apply_apply] at hed'
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hed'⟩⟩, huv⟩
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp he).2
        refine ⟨stretchEdge (e, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Equiv.symm_apply_apply]; exact hj⟩, ?_⟩
        dsimp only [thickenGraph]; rw [Equiv.symm_apply_apply]; exact huv
  have hgr_univ : graphRank (thickenGraph G k) Finset.univ = graphRank G Finset.univ := by
    rw [show (Finset.univ : Finset (Fin (m * k))) = (edgeBlocks m k).symm (fun _ => Finset.univ) from
        (edgeBlocks m k).eq_symm_apply.mpr (by ext e j; simp [edgeBlocks])]
    unfold graphRank numComps isCompRoot mgReach
    rw [hadj_eq, (show (Finset.univ.filter fun _ : Fin m => (Finset.univ : Finset (Fin k)).Nonempty) =
      Finset.univ by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩)]
  rw [tuttePoly, ← Fintype.sum_equiv (edgeBlocks m k).symm (fun f =>
      (x - 1) ^ (graphRank (thickenGraph G k) Finset.univ - graphRank (thickenGraph G k) ((edgeBlocks m k).symm f)) *
      (y - 1) ^ nullity (thickenGraph G k) ((edgeBlocks m k).symm f)) _ (fun _ => rfl)]
  have hterm : ∀ f : Fin m → Finset (Fin k),
      (x - 1) ^ (graphRank (thickenGraph G k) Finset.univ - graphRank (thickenGraph G k) ((edgeBlocks m k).symm f)) *
      (y - 1) ^ nullity (thickenGraph G k) ((edgeBlocks m k).symm f) =
        let E₀ := Finset.univ.filter fun e => f e = ∅
        (x - 1) ^ (graphRank G Finset.univ - graphRank G E₀ᶜ) * (y - 1) ^ nullity G E₀ᶜ *
          ∏ e ∈ E₀ᶜ, (y - 1) ^ ((f e).card - 1) := fun f => by
    let E₀ := Finset.univ.filter fun e => f e = ∅; let E' := (edgeBlocks m k).symm f
    have hEc : E₀ᶜ = Finset.univ.filter fun e => (f e).Nonempty := by ext e; simp [E₀, Finset.nonempty_iff_ne_empty]
    have hgr : graphRank (thickenGraph G k) E' = graphRank G E₀ᶜ := by
      unfold graphRank numComps isCompRoot mgReach; rw [hadj_eq, ← hEc]
    have hcard : E'.card = E₀ᶜ.card + ∑ e ∈ E₀ᶜ, ((f e).card - 1) := by
      rw [edgeBlocks_card f, ← Finset.sum_add_sum_compl E₀,
        Finset.sum_eq_zero (fun e he => by rw [(Finset.mem_filter.mp he).2]; simp), zero_add,
        show E₀ᶜ.card = ∑ _ ∈ E₀ᶜ, 1 by rw [Finset.sum_const, smul_eq_mul, mul_one], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e he => by
        have hpos : 0 < (f e).card := Finset.card_pos.mpr (by simpa [hEc] using he); omega
    have hr_le := graphRank_le_card G E₀ᶜ
    rw [hgr_univ, hgr, show nullity (thickenGraph G k) E' = nullity G E₀ᶜ + ∑ e ∈ E₀ᶜ, ((f e).card - 1) by
      unfold nullity; rw [hgr, hcard]; omega, pow_add, ← Finset.prod_pow_eq_pow_sum]
    dsimp only; rw [← mul_assoc]
  simp_rw [hterm]; let eqvC : Finset (Fin m) ≃ Finset (Fin m) := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [tutte_block_factor (fun S : Finset (Fin k) => S = ∅) (fun S => (y - 1) ^ (S.card - 1))
    (fun E₀ => (x - 1) ^ (graphRank G Finset.univ - graphRank G E₀ᶜ) * (y - 1) ^ nullity G E₀ᶜ)
    (stretchFactor k y) (by simp) hsum_ne, Fintype.sum_equiv eqvC _ (fun E =>
      (x - 1) ^ (graphRank G Finset.univ - graphRank G E) * (y - 1) ^ nullity G E * stretchFactor k y ^ E.card)
      (fun E₀ => by
        change _ = (x - 1) ^ (graphRank G Finset.univ - graphRank G E₀ᶜ) * (y - 1) ^ nullity G E₀ᶜ *
          stretchFactor k y ^ E₀ᶜ.card
        have hle : E₀.card ≤ m := (Finset.card_le_univ _).trans (by simp); rw [Finset.card_compl, Fintype.card_fin]),
    tuttePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hr1 := graphRank_mono G (Finset.subset_univ E); have hr2 := graphRank_le_card G E
  rw [div_sub_one_eq_mul_inv x (stretchFactor k y) hy,
    show y ^ k - 1 = (y - 1) * stretchFactor k y from (stretchFactor_mul_sub k y).symm, mul_pow, mul_pow]
  rw [← show stretchFactor k y ^ graphRank G Finset.univ *
      (stretchFactor k y)⁻¹ ^ (graphRank G Finset.univ - graphRank G E) *
      stretchFactor k y ^ nullity G E = stretchFactor k y ^ E.card by
    have h1 : stretchFactor k y ^ graphRank G Finset.univ =
        stretchFactor k y ^ graphRank G E * stretchFactor k y ^ (graphRank G Finset.univ - graphRank G E) :=
      (by rw [← pow_add, Nat.add_sub_cancel' hr1])
    rw [h1, mul_assoc (stretchFactor k y ^ graphRank G E), ← mul_pow, mul_inv_cancel₀ hy, one_pow, mul_one,
      ← pow_add, show graphRank G E + nullity G E = E.card by unfold nullity; omega]]
  exact mul_rearr_5 _ _ _ _ _
/-- Complete simple graph `K_2` as `MultiGraph 2 1`. -/
def completeMultiGraph2 : MultiGraph 2 1 where endpoints _ := (0, 1)
/-- Complete simple graph `K_3` as `MultiGraph 3 3`. -/
def completeMultiGraph3 : MultiGraph 3 3 where endpoints | 0 => (0, 1) | 1 => (0, 2) | _ => (1, 2)
/-- Complete simple graph `K_4` as `MultiGraph 4 6`. -/
def completeMultiGraph4 : MultiGraph 4 6 where
  endpoints | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
private theorem connected_numComps_one {n m : ℕ} (hn : 0 < n) (G : MultiGraph n m)
    (hconn : ∀ u v : Fin n, u ≠ v → mgAdj G Finset.univ u v = true) : numComps G Finset.univ = 1 := by
  have hreach0 : ∀ u : Fin n, mgReach G Finset.univ u ⟨0, hn⟩ = true := fun u => by
    by_cases h0 : u = ⟨0, hn⟩; subst h0; exact mgReach_refl G Finset.univ _
    exact (bfsReach_iff_reflTransGen _ _ _).mpr (Relation.ReflTransGen.single (hconn u ⟨0, hn⟩ h0))
  have hfilt : (Finset.univ.filter fun u : Fin n => isCompRoot G Finset.univ u = true) = {⟨0, hn⟩} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isCompRoot, decide_eq_true_eq]
    exact ⟨fun hu => by
        by_contra hne; have hlt : ⟨0, hn⟩ < u := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        exact absurd ((hu ⟨0, hn⟩ hlt).symm.trans (hreach0 u)) (by decide),
      fun h => h ▸ fun w hw => absurd hw (Nat.not_lt_zero w.val)⟩
  unfold numComps; rw [hfilt, Finset.card_singleton]
private theorem rat_div_of_mul_z {a b q : ℤ} (hb : b ≠ 0) (hmul : a = q * b)
    {x : ℚ} (hx : (b : ℚ) * x = (a : ℚ)) : x = (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) = (q : ℚ) :=
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  ⟨(eq_div_iff hb0).mpr ((mul_comm _ _).trans hx), div_eq_of_eq_mul hb0 (by exact_mod_cast hmul)⟩

/-- **Tutte `k`-Stretch & `#3-Coloring` Witnesses on `K_2, K_3, K_4`:** verified `(2, 2) ↦ (4, 4/3)` & `(-2, 0)`. -/
theorem tutte_k2_k3_k4_witnesses :
    stretchFactor 2 2 = 3 ∧ (2 + stretchFactor 2 2 - 1) / stretchFactor 2 2 = (4 / 3 : ℚ) ∧
    (graphRank completeMultiGraph2 Finset.univ = 1 ∧
      tuttePoly completeMultiGraph2 2 2 = 2 ∧ tuttePoly (stretchGraph completeMultiGraph2 2) 2 2 = 4 ∧
      tuttePoly completeMultiGraph2 4 (4 / 3) = 4 ∧ properThreeColoringCount completeMultiGraph2 = 6 ∧
      tuttePoly completeMultiGraph2 (-2) 0 = -2) ∧
    (graphRank completeMultiGraph3 Finset.univ = 2 ∧
      tuttePoly completeMultiGraph3 2 2 = 8 ∧ tuttePoly (stretchGraph completeMultiGraph3 2) 2 2 = 64 ∧
      tuttePoly completeMultiGraph3 4 (4 / 3) = 64 / 3 ∧ properThreeColoringCount completeMultiGraph3 = 6 ∧
      tuttePoly completeMultiGraph3 (-2) 0 = 2) ∧
    (graphRank completeMultiGraph4 Finset.univ = 3 ∧
      tuttePoly completeMultiGraph4 2 2 = 64 ∧ tuttePoly (stretchGraph completeMultiGraph4 2) 2 2 = 4096 ∧
      tuttePoly completeMultiGraph4 4 (4 / 3) = 4096 / 27 ∧ (4096 : ℚ) = 27 * (4096 / 27) ∧
      properThreeColoringCount completeMultiGraph4 = 0 ∧ tuttePoly completeMultiGraph4 (-2) 0 = 0) := by
  have hs : stretchFactor 2 2 = 3 := by
    unfold stretchFactor; rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact_mod_cast (by decide : (2 : ℕ) ^ 0 + 2 ^ 1 = 3)
  have hs_ne : stretchFactor 2 2 ≠ 0 := by rw [hs]; exact_mod_cast (by decide : (3 : ℕ) ≠ 0)
  have hc2 : numComps completeMultiGraph2 Finset.univ = 1 := connected_numComps_one (by decide) _ (by decide)
  have hc3 : numComps completeMultiGraph3 Finset.univ = 1 := connected_numComps_one (by decide) _ (by decide)
  have hc4 : numComps completeMultiGraph4 Finset.univ = 1 := connected_numComps_one (by decide) _ (by decide)
  have hr2 : graphRank completeMultiGraph2 Finset.univ = 1 := (by unfold graphRank; rw [hc2])
  have hr3 : graphRank completeMultiGraph3 Finset.univ = 2 := (by unfold graphRank; rw [hc3])
  have hr4 : graphRank completeMultiGraph4 Finset.univ = 3 := (by unfold graphRank; rw [hc4])
  have hks2 := tutte_kStretch completeMultiGraph2 (k := 2) (x := 2) (y := 2) (by decide) hs_ne
  have hks3 := tutte_kStretch completeMultiGraph3 (k := 2) (x := 2) (y := 2) (by decide) hs_ne
  have hks4 := tutte_kStretch completeMultiGraph4 (k := 2) (x := 2) (y := 2) (by decide) hs_ne
  have hxy : ((2 : ℚ) + 3 - 1) / 3 = 4 / 3 := by
    rw [show (2 : ℚ) + 3 - 1 = 4 from by exact_mod_cast (by decide : (2 : ℤ) + 3 - 1 = 4)]
  have hx2 : (2 : ℚ) ^ 2 = 4 := by exact_mod_cast (by decide : (2 : ℕ) ^ 2 = 4)
  simp only [tuttePoly_eval_two_two, hs, hr2, hr3, hr4, hxy, hx2] at hks2 hks3 hks4
  have hk2_val : tuttePoly completeMultiGraph2 4 (4 / 3) = 4 := by
    rw [show (3 : ℚ) ^ (1 - 1) = 1 from by exact_mod_cast (by decide : (3 : ℕ) ^ (1 - 1) = 1), one_mul] at hks2
    exact hks2.symm
  have hk3_val : tuttePoly completeMultiGraph3 4 (4 / 3) = 64 / 3 := by
    rw [show (3 : ℚ) ^ (3 - 2) = 3 from by exact_mod_cast (by decide : (3 : ℕ) ^ (3 - 2) = 3),
      show (2 : ℚ) ^ 6 = 64 from by exact_mod_cast (by decide : (2 : ℕ) ^ 6 = 64)] at hks3
    exact (eq_div_iff (by exact_mod_cast (by decide : (3 : ℕ) ≠ 0))).mpr ((mul_comm _ _).trans hks3.symm)
  have hk4_val : tuttePoly completeMultiGraph4 4 (4 / 3) = 4096 / 27 := by
    rw [show (3 : ℚ) ^ (6 - 3) = 27 from by exact_mod_cast (by decide : (3 : ℕ) ^ (6 - 3) = 27),
      show (2 : ℚ) ^ 12 = 4096 from by exact_mod_cast (by decide : (2 : ℕ) ^ 12 = 4096)] at hks4
    exact (eq_div_iff (by exact_mod_cast (by decide : (27 : ℕ) ≠ 0))).mpr ((mul_comm _ _).trans hks4.symm)
  have hcol2 : properThreeColoringCount completeMultiGraph2 = 6 := (by decide)
  have hcol3 : properThreeColoringCount completeMultiGraph3 = 6 := (by decide)
  have hcol4 : properThreeColoringCount completeMultiGraph4 = 0 := (by decide)
  have ht2 := tuttePoly_threeColoring completeMultiGraph2; rw [hcol2, hr2, hc2] at ht2
  have ht3 := tuttePoly_threeColoring completeMultiGraph3; rw [hcol3, hr3, hc3] at ht3
  have ht4 := tuttePoly_threeColoring completeMultiGraph4; rw [hcol4, hr4, hc4] at ht4
  have htt2 : tuttePoly completeMultiGraph2 (-2) 0 = -2 := by
    rw [show (-1 : ℚ) ^ 1 * (3 : ℚ) ^ 1 = ((-3 : ℤ) : ℚ) from by
      exact_mod_cast (by decide : (-1 : ℤ) ^ 1 * 3 ^ 1 = -3)] at ht2
    have r := rat_div_of_mul_z (by decide : (-3 : ℤ) ≠ 0) (by decide : (6 : ℤ) = (-2) * (-3)) ht2.symm
    exact r.1.trans (by exact_mod_cast r.2)
  have htt3 : tuttePoly completeMultiGraph3 (-2) 0 = 2 := by
    rw [show (-1 : ℚ) ^ 2 * (3 : ℚ) ^ 1 = ((3 : ℤ) : ℚ) from by
      exact_mod_cast (by decide : (-1 : ℤ) ^ 2 * 3 ^ 1 = 3)] at ht3
    have r := rat_div_of_mul_z (by decide : (3 : ℤ) ≠ 0) (by decide : (6 : ℤ) = 2 * 3) ht3.symm
    exact r.1.trans (by exact_mod_cast r.2)
  have htt4 : tuttePoly completeMultiGraph4 (-2) 0 = 0 := by
    rw [show (-1 : ℚ) ^ 3 * (3 : ℚ) ^ 1 = ((-3 : ℤ) : ℚ) from by
      exact_mod_cast (by decide : (-1 : ℤ) ^ 3 * 3 ^ 1 = -3), Nat.cast_zero] at ht4
    have r := rat_div_of_mul_z (by decide : (-3 : ℤ) ≠ 0) (by decide : (0 : ℤ) = 0 * (-3)) ht4.symm
    exact r.1.trans (by exact_mod_cast r.2)
  refine ⟨hs, by rw [hs]; exact hxy,
    ⟨hr2, tuttePoly_eval_two_two _, tuttePoly_eval_two_two _, hk2_val, hcol2, htt2⟩,
    ⟨hr3, tuttePoly_eval_two_two _, tuttePoly_eval_two_two _, hk3_val, hcol3, htt3⟩,
    ⟨hr4, tuttePoly_eval_two_two _, tuttePoly_eval_two_two _, hk4_val,
      (mul_div_cancel₀ _ (by exact_mod_cast (by decide : (27 : ℕ) ≠ 0))).symm, hcol4, htt4⟩⟩
end PNP.DHMTW14SharpETHSparsificationTutteCore
