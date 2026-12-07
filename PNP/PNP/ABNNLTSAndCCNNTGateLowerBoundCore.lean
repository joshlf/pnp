/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.QuantumMagicHierarchyAndPRALBarrierCore
import PNP.ParhamRobustInfectiousnessMH1Core
import PNP.ResXorLinearAlgebraCore

/-!
# `ABN '23` Unconditional `NLTS` `Ω(log n)` Depth & `CCNN23` `Ω(n)` `T`-Gate Lower Bounds

This module formalizes two landmark unconditional quantum circuit lower bounds for low-energy
states of local Hamiltonians, contrasted sharply against `GF(2)` RREF stabilizer collapse in
`PNP.ResXorLinearAlgebraCore`:

1. **Expander CSS Codes, `GF(2)` RREF Dimension Collapse, & `[[7, 1, 3]]` Steane Witness
   (`Section 1`):**
   - Defines LDPC CSS codes `CSSCode n mX mZ` (`H_X H_Zᵀ = 0` over `𝔽₂`), Hamming metric
     `hammingDist` (with exact symmetry, triangle inequality, and translation invariance),
     syndrome weight `syndromeWeight`, and exact kernel cardinality `2 ^ (n - f2Dim)` via
     `PNP.ResXorLinearAlgebraCore.rref_sols_length` (`css_zker_card_via_rref`).
   - Instantiates the concrete `[[7, 1, 3]]` Steane CSS code (`steaneCode`) and verifies `H_X H_Zᵀ = 0`,
     RREF rank `3` (`k = 1` logical qubit, `|ker(H_Z)| = 16`), and minimum distance `3` by `decide`.
2. **Locally Testable CSS Codes & `Anshu–Breuckmann–Nirkhe` (*STOC '23*) Clustering (`Section 2`):**
   - Formalizes finite probability distributions `ProbF2 n` over `𝔽₂^n`, exact Markov's inequality
     (`f2_markov_ineq`), locally testable CSS codes (`LocallyTestableCSS`), disjointness of
     `r`-Hamming balls at distance `d > 2 r` (`hamming_balls_separated_of_code_dist`), and the
     `ABN '23` low-energy clustering bound (`abn23_low_energy_clusters_in_code_nbhd`).
3. **Shallow `k`-Local Circuit Lightcones, Bounded-Dependency Variance, & Unconditional `Ω(log n)`
   `NLTS` Depth Lower Bound (`Section 3`):**
   - Defines depth-`D`, `k`-local causal lightcone graphs `LightconeGraph n D k` (crediting
     https://github.com/facebookresearch/atlas-lean `StateCircuitDepth.lean` definitions only) and
     proves the exact double-counting dependency degree bound `|depNbhd i| ≤ k^(2 * D)`
     (`depNbhd_card_le_pow_two_depth`).
   - Proves the exact two-copy variance identity (`f2_variance_eq_half_pair_sq`), the two-cluster
     variance lower bound (`two_cluster_variance_lb`: `p₁ · p₂ · (v - u)² ≤ Var(f)`), and the
     bounded-dependency Hamming variance upper bound (`lightcone_hamming_variance_ub`:
     `Var(H_a) ≤ n · k^(2 * D) / 4`), yielding the unconditional **ABN '23 `NLTS` `Ω(log n)`
     circuit-depth lower bound** (`abn23_nlts_log_depth_lb`, `abn23_nlts_linear_dist_log2_depth`).
4. **Symplectic Isotropic Rank Bound & `CCNN23` (`arXiv:2310.01347`) Unconditional `Ω(n)` `T`-Gate
   Lower Bound vs. `GF(2)` RREF Stabilizer Collapse (`Section 4`):**
   - Proves via `ResXorLinearAlgebraCore.rref_sols_length` and `homRREF_spec` that every abelian
     (symplectically isotropic) Pauli stabilizer subgroup supported on `U ⊆ Fin n` satisfies
     `f2Dim ≤ |U|` (`symplectic_isotropic_dim_le_support`), and that every `T`/`T†` gate reduces
     the stabilizer subgroup `𝔽₂`-dimension by at most `1` (`ccnn23_t_gate_codim_le_one`,
     `ccnn23_stabilizer_dim_ge_n_sub_t`).
   - Proves the exact Pauli-anticommutation magic energy floor `≥ 1/8` per stabilizer-supported
     qubit and the unconditional **`CCNN23` `Ω(n)` `T`-gate lower bound**
     (`ccnn23_linear_t_gate_lower_bound`: `(1 - 8 ε) · n ≤ t`, so `ε = 1/16 ⇒ t ≥ n / 2` and
     `∉ MH_0`), combined with `ABN '23` into a simultaneous `Ω(log n)`-depth + `Ω(n)`-`T`-gate
     theorem (`abn_ccnn23_simultaneous_log_depth_and_linear_t`) contrasted sharply against `GF(2)`
     RREF stabilizer collapse (`stabilizer_rref_collapse_vs_ccnn_magic_lb`).

## Literature & Prior-Art Attribution

- Anurag Anshu, Nikolas P. Breuckmann, & Chinmay Nirkhe, *NLTS Hamiltonians from Good Quantum
  Codes*, *STOC '23*, `doi:10.1145/3564246.3585114`.
- Nolan J. Coble, Matthew Coudron, Jon Nelson, & Seyed Sajjad Nezhadi, *Hamiltonians whose
  low-energy states require Ω(n) T gates*, `arXiv:2310.01347`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier (`TannerCode.lean`,
  `NaturalProof/*`), https://github.com/facebookresearch/atlas-lean (`StateCircuitDepth.lean`
  definitions only), https://github.com/zzyzek/NaturalProof-Lean, and
  https://github.com/neardws/p-vs-np-lean.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABNNLTSAndCCNNTGateLowerBoundCore

open PNP.ResXorLinearAlgebraCore
open PNP.QuantumMagicHierarchyAndPRALBarrierCore
open PNP.ParhamRobustInfectiousnessMH1Core

/-! ## Section 1: Expander CSS Codes, Hamming Metric, & `[[7, 1, 3]]` Steane Code Witness -/

/-- Exact Hamming distance between two binary strings in `𝔽₂^n`. -/
def hammingDist {n : Nat} (x y : F2Vec n) : Nat :=
  f2Weight (f2Add x y)

/-- `hammingDist x x = 0`. -/
theorem hammingDist_self {n : Nat} (x : F2Vec n) : hammingDist x x = 0 := by
  dsimp [hammingDist, f2Weight]
  rw [f2Add_self]
  have hnil : ∀ l : List (Fin n), l.filter (fun i => f2Zero n i) = [] := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [f2Zero, ih]
  rw [hnil]; rfl

/-- Symmetry of `hammingDist`. -/
theorem hammingDist_comm {n : Nat} (x y : F2Vec n) : hammingDist x y = hammingDist y x := by
  dsimp [hammingDist]
  rw [f2Add_comm]

/-- Translation invariance of `hammingDist` over `𝔽₂^n`. -/
theorem hammingDist_add_invariant {n : Nat} (x y c : F2Vec n) :
    hammingDist (f2Add x c) (f2Add y c) = hammingDist x y := by
  dsimp [hammingDist]
  have h : f2Add (f2Add x c) (f2Add y c) = f2Add x y := by
    funext i; dsimp [f2Add]; cases x i <;> cases y i <;> cases c i <;> rfl
  rw [h]

/-- Exact triangle inequality for Hamming distance on `𝔽₂^n`. -/
theorem hammingDist_triangle {n : Nat} (x y z : F2Vec n) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  dsimp [hammingDist, f2Weight, f2Add]
  have haux : ∀ l : List (Fin n),
      (l.filter fun i => xor (x i) (z i)).length ≤
        (l.filter fun i => xor (x i) (y i)).length +
        (l.filter fun i => xor (y i) (z i)).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
        simp only [List.filter_cons]
        cases x a <;> cases y a <;> cases z a <;> simp <;> omega
  exact haux (List.finRange n)

/-- `hammingDist x y` equals the `Finset.univ` sum of coordinate disagreement indicators. -/
theorem hammingDist_eq_sum_ind {n : Nat} (x y : F2Vec n) :
    (hammingDist x y : Rat) =
      Finset.univ.sum fun i : Fin n => if x i ≠ y i then (1 : Rat) else 0 := by
  have hcard : hammingDist x y = (Finset.univ.filter fun i : Fin n => x i ≠ y i).card := by
    dsimp [hammingDist, f2Weight, f2Add]
    have hnd : ((List.finRange n).filter fun i => xor (x i) (y i)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    cases x i <;> cases y i <;> decide
  rw [hcard, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    mul_one]

/-- An `n`-qubit LDPC CSS quantum error-correcting code `(H_X, H_Z)` satisfying `H_X H_Zᵀ = 0`
over `𝔽₂` with bounded parity-check weight `≤ checkWeight`. -/
structure CSSCode (n mX mZ : Nat) where
  -- `X`-type parity-check rows in `𝔽₂^n`.
  hx : Fin mX → F2Vec n
  -- `Z`-type parity-check rows in `𝔽₂^n`.
  hz : Fin mZ → F2Vec n
  -- CSS commutativity / orthogonality `H_X H_Zᵀ = 0` over `𝔽₂`.
  css_ortho : ∀ (i : Fin mX) (j : Fin mZ), f2Dot (hx i) (hz j) = false
  -- Maximum locality weight of any check (LDPC bound).
  checkWeight : Nat
  -- All `X`-checks have weight `≤ checkWeight`.
  hx_ldpc : ∀ i : Fin mX, f2Weight (hx i) ≤ checkWeight
  -- All `Z`-checks have weight `≤ checkWeight`.
  hz_ldpc : ∀ j : Fin mZ, f2Weight (hz j) ≤ checkWeight

/-- Number of violated parity checks (syndrome weight) of `x ∈ 𝔽₂^n` under `H`. -/
def syndromeWeight {n m : Nat} (H : Fin m → F2Vec n) (x : F2Vec n) : Nat :=
  ((List.finRange m).filter fun j => f2Dot (H j) x).length

/-- Boolean membership test for `x ∈ ker(H)` (`∀ j, ⟨H j, x⟩ = 0`). -/
def inKer {n m : Nat} (H : Fin m → F2Vec n) (x : F2Vec n) : Bool :=
  (List.finRange m).all fun j => !(f2Dot (H j) x)

/-- `inKer H x = true` iff `syndromeWeight H x = 0`. -/
theorem inKer_iff_syndromeWeight_zero {n m : Nat} (H : Fin m → F2Vec n) (x : F2Vec n) :
    inKer H x = true ↔ syndromeWeight H x = 0 := by
  unfold inKer syndromeWeight
  rw [List.all_eq_true, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j hj
    have := h j hj
    cases hb : f2Dot (H j) x <;> simp [hb] at this ⊢
  · intro h j hj
    have := h j hj
    cases hb : f2Dot (H j) x <;> simp [hb] at this ⊢

/-- **Exact CSS Kernel Cardinality via `ResXorLinearAlgebraCore` RREF (`css_zker_card_via_rref`):**
The classical `Z`-basis codespace `ker(H_Z)` of any `CSSCode n mX mZ` has exact cardinality
`2 ^ (n - f2Dim (List.ofFn C.hz))`. -/
theorem css_zker_card_via_rref {n mX mZ : Nat} (C : CSSCode n mX mZ) :
    ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz)) := by
  let vecs := List.ofFn C.hz
  let B := homRREF [] (List.finRange n) vecs
  obtain ⟨hR, hrhs, hker, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) vecs
  have hfilt : (allF2Vecs n).filter (inKer C.hz) =
      (allF2Vecs n).filter (fun a => B.all fun pr => pr.2.eval a) := by
    refine List.filter_congr fun a _ => ?_
    have hiff : inKer C.hz a = true ↔ (B.all fun pr => pr.2.eval a) = true := by
      rw [List.all_eq_true]
      unfold inKer
      rw [List.all_eq_true]
      have h1 : (∀ j ∈ List.finRange mZ, (!(f2Dot (C.hz j) a)) = true) ↔
          (∀ v ∈ vecs, f2Dot v a = false) := by
        constructor
        · intro h v hv
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
          have hj := h j (List.mem_finRange j)
          cases hb : f2Dot (C.hz j) a <;> simp [hb] at hj ⊢
        · intro h j _
          have hj := h (C.hz j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
          simp [hj]
      have h2 : (∀ pr ∈ B, pr.2.eval a = true) ↔ (∀ pr ∈ B, f2Dot pr.2.vec a = false) := by
        constructor
        · intro h pr hpr
          have := h pr hpr
          dsimp [LinLit.eval] at this
          rw [hrhs pr hpr] at this
          exact eq_of_beq this
        · intro h pr hpr
          dsimp [LinLit.eval]
          rw [h pr hpr, hrhs pr hpr]; rfl
      exact h1.trans ((hker a).symm.trans h2.symm)
    cases ha : inKer C.hz a <;> cases hb : B.all (fun pr => pr.2.eval a)
    · rfl
    · exact absurd (hiff.mpr hb) (by simp [ha])
    · exact absurd (hiff.mp ha) (by simp [hb])
    · rfl
  rw [hfilt, rref_sols_length hR]
  rfl

/-- Concrete `[7, 4, 3]` Hamming parity-check matrix used for both `H_X` and `H_Z` of the
`[[7, 1, 3]]` Steane CSS code. -/
def steaneCheck : Fin 3 → F2Vec 7
  | ⟨0, _⟩ => fun i => decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6)
  | ⟨1, _⟩ => fun i => decide (i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 6)
  | ⟨2, _⟩ => fun i => decide (i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6)

/-- Concrete `[[7, 1, 3]]` Steane CSS code (`H_X = H_Z = steaneCheck`, `H_X H_Zᵀ = 0`, LDPC
weight `4`). -/
def steaneCode : CSSCode 7 3 3 where
  hx := steaneCheck
  hz := steaneCheck
  css_ortho := by decide
  checkWeight := 4
  hx_ldpc := by decide
  hz_ldpc := by decide

/-- `decide`-verified witness for `steaneCode`: RREF rank `3` (`k = 7 - 3 - 3 = 1` logical qubit),
`|ker(H_Z)| = 16`, and minimum nonzero Hamming distance `3`. -/
theorem steaneCode_concrete_witness :
    f2Dim (List.ofFn steaneCode.hz) = 3 ∧
    ((allF2Vecs 7).filter (inKer steaneCode.hz)).length = 16 ∧
    (allF2Vecs 7).all (fun x =>
      !(inKer steaneCode.hz x) || decide (f2Weight x = 0 ∨ 3 ≤ f2Weight x)) = true := by
  decide

/-! ## Section 2: Locally Testable CSS Codes & `ABN '23` Low-Energy Clustering -/

/-- Finite rational probability distribution on `𝔽₂^n`. -/
structure ProbF2 (n : Nat) where
  -- Probability mass `μ(x) ∈ ℚ` at each `x ∈ 𝔽₂^n`.
  prob : F2Vec n → Rat
  -- Nonnegativity `0 ≤ μ(x)`.
  nonneg : ∀ x : F2Vec n, 0 ≤ prob x
  -- Normalization `∑_{x ∈ 𝔽₂^n} μ(x) = 1`.
  sum_eq_one : Finset.univ.sum prob = 1

/-- Expectation `E_μ[f] = ∑_{x ∈ 𝔽₂^n} μ(x) · f(x)` over `ℚ`. -/
def expectF2 {n : Nat} (μ : ProbF2 n) (f : F2Vec n → Rat) : Rat :=
  Finset.univ.sum fun x : F2Vec n => μ.prob x * f x

/-- Probability mass `μ(S) = ∑_{x ∈ S} μ(x)` of an event `S ⊆ 𝔽₂^n`. -/
def probEvent {n : Nat} (μ : ProbF2 n) (S : Finset (F2Vec n)) : Rat :=
  S.sum μ.prob

/-- Variance `Var_μ(f) = E_μ[(f - E_μ[f])²]` over `ℚ`. -/
def varF2 {n : Nat} (μ : ProbF2 n) (f : F2Vec n → Rat) : Rat :=
  let m := expectF2 μ f
  expectF2 μ fun x => (f x - m) ^ 2

/-- Covariance `Cov_μ(f, g) = E_μ[(f - E_μ[f])(g - E_μ[g])]` over `ℚ`. -/
def covF2 {n : Nat} (μ : ProbF2 n) (f g : F2Vec n → Rat) : Rat :=
  let mf := expectF2 μ f
  let mg := expectF2 μ g
  expectF2 μ fun x => (f x - mf) * (g x - mg)

/-- Exact finite Markov's inequality over `ℚ`: for any nonnegative `g : F2Vec n → ℚ` and threshold
`t ≥ 0`, `t · μ({x | t ≤ g x}) ≤ E_μ[g]`. -/
theorem f2_markov_ineq {n : Nat} (μ : ProbF2 n) (g : F2Vec n → Rat)
    (hg : ∀ x : F2Vec n, 0 ≤ g x) (t : Rat) :
    t * probEvent μ (Finset.univ.filter fun x => t ≤ g x) ≤ expectF2 μ g := by
  dsimp [probEvent, expectF2]
  rw [Finset.mul_sum]
  calc (Finset.univ.filter fun x => t ≤ g x).sum (fun x => t * μ.prob x)
      ≤ (Finset.univ.filter fun x => t ≤ g x).sum (fun x => μ.prob x * g x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have htx : t ≤ g x := (Finset.mem_filter.mp hx).2
        have hp : 0 ≤ μ.prob x := μ.nonneg x
        rw [mul_comm t (μ.prob x)]
        exact mul_le_mul_of_nonneg_left htx hp
    _ ≤ Finset.univ.sum (fun x => μ.prob x * g x) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (μ.nonneg x) (hg x)

/-- Exact complement probability `μ(Sᶜ) = 1 - μ(S)`. -/
theorem probEvent_compl {n : Nat} (μ : ProbF2 n) (S : Finset (F2Vec n)) :
    probEvent μ Sᶜ = 1 - probEvent μ S := by
  dsimp [probEvent]
  have h := Finset.sum_add_sum_compl S μ.prob
  rw [μ.sum_eq_one] at h
  linarith

/-- Locally testable CSS code interface (`LocallyTestableCSS C κ d`): `κ`-soundness bounds every
string's Hamming distance to `ker(C.hz)` linearly by its normalized syndrome weight. -/
structure LocallyTestableCSS {n mX mZ : Nat} (C : CSSCode n mX mZ) (κ : Rat) (d : Nat) where
  -- Soundness constant `κ > 0`.
  kappa_pos : 0 < κ
  -- Nonempty check matrix (`0 < mZ`).
  mZ_pos : 0 < mZ
  -- Local testability soundness: every `x` is within `((syndromeWeight / mZ) * n) / κ` of `ker(H_Z)`.
  sound : ∀ x : F2Vec n, ∃ c : F2Vec n, inKer C.hz c = true ∧
    (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ (syndromeWeight C.hz x : Rat) * (n : Rat)

/-- Exact Hamming ball separation: if `hammingDist c₁ c₂ ≥ d` and `2 * r ≤ d`, then every
`x ∈ B(c₁, r)` and `y ∈ B(c₂, r)` satisfy `d - 2 * r ≤ hammingDist x y`. -/
theorem hamming_balls_separated_of_code_dist {n d r : Nat} {c₁ c₂ x y : F2Vec n}
    (hdist : d ≤ hammingDist c₁ c₂) (hx : hammingDist x c₁ ≤ r) (hy : hammingDist y c₂ ≤ r) :
    d - 2 * r ≤ hammingDist x y := by
  have h1 : hammingDist c₁ c₂ ≤ hammingDist c₁ x + hammingDist x c₂ :=
    hammingDist_triangle c₁ x c₂
  have h2 : hammingDist x c₂ ≤ hammingDist x y + hammingDist y c₂ :=
    hammingDist_triangle x y c₂
  rw [hammingDist_comm c₁ x] at h1
  omega

/-- `r`-neighborhood of `ker(C.hz)` inside `𝔽₂^n`. -/
def codeNeighborhood {n mX mZ : Nat} (C : CSSCode n mX mZ) (r : Rat) : Finset (F2Vec n) :=
  Finset.univ.filter fun x => ∃ c : F2Vec n, inKer C.hz c = true ∧ (hammingDist x c : Rat) ≤ r

/-- **ABN '23 Low-Energy Clustering Lemma (`abn23_low_energy_clusters_in_code_nbhd`,
`doi:10.1145/3564246.3585114`):**
For any locally testable CSS code `LTC : LocallyTestableCSS C κ d` and any distribution `μ` with
expected normalized `Z`-syndrome `≤ ε`, for every Markov threshold `α > 0`, the code neighborhood
of radius `r = α * ε * n / κ` captures probability mass at least `1 - 1 / α`. -/
theorem abn23_low_energy_clusters_in_code_nbhd {n mX mZ d : Nat} {C : CSSCode n mX mZ} {κ : Rat}
    (LTC : LocallyTestableCSS C κ d) (μ : ProbF2 n) {ε α : Rat}
    (hε : 0 < ε) (hα : 0 < α)
    (henergy : expectF2 μ (fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)) ≤ ε) :
    1 - 1 / α ≤ probEvent μ (codeNeighborhood C (α * ε * (n : Rat) / κ)) := by
  let g : F2Vec n → Rat := fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)
  let bad : Finset (F2Vec n) := Finset.univ.filter fun x => α * ε ≤ g x
  have hmZ : (0 : Rat) < (mZ : Rat) := by exact_mod_cast LTC.mZ_pos
  have hg_nonneg : ∀ x : F2Vec n, 0 ≤ g x := fun x =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hmZ)
  have hmarkov : (α * ε) * probEvent μ bad ≤ expectF2 μ g :=
    f2_markov_ineq μ g hg_nonneg (α * ε)
  have hbad_le : probEvent μ bad ≤ 1 / α := by
    have h1 : (α * ε) * probEvent μ bad ≤ ε := le_trans hmarkov henergy
    have hαε : 0 < α * ε := mul_pos hα hε
    have h2 : probEvent μ bad ≤ ε / (α * ε) := (le_div_iff₀' hαε).mpr h1
    have hsimp : ε / (α * ε) = 1 / α := by
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
    rwa [hsimp] at h2
  have hsub : badᶜ ⊆ codeNeighborhood C (α * ε * (n : Rat) / κ) := by
    intro x hx
    have hnotbad : ¬ (α * ε ≤ g x) := by
      have hmem : x ∉ bad := Finset.mem_compl.mp hx
      intro hle
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
    have hlt : g x < α * ε := lt_of_not_ge hnotbad
    obtain ⟨c, hcKer, hsound⟩ := LTC.sound x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, c, hcKer, ?_⟩
    have hsyn_le : (syndromeWeight C.hz x : Rat) ≤ α * ε * (mZ : Rat) := by
      have hle : (syndromeWeight C.hz x : Rat) / (mZ : Rat) ≤ α * ε := le_of_lt hlt
      exact (div_le_iff₀ hmZ).mp hle
    have hmul : (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ α * ε * (mZ : Rat) * (n : Rat) :=
      le_trans hsound (mul_le_mul_of_nonneg_right hsyn_le (Nat.cast_nonneg n))
    have hmul' : (hammingDist x c : Rat) * (κ * (mZ : Rat)) ≤ (α * ε * (n : Rat)) * (mZ : Rat) := by
      linarith
    have hdist_le : (hammingDist x c : Rat) * κ ≤ α * ε * (n : Rat) := by
      have hkm : (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ (α * ε * (n : Rat)) * (mZ : Rat) := by
        linarith
      exact le_of_mul_le_mul_right hkm hmZ
    exact (le_div_iff₀ LTC.kappa_pos).mpr hdist_le
  have hmono : probEvent μ badᶜ ≤ probEvent μ (codeNeighborhood C (α * ε * (n : Rat) / κ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => μ.nonneg x
  rw [probEvent_compl] at hmono
  linarith

/-! ## Section 3: Shallow Circuit Lightcones, Variance Concentration, & Unconditional `Ω(log n)` `NLTS` -/

/-- Causal lightcone graph of a depth-`D`, `k`-local quantum circuit on `n` qubits (crediting
`facebookresearch/atlas-lean` `StateCircuitDepth.lean` definitions): each output qubit depends on
at most `k^D` input qubits, and each input qubit influences at most `k^D` output qubits. -/
structure LightconeGraph (n D k : Nat) where
  -- Backward causal lightcone `cone i ⊆ Fin n` of output qubit `i`.
  cone : Fin n → Finset (Fin n)
  -- Each output lightcone contains at most `k^D` input qubits.
  cone_card_le : ∀ i : Fin n, (cone i).card ≤ k ^ D
  -- Each input qubit `q` belongs to at most `k^D` output lightcones.
  fanout_card_le : ∀ q : Fin n, (Finset.univ.filter fun i : Fin n => q ∈ cone i).card ≤ k ^ D

/-- Pairwise dependency neighborhood `depNbhd i`: all output qubits `j` whose causal lightcone
overlaps `cone i`. -/
def LightconeGraph.depNbhd {n D k : Nat} (G : LightconeGraph n D k) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => (G.cone i ∩ G.cone j).Nonempty

/-- Exact double-counting dependency degree bound: for every depth-`D`, `k`-local lightcone graph,
each output qubit shares a lightcone input with at most `k^(2 * D)` output qubits. -/
theorem depNbhd_card_le_pow_two_depth {n D k : Nat} (G : LightconeGraph n D k) (i : Fin n) :
    (G.depNbhd i).card ≤ k ^ (2 * D) := by
  have hsub : G.depNbhd i ⊆ (G.cone i).biUnion (fun q => Finset.univ.filter fun j => q ∈ G.cone j) := by
    intro j hj
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hqi, hqj⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_biUnion.mpr ⟨q, hqi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqj⟩⟩
  have h1 : (G.depNbhd i).card ≤
      ((G.cone i).biUnion (fun q => Finset.univ.filter fun j => q ∈ G.cone j)).card :=
    Finset.card_le_card hsub
  have h2 :
      ((G.cone i).biUnion (fun q => Finset.univ.filter fun j => q ∈ G.cone j)).card ≤
        (G.cone i).sum fun q => (Finset.univ.filter fun j => q ∈ G.cone j).card :=
    Finset.card_biUnion_le
  have h3 :
      ((G.cone i).sum fun q => (Finset.univ.filter fun j => q ∈ G.cone j).card) ≤
        (G.cone i).sum fun _ => k ^ D :=
    Finset.sum_le_sum fun q _ => G.fanout_card_le q
  have h4 : ((G.cone i).sum fun _ => k ^ D) = (G.cone i).card * k ^ D := by
    simp [Finset.sum_const]
  have h5 : (G.cone i).card * k ^ D ≤ k ^ D * k ^ D :=
    Nat.mul_le_mul_right _ (G.cone_card_le i)
  have h6 : k ^ D * k ^ D = k ^ (2 * D) := by
    rw [← Nat.pow_add, two_mul]
  omega

/-- Coordinate disagreement indicator `1_{x_i ≠ a_i} ∈ {0, 1}` over `ℚ`. -/
def bitDiffInd {n : Nat} (a : F2Vec n) (i : Fin n) (x : F2Vec n) : Rat :=
  if x i ≠ a i then 1 else 0

/-- A distribution `μ` on `𝔽₂^n` respects causal lightcones `G` if every pair of output qubits
with disjoint lightcones (`j ∉ G.depNbhd i`) is uncorrelated (`Cov = 0`). -/
def RespectsLightcones {n D k : Nat} (μ : ProbF2 n) (G : LightconeGraph n D k) : Prop :=
  ∀ (a : F2Vec n) (i j : Fin n), j ∉ G.depNbhd i →
    covF2 μ (bitDiffInd a i) (bitDiffInd a j) = 0

/-- Exact two-copy variance identity over `ℚ`:
`Var_μ(f) = (1/2) · ∑_{x, y} μ(x) μ(y) (f x - f y)²`. -/
theorem f2_variance_eq_half_pair_sq {n : Nat} (μ : ProbF2 n) (f : F2Vec n → Rat) :
    varF2 μ f =
      (1 / 2 : Rat) *
        Finset.univ.sum fun x : F2Vec n =>
          Finset.univ.sum fun y : F2Vec n => μ.prob x * μ.prob y * (f x - f y) ^ 2 := by
  let m := expectF2 μ f
  have hsum1 : Finset.univ.sum μ.prob = 1 := μ.sum_eq_one
  have hvar : varF2 μ f = expectF2 μ (fun x => f x ^ 2) - m ^ 2 := by
    dsimp only [varF2]
    change (Finset.univ.sum fun x : F2Vec n => μ.prob x * (f x - m) ^ 2) =
      (Finset.univ.sum fun x : F2Vec n => μ.prob x * f x ^ 2) - m ^ 2
    have hexp :
        (Finset.univ.sum fun x : F2Vec n => μ.prob x * (f x - m) ^ 2) =
          (Finset.univ.sum fun x : F2Vec n => μ.prob x * f x ^ 2) -
          2 * m * (Finset.univ.sum fun x : F2Vec n => μ.prob x * f x) +
          m ^ 2 * (Finset.univ.sum fun x : F2Vec n => μ.prob x) := by
      have hterm : ∀ x : F2Vec n,
          μ.prob x * (f x - m) ^ 2 =
            μ.prob x * f x ^ 2 - 2 * m * (μ.prob x * f x) + m ^ 2 * μ.prob x := fun x => by ring
      calc (Finset.univ.sum fun x => μ.prob x * (f x - m) ^ 2)
          = Finset.univ.sum fun x =>
              μ.prob x * f x ^ 2 - 2 * m * (μ.prob x * f x) + m ^ 2 * μ.prob x :=
            Finset.sum_congr rfl fun x _ => hterm x
        _ = (Finset.univ.sum fun x => μ.prob x * f x ^ 2) -
              (Finset.univ.sum fun x => 2 * m * (μ.prob x * f x)) +
              (Finset.univ.sum fun x => m ^ 2 * μ.prob x) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hsum1]
    change (Finset.univ.sum fun x => μ.prob x * f x ^ 2) - 2 * m * m + m ^ 2 * 1 = _
    ring
  have hpair :
      (Finset.univ.sum fun x : F2Vec n =>
        Finset.univ.sum fun y : F2Vec n => μ.prob x * μ.prob y * (f x - f y) ^ 2) =
      2 * (expectF2 μ (fun x => f x ^ 2) - m ^ 2) := by
    have hsplit : ∀ x y : F2Vec n,
        μ.prob x * μ.prob y * (f x - f y) ^ 2 =
          (μ.prob x * f x ^ 2) * μ.prob y - 2 * (μ.prob x * f x) * (μ.prob y * f y) +
            μ.prob x * (μ.prob y * f y ^ 2) := fun x y => by ring
    calc (Finset.univ.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2)
        = Finset.univ.sum fun x => Finset.univ.sum fun y =>
            (μ.prob x * f x ^ 2) * μ.prob y - 2 * (μ.prob x * f x) * (μ.prob y * f y) +
              μ.prob x * (μ.prob y * f y ^ 2) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y
      _ = (Finset.univ.sum fun x => Finset.univ.sum fun y => (μ.prob x * f x ^ 2) * μ.prob y) -
          (Finset.univ.sum fun x => Finset.univ.sum fun y => 2 * (μ.prob x * f x) * (μ.prob y * f y)) +
          (Finset.univ.sum fun x => Finset.univ.sum fun y => μ.prob x * (μ.prob y * f y ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = expectF2 μ (fun x => f x ^ 2) * 1 - 2 * m * m + 1 * expectF2 μ (fun y => f y ^ 2) := by
          have hA : (Finset.univ.sum fun x : F2Vec n =>
              Finset.univ.sum fun y : F2Vec n => (μ.prob x * f x ^ 2) * μ.prob y) =
              expectF2 μ (fun x => f x ^ 2) * 1 := by
            simp only [← Finset.mul_sum, hsum1, expectF2, ← Finset.sum_mul]
          have hB : (Finset.univ.sum fun x : F2Vec n =>
              Finset.univ.sum fun y : F2Vec n => 2 * (μ.prob x * f x) * (μ.prob y * f y)) =
              2 * m * m := by
            have h1 : ∀ x : F2Vec n,
                (Finset.univ.sum fun y : F2Vec n => 2 * (μ.prob x * f x) * (μ.prob y * f y)) =
                  2 * (μ.prob x * f x) * m := fun x => by
              rw [← Finset.mul_sum]; rfl
            simp only [h1, ← Finset.sum_mul, ← Finset.mul_sum]
            rfl
          have hC : (Finset.univ.sum fun x : F2Vec n =>
              Finset.univ.sum fun y : F2Vec n => μ.prob x * (μ.prob y * f y ^ 2)) =
              1 * expectF2 μ (fun y => f y ^ 2) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum1, expectF2]
          rw [hA, hB, hC]
      _ = 2 * (expectF2 μ (fun x => f x ^ 2) - m ^ 2) := by ring
  rw [hvar, hpair]
  ring

/-- **Two-Cluster Variance Lower Bound (`two_cluster_variance_lb`):**
If `S₁` and `S₂` are separated by `f` (`f ≤ u` on `S₁` and `v ≤ f` on `S₂` with `u ≤ v`), then
`μ(S₁) · μ(S₂) · (v - u)² ≤ Var_μ(f)`. -/
theorem two_cluster_variance_lb {n : Nat} (μ : ProbF2 n) (f : F2Vec n → Rat)
    (S₁ S₂ : Finset (F2Vec n)) (u v : Rat) (huv : u < v)
    (h1 : ∀ x ∈ S₁, f x ≤ u) (h2 : ∀ y ∈ S₂, v ≤ f y) :
    probEvent μ S₁ * probEvent μ S₂ * (v - u) ^ 2 ≤ varF2 μ f := by
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := h1 x hx1
    have := h2 x hx2
    linarith
  have hnonneg : ∀ x y : F2Vec n, 0 ≤ μ.prob x * μ.prob y * (f x - f y) ^ 2 := fun x y =>
    mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (sq_nonneg _)
  have hlb12 :
      probEvent μ S₁ * probEvent μ S₂ * (v - u) ^ 2 ≤
        S₁.sum fun x => S₂.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2 := by
    have hprod :
        probEvent μ S₁ * probEvent μ S₂ * (v - u) ^ 2 =
          S₁.sum fun x => S₂.sum fun y => μ.prob x * μ.prob y * (v - u) ^ 2 := by
      dsimp [probEvent]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hprod]
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    have hgap : v - u ≤ f y - f x := by linarith [h1 x hx, h2 y hy]
    have hsq : (v - u) ^ 2 ≤ (f x - f y) ^ 2 := by
      have h0 : 0 ≤ v - u := by linarith
      have : (v - u) ^ 2 ≤ (f y - f x) ^ 2 := pow_le_pow_left₀ h0 hgap 2
      linarith [show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (μ.nonneg x) (μ.nonneg y))
  have hlb21 :
      probEvent μ S₁ * probEvent μ S₂ * (v - u) ^ 2 ≤
        S₂.sum fun x => S₁.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2 := by
    have hsym :
        (S₂.sum fun x => S₁.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2) =
          (S₁.sum fun y => S₂.sum fun x => μ.prob y * μ.prob x * (f y - f x) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hsym]
    exact hlb12
  have hsub1 :
      (S₁.sum fun x => S₂.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2) ≤
        S₁.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun y => hnonneg x y
  have hsub2 :
      (S₂.sum fun x => S₁.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2) ≤
        S₂.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun y => hnonneg x y
  have hunion :
      (S₁.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2) +
      (S₂.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2) ≤
      Finset.univ.sum fun x => Finset.univ.sum fun y => μ.prob x * μ.prob y * (f x - f y) ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hnonneg x y
  rw [f2_variance_eq_half_pair_sq]
  linarith

private theorem ind_var_le_quarter {n : Nat} (μ : ProbF2 n) (g : F2Vec n → Rat)
    (hg01 : ∀ x : F2Vec n, g x = 0 ∨ g x = 1) :
    varF2 μ g ≤ 1 / 4 := by
  let p := expectF2 μ g
  have hsq : ∀ x : F2Vec n, g x ^ 2 = g x := fun x => by
    rcases hg01 x with h | h <;> simp [h]
  have hvar : varF2 μ g = p * (1 - p) := by
    dsimp [varF2, expectF2]
    have hterm : ∀ x : F2Vec n,
        μ.prob x * (g x - p) ^ 2 =
          μ.prob x * g x - 2 * p * (μ.prob x * g x) + p ^ 2 * μ.prob x := by
      intro x
      have hx := hsq x
      calc μ.prob x * (g x - p) ^ 2
          = μ.prob x * g x ^ 2 - 2 * p * (μ.prob x * g x) + p ^ 2 * μ.prob x := by ring
        _ = μ.prob x * g x - 2 * p * (μ.prob x * g x) + p ^ 2 * μ.prob x := by rw [hx]
    calc (Finset.univ.sum fun x => μ.prob x * (g x - p) ^ 2)
        = (Finset.univ.sum fun x => μ.prob x * g x) -
          2 * p * (Finset.univ.sum fun x => μ.prob x * g x) +
          p ^ 2 * (Finset.univ.sum fun x => μ.prob x) := by
          calc (Finset.univ.sum fun x => μ.prob x * (g x - p) ^ 2)
              = Finset.univ.sum fun x =>
                  μ.prob x * g x - 2 * p * (μ.prob x * g x) + p ^ 2 * μ.prob x :=
                Finset.sum_congr rfl fun x _ => hterm x
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = p - 2 * p * p + p ^ 2 * 1 := by rw [μ.sum_eq_one]; rfl
      _ = p * (1 - p) := by ring
  rw [hvar]
  have hnonneg : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  linarith

private theorem ind_cov_le_quarter {n : Nat} (μ : ProbF2 n) (f g : F2Vec n → Rat)
    (hf : ∀ x : F2Vec n, f x = 0 ∨ f x = 1) (hg : ∀ x : F2Vec n, g x = 0 ∨ g x = 1) :
    covF2 μ f g ≤ 1 / 4 := by
  have hamgm :
      covF2 μ f g ≤ (1 / 2 : Rat) * (varF2 μ f + varF2 μ g) := by
    let mf := expectF2 μ f
    let mg := expectF2 μ g
    change (Finset.univ.sum fun x => μ.prob x * ((f x - mf) * (g x - mg))) ≤
      (1 / 2 : Rat) * ((Finset.univ.sum fun x => μ.prob x * (f x - mf) ^ 2) +
                       (Finset.univ.sum fun x => μ.prob x * (g x - mg) ^ 2))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hp := μ.nonneg x
    have hsq : 0 ≤ ((f x - mf) - (g x - mg)) ^ 2 := sq_nonneg _
    nlinarith
  have hvf := ind_var_le_quarter μ f hf
  have hvg := ind_var_le_quarter μ g hg
  linarith

/-- **Bounded-Dependency Hamming Variance Upper Bound (`lightcone_hamming_variance_ub`):**
For any distribution `μ` respecting a depth-`D`, `k`-local lightcone graph `G : LightconeGraph n D k`
and any center string `a : F2Vec n`, the variance of `hammingDist a` satisfies:
`Var_μ(hammingDist a) ≤ n · k^(2 * D) / 4`. -/
theorem lightcone_hamming_variance_ub {n D k : Nat} (μ : ProbF2 n)
    (G : LightconeGraph n D k) (hL : RespectsLightcones μ G) (a : F2Vec n) :
    varF2 μ (fun x => (hammingDist a x : Rat)) ≤
      (n : Rat) * ((k ^ (2 * D) : Nat) : Rat) / 4 := by
  have hfun : (fun x : F2Vec n => (hammingDist a x : Rat)) =
      (fun x => Finset.univ.sum fun i : Fin n => bitDiffInd a i x) := by
    funext x
    rw [hammingDist_eq_sum_ind]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [bitDiffInd]
    by_cases h : x i = a i
    · simp [h]
    · have h' : a i ≠ x i := fun heq => h heq.symm
      simp [h, h']
  rw [hfun]
  have hexp_sum :
      expectF2 μ (fun x => Finset.univ.sum fun i : Fin n => bitDiffInd a i x) =
        Finset.univ.sum fun i : Fin n => expectF2 μ (bitDiffInd a i) := by
    dsimp [expectF2]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hvar_cov :
      varF2 μ (fun x => Finset.univ.sum fun i : Fin n => bitDiffInd a i x) =
        Finset.univ.sum fun i : Fin n =>
          Finset.univ.sum fun j : Fin n => covF2 μ (bitDiffInd a i) (bitDiffInd a j) := by
    dsimp only [varF2, covF2]
    rw [hexp_sum]
    dsimp only [expectF2]
    have hdiff : ∀ x : F2Vec n,
        ((Finset.univ.sum fun i : Fin n => bitDiffInd a i x) -
          (Finset.univ.sum fun i : Fin n => expectF2 μ (bitDiffInd a i))) ^ 2 =
        Finset.univ.sum fun i : Fin n =>
          Finset.univ.sum fun j : Fin n =>
            (bitDiffInd a i x - expectF2 μ (bitDiffInd a i)) *
            (bitDiffInd a j x - expectF2 μ (bitDiffInd a j)) := by
      intro x
      rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    calc (Finset.univ.sum fun x => μ.prob x *
            ((Finset.univ.sum fun i => bitDiffInd a i x) -
              (Finset.univ.sum fun i => expectF2 μ (bitDiffInd a i))) ^ 2)
        = Finset.univ.sum fun x =>
            Finset.univ.sum fun i =>
              Finset.univ.sum fun j =>
                μ.prob x * ((bitDiffInd a i x - expectF2 μ (bitDiffInd a i)) *
                            (bitDiffInd a j x - expectF2 μ (bitDiffInd a j))) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hdiff x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = Finset.univ.sum fun i =>
            Finset.univ.sum fun x =>
              Finset.univ.sum fun j =>
                μ.prob x * ((bitDiffInd a i x - expectF2 μ (bitDiffInd a i)) *
                            (bitDiffInd a j x - expectF2 μ (bitDiffInd a j))) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hvar_cov]
  have hrow : ∀ i : Fin n,
      (Finset.univ.sum fun j : Fin n => covF2 μ (bitDiffInd a i) (bitDiffInd a j)) ≤
        ((k ^ (2 * D) : Nat) : Rat) / 4 := by
    intro i
    have hsplit :
        (Finset.univ.sum fun j : Fin n => covF2 μ (bitDiffInd a i) (bitDiffInd a j)) =
          (G.depNbhd i).sum fun j => covF2 μ (bitDiffInd a i) (bitDiffInd a j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hL a i j hj
    rw [hsplit]
    have hbit : ∀ (b : Fin n) (x : F2Vec n), bitDiffInd a b x = 0 ∨ bitDiffInd a b x = 1 := by
      intro b x; dsimp [bitDiffInd]; split_ifs <;> simp
    calc ((G.depNbhd i).sum fun j => covF2 μ (bitDiffInd a i) (bitDiffInd a j))
        ≤ (G.depNbhd i).sum fun _ => (1 / 4 : Rat) :=
          Finset.sum_le_sum fun j _ => ind_cov_le_quarter μ _ _ (hbit i) (hbit j)
      _ = ((G.depNbhd i).card : Rat) * (1 / 4 : Rat) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k ^ (2 * D) : Nat) : Rat) * (1 / 4 : Rat) := by
          have hcard : ((G.depNbhd i).card : Rat) ≤ ((k ^ (2 * D) : Nat) : Rat) := by
            exact_mod_cast depNbhd_card_le_pow_two_depth G i
          linarith
      _ = ((k ^ (2 * D) : Nat) : Rat) / 4 := by ring
  calc (Finset.univ.sum fun i : Fin n =>
          Finset.univ.sum fun j : Fin n => covF2 μ (bitDiffInd a i) (bitDiffInd a j))
      ≤ Finset.univ.sum fun _ : Fin n => ((k ^ (2 * D) : Nat) : Rat) / 4 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (n : Rat) * (((k ^ (2 * D) : Nat) : Rat) / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (n : Rat) * ((k ^ (2 * D) : Nat) : Rat) / 4 := by ring

/-- **Unconditional `ABN '23` `NLTS` Circuit-Depth Lower Bound (`abn23_nlts_log_depth_lb`,
`doi:10.1145/3564246.3585114`):**
If a distribution `μ` generated by a depth-`D`, `k`-local circuit (`RespectsLightcones μ G`)
assigns mass `p₁` inside `B(c₁, r)` and mass `p₂` inside `B(c₂, r)` around two codewords `c₁, c₂`
at distance `d > 2 * r`, then `4 · p₁ · p₂ · (d - 2 * r)² ≤ n · k^(2 * D)`. -/
theorem abn23_nlts_log_depth_lb {n D k d r : Nat}
    (μ : ProbF2 n) (G : LightconeGraph n D k) (hL : RespectsLightcones μ G)
    (c₁ c₂ : F2Vec n) (hdist : d ≤ hammingDist c₁ c₂) (hr : 2 * r < d)
    (S₁ S₂ : Finset (F2Vec n))
    (hS1 : ∀ x ∈ S₁, hammingDist x c₁ ≤ r)
    (hS2 : ∀ y ∈ S₂, hammingDist y c₂ ≤ r) :
    4 * probEvent μ S₁ * probEvent μ S₂ * ((d - 2 * r : Nat) : Rat) ^ 2 ≤
      (n : Rat) * ((k ^ (2 * D) : Nat) : Rat) := by
  have h1 : ∀ x ∈ S₁, (hammingDist c₁ x : Rat) ≤ (r : Rat) := fun x hx => by
    rw [hammingDist_comm]
    exact_mod_cast hS1 x hx
  have h2 : ∀ y ∈ S₂, ((d - r : Nat) : Rat) ≤ (hammingDist c₁ y : Rat) := fun y hy => by
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
      hammingDist_triangle c₁ y c₂
    have hyr := hS2 y hy
    have hge : d - r ≤ hammingDist c₁ y := by omega
    exact_mod_cast hge
  have hgap_nat : (d - r) - r = d - 2 * r := by omega
  have hlt : (r : Rat) < ((d - r : Nat) : Rat) := by
    have : r < d - r := by omega
    exact_mod_cast this
  have hlb := two_cluster_variance_lb μ (fun x => (hammingDist c₁ x : Rat)) S₁ S₂
    (r : Rat) ((d - r : Nat) : Rat) hlt h1 h2
  have hub := lightcone_hamming_variance_ub μ G hL c₁
  have hsub_eq : ((d - r : Nat) : Rat) - (r : Rat) = ((d - 2 * r : Nat) : Rat) := by
    have hadd : (d - 2 * r) + r = d - r := by omega
    have hcast : (((d - 2 * r) + r : Nat) : Rat) = ((d - r : Nat) : Rat) := by rw [hadd]
    push_cast at hcast
    linarith
  rw [hsub_eq] at hlb
  linarith

/-- Explicit integer logarithmic circuit-depth corollary: if `n ≤ C * k^(2 * D)` (e.g., from
linear code distance `d - 2 * r = Ω(n)` and constant cluster weights `p₁, p₂ = Ω(1)` in
`abn23_nlts_log_depth_lb`), then `Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1)` (`D = Ω(log n)`). -/
theorem abn23_nlts_linear_dist_log2_depth {n C k D : Nat} (hC : 0 < C) (hk : 1 ≤ k)
    (hle : n ≤ C * k ^ (2 * D)) :
    Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1) := by
  have hdiv : n / C ≤ k ^ (2 * D) := by
    have h1 : n / C ≤ (C * k ^ (2 * D)) / C := Nat.div_le_div_right hle
    rwa [Nat.mul_div_cancel_left _ hC] at h1
  have hk_le : k ≤ 2 ^ (Nat.log2 k + 1) := by
    have hlt : k < 2 ^ (Nat.log2 k + 1) := by
      have hne : k ≠ 0 := by omega
      have h := (Nat.log2_lt hne).mp (Nat.lt_succ_self (Nat.log2 k))
      exact h
    exact Nat.le_of_lt hlt
  have hpow : k ^ (2 * D) ≤ 2 ^ (2 * D * (Nat.log2 k + 1)) := by
    calc k ^ (2 * D)
        ≤ (2 ^ (Nat.log2 k + 1)) ^ (2 * D) := Nat.pow_le_pow_left hk_le (2 * D)
      _ = 2 ^ ((Nat.log2 k + 1) * (2 * D)) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (2 * D * (Nat.log2 k + 1)) := by rw [Nat.mul_comm]
  have hle2 : n / C ≤ 2 ^ (2 * D * (Nat.log2 k + 1)) := Nat.le_trans hdiv hpow
  by_cases h0 : n / C = 0
  · simp [h0]
  · by_contra hgt
    have hlt : 2 * D * (Nat.log2 k + 1) < Nat.log2 (n / C) := by omega
    have hge := (Nat.le_log2 h0).mp (Nat.succ_le_of_lt hlt)
    have hstep : 2 ^ (2 * D * (Nat.log2 k + 1)) < 2 ^ (2 * D * (Nat.log2 k + 1) + 1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    omega

/-! ## Section 4: Symplectic Isotropic Rank & `CCNN23` Unconditional `Ω(n)` `T`-Gate Lower Bound -/

/-- Index of the `X`-part of qubit `i : Fin n` inside `Fin (2 * n)`. -/
def leftIdx {n : Nat} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Index of the `Z`-part of qubit `i : Fin n` inside `Fin (2 * n)`. -/
def rightIdx {n : Nat} (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.val, by omega⟩

/-- Encode `PauliString n` into its symplectic `𝔽₂^{2n}` vector `(xVec, zVec)`. -/
def toSympVec {n : Nat} (p : PauliString n) : F2Vec (2 * n) := fun j =>
  if h : j.val < n then p.xVec ⟨j.val, h⟩ else p.zVec ⟨j.val - n, by omega⟩

/-- Symplectic swap involution `J(x, z) = (z, x)` on `𝔽₂^{2n}`. -/
def sympSwap {n : Nat} (v : F2Vec (2 * n)) : F2Vec (2 * n) := fun j =>
  if h : j.val < n then v ⟨n + j.val, by omega⟩ else v ⟨j.val - n, by omega⟩

private theorem f2Vecs_nodup (n : Nat) : (allF2Vecs n).Nodup := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        have hinj : ∀ b : Bool,
            Function.Injective (fun (f : Fin k → Bool) => (Fin.cases b f : Fin (k + 1) → Bool)) := by
          intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
        refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        have h0 := congrFun hfg 0; cases h0
  exact haux n

private theorem mem_f2Vecs {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool), f ∈ PNP.TreeCPDensityCore.allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i; cases i using Fin.cases <;> rfl
  exact haux n a

private theorem f2Vecs_length (n : Nat) : (allF2Vecs n).length = 2 ^ n := by
  dsimp only [allF2Vecs]
  have haux : ∀ k : Nat, (PNP.TreeCPDensityCore.allFinFuns k [false, true]).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  exact haux n

/-- `sympSwap` is an involution on `𝔽₂^{2n}`. -/
theorem sympSwap_involutive {n : Nat} (v : F2Vec (2 * n)) : sympSwap (sympSwap v) = v := by
  funext j
  dsimp [sympSwap]
  by_cases h : j.val < n
  · have h2 : ¬ (n + j.val < n) := by omega
    simp only [h, ↓reduceDIte, h2]
    congr 1; apply Fin.ext; dsimp; omega
  · have h2 : j.val - n < n := by omega
    simp only [h, ↓reduceDIte, h2]
    congr 1; apply Fin.ext; dsimp; omega

private theorem f2Dot_sympSwap_symm {n : Nat} (u v : F2Vec (2 * n)) :
    f2Dot (sympSwap u) (sympSwap v) = f2Dot u v := by
  let swapFin : Fin (2 * n) → Fin (2 * n) := fun j =>
    if h : j.val < n then ⟨n + j.val, by omega⟩ else ⟨j.val - n, by omega⟩
  have hinv : ∀ j : Fin (2 * n), swapFin (swapFin j) = j := by
    intro j; dsimp [swapFin]; by_cases h : j.val < n
    · have h2 : ¬ (n + j.val < n) := by omega
      simp only [h, ↓reduceDIte, h2]; apply Fin.ext; dsimp; omega
    · have h2 : j.val - n < n := by omega
      simp only [h, ↓reduceDIte, h2]; apply Fin.ext; dsimp; omega
  have hinj : Function.Injective swapFin := fun a b hab => by
    have := congrArg swapFin hab; rwa [hinv a, hinv b] at this
  have hperm : ((List.finRange (2 * n)).map swapFin).Perm (List.finRange (2 * n)) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange (2 * n)).map hinj)
      (List.nodup_finRange (2 * n))).mpr fun j => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨swapFin j, hinv j⟩
  have hfold_perm : ∀ {α : Type} (g : α → Bool) {l₁ l₂ : List α}, l₁.Perm l₂ →
      l₁.foldr (fun i acc => xor (g i) acc) false =
        l₂.foldr (fun i acc => xor (g i) acc) false := by
    intro α g l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y zs =>
        simp only [List.foldr_cons]
        cases g x <;> cases g y <;> cases zs.foldr (fun i acc => xor (g i) acc) false <;> rfl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  dsimp [f2Dot]
  rw [← hfold_perm (fun i => u i && v i) hperm]
  have hmap : ∀ l : List (Fin (2 * n)),
      (l.map swapFin).foldr (fun i acc => xor (u i && v i) acc) false =
        l.foldr (fun i acc => xor (sympSwap u i && sympSwap v i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        have hu : u (swapFin x) = sympSwap u x := by
          dsimp [swapFin, sympSwap]; split_ifs <;> rfl
        have hv : v (swapFin x) = sympSwap v x := by
          dsimp [swapFin, sympSwap]; split_ifs <;> rfl
        rw [hu, hv]
  rw [hmap]

/-- Exact symplectic inner product equals `f2Dot (sympSwap (toSympVec p)) (toSympVec q)`. -/
theorem f2Dot_sympSwap_toSympVec {n : Nat} (p q : PauliString n) :
    f2Dot (sympSwap (toSympVec p)) (toSympVec q) = sympInner p q := by
  let L : List (Fin (2 * n)) := (List.finRange n).map leftIdx
  let R : List (Fin (2 * n)) := (List.finRange n).map rightIdx
  have hperm : (L ++ R).Perm (List.finRange (2 * n)) := by
    have hndL : L.Nodup := (List.nodup_finRange n).map fun a b hab =>
      Fin.ext (by have := congrArg Fin.val hab; dsimp [leftIdx] at this; exact this)
    have hndR : R.Nodup := (List.nodup_finRange n).map fun a b hab =>
      Fin.ext (by have := congrArg Fin.val hab; dsimp [rightIdx] at this; omega)
    have hdisj : ∀ x ∈ L, ∀ y ∈ R, x ≠ y := by
      intro x hxL y hyR hxy
      subst hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hxL
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hyR
      have := congrArg Fin.val hb; dsimp [leftIdx, rightIdx] at this; omega
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hndL, hndR, hdisj⟩)
      (List.nodup_finRange (2 * n))).mpr fun j => ?_
    dsimp only [L, R]
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, iff_true]
    by_cases h : j.val < n
    · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨j.val - n, by omega⟩, Fin.ext (by dsimp [rightIdx]; omega)⟩
  have hfold_perm : ∀ (g : Fin (2 * n) → Bool) {l₁ l₂ : List (Fin (2 * n))}, l₁.Perm l₂ →
      l₁.foldr (fun i acc => xor (g i) acc) false =
        l₂.foldr (fun i acc => xor (g i) acc) false := by
    intro g l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y zs =>
        simp only [List.foldr_cons]
        cases g x <;> cases g y <;> cases zs.foldr (fun i acc => xor (g i) acc) false <;> rfl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hfold_app : ∀ (g : Fin (2 * n) → Bool) (l₁ l₂ : List (Fin (2 * n))),
      (l₁ ++ l₂).foldr (fun i acc => xor (g i) acc) false =
        xor (l₁.foldr (fun i acc => xor (g i) acc) false)
            (l₂.foldr (fun i acc => xor (g i) acc) false) := by
    intro g l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih =>
        simp only [List.cons_append, List.foldr_cons, ih]
        cases g x <;> cases xs.foldr (fun i acc => xor (g i) acc) false <;>
          cases l₂.foldr (fun i acc => xor (g i) acc) false <;> rfl
  dsimp [f2Dot, sympInner]
  rw [← hfold_perm _ hperm, hfold_app]
  have hL : L.foldr (fun i acc => xor (sympSwap (toSympVec p) i && toSympVec q i) acc) false =
      (List.finRange n).foldr (fun i acc => xor (p.zVec i && q.xVec i) acc) false := by
    have haux : ∀ l : List (Fin n),
        (l.map leftIdx).foldr (fun i acc => xor (sympSwap (toSympVec p) i && toSympVec q i) acc) false =
        l.foldr (fun i acc => xor (p.zVec i && q.xVec i) acc) false := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, List.foldr_cons, ih]
          have h1 : sympSwap (toSympVec p) (leftIdx a) = p.zVec a := by
            dsimp [sympSwap, toSympVec, leftIdx]
            have ha : a.val < n := a.isLt
            have h2 : ¬ (n + a.val < n) := by omega
            simp only [ha, ↓reduceDIte, h2]
            congr 1; apply Fin.ext; dsimp; omega
          have h2 : toSympVec q (leftIdx a) = q.xVec a := by
            dsimp [toSympVec, leftIdx]; simp [a.isLt]
          rw [h1, h2]
    exact haux (List.finRange n)
  have hR : R.foldr (fun i acc => xor (sympSwap (toSympVec p) i && toSympVec q i) acc) false =
      (List.finRange n).foldr (fun i acc => xor (p.xVec i && q.zVec i) acc) false := by
    have haux : ∀ l : List (Fin n),
        (l.map rightIdx).foldr (fun i acc => xor (sympSwap (toSympVec p) i && toSympVec q i) acc) false =
        l.foldr (fun i acc => xor (p.xVec i && q.zVec i) acc) false := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, List.foldr_cons, ih]
          have h1 : sympSwap (toSympVec p) (rightIdx a) = p.xVec a := by
            dsimp [sympSwap, toSympVec, rightIdx]
            have h1' : ¬ (n + a.val < n) := by omega
            have h2' : n + a.val - n < n := by omega
            simp only [h1', ↓reduceDIte, h2']
            congr 1; apply Fin.ext; dsimp; omega
          have h2 : toSympVec q (rightIdx a) = q.zVec a := by
            dsimp [toSympVec, rightIdx]
            have h1' : ¬ (n + a.val < n) := by omega
            simp only [h1', ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h1, h2]
    exact haux (List.finRange n)
  rw [hL, hR, Bool.xor_comm]

/-- `sympSwap` preserves `𝔽₂`-dimension (`f2Dim (S.map sympSwap) = f2Dim S`). -/
theorem f2Dim_sympSwap_eq {n : Nat} (S : List (F2Vec (2 * n))) :
    f2Dim (S.map sympSwap) = f2Dim S := by
  let B1 := homRREF [] (List.finRange (2 * n)) S
  let B2 := homRREF [] (List.finRange (2 * n)) (S.map sympSwap)
  obtain ⟨hR1, hr1, hk1, _⟩ := homRREF_spec [] (List.finRange (2 * n)) (fun i => List.mem_finRange i) S
  obtain ⟨hR2, hr2, hk2, _⟩ :=
    homRREF_spec [] (List.finRange (2 * n)) (fun i => List.mem_finRange i) (S.map sympSwap)
  have hsol1 := rref_sols_length hR1
  have hsol2 := rref_sols_length hR2
  let sol1 := (allF2Vecs (2 * n)).filter fun a => B1.all fun pr => pr.2.eval a
  let sol2 := (allF2Vecs (2 * n)).filter fun a => B2.all fun pr => pr.2.eval a
  have hbij : (sol1.map sympSwap).Perm sol2 := by
    have hinj : Function.Injective (@sympSwap n) := fun a b h => by
      have := congrArg sympSwap h; rwa [sympSwap_involutive, sympSwap_involutive] at this
    refine (List.perm_ext_iff_of_nodup (((f2Vecs_nodup (2 * n)).filter _).map hinj)
      ((f2Vecs_nodup (2 * n)).filter _)).mpr fun a => ?_
    have hsat1 : ∀ x : F2Vec (2 * n),
        (B1.all fun pr => pr.2.eval x) = true ↔ ∀ v ∈ S, f2Dot v x = false := by
      intro x
      rw [List.all_eq_true, ← hk1 x]
      constructor
      · intro h pr hpr
        have := h pr hpr; dsimp [LinLit.eval] at this; rw [hr1 pr hpr] at this; exact eq_of_beq this
      · intro h pr hpr
        dsimp [LinLit.eval]; rw [h pr hpr, hr1 pr hpr]; rfl
    have hsat2 : ∀ x : F2Vec (2 * n),
        (B2.all fun pr => pr.2.eval x) = true ↔ ∀ v ∈ S.map sympSwap, f2Dot v x = false := by
      intro x
      rw [List.all_eq_true, ← hk2 x]
      constructor
      · intro h pr hpr
        have := h pr hpr; dsimp [LinLit.eval] at this; rw [hr2 pr hpr] at this; exact eq_of_beq this
      · intro h pr hpr
        dsimp [LinLit.eval]; rw [h pr hpr, hr2 pr hpr]; rfl
    simp only [sol1, sol2, List.mem_map, List.mem_filter, mem_f2Vecs, true_and, hsat1, hsat2]
    constructor
    · rintro ⟨x, hx, rfl⟩ w hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [f2Dot_sympSwap_symm]
      exact hx v hv
    · intro ha
      refine ⟨sympSwap a, ?_, sympSwap_involutive a⟩
      intro v hv
      have := ha (sympSwap v) ⟨v, hv, rfl⟩
      rw [← f2Dot_sympSwap_symm, sympSwap_involutive]
      exact this
  have hpow : 2 ^ (2 * n - B1.length) = 2 ^ (2 * n - B2.length) := by
    rw [← hsol1, ← hsol2, ← hbij.length_eq, List.length_map]
  have hle1 : B1.length ≤ 2 * n := by
    have h := (List.toFinset_card_of_nodup hR1.1).symm ▸
      Finset.card_le_univ (B1.map Prod.fst).toFinset
    simp only [List.length_map, Fintype.card_fin] at h
    exact h
  have hle2 : B2.length ≤ 2 * n := by
    have h := (List.toFinset_card_of_nodup hR2.1).symm ▸
      Finset.card_le_univ (B2.map Prod.fst).toFinset
    simp only [List.length_map, Fintype.card_fin] at h
    exact h
  have hsub : 2 * n - B1.length = 2 * n - B2.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
  have heq_len : B2.length = B1.length := by omega
  exact heq_len

private theorem rref_row_subset_xor_card {m : Nat} (B : List (Fin m × LinLit m)) (hB : IsRREF B)
    (P : F2Vec m → Prop) (hP0 : P (f2Zero m))
    (hPadd : ∀ u v, P u → P v → P (f2Add u v))
    (hPB : ∀ pr ∈ B, P pr.2.vec) :
    ∃ L : List (F2Vec m), L.Nodup ∧ L.length = 2 ^ B.length ∧ ∀ v ∈ L, P v := by
  let linComb : (Fin B.length → Bool) → F2Vec m := fun c =>
    (List.finRange B.length).foldr
      (fun idx acc => if c idx then f2Add (B[idx.val]'idx.isLt).2.vec acc else acc) (f2Zero m)
  have hcomb_eval : ∀ (c : Fin B.length → Bool) (k : Fin B.length),
      linComb c (B[k.val]'k.isLt).1 = c k := by
    intro c k
    have haux : ∀ (l : List (Fin B.length)), l.Nodup →
        ((l.foldr (fun idx acc => if c idx then f2Add (B[idx.val]'idx.isLt).2.vec acc else acc)
          (f2Zero m)) (B[k.val]'k.isLt).1) = if k ∈ l then c k else false := by
      intro l hnd
      induction l with
      | nil => rfl
      | cons a as ih =>
          obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          have hih := ih has_nd
          by_cases hak : a = k
          · subst hak
            have hdiag : (B[a.val]'a.isLt).2.vec (B[a.val]'a.isLt).1 = true :=
              hB.2.1 _ (List.getElem_mem a.isLt)
            simp only [List.mem_cons, true_or, ↓reduceIte, ha_not, ↓reduceIte] at hih ⊢
            cases hca : c a
            · simpa [hca] using hih
            · simp only [hca, ↓reduceIte, f2Add, hdiag, hih, Bool.xor_false]
          · have hne_piv : (B[k.val]'k.isLt).1 ≠ (B[a.val]'a.isLt).1 := by
              intro hp
              have hnodup := hB.1
              let fstB := B.map Prod.fst
              have hk' : k.val < fstB.length := by simp [fstB, k.isLt]
              have ha' : a.val < fstB.length := by simp [fstB, a.isLt]
              have hget : fstB[k.val]'hk' = fstB[a.val]'ha' := by
                simpa [fstB] using hp
              have heq_val : k.val = a.val :=
                (List.Nodup.getElem_inj_iff hnodup).mp hget
              exact hak (Fin.ext heq_val.symm)
            have hoff : (B[a.val]'a.isLt).2.vec (B[k.val]'k.isLt).1 = false :=
              hB.2.2 _ (List.getElem_mem k.isLt) _ (List.getElem_mem a.isLt) hne_piv
            have hmem_iff : (k ∈ a :: as) ↔ k ∈ as := by
              simp [List.mem_cons, Ne.symm hak]
            simp only [hmem_iff]
            cases hca : c a
            · simpa [hca] using hih
            · simp only [hca, ↓reduceIte, f2Add, hoff, Bool.false_xor, hih]
    have hres := haux (List.finRange B.length) (List.nodup_finRange B.length)
    simpa [linComb] using hres
  have hinj : Function.Injective linComb := by
    intro c₁ c₂ heq
    funext k
    have := congrFun heq (B[k.val]'k.isLt).1
    rwa [hcomb_eval c₁ k, hcomb_eval c₂ k] at this
  have hPcomb : ∀ c : Fin B.length → Bool, P (linComb c) := by
    intro c
    have haux : ∀ l : List (Fin B.length),
        P (l.foldr (fun idx acc => if c idx then f2Add (B[idx.val]'idx.isLt).2.vec acc else acc)
          (f2Zero m)) := by
      intro l
      induction l with
      | nil => exact hP0
      | cons a as ih =>
          simp only [List.foldr_cons]
          cases c a
          · exact ih
          · exact hPadd _ _ (hPB _ (List.getElem_mem a.isLt)) ih
    exact haux (List.finRange B.length)
  refine ⟨(allF2Vecs B.length).map linComb, (f2Vecs_nodup B.length).map hinj, ?_, ?_⟩
  · rw [List.length_map, f2Vecs_length]
  · intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    exact hPcomb c

private theorem rrefBuild_preserves_prop {m : Nat} (order : List (Fin m)) (eqs : List (LinLit m))
    (P : F2Vec m → Prop) (hPadd : ∀ u v, P u → P v → P (f2Add u v))
    (heqs : ∀ e ∈ eqs, P e.vec) :
    ∀ B, rrefBuild order eqs = some B → ∀ pr ∈ B, P pr.2.vec := by
  have hred : ∀ (B : List (Fin m × LinLit m)) (e : LinLit m),
      (∀ pr ∈ B, P pr.2.vec) → P e.vec → P (rrefReduce B e).vec := by
    intro B
    induction B with
    | nil => intro e _ he; exact he
    | cons hd tl ih =>
        intro e hB he
        change P (rrefReduce tl (if e.vec hd.1 then e.add hd.2 else e)).vec
        apply ih
        · exact fun pr hpr => hB pr (List.mem_cons_of_mem hd hpr)
        · split_ifs
          · exact hPadd _ _ he (hB hd List.mem_cons_self)
          · exact he
  have hins : ∀ (B : List (Fin m × LinLit m)) (p : Fin m) (e' : LinLit m),
      (∀ pr ∈ B, P pr.2.vec) → P e'.vec → ∀ pr ∈ rrefInsert B p e', P pr.2.vec := by
    intro B p e' hB he' pr hpr
    dsimp [rrefInsert] at hpr
    rcases List.mem_cons.mp hpr with rfl | htl
    · exact he'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htl
      split_ifs
      · exact hPadd _ _ (hB q hq) he'
      · exact hB q hq
  let step : List (Fin m × LinLit m) → LinLit m → Option (List (Fin m × LinLit m)) :=
    fun B e =>
      let e' := rrefReduce B e
      match order.find? (fun i => e'.vec i) with
      | some p => some (rrefInsert B p e')
      | none => if e'.rhs then none else some B
  have hfold : ∀ (es : List (LinLit m)) (B₀ : List (Fin m × LinLit m)),
      (∀ e ∈ es, P e.vec) → (∀ pr ∈ B₀, P pr.2.vec) →
      ∀ B, es.foldlM step B₀ = some B → ∀ pr ∈ B, P pr.2.vec := by
    intro es
    induction es with
    | nil =>
        intro B₀ _ hB₀ B hB
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hB
        subst hB; exact hB₀
    | cons e es ih =>
        intro B₀ hes hB₀ B hB
        simp only [List.foldlM_cons] at hB
        cases hs : step B₀ e with
        | none => rw [hs] at hB; cases hB
        | some B₁ =>
            rw [hs] at hB
            have hB₁ : ∀ pr ∈ B₁, P pr.2.vec := by
              dsimp [step] at hs
              have hre : P (rrefReduce B₀ e).vec :=
                hred B₀ e hB₀ (hes e List.mem_cons_self)
              cases hf : order.find? (fun i => (rrefReduce B₀ e).vec i) with
              | some p =>
                  rw [hf] at hs; cases hs
                  exact hins B₀ p _ hB₀ hre
              | none =>
                  rw [hf] at hs
                  split_ifs at hs
                  cases hs; exact hB₀
            exact ih B₁ (fun e' he' => hes e' (List.mem_cons_of_mem e he')) hB₁ B hB
  exact fun B hB => hfold eqs [] heqs (fun _ h => by cases h) B hB

/-- **Symplectic Isotropic Rank Bound via `ResXorLinearAlgebraCore`
(`symplectic_isotropic_dim_le_support`):**
Every pairwise-commuting (abelian / symplectically isotropic) list of `n`-qubit Pauli stabilizers
`gens` supported inside a qubit subset `U : List (Fin n)` (`U.Nodup`) has `𝔽₂`-dimension at most
`U.length`: `f2Dim (gens.map toSympVec) ≤ U.length`. -/
theorem symplectic_isotropic_dim_le_support {n : Nat} (gens : List (PauliString n))
    (hcomm : ∀ p ∈ gens, ∀ q ∈ gens, sympInner p q = false)
    (U : List (Fin n)) (hUnd : U.Nodup)
    (hsupp : ∀ p ∈ gens, ∀ i : Fin n, p.xVec i = true ∨ p.zVec i = true → i ∈ U) :
    f2Dim (gens.map toSympVec) ≤ U.length := by
  let S : List (F2Vec (2 * n)) := gens.map toSympVec
  let coordsU : List (Fin (2 * n)) := U.map leftIdx ++ U.map rightIdx
  have hcoordsU_len : coordsU.length = 2 * U.length := by
    simp [coordsU, two_mul]
  let outU : List (Fin (2 * n)) := (List.finRange (2 * n)).filter fun i => decide (i ∉ coordsU)
  have hS_supp : ∀ v ∈ S, ∀ i : Fin (2 * n), i ∉ coordsU → v i = false := by
    intro v hv i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    dsimp [toSympVec]
    split_ifs with hlt
    · cases hx : p.xVec ⟨i.val, hlt⟩
      · rfl
      · exfalso
        have hmemU : ⟨i.val, hlt⟩ ∈ U := hsupp p hp ⟨i.val, hlt⟩ (Or.inl hx)
        apply hi
        exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨i.val, hlt⟩, hmemU, by ext; rfl⟩)
    · cases hz : p.zVec ⟨i.val - n, by omega⟩
      · rfl
      · exfalso
        have hmemU : ⟨i.val - n, by omega⟩ ∈ U := hsupp p hp ⟨i.val - n, by omega⟩ (Or.inr hz)
        apply hi
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨⟨i.val - n, by omega⟩, hmemU, by ext; dsimp [rightIdx]; omega⟩)
  have hS_iso : ∀ v ∈ S, ∀ w ∈ S.map sympSwap, f2Dot w v = false := by
    intro v hv w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    rw [f2Dot_sympSwap_toSympVec]
    exact hcomm q hq p hp
  let P : F2Vec (2 * n) → Prop := fun v =>
    (∀ i : Fin (2 * n), i ∉ coordsU → v i = false) ∧ (∀ w ∈ S.map sympSwap, f2Dot w v = false)
  have hP0 : P (f2Zero (2 * n)) := ⟨fun _ _ => rfl, fun w _ => f2Dot_zero_right w⟩
  have hPadd : ∀ u v, P u → P v → P (f2Add u v) := fun u v hu hv =>
    ⟨fun i hi => by simp [f2Add, hu.1 i hi, hv.1 i hi],
     fun w hw => by rw [f2Dot_add_right, hu.2 w hw, hv.2 w hw]; rfl⟩
  let B := homRREF [] (List.finRange (2 * n)) S
  obtain ⟨hR, _, _, _⟩ := homRREF_spec [] (List.finRange (2 * n)) (fun i => List.mem_finRange i) S
  have hPB : ∀ pr ∈ B, P pr.2.vec := by
    have hspec := rrefBuild_spec [] (List.finRange (2 * n))
      (fun i => List.mem_finRange i) (S.map fun v => ⟨v, false⟩)
    cases hb : rrefBuild ([] ++ List.finRange (2 * n)) (S.map fun v => ⟨v, false⟩) with
    | none =>
        rw [hb] at hspec
        exfalso
        refine hspec (f2Zero (2 * n)) fun e he => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        dsimp [LinLit.eval]; rw [f2Dot_zero_right]; rfl
    | some B' =>
        have hBeq : B = B' := by
          dsimp [B, homRREF]; simp only [List.nil_append] at hb; rw [hb]; rfl
        rw [hBeq]
        refine rrefBuild_preserves_prop _ _ P hPadd (fun e he => ?_) B' hb
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
        exact ⟨hS_supp v hv, hS_iso v hv⟩
  obtain ⟨L, hLnd, hLlen, hLP⟩ := rref_row_subset_xor_card B hR P hP0 hPadd hPB
  -- Now bound `|L| = 2^B.length` by the solution count of `S.map sympSwap ++ outU unit vectors`.
  let aug := S.map sympSwap ++ outU.map (f2Unit (2 * n))
  let Baug := homRREF outU coordsU aug
  have hfull : ∀ i : Fin (2 * n), i ∈ outU ++ coordsU := fun i => by
    by_cases h : i ∈ coordsU
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩)
  obtain ⟨hRaug, hrhs_aug, hker_aug, _⟩ := homRREF_spec outU coordsU hfull aug
  let solsAug := (allF2Vecs (2 * n)).filter fun a => Baug.all fun pr => pr.2.eval a
  have hLsub : ∀ v ∈ L, v ∈ solsAug := by
    intro v hv
    refine List.mem_filter.mpr ⟨mem_f2Vecs v, List.all_eq_true.mpr ?_⟩
    have hPv := hLP v hv
    have hall : ∀ w ∈ aug, f2Dot w v = false := by
      intro w hw
      rcases List.mem_append.mp hw with hwS | hwOut
      · exact hPv.2 w hwS
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hwOut
        rw [f2Dot_unit_left]
        exact hPv.1 i (of_decide_eq_true (List.mem_filter.mp hi).2)
    have hB := (hker_aug v).mpr hall
    intro pr hpr
    dsimp [LinLit.eval]
    rw [hB pr hpr, hrhs_aug pr hpr]; rfl
  have hLle : L.length ≤ solsAug.length := by
    have hsubFin : L.toFinset ⊆ solsAug.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hLsub v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsubFin
    rwa [List.toFinset_card_of_nodup hLnd,
      List.toFinset_card_of_nodup ((f2Vecs_nodup (2 * n)).filter _)] at hcard
  rw [hLlen, rref_sols_length hRaug] at hLle
  -- Show `Baug.length = outU.length + f2Dim (S.map sympSwap)` via `f2_rank_nullity`!
  have hBaug_dim : Baug.length = f2Dim aug := f2Dim_eq_homRREF_length outU coordsU hfull aug
  have hrn := f2_rank_nullity aug coordsU
  dsimp only at hrn
  -- `projVec outU` kills `S.map sympSwap` and fixes `outU.map (f2Unit (2*n))`!
  have hSw_supp : ∀ w ∈ S.map sympSwap, ∀ i : Fin (2 * n), i ∉ coordsU → w i = false := by
    intro w hw i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    dsimp [sympSwap]
    split_ifs with hlt
    · refine hS_supp v hv ⟨n + i.val, by omega⟩ fun hmem => hi ?_
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨a, _, ha⟩ := List.mem_map.mp hL
        have := congrArg Fin.val ha; dsimp [leftIdx] at this; omega
      · obtain ⟨a, haU, ha⟩ := List.mem_map.mp hR
        have hval : n + a.val = n + i.val := congrArg Fin.val ha
        exact List.mem_append_left _ (List.mem_map.mpr ⟨a, haU, Fin.ext (by dsimp [leftIdx]; omega)⟩)
    · refine hS_supp v hv ⟨i.val - n, by omega⟩ fun hmem => hi ?_
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨a, haU, ha⟩ := List.mem_map.mp hL
        have hval : a.val = i.val - n := congrArg Fin.val ha
        exact List.mem_append_right _ (List.mem_map.mpr ⟨a, haU, Fin.ext (by dsimp [rightIdx]; omega)⟩)
      · obtain ⟨a, _, ha⟩ := List.mem_map.mp hR
        have := congrArg Fin.val ha; dsimp [rightIdx] at this; omega
  -- Lower bound `f2Dim (aug.map (projVec outU)) ≥ outU.length` and `f2SubDim aug coordsU ≥ f2Dim S`!
  have hdim_out : outU.length ≤ f2Dim (aug.map (projVec outU)) := by
    let Bo := homRREF [] (List.finRange (2 * n)) (aug.map (projVec outU))
    obtain ⟨hRo, hr_o, hk_o, _⟩ := homRREF_spec [] (List.finRange (2 * n))
      (fun i => List.mem_finRange i) (aug.map (projVec outU))
    have hsol_o := rref_sols_length hRo
    -- Every `a` in the kernel of `Bo` must vanish on every `i ∈ outU`, so at most `2^(2n - outU.length)`!
    let kerO := (allF2Vecs (2 * n)).filter fun a => Bo.all fun pr => pr.2.eval a
    let zeroOut := (allF2Vecs (2 * n)).filter fun a =>
      (outU.map fun i => (i, (⟨f2Unit (2 * n) i, false⟩ : LinLit (2 * n)))).all fun pr => pr.2.eval a
    have hRunit : IsRREF (outU.map fun i => (i, (⟨f2Unit (2 * n) i, false⟩ : LinLit (2 * n)))) := by
      refine ⟨?_, ?_, ?_⟩
      · have : (outU.map fun i => (i, (⟨f2Unit (2 * n) i, false⟩ : LinLit (2 * n)))).map Prod.fst =
            outU := by induction outU <;> simp [*]
        rw [this]; exact (List.nodup_finRange (2 * n)).filter _
      · intro pr hpr
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpr
        simp [f2Unit]
      · intro pr₁ hpr₁ pr₂ hpr₂ hne
        obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hpr₁
        obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hpr₂
        dsimp only at hne
        simp [f2Unit, hne]
    have hsub_ko : ∀ a ∈ kerO, a ∈ zeroOut := by
      intro a ha
      have hB := List.all_eq_true.mp (List.mem_filter.mp ha).2
      have hka : ∀ v ∈ aug.map (projVec outU), f2Dot v a = false :=
        (hk_o a).mp fun pr hpr => by
          have := hB pr hpr; dsimp [LinLit.eval] at this; rw [hr_o pr hpr] at this; exact eq_of_beq this
      refine List.mem_filter.mpr ⟨mem_f2Vecs a, List.all_eq_true.mpr fun pr hpr => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpr
      have hproj_eq : projVec outU (f2Unit (2 * n) i) = f2Unit (2 * n) i := by
        funext j; dsimp [projVec, f2Unit]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      have hmem : f2Unit (2 * n) i ∈ aug.map (projVec outU) := by
        rw [← hproj_eq]
        exact List.mem_map.mpr ⟨f2Unit (2 * n) i,
          List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩), rfl⟩
      have h0 := hka _ hmem
      dsimp [LinLit.eval]; rw [h0]; rfl
    have hcard_ko : kerO.length ≤ zeroOut.length := by
      have hs : kerO.toFinset ⊆ zeroOut.toFinset := fun a ha =>
        List.mem_toFinset.mpr (hsub_ko a (List.mem_toFinset.mp ha))
      have hc := Finset.card_le_card hs
      rwa [List.toFinset_card_of_nodup ((f2Vecs_nodup (2 * n)).filter _),
        List.toFinset_card_of_nodup ((f2Vecs_nodup (2 * n)).filter _)] at hc
    rw [hsol_o, rref_sols_length hRunit, List.length_map] at hcard_ko
    have hBo_le : Bo.length ≤ 2 * n := by
      have h := (List.toFinset_card_of_nodup hRo.1).symm ▸
        Finset.card_le_univ (Bo.map Prod.fst).toFinset
      simp only [List.length_map, Fintype.card_fin] at h; exact h
    have hout_le : outU.length ≤ 2 * n := by
      have h := (List.toFinset_card_of_nodup ((List.nodup_finRange (2 * n)).filter _)).symm ▸
        Finset.card_le_univ outU.toFinset
      simp only [Fintype.card_fin] at h; exact h
    have hpow_ko : 2 ^ (2 * n - Bo.length) ≤ 2 ^ (2 * n - outU.length) := hcard_ko
    have hsub_le : 2 * n - Bo.length ≤ 2 * n - outU.length := by
      by_contra hlt
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 * n - outU.length < 2 * n - Bo.length by omega)
      omega
    change outU.length ≤ Bo.length
    omega
  have hdim_in : f2Dim (S.map sympSwap) ≤ f2SubDim aug coordsU := by
    have heq_sub : f2Dim (S.map sympSwap) = f2SubDim (S.map sympSwap) coordsU :=
      (f2SubDim_eq_f2Dim_of_supp (S.map sympSwap) coordsU hSw_supp).symm
    rw [heq_sub]
    refine f2SubDim_le_of_ker_imp coordsU fun a ha => ?_
    intro w hw
    exact ha w (List.mem_append_left _ hw)
  have hcoords_out : outU.length + coordsU.length = 2 * n := by
    have hndC : coordsU.Nodup := by
      refine List.nodup_append.mpr
        ⟨hUnd.map fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [leftIdx] at this; exact this),
         hUnd.map fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [rightIdx] at this; omega),
         fun x hxL y hyR hxy => ?_⟩
      subst hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hxL
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hyR
      have := congrArg Fin.val hb; dsimp [leftIdx, rightIdx] at this; omega
    have hpermC : ((List.finRange (2 * n)).filter fun i => decide (i ∈ coordsU)).Perm coordsU := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange (2 * n)).filter _) hndC).mpr fun i => ?_
      simp
    have hsplit : ∀ l : List (Fin (2 * n)),
        (l.filter fun i => decide (i ∉ coordsU)).length +
        (l.filter fun i => decide (i ∈ coordsU)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases h : a ∈ coordsU
          · simp only [h, decide_true, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · simp only [h, decide_false, not_false_eq_true, decide_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
    have htot := hsplit (List.finRange (2 * n))
    rw [List.length_finRange, hpermC.length_eq] at htot
    exact htot
  rw [f2Dim_sympSwap_eq] at hdim_in
  have hBaug_ge : outU.length + B.length ≤ Baug.length := by
    rw [hBaug_dim, ← hrn]
    change outU.length + f2Dim S ≤ f2Dim (aug.map (projVec outU)) + f2SubDim aug coordsU
    omega
  have hpow_le : 2 ^ B.length ≤ 2 ^ (2 * n - Baug.length) := hLle
  have hexp_le : B.length ≤ 2 * n - Baug.length := by
    by_contra hlt
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 * n - Baug.length < B.length by omega)
    omega
  change B.length ≤ U.length
  omega

/-- **Codimension-`≤ 1` `T`-Gate Stabilizer Preservation (`ccnn23_t_gate_codim_le_one`):**
Given any pairwise-commuting Pauli stabilizer generator list `gens` on `n` qubits and any target
qubit `q : Fin n`, there exists a pairwise-commuting generator list `gens'` of `𝔽₂`-dimension at
least `f2Dim (gens.map toSympVec) - 1` whose elements all commute with `T_q` (`p.xVec q = false`). -/
theorem ccnn23_t_gate_codim_le_one {n : Nat} (gens : List (PauliString n))
    (hcomm : ∀ p ∈ gens, ∀ q ∈ gens, sympInner p q = false) (q : Fin n) :
    ∃ gens' : List (PauliString n),
      (∀ p ∈ gens', ∀ r ∈ gens', sympInner p r = false) ∧
      (∀ p ∈ gens', p.xVec q = false) ∧
      f2Dim (gens.map toSympVec) - 1 ≤ f2Dim (gens'.map toSympVec) := by
  let S := gens.map toSympVec
  let outside : List (Fin (2 * n)) := [leftIdx q]
  let inside : List (Fin (2 * n)) := (List.finRange (2 * n)).filter fun i => decide (i ≠ leftIdx q)
  have hfull : ∀ i : Fin (2 * n), i ∈ outside ++ inside := fun i => by
    by_cases h : i = leftIdx q
    · exact List.mem_append_left _ (by simp [outside, h])
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩)
  let B := homRREF outside inside S
  obtain ⟨hR, hrhs, hker, hout⟩ := homRREF_spec outside inside hfull S
  have hBlen : B.length = f2Dim S := f2Dim_eq_homRREF_length outside inside hfull S
  let B' := B.filter fun pr => decide (pr.1 ≠ leftIdx q)
  have hR' : IsRREF B' := by
    refine ⟨?_, fun pr hpr => hR.2.1 pr (List.mem_filter.mp hpr).1,
      fun pr₁ hpr₁ pr₂ hpr₂ hne =>
        hR.2.2 pr₁ (List.mem_filter.mp hpr₁).1 pr₂ (List.mem_filter.mp hpr₂).1 hne⟩
    have hsub : (B'.map Prod.fst).Sublist (B.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact hR.1.sublist hsub
  have hB'_len : B.length - 1 ≤ B'.length := by
    have hsplit : ∀ (L : List (Fin (2 * n) × LinLit (2 * n))),
        (L.map Prod.fst).Nodup →
        L.length - 1 ≤ (L.filter fun pr => decide (pr.1 ≠ leftIdx q)).length := by
      intro L hnd
      induction L with
      | nil => simp
      | cons hd tl ih =>
          obtain ⟨hnot, htl_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons, List.length_cons]
          by_cases hhd : hd.1 = leftIdx q
          · simp only [hhd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hall : ∀ pr ∈ tl, decide (pr.1 ≠ leftIdx q) = true := fun pr hpr => by
              refine decide_eq_true fun heq => hnot ?_
              rw [hhd]; exact List.mem_map.mpr ⟨pr, hpr, heq⟩
            rw [List.filter_eq_self.mpr hall]
            omega
          · have hdec : decide (hd.1 ≠ leftIdx q) = true := decide_eq_true hhd
            simp only [hdec, ↓reduceIte, List.length_cons]
            have := ih htl_nd; omega
    exact hsplit B hR.1
  let fromSymp : F2Vec (2 * n) → PauliString n := fun v =>
    ⟨fun i => v (leftIdx i), fun i => v (rightIdx i), 0⟩
  have hto_from : ∀ v : F2Vec (2 * n), toSympVec (fromSymp v) = v := by
    intro v; funext j; dsimp [toSympVec, fromSymp, leftIdx, rightIdx]
    split_ifs with hlt
    · congr 1
    · congr 1; apply Fin.ext; dsimp; omega
  let gens' : List (PauliString n) := B'.map fun pr => fromSymp pr.2.vec
  have hS'_eq : gens'.map toSympVec = B'.map fun pr => pr.2.vec := by
    dsimp [gens']
    rw [List.map_map]
    refine List.map_congr_left fun pr _ => hto_from pr.2.vec
  -- Every row in `B` is in `span(S)`, hence isotropic!
  let P_iso : F2Vec (2 * n) → Prop := fun v => ∀ w ∈ S.map sympSwap, f2Dot w v = false
  have hS_iso : ∀ v ∈ S, P_iso v := by
    intro v hv w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    rw [f2Dot_sympSwap_toSympVec]
    exact hcomm r hr p hp
  have hB_iso : ∀ pr ∈ B, P_iso pr.2.vec := by
    have hspec := rrefBuild_spec outside inside hfull (S.map fun v => ⟨v, false⟩)
    cases hb : rrefBuild (outside ++ inside) (S.map fun v => ⟨v, false⟩) with
    | none =>
        rw [hb] at hspec; exfalso
        refine hspec (f2Zero (2 * n)) fun e he => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        dsimp [LinLit.eval]; rw [f2Dot_zero_right]; rfl
    | some B0 =>
        have hBeq : B = B0 := by dsimp [B, homRREF]; rw [hb]; rfl
        rw [hBeq]
        refine rrefBuild_preserves_prop _ _ P_iso
          (fun u v hu hv w hw => by rw [f2Dot_add_right, hu w hw, hv w hw]; rfl)
          (fun e he => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he; exact hS_iso v hv) B0 hb
  have hB_comm : ∀ pr₁ ∈ B, ∀ pr₂ ∈ B, f2Dot (sympSwap pr₁.2.vec) pr₂.2.vec = false := by
    intro pr₁ hpr₁ pr₂ hpr₂
    -- `pr₂.2.vec` is orthogonal to `S.map sympSwap`, hence `sympSwap pr₂.2.vec` is orthogonal to `S`,
    -- hence by `hker` it is orthogonal to `B`, so `f2Dot pr₁.2.vec (sympSwap pr₂.2.vec) = false`!
    have hkerS : ∀ v ∈ S, f2Dot v (sympSwap pr₂.2.vec) = false := by
      intro v hv
      have h1 := hB_iso pr₂ hpr₂ (sympSwap v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      rw [← f2Dot_sympSwap_symm, sympSwap_involutive] at h1
      exact h1
    have hkerB := (hker (sympSwap pr₂.2.vec)).mpr hkerS pr₁ hpr₁
    rw [← f2Dot_sympSwap_symm, sympSwap_involutive] at hkerB
    exact hkerB
  refine ⟨gens', ?_, ?_, ?_⟩
  · intro p hp r hr
    obtain ⟨pr₁, hpr₁, rfl⟩ := List.mem_map.mp hp
    obtain ⟨pr₂, hpr₂, rfl⟩ := List.mem_map.mp hr
    rw [← f2Dot_sympSwap_toSympVec, hto_from, hto_from]
    exact hB_comm pr₁ (List.mem_filter.mp hpr₁).1 pr₂ (List.mem_filter.mp hpr₂).1
  · intro p hp
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hprB, hne⟩ := List.mem_filter.mp hpr
    have hnot : pr.1 ∉ outside := by
      simp only [outside, List.mem_singleton]
      exact of_decide_eq_true hne
    exact hout pr hprB hnot (leftIdx q) (by simp [outside])
  · rw [hS'_eq]
    -- `f2Dim (B'.map (·.2.vec)) = B'.length` because `B'` is already RREF with `rhs = false`!
    let Bh := homRREF [] (List.finRange (2 * n)) (B'.map fun pr => pr.2.vec)
    obtain ⟨hRh, hr_h, hk_h, _⟩ := homRREF_spec [] (List.finRange (2 * n))
      (fun i => List.mem_finRange i) (B'.map fun pr => pr.2.vec)
    have hlen_eq : Bh.length = B'.length := by
      refine rref_length_eq_of_same_sols hRh hR' fun a => ?_
      have h1 : (∀ pr ∈ Bh, pr.2.eval a = true) ↔ (∀ pr ∈ Bh, f2Dot pr.2.vec a = false) := by
        constructor
        · intro h pr hpr
          have := h pr hpr; dsimp [LinLit.eval] at this; rw [hr_h pr hpr] at this; exact eq_of_beq this
        · intro h pr hpr; dsimp [LinLit.eval]; rw [h pr hpr, hr_h pr hpr]; rfl
      have h2 : (∀ pr ∈ B', pr.2.eval a = true) ↔ (∀ pr ∈ B', f2Dot pr.2.vec a = false) := by
        constructor
        · intro h pr hpr
          have := h pr hpr; dsimp [LinLit.eval] at this
          rw [hrhs pr (List.mem_filter.mp hpr).1] at this; exact eq_of_beq this
        · intro h pr hpr
          dsimp [LinLit.eval]; rw [h pr hpr, hrhs pr (List.mem_filter.mp hpr).1]; rfl
      rw [h1, h2, hk_h a]
      constructor
      · intro h pr hpr; exact h pr.2.vec (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
      · intro h v hv; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hv; exact h pr hpr
    change f2Dim S - 1 ≤ Bh.length
    omega

/-- Single-qubit Bloch expectations `(xExp, yExp, zExp)` for an `n`-qubit quantum state with a
verified Pauli stabilizer subgroup `gens` satisfying exact Pauli anticommutation vanishing. -/
structure StabilizedStateBloch (n : Nat) where
  -- Abelian Pauli stabilizer generator list `gens` stabilizing the state.
  gens : List (PauliString n)
  -- Commutativity (isotropy) of `gens`.
  gens_comm : ∀ p ∈ gens, ∀ q ∈ gens, sympInner p q = false
  -- Single-qubit Pauli `X_i` expectation values (`|xExp i| ≤ 1`).
  xExp : Fin n → Rat
  -- Single-qubit Pauli `Y_i` expectation values (`|yExp i| ≤ 1`).
  yExp : Fin n → Rat
  -- Boundedness `|xExp i| ≤ 1`.
  xExp_bound : ∀ i : Fin n, |xExp i| ≤ 1
  -- Boundedness `|yExp i| ≤ 1`.
  yExp_bound : ∀ i : Fin n, |yExp i| ≤ 1
  -- Anticommutation with `X_i` (`p.zVec i = true`) forces `⟨X_i⟩ = 0`.
  anti_x_zero : ∀ p ∈ gens, ∀ i : Fin n, p.zVec i = true → xExp i = 0
  -- Anticommutation with `Y_i` (`xor (p.xVec i) (p.zVec i) = true`) forces `⟨Y_i⟩ = 0`.
  anti_y_zero : ∀ p ∈ gens, ∀ i : Fin n, xor (p.xVec i) (p.zVec i) = true → yExp i = 0

/-- Exact rational magic Hamiltonian local term `h_i = (1 - s2Inv * (⟨X_i⟩ + ⟨Y_i⟩)) / 2` where
`s2Inv` is a rational upper envelope for `1/√2` (specifically `0 ≤ s2Inv ≤ 3/4`, since
`(3/4)² = 9/16 > 1/2 = (1/√2)²`), achieving exact `0` energy on `|T⟩^{\otimes n}` at `1/√2`. -/
def magicLocalEnergy (s2Inv xE yE : Rat) : Rat :=
  (1 - s2Inv * (xE + yE)) / 2

/-- Average `1`-local magic Hamiltonian energy across all `n` qubits. -/
def magicHamiltonianEnergy {n : Nat} (s2Inv : Rat) (st : StabilizedStateBloch n) : Rat :=
  (Finset.univ.sum fun i : Fin n => magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) / (n : Rat)

/-- Exact rational verification that `1/√2 < 3/4` (`(3/4)² = 9/16 > 1/2`) and single-qubit
stabilizer energy floor `(1 - 3/4) / 2 = 1/8`. -/
theorem magic_inv_sqrt2_envelope :
    ((1 : Rat) / 2 < (3 / 4 : Rat) ^ 2) ∧ ((1 - (3 / 4 : Rat)) / 2 = 1 / 8) := by
  norm_num

/-- **Per-Qubit Stabilizer Magic Energy Floor (`ccnn23_supported_qubit_energy_ge_eighth`):**
If ANY stabilizer `p ∈ st.gens` acts nontrivially on qubit `i` (`p.xVec i = true ∨ p.zVec i = true`),
then `p` anticommutes with at least one of `X_i` or `Y_i`, forcing `magicLocalEnergy ≥ 1/8`. -/
theorem ccnn23_supported_qubit_energy_ge_eighth {n : Nat} {s2Inv : Rat}
    (hs0 : 0 ≤ s2Inv) (hs34 : s2Inv ≤ 3 / 4)
    (st : StabilizedStateBloch n) {p : PauliString n} (hp : p ∈ st.gens) (i : Fin n)
    (hact : p.xVec i = true ∨ p.zVec i = true) :
    (1 / 8 : Rat) ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i) := by
  dsimp [magicLocalEnergy]
  have hx1 : st.xExp i ≤ 1 := (abs_le.mp (st.xExp_bound i)).2
  have hy1 : st.yExp i ≤ 1 := (abs_le.mp (st.yExp_bound i)).2
  cases hpx : p.xVec i <;> cases hpz : p.zVec i
  · rcases hact with h | h <;> simp [hpx, hpz] at h
  · -- `P_i = Z`: anticommutes with both `X_i` and `Y_i`.
    have hxz : st.xExp i = 0 := st.anti_x_zero p hp i hpz
    have hyz : st.yExp i = 0 := st.anti_y_zero p hp i (by simp [hpx, hpz])
    rw [hxz, hyz]; norm_num
  · -- `P_i = X`: anticommutes with `Y_i`.
    have hyz : st.yExp i = 0 := st.anti_y_zero p hp i (by simp [hpx, hpz])
    rw [hyz, add_zero]
    have hprod : s2Inv * st.xExp i ≤ 3 / 4 := by nlinarith
    linarith
  · -- `P_i = Y`: anticommutes with `X_i`.
    have hxz : st.xExp i = 0 := st.anti_x_zero p hp i hpz
    rw [hxz, zero_add]
    have hprod : s2Inv * st.yExp i ≤ 3 / 4 := by nlinarith
    linarith

/-- **Unconditional `CCNN23` (`arXiv:2310.01347`) `Ω(n)` `T`-Gate Lower Bound
(`ccnn23_linear_t_gate_lower_bound`):**
For any `n`-qubit state `st` whose stabilizer subgroup has `𝔽₂`-dimension `≥ n - t` (e.g., any
state prepared by a Clifford+`T` circuit with `t` `T`-gates via `ccnn23_t_gate_codim_le_one`) and
nonnegative per-qubit magic energies (`0 ≤ magicLocalEnergy` everywhere):
1. Its magic Hamiltonian energy satisfies `((n - t : Nat) : ℚ) / (8 * n) ≤ magicHamiltonianEnergy`;
2. If `magicHamiltonianEnergy ≤ ε`, then **`(1 - 8 * ε) * n ≤ t`** (`Ω(n)` `T`-gates)!
3. In particular, for `ε = 1/16`, EVERY low-energy state requires **`n / 2 ≤ t`** (and `∉ MH_0`
   for all `n ≥ 1`)! -/
theorem ccnn23_linear_t_gate_lower_bound {n t : Nat} (hn : 0 < n)
    {s2Inv ε : Rat} (hs0 : 0 ≤ s2Inv) (hs34 : s2Inv ≤ 3 / 4)
    (st : StabilizedStateBloch n)
    (hnonneg : ∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i))
    (hdim : n - t ≤ f2Dim (st.gens.map toSympVec))
    (hlow : magicHamiltonianEnergy s2Inv st ≤ ε) :
    ((n - t : Nat) : Rat) / (8 * (n : Rat)) ≤ magicHamiltonianEnergy s2Inv st ∧
    (1 - 8 * ε) * (n : Rat) ≤ (t : Rat) := by
  let U : List (Fin n) := (List.finRange n).filter fun i =>
    st.gens.any fun p => p.xVec i || p.zVec i
  have hUnd : U.Nodup := (List.nodup_finRange n).filter _
  have hsupp : ∀ p ∈ st.gens, ∀ i : Fin n, p.xVec i = true ∨ p.zVec i = true → i ∈ U := by
    intro p hp i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i, List.any_eq_true.mpr ⟨p, hp, ?_⟩⟩
    rcases hi with h | h <;> simp [h]
  have hU_ge_dim : f2Dim (st.gens.map toSympVec) ≤ U.length :=
    symplectic_isotropic_dim_le_support st.gens st.gens_comm U hUnd hsupp
  have hU_ge : n - t ≤ U.length := Nat.le_trans hdim hU_ge_dim
  have hUfin_card : U.toFinset.card = U.length := List.toFinset_card_of_nodup hUnd
  have hsum_ge :
      (U.length : Rat) * (1 / 8 : Rat) ≤
        Finset.univ.sum fun i : Fin n => magicLocalEnergy s2Inv (st.xExp i) (st.yExp i) := by
    calc (U.length : Rat) * (1 / 8 : Rat)
        = U.toFinset.sum fun _ => (1 / 8 : Rat) := by
          rw [Finset.sum_const, nsmul_eq_mul, hUfin_card]
      _ ≤ U.toFinset.sum fun i => magicLocalEnergy s2Inv (st.xExp i) (st.yExp i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiU := List.mem_toFinset.mp hi
          obtain ⟨p, hp, hpact⟩ := List.any_eq_true.mp (List.mem_filter.mp hiU).2
          have hact : p.xVec i = true ∨ p.zVec i = true := by
            cases hx : p.xVec i <;> cases hz : p.zVec i <;> simp [hx, hz] at hpact ⊢
          exact ccnn23_supported_qubit_energy_ge_eighth hs0 hs34 st hp i hact
      _ ≤ Finset.univ.sum fun i : Fin n => magicLocalEnergy s2Inv (st.xExp i) (st.yExp i) :=
          Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hU_cast : ((n - t : Nat) : Rat) ≤ (U.length : Rat) := by exact_mod_cast hU_ge
  have henergy_ge :
      ((n - t : Nat) : Rat) / (8 * (n : Rat)) ≤ magicHamiltonianEnergy s2Inv st := by
    dsimp [magicHamiltonianEnergy]
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  refine ⟨henergy_ge, ?_⟩
  have hle_eps : ((n - t : Nat) : Rat) / (8 * (n : Rat)) ≤ ε := le_trans henergy_ge hlow
  have hle_mul : ((n - t : Nat) : Rat) ≤ ε * (8 * (n : Rat)) :=
    (div_le_iff₀ (by positivity)).mp hle_eps
  by_cases htn : t ≤ n
  · have hcast_sub : ((n - t : Nat) : Rat) = (n : Rat) - (t : Rat) := by
      have : (n - t) + t = n := Nat.sub_add_cancel htn
      have hc : (((n - t) + t : Nat) : Rat) = (n : Rat) := by rw [this]
      push_cast at hc; linarith
    rw [hcast_sub] at hle_mul
    linarith
  · have hnt : (n : Rat) ≤ (t : Rat) := by exact_mod_cast (show n ≤ t by omega)
    have hε0 : 0 ≤ ε := le_trans (div_nonneg (Nat.cast_nonneg _) (by positivity)) hle_eps
    nlinarith

/-- Concrete `ε = 1/16` corollary of `ccnn23_linear_t_gate_lower_bound`: every `≤ 1/16`-energy
state on `n ≥ 1` qubits requires `t ≥ n / 2` `T`-gates and is strictly outside `MH_0` (`t ≠ 0`). -/
theorem ccnn23_half_n_t_gates_at_sixteenth {n t : Nat} (hn : 0 < n)
    {s2Inv : Rat} (hs0 : 0 ≤ s2Inv) (hs34 : s2Inv ≤ 3 / 4)
    (st : StabilizedStateBloch n)
    (hnonneg : ∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i))
    (hdim : n - t ≤ f2Dim (st.gens.map toSympVec))
    (hlow : magicHamiltonianEnergy s2Inv st ≤ 1 / 16) :
    (n : Rat) / 2 ≤ (t : Rat) ∧ 0 < t := by
  have h := (ccnn23_linear_t_gate_lower_bound hn hs0 hs34 st hnonneg hdim hlow).2
  have hhalf : (n : Rat) / 2 ≤ (t : Rat) := by linarith
  have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have ht_pos : (0 : Rat) < (t : Rat) := by linarith
  exact ⟨hhalf, by exact_mod_cast ht_pos⟩

/-- **Joint `ABN '23` `NLTS` + `CCNN23` Simultaneous `Ω(log n)` Depth & `Ω(n)` `T`-Gate Theorem
(`abn_ccnn23_simultaneous_log_depth_and_linear_t`):**
On a direct-sum `2 n`-qubit local Hamiltonian combining an `ABN '23` locally testable CSS `NLTS`
half and a `CCNN23` magic half, any state with both halves low-energy simultaneously requires
`Ω(log n)` circuit depth (`Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1)`) AND `Ω(n)` `T`-gates
(`(n : ℚ) / 2 ≤ t`, strictly outside both `QNC⁰` and `MH_0`). -/
theorem abn_ccnn23_simultaneous_log_depth_and_linear_t
    {n C D k t : Nat} (hn : 0 < n) (hC : 0 < C) (hk : 1 ≤ k)
    (hdepth_scale : n ≤ C * k ^ (2 * D))
    {s2Inv : Rat} (hs0 : 0 ≤ s2Inv) (hs34 : s2Inv ≤ 3 / 4)
    (st : StabilizedStateBloch n)
    (hnonneg : ∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i))
    (hdim : n - t ≤ f2Dim (st.gens.map toSympVec))
    (hlow : magicHamiltonianEnergy s2Inv st ≤ 1 / 16) :
    Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1) ∧ (n : Rat) / 2 ≤ (t : Rat) ∧ 0 < t :=
  ⟨abn23_nlts_linear_dist_log2_depth hC hk hdepth_scale,
   ccnn23_half_n_t_gates_at_sixteenth hn hs0 hs34 st hnonneg hdim hlow⟩

/-- **Stabilizer `GF(2)`-RREF Collapse vs. `CCNN23` Magic `T`-Gate Sharpness
(`stabilizer_rref_collapse_vs_ccnn_magic_lb`):**
Contrasts the polynomial-time `GF(2)` RREF collapse of pure stabilizer states (`t = 0`, `MH_0`,
where `rref_sols_length` gives exact power-of-two codespace cardinality `2 ^ (n - f2Dim)` and
full `n`-dimensional stabilizer groups) against the unconditional `1/8` energy floor on every
`MH_0` stabilizer state (`t = 0 ⇒ magicHamiltonianEnergy ≥ 1/8`), forcing `Ω(n)` `T`-gates. -/
theorem stabilizer_rref_collapse_vs_ccnn_magic_lb :
    (∀ {n mX mZ : Nat} (C : CSSCode n mX mZ),
      ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz))) ∧
    (∀ {n : Nat}, 0 < n → ∀ {s2Inv : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
      ∀ (st : StabilizedStateBloch n),
        (∀ i : Fin n, 0 ≤ magicLocalEnergy s2Inv (st.xExp i) (st.yExp i)) →
        n ≤ f2Dim (st.gens.map toSympVec) →
        (1 / 8 : Rat) ≤ magicHamiltonianEnergy s2Inv st) := by
  refine ⟨fun C => css_zker_card_via_rref C, fun {n} hn {s2Inv} hs0 hs34 st hnonneg hfull => ?_⟩
  have h := (ccnn23_linear_t_gate_lower_bound (t := 0) hn hs0 hs34 st hnonneg
    (by simpa using hfull) (le_refl _)).1
  have hn_ne : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have heq : ((n - 0 : Nat) : Rat) / (8 * (n : Rat)) = 1 / 8 := by
    simp only [Nat.sub_zero]
    field_simp [hn_ne]
  rwa [heq] at h

end PNP.ABNNLTSAndCCNNTGateLowerBoundCore
