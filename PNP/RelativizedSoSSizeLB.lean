/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedCliqueCore
import PNP.ExpanderCliqueSoSDegreeLB
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Relativized Clique Sum-of-Squares Tight Size–Degree Lower Bound (`Theorem 4.12`)

Formalizes Section 4 of Lauria and Nordström (*CCC* 2015, `https://doi.org/10.4230/LIPIcs.CCC.2015.448`;
ECCC `TR15-053`, `https://eccc.weizmann.ac.il/report/2015/053/`), amplifying the unconditional linear
domain-degree lower bound of `ExpanderCliqueSoSDegreeLB` into a tight `m^{Ω(k)}` Sum-of-Squares
monomial-size lower bound on `4`-CNF formulas refutable in width `2k + 1` and size `k^{O(k)} · m^k`:

1. **Threshold-`k` Encoding (`thrCNF`, `Definition 4.4`) & `Observation 4.5`:**
   - Defines the relativized variable space `relN k m N` (`s_i`, `p_{ℓ, i}`, `y_{ℓ, j}`, plus `m`
     slots of `cliqueN` variables) and `3`-CNF threshold formula `thrCNF k m N` with the range fix
     `ℓ ∈ Fin k` on end-chain clauses `(4.3c)`.
   - Proves polynomial size (`thrCNF_length_le`), width `≤ 3` (`thrCNF_width_le_three`),
     extension satisfiability whenever at least `k` selectors hold (`thrCNF_satisfiable_of_card_ge`),
     and `DAGRes` refutability from all `k`-subset selector negations in width `max baseW (k + 1)`
     and `O(k · m^k)` additional steps via `chainLemma27DAG` (`thrCNF_resolve_subsets`).

2. **Relativized Clique `4`-CNF & `DAGRes` Upper Bound (`Proposition 4.7`):**
   - Defines `relativizeCliqueCNF k m G`, proving `cnfWidth ≤ 4`, variable count `O(k · m)` and
     clause count `O(k^2 · m^2)` when `G.numV = O(k)`, and `DAGRes` refutability in width
     `max (π.width + k) (k + 1)` (`≤ 2k + 1`) and size `2 · S · choose m k + O(k · m^k)`
     (`relativizeClique_dagRes_ub`).

3. **Random Restrictions, Domain-Degree Contraction (`Lemma 4.10`), & Size Amplification
   (`Theorem 4.11`):**
   - Formalizes the finite restriction space `RelRestriction k m N`, monomial-level restriction
     `relRestrictMono` / `restrictSoSProof` (`Observation 4.9`), exact finite counting
     `card_badRelSet_mul_pow_le` (`(badRelSet).card * m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * |Ω|`),
     and `relativizeClique_sos_size_of_domainDeg_lb` (`Theorem 4.11`).

4. **Main Tight Size–Degree Theorem (`Theorem 4.12`):**
   - Instantiates `relativized_expanderClique_tight_size_degree` and
     `relativized_expanderClique_exists_family` on the `k`-partite expander graph
     `(expanderPartiteGraph k b).toCliqueGraph` for `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, yielding
     an `m^{Ω(k)}` `SoS` monomial-size lower bound in the regime `k^q ≤ m^p` (`80000 * p < q`)
     paired with `DAGRes` width `≤ 2k + 1` and size `k^{O(k)} · m^k`.
-/

namespace PNP.RelativizedSoSSizeLB

open Classical
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.RelativizedCliqueCore
open PNP.ExpanderCliqueSoSDegreeLB

private theorem monomial_eval_eq_true_iff {n : Nat} (m : Monomial n) (a : Assignment n) :
    m.eval a = true ↔ ∀ v ∈ m.vars, a v = true := by
  simp [Monomial.eval, List.all_eq_true]

/-! ## Section 1: Threshold Variable Layout, `thrCNF` (`Definition 4.4`), & `Observation 4.5` -/

/-- Number of threshold and selector variables (`m` selectors + `k * m` bijections +
`k * (m + 1)` extension chain variables) in `thrCNF k m`. -/
def thrN (k m : Nat) : Nat := m + k * (2 * m + 1)

/-- Total number of variables in `relativizeCliqueCNF k m G` when `G.numV = N`. -/
def relN (k m N : Nat) : Nat := thrN k m + cliqueN m N

/-- Tagged representation of every variable in `Fin (relN k m N)`. -/
inductive RelVarTag (k m N : Nat) where
  -- Subset selector `s_i` (`i ∈ Fin m`).
  | s (i : Fin m)
  -- Injection mapping indicator `p_{ℓ, i}` (`ℓ ∈ Fin k`, `i ∈ Fin m`).
  | p (ℓ : Fin k) (i : Fin m)
  -- Chain extension variable `y_{ℓ, j}` (`ℓ ∈ Fin k`, `j ∈ Fin (m + 1)`).
  | y (ℓ : Fin k) (j : Fin (m + 1))
  -- Underlying `m-Clique` slot variable `(i, t)`.
  | c (u : Fin (cliqueN m N))
  deriving DecidableEq, Repr

/-- Variable `s_i` (`i ∈ Fin m`) indicating selection of slot `i`. -/
def relSVar {k m N : Nat} (i : Fin m) : Fin (relN k m N) :=
  ⟨i.val, by
    have hi : i.val < m := i.isLt
    unfold relN thrN
    omega⟩

/-- Variable `p_{ℓ, i}` indicating rank `ℓ ∈ Fin k` maps to selected slot `i ∈ Fin m`. -/
def relPVar {k m N : Nat} (ℓ : Fin k) (i : Fin m) : Fin (relN k m N) :=
  ⟨m + ℓ.val * m + i.val, by
    have hℓ : ℓ.val + 1 ≤ k := ℓ.isLt
    have hi : i.val < m := i.isLt
    have hm : ℓ.val * m + i.val < k * m := by nlinarith
    unfold relN thrN
    nlinarith⟩

/-- Chain extension variable `y_{ℓ, j}` for `ℓ ∈ Fin k` and `j ∈ Fin (m + 1)`. -/
def relYVar {k m N : Nat} (ℓ : Fin k) (j : Fin (m + 1)) : Fin (relN k m N) :=
  ⟨m + k * m + ℓ.val * (m + 1) + j.val, by
    have hℓ : ℓ.val + 1 ≤ k := ℓ.isLt
    have hj : j.val < m + 1 := j.isLt
    have hm : ℓ.val * (m + 1) + j.val < k * (m + 1) := by nlinarith
    unfold relN thrN
    nlinarith⟩

/-- Lift a variable `u : Fin (cliqueN m N)` of `m-Clique` into `Fin (relN k m N)`. -/
def relCliqueVar {k m N : Nat} (u : Fin (cliqueN m N)) : Fin (relN k m N) :=
  ⟨thrN k m + u.val, by
    have hu : u.val < cliqueN m N := u.isLt
    unfold relN
    omega⟩

/-- Relativized vertex variable `x_{i, u}` (`i ∈ Fin m`, `u ∈ Fin N`). -/
def relXVar {k m N : Nat} (i : Fin m) (u : Fin N) : Fin (relN k m N) :=
  relCliqueVar (cliqueXVar i u)

/-- Relativized clique-chain variable `z_{i, j}` (`i ∈ Fin m`, `j ∈ Fin (N + 1)`). -/
def relZVar {k m N : Nat} (i : Fin m) (j : Fin (N + 1)) : Fin (relN k m N) :=
  relCliqueVar (cliqueZVar i j)

/-- Encode a `RelVarTag k m N` into `Fin (relN k m N)`. -/
def relVarEncode {k m N : Nat} : RelVarTag k m N → Fin (relN k m N)
  | .s i => relSVar i
  | .p ℓ i => relPVar ℓ i
  | .y ℓ j => relYVar ℓ j
  | .c u => relCliqueVar u

/-- Decode any `v : Fin (relN k m N)` into its `RelVarTag k m N`. -/
def relVarDecode {k m N : Nat} (v : Fin (relN k m N)) : RelVarTag k m N :=
  if h1 : v.val < m then
    .s ⟨v.val, h1⟩
  else if h2 : v.val < m + k * m then
    let off := v.val - m
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0; simp at h2
    have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.zero_mul, Nat.add_zero] at h2
      exact absurd h2 h1
    .p ⟨off / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩ ⟨off % m, Nat.mod_lt _ hm⟩
  else if h3 : v.val < thrN k m then
    let off := v.val - (m + k * m)
    have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      unfold thrN at h3; omega
    have hthr : off < k * (m + 1) := by
      have hthr_eq : thrN k m = m + k * m + k * (m + 1) := by unfold thrN; ring
      rw [hthr_eq] at h3
      dsimp [off]; omega
    .y ⟨off / (m + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hthr)⟩
      ⟨off % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  else
    .c ⟨v.val - thrN k m, by
      have hv : v.val < thrN k m + cliqueN m N := v.isLt
      omega⟩

/-- Decoding inverts `relSVar`. -/
@[simp] theorem relVarDecode_relSVar {k m N : Nat} (i : Fin m) :
    relVarDecode (relSVar (k := k) (N := N) i) = .s i := by
  unfold relVarDecode relSVar
  simp only [i.isLt, ↓reduceDIte]

/-- Decoding inverts `relPVar`. -/
@[simp] theorem relVarDecode_relPVar {k m N : Nat} (ℓ : Fin k) (i : Fin m) :
    relVarDecode (relPVar (N := N) ℓ i) = .p ℓ i := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h1 : ¬ (m + ℓ.val * m + i.val < m) := by omega
  have h2 : m + ℓ.val * m + i.val < m + k * m := by
    have hℓ : ℓ.val + 1 ≤ k := ℓ.isLt
    have hi : i.val < m := i.isLt
    nlinarith
  have hoff : (m + ℓ.val * m + i.val - m) = m * ℓ.val + i.val := by
    rw [Nat.mul_comm ℓ.val m]; omega
  unfold relVarDecode relPVar
  simp only [h1, h2, ↓reduceDIte]
  congr 1 <;> ext <;> dsimp only
  · rw [hoff, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  · rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- Decoding inverts `relYVar`. -/
@[simp] theorem relVarDecode_relYVar {k m N : Nat} (ℓ : Fin k) (j : Fin (m + 1)) :
    relVarDecode (relYVar (N := N) ℓ j) = .y ℓ j := by
  have hj : j.val < m + 1 := j.isLt
  have hℓ : ℓ.val + 1 ≤ k := ℓ.isLt
  have h1 : ¬ (m + k * m + ℓ.val * (m + 1) + j.val < m) := by omega
  have h2 : ¬ (m + k * m + ℓ.val * (m + 1) + j.val < m + k * m) := by omega
  have h3 : m + k * m + ℓ.val * (m + 1) + j.val < thrN k m := by
    unfold thrN; nlinarith
  have hoff : m + k * m + ℓ.val * (m + 1) + j.val - (m + k * m) = (m + 1) * ℓ.val + j.val := by
    rw [Nat.mul_comm ℓ.val (m + 1)]; omega
  unfold relVarDecode relYVar
  simp only [h1, h2, h3, ↓reduceDIte]
  congr 1 <;> ext <;> dsimp only
  · rw [hoff, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- Decoding inverts `relCliqueVar`. -/
@[simp] theorem relVarDecode_relCliqueVar {k m N : Nat} (u : Fin (cliqueN m N)) :
    relVarDecode (relCliqueVar (k := k) u) = .c u := by
  have hle : m + k * m ≤ thrN k m := by unfold thrN; nlinarith
  have h1 : ¬ (thrN k m + u.val < m) := by unfold thrN; omega
  have h2 : ¬ (thrN k m + u.val < m + k * m) := by omega
  have h3 : ¬ (thrN k m + u.val < thrN k m) := by omega
  unfold relVarDecode relCliqueVar
  simp only [h1, h2, h3, ↓reduceDIte]
  congr 1; ext; dsimp only; exact Nat.add_sub_cancel_left _ _

/-- Encoding inverts `relVarDecode`. -/
@[simp] theorem relVarEncode_relVarDecode {k m N : Nat} (v : Fin (relN k m N)) :
    relVarEncode (relVarDecode v) = v := by
  unfold relVarDecode
  split_ifs with h1 h2 h3
  · ext; rfl
  · ext
    simp only [relVarEncode, relPVar]
    have hdiv := Nat.div_add_mod (v.val - m) m
    rw [Nat.mul_comm ((v.val - m) / m) m]
    omega
  · ext
    simp only [relVarEncode, relYVar]
    have hdiv := Nat.div_add_mod (v.val - (m + k * m)) (m + 1)
    rw [Nat.mul_comm ((v.val - (m + k * m)) / (m + 1)) (m + 1)]
    omega
  · ext
    simp only [relVarEncode, relCliqueVar]
    omega

/-- `relVarDecode` is injective. -/
theorem relVarDecode_injective {k m N : Nat} :
    Function.Injective (relVarDecode (k := k) (m := m) (N := N)) := by
  intro v₁ v₂ h
  have := congrArg relVarEncode h
  simpa using this

/-- `relCliqueVar` is injective. -/
theorem relCliqueVar_injective {k m N : Nat} :
    Function.Injective (relCliqueVar (k := k) (m := m) (N := N)) := by
  intro u₁ u₂ h
  have h' := congrArg relVarDecode h
  simp only [relVarDecode_relCliqueVar, RelVarTag.c.injEq] at h'
  exact h'

/-- Domain map `relDom` for relativized formulas: `none` on `Thr_k(s)` variables and
`some (cliqueVarBlock u)` on `relCliqueVar u`. -/
def relDom (k m N : Nat) (v : Fin (relN k m N)) : Option (Fin m) :=
  match relVarDecode v with
  | .c u => some (cliqueVarBlock u)
  | _ => none

/-- `relDom` returns `none` on selector variables `relSVar`. -/
@[simp] theorem relDom_relSVar {k m N : Nat} (i : Fin m) :
    relDom k m N (relSVar i) = none := by
  simp [relDom]

/-- `relDom` returns `none` on mapping variables `relPVar`. -/
@[simp] theorem relDom_relPVar {k m N : Nat} (ℓ : Fin k) (i : Fin m) :
    relDom k m N (relPVar ℓ i) = none := by
  simp [relDom]

/-- `relDom` returns `none` on threshold chain variables `relYVar`. -/
@[simp] theorem relDom_relYVar {k m N : Nat} (ℓ : Fin k) (j : Fin (m + 1)) :
    relDom k m N (relYVar ℓ j) = none := by
  simp [relDom]

/-- `relDom` recovers `cliqueVarBlock u` on `relCliqueVar u`. -/
@[simp] theorem relDom_relCliqueVar {k m N : Nat} (u : Fin (cliqueN m N)) :
    relDom k m N (relCliqueVar u) = some (cliqueVarBlock u) := by
  simp [relDom]

/-- `relDom` recovers `i` on `relXVar i u`. -/
@[simp] theorem relDom_relXVar {k m N : Nat} (i : Fin m) (u : Fin N) :
    relDom k m N (relXVar i u) = some i := by
  simp [relXVar, cliqueXVar]

/-- `relDom` recovers `i` on `relZVar i j`. -/
@[simp] theorem relDom_relZVar {k m N : Nat} (i : Fin m) (j : Fin (N + 1)) :
    relDom k m N (relZVar i j) = some i := by
  simp [relZVar, cliqueZVar]

/-- Clauses `(4.3a)`: chain starts `y_{ℓ, 0}` (`ℓ ∈ Fin k`). -/
def thrStartClauses (k m N : Nat) : CNF (relN k m N) :=
  (List.finRange k).map fun ℓ => [⟨relYVar ℓ ⟨0, Nat.zero_lt_succ _⟩, true⟩]

/-- Clauses `(4.3b)`: threshold chain links `¬y_{ℓ, i} ∨ p_{ℓ, i} ∨ y_{ℓ, i+1}`. -/
def thrChainClauses (k m N : Nat) : CNF (relN k m N) :=
  (List.finRange k).flatMap fun ℓ =>
    (List.finRange m).map fun i =>
      [⟨relYVar ℓ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
       ⟨relPVar ℓ i, true⟩,
       ⟨relYVar ℓ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩]

/-- Clauses `(4.3c)` (`[TR15-E2]` fixed): chain ends `¬y_{ℓ, m}` indexed by `ℓ ∈ Fin k`. -/
def thrEndClauses (k m N : Nat) : CNF (relN k m N) :=
  (List.finRange k).map fun ℓ => [⟨relYVar ℓ ⟨m, Nat.lt_succ_self _⟩, false⟩]

/-- Clauses `(4.3d)`: injectivity `¬p_{ℓ, i} ∨ ¬p_{ℓ', i}` (`ℓ ≠ ℓ'`, `i ∈ Fin m`). -/
def thrInjClauses (k m N : Nat) : CNF (relN k m N) :=
  (List.finRange k).flatMap fun ℓ =>
    (List.finRange k).flatMap fun ℓ' =>
      if ℓ = ℓ' then []
      else (List.finRange m).map fun i => [⟨relPVar ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩]

/-- Clauses `(4.3e)`: selector implication `¬p_{ℓ, i} ∨ s_i`. -/
def thrSelClauses (k m N : Nat) : CNF (relN k m N) :=
  (List.finRange k).flatMap fun ℓ =>
    (List.finRange m).map fun i => [⟨relPVar ℓ i, false⟩, ⟨relSVar i, true⟩]

/-- **Definition 4.4 (`thrCNF k m N`):** the `3`-CNF threshold constraint `∑_{i} s_i ≥ k`. -/
def thrCNF (k m N : Nat) : CNF (relN k m N) :=
  thrStartClauses k m N ++ thrChainClauses k m N ++ thrEndClauses k m N ++
    thrInjClauses k m N ++ thrSelClauses k m N

/-- Characterization of clause membership in `thrCNF k m N`. -/
theorem mem_thrCNF_iff {k m N : Nat} {C : Clause (relN k m N)} :
    C ∈ thrCNF k m N ↔
      (∃ ℓ : Fin k, C = [⟨relYVar ℓ ⟨0, Nat.zero_lt_succ _⟩, true⟩]) ∨
      (∃ (ℓ : Fin k) (i : Fin m),
        C = [⟨relYVar ℓ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
             ⟨relPVar ℓ i, true⟩,
             ⟨relYVar ℓ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩]) ∨
      (∃ ℓ : Fin k, C = [⟨relYVar ℓ ⟨m, Nat.lt_succ_self _⟩, false⟩]) ∨
      (∃ (ℓ ℓ' : Fin k) (i : Fin m), ℓ ≠ ℓ' ∧
        C = [⟨relPVar ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩]) ∨
      (∃ (ℓ : Fin k) (i : Fin m), C = [⟨relPVar ℓ i, false⟩, ⟨relSVar i, true⟩]) := by
  unfold thrCNF thrStartClauses thrChainClauses thrEndClauses thrInjClauses thrSelClauses
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ((((⟨ℓ, rfl⟩ | ⟨ℓ, i, rfl⟩) | ⟨ℓ, rfl⟩) | ⟨ℓ, ℓ', h⟩) | ⟨ℓ, i, rfl⟩)
    · exact Or.inl ⟨ℓ, rfl⟩
    · exact Or.inr (Or.inl ⟨ℓ, i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ℓ, rfl⟩))
    · split_ifs at h with hne
      · cases h
      · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, ℓ', i, hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, i, rfl⟩)))
  · rintro (⟨ℓ, rfl⟩ | ⟨ℓ, i, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ, ℓ', i, hne, rfl⟩ | ⟨ℓ, i, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ℓ, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ℓ, i, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ℓ, rfl⟩))
    · refine Or.inl (Or.inr ⟨ℓ, ℓ', ?_⟩)
      simp only [hne, ↓reduceIte, List.mem_map, List.mem_finRange, true_and]
      exact ⟨i, rfl⟩
    · exact Or.inr ⟨ℓ, i, rfl⟩

/-- **`Observation 4.5 (1a)`:** `thrCNF k m N` is a `3`-CNF (`cnfWidth ≤ 3`). -/
theorem thrCNF_width_le_three (k m N : Nat) : cnfWidth (thrCNF k m N) ≤ 3 := by
  apply cnfWidth_le_of_all
  intro C hC
  refine Nat.le_trans (length_dedupLits_le C) ?_
  rcases mem_thrCNF_iff.mp hC with
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private theorem flatMap_length_le_bound {α β : Type} (ls : List α) (g : α → List β) (B : Nat)
    (h : ∀ x ∈ ls, (g x).length ≤ B) : (ls.flatMap g).length ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons x rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega

/-- **`Observation 4.5 (1b)`:** `thrCNF k m N` has polynomial size `≤ 2 * k + 2 * k * m + k^2 * m`. -/
theorem thrCNF_length_le (k m N : Nat) :
    (thrCNF k m N).length ≤ 2 * k + 2 * k * m + k * k * m := by
  unfold thrCNF thrStartClauses thrChainClauses thrEndClauses thrInjClauses thrSelClauses
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h1 : ((List.finRange k).flatMap fun ℓ =>
      (List.finRange m).map fun i =>
        ([⟨relYVar (N := N) ℓ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
          ⟨relPVar ℓ i, true⟩,
          ⟨relYVar ℓ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩] : Clause (relN k m N))).length ≤
      k * m := by
    have := flatMap_length_le_bound (List.finRange k) (fun ℓ =>
      (List.finRange m).map fun i =>
        ([⟨relYVar (N := N) ℓ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
          ⟨relPVar ℓ i, true⟩,
          ⟨relYVar ℓ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩] : Clause (relN k m N))) m
      (fun _ _ => by simp)
    simp only [List.length_finRange] at this
    exact this
  have h2 : ((List.finRange k).flatMap fun ℓ => (List.finRange k).flatMap fun ℓ' =>
      if ℓ = ℓ' then []
      else (List.finRange m).map fun i =>
        ([⟨relPVar (N := N) ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩] : Clause (relN k m N))).length ≤
      k * k * m := by
    have houter := flatMap_length_le_bound (List.finRange k) (fun ℓ =>
      (List.finRange k).flatMap fun ℓ' =>
        if ℓ = ℓ' then []
        else (List.finRange m).map fun i =>
          ([⟨relPVar (N := N) ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩] : Clause (relN k m N)))
      (k * m) (fun ℓ _ => by
        have hinner := flatMap_length_le_bound (List.finRange k) (fun ℓ' =>
          if ℓ = ℓ' then []
          else (List.finRange m).map fun i =>
            ([⟨relPVar (N := N) ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩] : Clause (relN k m N)))
          m (fun ℓ' _ => by split_ifs <;> simp)
        simpa [List.length_finRange] using hinner)
    simp only [List.length_finRange] at houter
    nlinarith
  have h3 : ((List.finRange k).flatMap fun ℓ => (List.finRange m).map fun i =>
      ([⟨relPVar (N := N) ℓ i, false⟩, ⟨relSVar i, true⟩] : Clause (relN k m N))).length ≤
      k * m := by
    have := flatMap_length_le_bound (List.finRange k) (fun ℓ =>
      (List.finRange m).map fun i =>
        ([⟨relPVar (N := N) ℓ i, false⟩, ⟨relSVar i, true⟩] : Clause (relN k m N))) m
      (fun _ _ => by simp)
    simp only [List.length_finRange] at this
    exact this
  nlinarith

/-- Canonical extension assignment satisfying `thrCNF k m N` from any injective `emb : Fin k → Fin m`
whose range consists of active selectors `s i = true`. -/
def thrExtAssign {k m N : Nat} (s : Fin m → Bool) (emb : Fin k → Fin m)
    (rest : Fin (cliqueN m N) → Bool) : Assignment (relN k m N) :=
  fun v =>
    match relVarDecode v with
    | .s i => s i
    | .p ℓ i => decide (emb ℓ = i)
    | .y ℓ j => decide (j.val ≤ (emb ℓ).val)
    | .c u => rest u

/-- Verification that `thrExtAssign` satisfies every clause of `thrCNF k m N` whenever
`emb : Fin k → Fin m` is injective into `{i | s i = true}`. -/
theorem thrCNF_eval_thrExtAssign {k m N : Nat} (s : Fin m → Bool) (emb : Fin k → Fin m)
    (rest : Fin (cliqueN m N) → Bool)
    (hinj : Function.Injective emb) (hs : ∀ ℓ : Fin k, s (emb ℓ) = true) :
    (thrCNF k m N).eval (thrExtAssign s emb rest) = true := by
  rw [CNF.eval_eq_true_iff]
  intro C hC
  rw [Clause.eval_eq_true_iff]
  have has : ∀ i, thrExtAssign s emb rest (relSVar i) = s i := fun i => by
    simp [thrExtAssign]
  have hap : ∀ ℓ i, thrExtAssign s emb rest (relPVar ℓ i) = decide (emb ℓ = i) := fun ℓ i => by
    simp [thrExtAssign]
  have hay : ∀ ℓ j, thrExtAssign s emb rest (relYVar ℓ j) = decide (j.val ≤ (emb ℓ).val) :=
    fun ℓ j => by simp [thrExtAssign]
  rcases mem_thrCNF_iff.mp hC with
    ⟨ℓ, rfl⟩ | ⟨ℓ, i, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ, ℓ', i, hne, rfl⟩ | ⟨ℓ, i, rfl⟩
  · exact ⟨_, List.mem_cons_self, by simp [Lit.eval, hay]⟩
  · by_cases hi : i.val < (emb ℓ).val
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by simp [Lit.eval, hay, hi]⟩
    · by_cases heq : i.val = (emb ℓ).val
      · have hfi : emb ℓ = i := Fin.ext heq.symm
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, hap, hfi]⟩
      · have hgt : ¬ i.val ≤ (emb ℓ).val := by omega
        exact ⟨_, List.mem_cons_self, by simp [Lit.eval, hay, hgt]⟩
  · have hnot : ¬ m ≤ (emb ℓ).val := Nat.not_le_of_gt (emb ℓ).isLt
    exact ⟨_, List.mem_cons_self, by simp [Lit.eval, hay, hnot]⟩
  · by_cases h1 : emb ℓ = i
    · have h2 : emb ℓ' ≠ i := fun h => hne (hinj (h1.trans h.symm))
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, hap, h2]⟩
    · exact ⟨_, List.mem_cons_self, by simp [Lit.eval, hap, h1]⟩
  · by_cases h1 : emb ℓ = i
    · subst h1
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, has, hs ℓ]⟩
    · exact ⟨_, List.mem_cons_self, by simp [Lit.eval, hap, h1]⟩

/-- **`Observation 4.5 (2)`:** any selector vector `s` with at least `k` ones extends to an
assignment satisfying `thrCNF k m N`. -/
theorem thrCNF_satisfiable_of_card_ge {k m N : Nat} (s : Fin m → Bool)
    (hcard : k ≤ (Finset.univ.filter fun i : Fin m => s i = true).card)
    (rest : Fin (cliqueN m N) → Bool) :
    ∃ a : Assignment (relN k m N),
      (∀ i, a (relSVar i) = s i) ∧ (∀ u, a (relCliqueVar u) = rest u) ∧
      (thrCNF k m N).eval a = true := by
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcard
  let emb := D.orderEmbOfFin hDcard
  refine ⟨thrExtAssign s emb rest, fun i => by simp [thrExtAssign],
    fun u => by simp [thrExtAssign], thrCNF_eval_thrExtAssign s emb rest emb.injective fun ℓ => ?_⟩
  exact (Finset.mem_filter.mp (hDsub (D.orderEmbOfFin_mem hDcard ℓ))).2

/-- Finite set of `k`-element subsets of `Fin m` packaged as a `Fintype`. -/
abbrev SubsetFin (m k : Nat) : Type :=
  ↥(Finset.powersetCard k (Finset.univ : Finset (Fin m)))

/-- Cardinality of `SubsetFin m k` equals `Nat.choose m k`. -/
theorem card_subsetFin (m k : Nat) : Fintype.card (SubsetFin m k) = Nat.choose m k := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical negation clause `⋁_{ℓ ∈ Fin k} ¬s_{emb_D ℓ}` for `D : SubsetFin m k` (`(4.4)`). -/
def selNegClause (k m N : Nat) (D : SubsetFin m k) : Clause (relN k m N) :=
  let emb := D.1.orderEmbOfFin (Finset.mem_powersetCard.mp D.2).2
  List.ofFn fun ℓ : Fin k => ⟨relSVar (emb ℓ), false⟩

/-- Clause width of `selNegClause k m N D` is at most `k`. -/
theorem clauseWidth_selNegClause_le (k m N : Nat) (D : SubsetFin m k) :
    clauseWidth (selNegClause k m N D) ≤ k := by
  refine Nat.le_trans (length_dedupLits_le _) ?_
  simp [selNegClause]

private def substSelStepClause {k m N : Nat} (emb : Fin k ↪o Fin m) (inv : Fin k → Fin k)
    (t : Nat) : Clause (relN k m N) :=
  List.ofFn fun r : Fin k =>
    if r.val < t then ⟨relPVar (inv r) (emb r), false⟩ else ⟨relSVar (emb r), false⟩

/-- Convert a derived clause `selNegClause D` into a leaf clause over `¬p_{ℓ, f ℓ}` by resolving
`k` times against axioms `(4.3e)` in `2 * k` steps and width `≤ max 2 k`. -/
private theorem substSelToPVar {k m N : Nat} {cnf : CNF (relN k m N)}
    (h43e : ∀ (ℓ : Fin k) (i : Fin m), [⟨relPVar ℓ i, false⟩, ⟨relSVar i, true⟩] ∈ cnf)
    (D : SubsetFin m k) (f : Fin k → Fin m) (himg : ∀ i ∈ D.1, ∃ ℓ : Fin k, f ℓ = i)
    {d : DAGDerivation cnf} {baseW : Nat}
    (hdW : ∀ s ∈ d.steps, clauseWidth s.clause ≤ baseW)
    (idxD : Nat) (hidxD : d.clauses[idxD]? = some (selNegClause k m N D)) :
    ∃ dOut : DAGDerivation cnf,
      dOut.steps.length ≤ d.steps.length + 2 * k ∧
      (∀ (idx : Nat) (C : Clause (relN k m N)),
        d.clauses[idx]? = some C → dOut.clauses[idx]? = some C) ∧
      (∃ idxOut : Nat, ∃ C : Clause (relN k m N),
        dOut.clauses[idxOut]? = some C ∧
        ∀ l ∈ C, ∃ ℓ : Fin k, l = ⟨relPVar ℓ (f ℓ), false⟩) ∧
      (∀ s ∈ dOut.steps, clauseWidth s.clause ≤ max baseW (max 2 k)) := by
  let hDc : D.1.card = k := (Finset.mem_powersetCard.mp D.2).2
  let emb : Fin k ↪o Fin m := D.1.orderEmbOfFin hDc
  have hinv_ex : ∀ r : Fin k, ∃ ℓ : Fin k, f ℓ = emb r :=
    fun r => himg (emb r) (D.1.orderEmbOfFin_mem hDc r)
  let inv : Fin k → Fin k := fun r => Classical.choose (hinv_ex r)
  have hinv_spec : ∀ r : Fin k, f (inv r) = emb r :=
    fun r => Classical.choose_spec (hinv_ex r)
  have hloop : ∀ (t : Nat) (ht : t ≤ k),
      ∃ dCur : DAGDerivation cnf,
        dCur.steps.length ≤ d.steps.length + 2 * t ∧
        (∀ (idx : Nat) (C : Clause (relN k m N)),
          d.clauses[idx]? = some C → dCur.clauses[idx]? = some C) ∧
        (∃ idxCur : Nat, dCur.clauses[idxCur]? = some (substSelStepClause emb inv t)) ∧
        ∀ s ∈ dCur.steps, clauseWidth s.clause ≤ max baseW (max 2 k) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨d, by simp, (fun _ _ h => h), ⟨idxD, ?_⟩, fun s hs =>
          Nat.le_trans (hdW s hs) (Nat.le_max_left _ _)⟩
        simpa [substSelStepClause, selNegClause] using hidxD
    | succ t ih =>
        intro ht
        obtain ⟨dCur, hlen, hpres, ⟨idxCur, hidxCur⟩, hdCurW⟩ := ih (by omega)
        let r₀ : Fin k := ⟨t, ht⟩
        let i₀ : Fin m := emb r₀
        let ℓ₀ : Fin k := inv r₀
        let axC : Clause (relN k m N) := [⟨relPVar ℓ₀ i₀, false⟩, ⟨relSVar i₀, true⟩]
        have hax_val : (DAGResStep.axiomClause axC).isValid cnf dCur.clauses = true :=
          decide_eq_true (h43e ℓ₀ i₀)
        let d1 := dCur.pushStep (.axiomClause axC) hax_val
        let axIdx := dCur.steps.length
        have hax_idx : d1.clauses[axIdx]? = some axC := dCur.getElem?_pushStep_new _ hax_val
        have hcur_idx : d1.clauses[idxCur]? = some (substSelStepClause emb inv t) :=
          dCur.getElem?_pushStep_old _ hax_val hidxCur
        let nextC : Clause (relN k m N) := substSelStepClause emb inv (t + 1)
        have hres_val : (DAGResStep.resolve (relSVar i₀) axIdx idxCur nextC).isValid cnf d1.clauses =
            true := by
          simp only [DAGResStep.isValid, hax_idx, hcur_idx, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩, fun lt hlt => ?_⟩,
            fun lt hlt => ?_⟩
          · refine List.mem_ofFn.mpr ⟨r₀, ?_⟩
            have hnot : ¬ r₀.val < t := by dsimp [r₀]; omega
            simp [hnot, i₀]
          · rcases List.mem_cons.mp hlt with rfl | h2
            · refine Or.inr (List.mem_ofFn.mpr ⟨r₀, ?_⟩)
              have hlt' : r₀.val < t + 1 := by dsimp [r₀]; omega
              simp [hlt', ℓ₀, i₀]
            · rcases List.mem_singleton.mp h2 with rfl
              exact Or.inl rfl
          · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hlt
            by_cases hr0 : r = r₀
            · subst hr0
              have hnot : ¬ r₀.val < t := by dsimp [r₀]; omega
              left; simp [hnot, i₀]
            · have hne : r.val ≠ t := fun e => hr0 (Fin.ext e)
              have heqv : r.val < t ↔ r.val < t + 1 := by omega
              right
              refine List.mem_ofFn.mpr ⟨r, ?_⟩
              by_cases hrt : r.val < t
              · have hrt' : r.val < t + 1 := heqv.mp hrt
                simp [hrt, hrt']
              · have hrt' : ¬ r.val < t + 1 := fun h => hrt (heqv.mpr h)
                simp [hrt, hrt']
        let d2 := d1.pushStep (.resolve (relSVar i₀) axIdx idxCur nextC) hres_val
        refine ⟨d2, ?_, fun idx C hidx => ?_, ⟨d1.steps.length, d1.getElem?_pushStep_new _ hres_val⟩,
          fun s hs => ?_⟩
        · simp only [d2, d1, DAGDerivation.pushStep, List.length_append, List.length_singleton]
          omega
        · exact d1.getElem?_pushStep_old _ hres_val (dCur.getElem?_pushStep_old _ hax_val (hpres idx C hidx))
        · simp only [d2, d1, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
          rcases hs with (hs_old | rfl) | rfl
          · exact hdCurW s hs_old
          · have hw : clauseWidth axC ≤ 2 :=
              Nat.le_trans (length_dedupLits_le _) (by simp [axC])
            exact Nat.le_trans hw (Nat.le_trans (Nat.le_max_left 2 k) (Nat.le_max_right baseW _))
          · have hw : clauseWidth nextC ≤ k :=
              Nat.le_trans (length_dedupLits_le _) (by simp [nextC, substSelStepClause])
            exact Nat.le_trans hw (Nat.le_trans (Nat.le_max_right 2 k) (Nat.le_max_right baseW _))
  obtain ⟨dOut, hlen, hpres, ⟨idxOut, hidxOut⟩, hdOutW⟩ := hloop k (Nat.le_refl k)
  refine ⟨dOut, hlen, hpres, ⟨idxOut, substSelStepClause emb inv k, hidxOut, fun l hl => ?_⟩, hdOutW⟩
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
  simp only [r.isLt, ↓reduceIte]
  exact ⟨inv r, by rw [hinv_spec r]⟩

/-- **`Observation 4.5 (3)` (`thrCNF_resolve_subsets`):** given any CNF containing `thrCNF k m N`
and a derivation `d₀` already containing `selNegClause D` for every `k`-subset `D`, derives `[]`
in width `max (max baseW (max 2 k)) (max 3 (k + 1))` and at most `(10 * k + 2) * m ^ k` new steps. -/
theorem thrCNF_resolve_subsets {k m N baseW : Nat} {cnf : CNF (relN k m N)}
    (hm : 1 ≤ m) (hthr : ∀ C ∈ thrCNF k m N, C ∈ cnf)
    (d₀ : DAGDerivation cnf) (hd₀W : ∀ s ∈ d₀.steps, clauseWidth s.clause ≤ baseW)
    (hsub : ∀ D : SubsetFin m k, ∃ idx : Nat, d₀.clauses[idx]? = some (selNegClause k m N D)) :
    ∃ π : DAGResProof cnf,
      π.size ≤ d₀.steps.length + (10 * k + 2) * m ^ k ∧
      π.width ≤ max (max baseW (max 2 k)) (max 3 (k + 1)) := by
  have h43e : ∀ (ℓ : Fin k) (i : Fin m), [⟨relPVar ℓ i, false⟩, ⟨relSVar i, true⟩] ∈ cnf :=
    fun ℓ i => hthr _ (mem_thrCNF_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, i, rfl⟩)))))
  have h43d : ∀ (ℓ ℓ' : Fin k) (i : Fin m), ℓ ≠ ℓ' →
      [⟨relPVar ℓ i, false⟩, ⟨relPVar ℓ' i, false⟩] ∈ cnf := fun ℓ ℓ' i hne =>
    hthr _ (mem_thrCNF_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, ℓ', i, hne, rfl⟩)))))
  let allFuncs : List (Fin k → Fin m) := (Finset.univ : Finset (Fin k → Fin m)).toList
  have hfs_len : allFuncs.length = m ^ k := by
    simp [allFuncs, Finset.length_toList, Fintype.card_fin]
  have hphase2 : ∀ (fs : List (Fin k → Fin m)),
      ∃ d : DAGDerivation cnf,
        d.steps.length ≤ d₀.steps.length + (2 * k + 1) * fs.length ∧
        (∀ (idx : Nat) (C : Clause (relN k m N)),
          d₀.clauses[idx]? = some C → d.clauses[idx]? = some C) ∧
        (∀ f ∈ fs, ∃ (idx : Nat) (C : Clause (relN k m N)), d.clauses[idx]? = some C ∧
          ∀ l ∈ C, ∃ ℓ : Fin k, l = ⟨relPVar ℓ (f ℓ), false⟩) ∧
        (∀ s ∈ d.steps, clauseWidth s.clause ≤ max baseW (max 2 k)) := by
    intro fs
    induction fs with
    | nil =>
        refine ⟨d₀, by simp, (fun _ _ h => h), (fun _ h => nomatch h), fun s hs =>
          Nat.le_trans (hd₀W s hs) (Nat.le_max_left _ _)⟩
    | cons f rest ih =>
        obtain ⟨d, hlen, hpres, hrest, hdW⟩ := ih
        by_cases hinj : Function.Injective f
        · let Dset : Finset (Fin m) := Finset.image f Finset.univ
          have hDcard : Dset.card = k := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          let D : SubsetFin m k := ⟨Dset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩⟩
          obtain ⟨idx0, hidx0⟩ := hsub D
          have hidx0' : d.clauses[idx0]? = some (selNegClause k m N D) := hpres idx0 _ hidx0
          have himg : ∀ i ∈ D.1, ∃ ℓ : Fin k, f ℓ = i := by
            intro i hi
            obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hi
            exact ⟨ℓ, rfl⟩
          obtain ⟨dOut, hdOut_len, hdOut_pres, ⟨idxOut, C, hCidx, hCsub⟩, hdOutW⟩ :=
            substSelToPVar h43e D f himg hdW idx0 hidx0'
          refine ⟨dOut, ?_, fun idx C₀ h => hdOut_pres idx C₀ (hpres idx C₀ h), ?_, fun s hs => ?_⟩
          · simp only [List.length_cons, Nat.mul_succ]
            omega
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact ⟨idxOut, C, hCidx, hCsub⟩
            · obtain ⟨idx', C', hCidx', hCsub'⟩ := hrest g hgr
              exact ⟨idx', C', hdOut_pres idx' C' hCidx', hCsub'⟩
          · have hmax : max (max baseW (max 2 k)) (max 2 k) = max baseW (max 2 k) := by omega
            exact Nat.le_trans (hdOutW s hs) (Nat.le_of_eq hmax)
        · have hex_col : ∃ ℓ₁ ℓ₂ : Fin k, ℓ₁ ≠ ℓ₂ ∧ f ℓ₁ = f ℓ₂ := by
            by_contra hno; push Not at hno
            exact hinj fun ℓ₁ ℓ₂ heq => by by_contra hne; exact hno ℓ₁ ℓ₂ hne heq
          rcases hex_col with ⟨ℓ₁, ℓ₂, hne, hfeq⟩
          let axC : Clause (relN k m N) := [⟨relPVar ℓ₁ (f ℓ₁), false⟩, ⟨relPVar ℓ₂ (f ℓ₁), false⟩]
          have hax_val : (DAGResStep.axiomClause axC).isValid cnf d.clauses = true :=
            decide_eq_true (h43d ℓ₁ ℓ₂ (f ℓ₁) hne)
          let dOut := d.pushStep (.axiomClause axC) hax_val
          refine ⟨dOut, ?_, fun idx C₀ h => d.getElem?_pushStep_old _ hax_val (hpres idx C₀ h), ?_,
            fun s hs => ?_⟩
          · simp only [dOut, DAGDerivation.pushStep, List.length_append, List.length_cons,
              List.length_nil, Nat.mul_succ]
            omega
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hgr
            · refine ⟨d.steps.length, axC, d.getElem?_pushStep_new _ hax_val, fun l hl => ?_⟩
              rcases List.mem_cons.mp hl with rfl | hl2
              · exact ⟨ℓ₁, rfl⟩
              · rcases List.mem_singleton.mp hl2 with rfl
                exact ⟨ℓ₂, by rw [hfeq]⟩
            · obtain ⟨idx', C', hCidx', hCsub'⟩ := hrest g hgr
              exact ⟨idx', C', d.getElem?_pushStep_old _ hax_val hCidx', hCsub'⟩
          · simp only [dOut, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
            rcases hs with hs_old | rfl
            · exact hdW s hs_old
            · have hw : clauseWidth axC ≤ 2 :=
                Nat.le_trans (length_dedupLits_le _) (by simp [axC])
              exact Nat.le_trans hw (Nat.le_trans (Nat.le_max_left 2 k) (Nat.le_max_right baseW _))
  obtain ⟨d1, hd1_len, _, hd1_leaf, hd1W⟩ := hphase2 allFuncs
  have hleaf_ex : ∀ f : Fin k → Fin m,
      ∃ idx : Nat, ∃ C : Clause (relN k m N),
        d1.clauses[idx]? = some C ∧ ∀ l ∈ C, ∃ ℓ : Fin k, l = ⟨relPVar ℓ (f ℓ), false⟩ :=
    fun f => hd1_leaf f (Finset.mem_toList.mpr (Finset.mem_univ f))
  let leafIdx : (Fin k → Fin m) → Nat := fun f => Classical.choose (hleaf_ex f)
  have hleaf : ∀ f : Fin k → Fin m,
      ∃ C, d1.clauses[leafIdx f]? = some C ∧ ∀ l ∈ C, ∃ ℓ : Fin k, l = ⟨relPVar ℓ (f ℓ), false⟩ :=
    fun f => Classical.choose_spec (hleaf_ex f)
  have hy0 : ∀ ℓ : Fin k, [⟨relYVar (N := N) ℓ ⟨0, Nat.zero_lt_succ _⟩, true⟩] ∈ cnf :=
    fun ℓ => hthr _ (mem_thrCNF_iff.mpr (Or.inl ⟨ℓ, rfl⟩))
  have hychain : ∀ (ℓ : Fin k) (i : Fin m),
      [⟨relYVar (N := N) ℓ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false⟩,
       ⟨relPVar ℓ i, true⟩,
       ⟨relYVar ℓ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, true⟩] ∈ cnf :=
    fun ℓ i => hthr _ (mem_thrCNF_iff.mpr (Or.inr (Or.inl ⟨ℓ, i, rfl⟩)))
  have hym : ∀ ℓ : Fin k, [⟨relYVar (N := N) ℓ ⟨m, Nat.lt_succ_self _⟩, false⟩] ∈ cnf :=
    fun ℓ => hthr _ (mem_thrCNF_iff.mpr (Or.inr (Or.inr (Or.inl ⟨ℓ, rfl⟩))))
  obtain ⟨dOut, hdOut_len, ⟨hne, hlast⟩, hdOutW⟩ :=
    chainLemma27DAG (baseW := max baseW (max 2 k)) k (fun _ => m) (fun _ => hm)
      relYVar relPVar hy0 hychain hym d1 leafIdx hleaf hd1W
  refine ⟨⟨dOut.steps, dOut.valid, hne, hlast⟩, ?_, ?_⟩
  · have hprod : ((List.finRange k).map fun _ : Fin k => m).prod = m ^ k := by
      simp [List.map_const', List.prod_replicate]
    have hadd_mk : (2 * k + 1) * m ^ k + (8 * k + 1) * m ^ k = (10 * k + 2) * m ^ k := by ring
    rw [hprod] at hdOut_len
    rw [hfs_len] at hd1_len
    dsimp only [DAGResProof.size]
    omega
  · exact dagStepsWidth_le_of_all hdOutW

/-! ## Section 2: Relativized `k-Clique` Formula (`Definition 4.6`) & `Proposition 4.7` -/

/-- Selectable non-edge clauses: `¬s_i ∨ ¬s_{i'} ∨ ¬x_{i, u} ∨ ¬x_{i', v}` (`i ≠ i'`). -/
def relNonEdgeClauses (k m : Nat) (G : CliqueGraph) : CNF (relN k m G.numV) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange m).flatMap fun i' =>
      if i = i' then []
      else (List.finRange G.numV).flatMap fun u =>
        (List.finRange G.numV).flatMap fun v =>
          if G.adj u v = false then
            [[⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
              ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]]
          else []

/-- Selectable uniqueness clauses: `¬s_i ∨ ¬x_{i, u} ∨ ¬x_{i, v}` (`u ≠ v`). -/
def relUniqueClauses (k m : Nat) (G : CliqueGraph) : CNF (relN k m G.numV) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange G.numV).flatMap fun u =>
      (List.finRange G.numV).flatMap fun v =>
        if u = v then []
        else [[⟨relSVar i, false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i v, false⟩]]

/-- Selectable chain clauses guarding `(3.1c)`–`(3.1e)` with `¬s_i`. -/
def relChainClauses (k m : Nat) (G : CliqueGraph) : CNF (relN k m G.numV) :=
  (List.finRange m).map (fun i =>
    [⟨relSVar i, false⟩, ⟨relZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩]) ++
  ((List.finRange m).flatMap fun i =>
    (List.finRange G.numV).map fun j =>
      [⟨relSVar i, false⟩,
       ⟨relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
       ⟨relXVar i j, true⟩,
       ⟨relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]) ++
  (List.finRange m).map (fun i =>
    [⟨relSVar i, false⟩, ⟨relZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩])

/-- All selectable `m-Clique(G)` clauses guarded by domain selectors `¬s_i`. -/
def relCliqueClauses (k m : Nat) (G : CliqueGraph) : CNF (relN k m G.numV) :=
  relNonEdgeClauses k m G ++ relUniqueClauses k m G ++ relChainClauses k m G

/-- **Definition 4.6 (`relativizeCliqueCNF k m G`):** `k`-relativization of `m-Clique(G)`,
combining `thrCNF k m G.numV` with selectable clauses `relCliqueClauses k m G`. -/
def relativizeCliqueCNF (k m : Nat) (G : CliqueGraph) : CNF (relN k m G.numV) :=
  thrCNF k m G.numV ++ relCliqueClauses k m G

/-- Membership in `relNonEdgeClauses k m G`. -/
theorem mem_relNonEdgeClauses_iff {k m : Nat} {G : CliqueGraph}
    {C : Clause (relN k m G.numV)} :
    C ∈ relNonEdgeClauses k m G ↔
      ∃ (i i' : Fin m) (u v : Fin G.numV), i ≠ i' ∧ G.adj u v = false ∧
        C = [⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
             ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩] := by
  unfold relNonEdgeClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, i', h⟩
    split_ifs at h with hii
    · cases h
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h
      rcases h with ⟨u, v, huv⟩
      split_ifs at huv with hadj
      · rcases List.mem_singleton.mp huv with rfl
        exact ⟨i, i', u, v, hii, hadj, rfl⟩
      · cases huv
  · rintro ⟨i, i', u, v, hii, hadj, rfl⟩
    exact ⟨i, i', by simp [hii]; exact ⟨u, v, hadj, rfl, rfl⟩⟩

/-- Membership in `relUniqueClauses k m G`. -/
theorem mem_relUniqueClauses_iff {k m : Nat} {G : CliqueGraph}
    {C : Clause (relN k m G.numV)} :
    C ∈ relUniqueClauses k m G ↔
      ∃ (i : Fin m) (u v : Fin G.numV), u ≠ v ∧
        C = [⟨relSVar i, false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i v, false⟩] := by
  unfold relUniqueClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, u, v, h⟩
    split_ifs at h with huv
    · cases h
    · rcases List.mem_singleton.mp h with rfl
      exact ⟨i, u, v, huv, rfl⟩
  · rintro ⟨i, u, v, huv, rfl⟩
    exact ⟨i, u, v, by simp [huv]⟩

/-- Membership in `relChainClauses k m G`. -/
theorem mem_relChainClauses_iff {k m : Nat} {G : CliqueGraph}
    {C : Clause (relN k m G.numV)} :
    C ∈ relChainClauses k m G ↔
      (∃ i : Fin m, C = [⟨relSVar i, false⟩, ⟨relZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩]) ∨
      (∃ (i : Fin m) (j : Fin G.numV),
        C = [⟨relSVar i, false⟩,
             ⟨relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
             ⟨relXVar i j, true⟩,
             ⟨relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]) ∨
      (∃ i : Fin m, C = [⟨relSVar i, false⟩, ⟨relZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩]) := by
  unfold relChainClauses
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

/-- `relativizeCliqueCNF k m G` is a `4`-CNF (`cnfWidth ≤ 4`). -/
theorem relativizeCliqueCNF_width_le_four (k m : Nat) (G : CliqueGraph) :
    cnfWidth (relativizeCliqueCNF k m G) ≤ 4 := by
  apply cnfWidth_le_of_all
  intro C hC
  simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append] at hC
  rcases hC with hthr | ((h1 | h2) | h3)
  · exact Nat.le_trans (clauseWidth_le_cnfWidth hthr)
      (Nat.le_trans (thrCNF_width_le_three k m G.numV) (by omega))
  · refine Nat.le_trans (length_dedupLits_le C) ?_
    obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_relNonEdgeClauses_iff.mp h1
    simp
  · refine Nat.le_trans (length_dedupLits_le C) ?_
    obtain ⟨_, _, _, _, rfl⟩ := mem_relUniqueClauses_iff.mp h2
    simp
  · refine Nat.le_trans (length_dedupLits_le C) ?_
    rcases mem_relChainClauses_iff.mp h3 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- Exact polynomial size bound (`O((k^2 + N^2) * m^2)`) on `relativizeCliqueCNF k m G`, yielding
`O(k^2 * m^2)` clauses (`[TR15-E3]`) when `G.numV = O(k)` and `O(k * m)` variables. -/
theorem relativizeCliqueCNF_size_bounds (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (G : CliqueGraph) (_hN : 1 ≤ G.numV) :
    relN k m G.numV ≤ 5 * k * m + 2 * G.numV * m ∧
    (relativizeCliqueCNF k m G).length ≤ (7 * k * k + 3 * G.numV * G.numV) * m * m := by
  constructor
  · unfold relN thrN cliqueN
    have hk_le_km : k ≤ k * m := Nat.le_mul_of_pos_right k hm
    have hm_le_km : m ≤ k * m := Nat.le_mul_of_pos_left m hk
    have heq1 : k * (2 * m + 1) = 2 * (k * m) + k := by ring
    have heq2 : m * (2 * G.numV + 1) = 2 * (G.numV * m) + m := by ring
    have heq3 : 5 * k * m = 5 * (k * m) := by ring
    have heq4 : 2 * G.numV * m = 2 * (G.numV * m) := by ring
    omega
  · have hthr := thrCNF_length_le k m G.numV
    have hne : (relNonEdgeClauses k m G).length ≤ m * m * G.numV * G.numV := by
      unfold relNonEdgeClauses
      have h1 := flatMap_length_le_bound (List.finRange m)
        (fun i => (List.finRange m).flatMap fun i' =>
          if i = i' then [] else (List.finRange G.numV).flatMap fun u =>
            (List.finRange G.numV).flatMap fun v =>
              if G.adj u v = false then
                ([[⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
                  ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]] : CNF (relN k m G.numV))
              else [])
        (m * (G.numV * G.numV)) (fun i _ => by
          have h2 := flatMap_length_le_bound (List.finRange m)
            (fun i' => if i = i' then [] else (List.finRange G.numV).flatMap fun u =>
              (List.finRange G.numV).flatMap fun v =>
                if G.adj u v = false then
                  ([[⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
                    ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]] : CNF (relN k m G.numV))
                else [])
            (G.numV * G.numV) (fun i' _ => by
              split_ifs
              · simp
              · have h3 := flatMap_length_le_bound (List.finRange G.numV)
                  (fun u => (List.finRange G.numV).flatMap fun v =>
                    if G.adj u v = false then
                      ([[⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
                        ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]] : CNF (relN k m G.numV))
                    else [])
                  G.numV (fun u _ => by
                    have h4 := flatMap_length_le_bound (List.finRange G.numV)
                      (fun v => if G.adj u v = false then
                        ([[⟨relSVar i, false⟩, ⟨relSVar i', false⟩,
                          ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]] : CNF (relN k m G.numV))
                        else [])
                      1 (fun v _ => by split_ifs <;> simp)
                    simpa [List.length_finRange] using h4)
                simpa [List.length_finRange] using h3)
          simpa [List.length_finRange] using h2)
      simp only [List.length_finRange] at h1
      nlinarith
    have hun : (relUniqueClauses k m G).length ≤ m * G.numV * G.numV := by
      unfold relUniqueClauses
      have h1 := flatMap_length_le_bound (List.finRange m)
        (fun i => (List.finRange G.numV).flatMap fun u =>
          (List.finRange G.numV).flatMap fun v =>
            if u = v then []
            else ([[⟨relSVar i, false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i v, false⟩]] :
              CNF (relN k m G.numV)))
        (G.numV * G.numV) (fun i _ => by
          have h2 := flatMap_length_le_bound (List.finRange G.numV)
            (fun u => (List.finRange G.numV).flatMap fun v =>
              if u = v then []
              else ([[⟨relSVar i, false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i v, false⟩]] :
                CNF (relN k m G.numV)))
            G.numV (fun u _ => by
              have h3 := flatMap_length_le_bound (List.finRange G.numV)
                (fun v => if u = v then []
                  else ([[⟨relSVar i, false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i v, false⟩]] :
                    CNF (relN k m G.numV)))
                1 (fun v _ => by split_ifs <;> simp)
              simpa [List.length_finRange] using h3)
          simpa [List.length_finRange] using h2)
      simp only [List.length_finRange] at h1
      nlinarith
    have hch : (relChainClauses k m G).length ≤ 2 * m + m * G.numV := by
      unfold relChainClauses
      simp only [List.length_append, List.length_map, List.length_finRange]
      have h1 := flatMap_length_le_bound (List.finRange m)
        (fun i => (List.finRange G.numV).map fun j =>
          ([⟨relSVar (k := k) i, false⟩,
            ⟨relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
            ⟨relXVar i j, true⟩,
            ⟨relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] :
              Clause (relN k m G.numV))) G.numV (fun _ _ => by simp)
      simp only [List.length_finRange] at h1
      omega
    have hrel_len : (relativizeCliqueCNF k m G).length =
        (thrCNF k m G.numV).length + (relNonEdgeClauses k m G).length +
          (relUniqueClauses k m G).length + (relChainClauses k m G).length := by
      simp [relativizeCliqueCNF, relCliqueClauses, List.length_append, Nat.add_assoc]
    rw [hrel_len]
    have hmk : 1 ≤ k * m := Nat.mul_pos hk hm
    have hk_le_kkm : k ≤ k * k * m * m := by
      calc k = k * 1 := by ring
        _ ≤ k * (k * (m * m)) := Nat.mul_le_mul_left k (Nat.mul_pos hk (Nat.mul_pos hm hm))
        _ = k * k * m * m := by ring
    have hm_le_kkm : m ≤ k * k * m * m := by
      calc m = 1 * m := by ring
        _ ≤ (k * k * m) * m := Nat.mul_le_mul_right m (Nat.mul_pos (Nat.mul_pos hk hk) hm)
        _ = k * k * m * m := by ring
    have hkm_le_kkm : k * m ≤ k * k * m * m := by nlinarith
    have hkkm_le_kkm : k * k * m ≤ k * k * m * m := by nlinarith
    have h5 : m * G.numV ≤ G.numV * G.numV * m * m := by
      calc m * G.numV = (1 * m) * (1 * G.numV) := by ring
        _ ≤ (m * G.numV) * (1 * G.numV) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = G.numV * G.numV * m := by ring
        _ ≤ G.numV * G.numV * m * m := Nat.le_mul_of_pos_right _ hm
    have h6 : m * G.numV * G.numV ≤ G.numV * G.numV * m * m := by
      calc m * G.numV * G.numV = (G.numV * G.numV) * m := by ring
        _ ≤ (G.numV * G.numV) * (m * m) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m hm)
        _ = G.numV * G.numV * m * m := by ring
    have h7 : m * m * G.numV * G.numV = G.numV * G.numV * m * m := by ring
    nlinarith

private theorem clauseWidth_map_le {n₁ n₂ : Nat} (ι : Fin n₁ → Fin n₂) (C : Clause n₁) :
    clauseWidth (C.map fun l => (⟨ι l.var, l.sign⟩ : Lit n₂)) ≤ clauseWidth C := by
  have hsub : ∀ lt ∈ dedupLits (C.map fun l => (⟨ι l.var, l.sign⟩ : Lit n₂)),
      lt ∈ (dedupLits C).map fun l => (⟨ι l.var, l.sign⟩ : Lit n₂) := by
    intro lt hlt
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hlt)
    exact List.mem_map.mpr ⟨l₀, mem_dedupLits.mpr hl₀, rfl⟩
  have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
  simp only [List.length_map] at hle
  exact hle

/-- Rename variables of a `DAGResStep` along `ι : Fin n₁ → Fin n₂`. -/
def mapDAGResStep {n₁ n₂ : Nat} (ι : Fin n₁ → Fin n₂) : DAGResStep n₁ → DAGResStep n₂
  | .axiomClause c => .axiomClause (c.map fun l => ⟨ι l.var, l.sign⟩)
  | .weaken idx c => .weaken idx (c.map fun l => ⟨ι l.var, l.sign⟩)
  | .resolve v iL iR c => .resolve (ι v) iL iR (c.map fun l => ⟨ι l.var, l.sign⟩)

/-- Mapped clause coincides with `c.map`. -/
@[simp] theorem mapDAGResStep_clause {n₁ n₂ : Nat} (ι : Fin n₁ → Fin n₂) (s : DAGResStep n₁) :
    (mapDAGResStep ι s).clause = s.clause.map fun l => ⟨ι l.var, l.sign⟩ := by
  cases s <;> rfl

/-- Lift any `DAGResProof cnf₁` along an arbitrary variable map `ι : Fin n₁ → Fin n₂`
preserving size and not increasing width. -/
theorem mapDAGResProof {n₁ n₂ : Nat} {cnf₁ : CNF n₁} {cnf₂ : CNF n₂}
    (ι : Fin n₁ → Fin n₂)
    (hmap : ∀ C ∈ cnf₁, C.map (fun l => ⟨ι l.var, l.sign⟩) ∈ cnf₂)
    (π : DAGResProof cnf₁) :
    ∃ π' : DAGResProof cnf₂, π'.size = π.size ∧ π'.width ≤ π.width := by
  let f : Lit n₁ → Lit n₂ := fun l => ⟨ι l.var, l.sign⟩
  have hstep : ∀ (ss : List (DAGResStep n₁)) (prev : List (Clause n₁)),
      dagStepsValid cnf₁ prev ss = true →
      dagStepsValid cnf₂ (prev.map fun c => c.map f) (ss.map (mapDAGResStep ι)) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · cases s with
          | axiomClause c =>
              exact decide_eq_true (hmap c (of_decide_eq_true hv.1))
          | weaken idx c =>
              have hv1 := hv.1
              dsimp only [DAGResStep.isValid] at hv1
              rcases hget : prev[idx]? with _ | c₀
              · rw [hget] at hv1; cases hv1
              · rw [hget] at hv1
                simp only [mapDAGResStep, DAGResStep.isValid, List.getElem?_map, hget,
                  Option.map_some, List.all_eq_true, decide_eq_true_eq]
                intro lt hlt_m
                obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlt_m
                rw [List.all_eq_true] at hv1
                exact List.mem_map.mpr ⟨l₀, of_decide_eq_true (hv1 l₀ hl₀), rfl⟩
          | resolve v iL iR c =>
              have hv1 := hv.1
              dsimp only [DAGResStep.isValid] at hv1
              rcases hL : prev[iL]? with _ | cL
              · rw [hL] at hv1; cases hv1
              · rcases hR : prev[iR]? with _ | cR
                · rw [hL, hR] at hv1; cases hv1
                · rw [hL, hR] at hv1
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hv1
                  simp only [mapDAGResStep, DAGResStep.isValid, List.getElem?_map, hL, hR,
                    Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true]
                  refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hv1.1.1.1, rfl⟩,
                    List.mem_map.mpr ⟨⟨v, false⟩, hv1.1.1.2, rfl⟩⟩, fun lt hlt => ?_⟩,
                    fun lt hlt => ?_⟩
                  · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlt
                    rcases hv1.1.2 l₀ hl₀ with rfl | hinc
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_map.mpr ⟨l₀, hinc, rfl⟩)
                  · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlt
                    rcases hv1.2 l₀ hl₀ with rfl | hinc
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_map.mpr ⟨l₀, hinc, rfl⟩)
        · have ih' := ih (prev ++ [s.clause]) hv.2
          simpa [List.map_append, mapDAGResStep_clause, f] using ih'
  have hval : dagStepsValid cnf₂ [] (π.steps.map (mapDAGResStep ι)) = true :=
    hstep π.steps [] π.valid
  have hne : π.steps.map (mapDAGResStep ι) ≠ [] := by
    simp [π.nonempty]
  have hlast : ((π.steps.map (mapDAGResStep ι)).getLast hne).clause = [] := by
    rw [List.getLast_map, mapDAGResStep_clause, π.last_nil]; rfl
  refine ⟨⟨π.steps.map (mapDAGResStep ι), hval, hne, hlast⟩, by simp [DAGResProof.size], ?_⟩
  apply dagStepsWidth_le_of_all
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  rw [mapDAGResStep_clause]
  exact Nat.le_trans (clauseWidth_map_le ι s₀.clause) (clauseWidth_le_dagStepsWidth hs₀)

/-- **Proposition 4.7 (`relativizeClique_dagRes_ub`):** any `DAGResProof` of `cliqueCNF k G`
of width `w` and size `S` lifts to a `DAGResProof` of `relativizeCliqueCNF k m G` of width at
most `max (max (w + k) (max 2 k)) (max 3 (k + 1))` and size at most
`2 * S * Nat.choose m k + (10 * k + 2) * m ^ k`. -/
theorem relativizeClique_dagRes_ub {k m : Nat} (hm : 1 ≤ m) {G : CliqueGraph}
    (π : DAGResProof (cliqueCNF k G)) :
    ∃ π' : DAGResProof (relativizeCliqueCNF k m G),
      π'.width ≤ max (max (π.width + k) (max 2 k)) (max 3 (k + 1)) ∧
      π'.size ≤ 2 * π.size * Nat.choose m k + (10 * k + 2) * m ^ k := by
  let Ds : List (SubsetFin m k) := (Finset.univ : Finset (SubsetFin m k)).toList
  have hDs_len : Ds.length = Nat.choose m k := by
    simp [Ds, Finset.length_toList]
  let liftLit (emb : Fin k ↪o Fin m) (l : Lit (cliqueN k G.numV)) : Lit (relN k m G.numV) :=
    ⟨relCliqueVar (cliqueVar (emb (cliqueVarBlock l.var)) (cliqueVarOffset l.var)), l.sign⟩
  have hlift_D : ∀ D : SubsetFin m k,
      ∃ steps : List (DAGResStep (relN k m G.numV)),
        dagStepsValid (relativizeCliqueCNF k m G) [] steps = true ∧
        ∃ hne : steps ≠ [], (steps.getLast hne).clause = selNegClause k m G.numV D ∧
        steps.length = 2 * π.size ∧
        dagStepsWidth steps ≤ π.width + k := by
    intro D
    let hDc : D.1.card = k := (Finset.mem_powersetCard.mp D.2).2
    let emb : Fin k ↪o Fin m := D.1.orderEmbOfFin hDc
    let ι : Fin (cliqueN k G.numV) → Fin (relN k m G.numV) :=
      fun v => relCliqueVar (cliqueVar (emb (cliqueVarBlock v)) (cliqueVarOffset v))
    let mappedCNF : CNF (relN k m G.numV) :=
      (cliqueCNF k G).map (fun C => C.map fun l => ⟨ι l.var, l.sign⟩)
    obtain ⟨π_emb, hsz_emb, hw_emb⟩ :=
      mapDAGResProof (cnf₂ := mappedCNF) ι (fun C hC => List.mem_map.mpr ⟨C, hC, rfl⟩) π
    have hιX : ∀ ℓ u, ι (cliqueXVar ℓ u) = relXVar (emb ℓ) u := fun ℓ u => by
      simp [ι, relXVar, cliqueXVar]
    have hιZ : ∀ ℓ j, ι (cliqueZVar ℓ j) = relZVar (emb ℓ) j := fun ℓ j => by
      simp [ι, relZVar, cliqueZVar]
    have hsub : ∀ C ∈ mappedCNF, ∃ C₀ ∈ relativizeCliqueCNF k m G,
        ∀ l ∈ C₀, l ∈ C ∨ l ∈ selNegClause k m G.numV D := by
      intro C hC
      obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC
      have hsel_mem : ∀ ℓ : Fin k,
          (⟨relSVar (emb ℓ), false⟩ : Lit (relN k m G.numV)) ∈ selNegClause k m G.numV D :=
        fun ℓ => List.mem_ofFn.mpr ⟨ℓ, rfl⟩
      simp only [cliqueCNF, List.mem_append] at hC₁
      rcases hC₁ with (h1 | h2) | h3
      · obtain ⟨ℓ, ℓ', u, v, hne, hadj, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp h1
        have hemb_ne : emb ℓ ≠ emb ℓ' := fun e => hne (emb.injective e)
        refine ⟨[⟨relSVar (emb ℓ), false⟩, ⟨relSVar (emb ℓ'), false⟩,
            ⟨relXVar (emb ℓ) u, false⟩, ⟨relXVar (emb ℓ') v, false⟩], ?_, ?_⟩
        · simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append]
          exact Or.inr (Or.inl (Or.inl (mem_relNonEdgeClauses_iff.mpr
            ⟨emb ℓ, emb ℓ', u, v, hemb_ne, hadj, rfl⟩)))
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | h_a
          · exact Or.inr (hsel_mem ℓ)
          · rcases List.mem_cons.mp h_a with rfl | h_b
            · exact Or.inr (hsel_mem ℓ')
            · rcases List.mem_cons.mp h_b with rfl | h_c
              · exact Or.inl (by simp [hιX])
              · rcases List.mem_singleton.mp h_c with rfl
                exact Or.inl (by simp [hιX])
      · obtain ⟨ℓ, u, v, huv, rfl⟩ := mem_cliqueUniqueClauses_iff.mp h2
        refine ⟨[⟨relSVar (emb ℓ), false⟩,
            ⟨relXVar (emb ℓ) u, false⟩, ⟨relXVar (emb ℓ) v, false⟩], ?_, ?_⟩
        · simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append]
          exact Or.inr (Or.inl (Or.inr (mem_relUniqueClauses_iff.mpr ⟨emb ℓ, u, v, huv, rfl⟩)))
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | h_a
          · exact Or.inr (hsel_mem ℓ)
          · rcases List.mem_cons.mp h_a with rfl | h_b
            · exact Or.inl (by simp [hιX])
            · rcases List.mem_singleton.mp h_b with rfl
              exact Or.inl (by simp [hιX])
      · rcases mem_cliqueChainClauses_iff.mp h3 with ⟨ℓ, rfl⟩ | ⟨ℓ, j, rfl⟩ | ⟨ℓ, rfl⟩
        · refine ⟨[⟨relSVar (emb ℓ), false⟩,
              ⟨relZVar (emb ℓ) ⟨0, Nat.zero_lt_succ _⟩, true⟩], ?_, ?_⟩
          · simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append]
            exact Or.inr (Or.inr (mem_relChainClauses_iff.mpr (Or.inl ⟨emb ℓ, rfl⟩)))
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | h_a
            · exact Or.inr (hsel_mem ℓ)
            · rcases List.mem_singleton.mp h_a with rfl
              exact Or.inl (by simp [hιZ])
        · refine ⟨[⟨relSVar (emb ℓ), false⟩,
              ⟨relZVar (emb ℓ) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
              ⟨relXVar (emb ℓ) j, true⟩,
              ⟨relZVar (emb ℓ) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩], ?_, ?_⟩
          · simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append]
            exact Or.inr (Or.inr (mem_relChainClauses_iff.mpr (Or.inr (Or.inl ⟨emb ℓ, j, rfl⟩))))
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | h_a
            · exact Or.inr (hsel_mem ℓ)
            · rcases List.mem_cons.mp h_a with rfl | h_b
              · exact Or.inl (by simp [hιZ])
              · rcases List.mem_cons.mp h_b with rfl | h_c
                · exact Or.inl (by simp [hιX])
                · rcases List.mem_singleton.mp h_c with rfl
                  exact Or.inl (by simp [hιZ])
        · refine ⟨[⟨relSVar (emb ℓ), false⟩,
              ⟨relZVar (emb ℓ) ⟨G.numV, Nat.lt_succ_self _⟩, false⟩], ?_, ?_⟩
          · simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append]
            exact Or.inr (Or.inr (mem_relChainClauses_iff.mpr (Or.inr (Or.inr ⟨emb ℓ, rfl⟩))))
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | h_a
            · exact Or.inr (hsel_mem ℓ)
            · rcases List.mem_singleton.mp h_a with rfl
              exact Or.inl (by simp [hιZ])
    obtain ⟨steps, hval, hne, hlast, hlen, hw⟩ :=
      dagRes_lift_of_sub_append (selNegClause k m G.numV D) hsub π_emb
    refine ⟨steps, hval, hne, hlast, by rw [hlen, hsz_emb], ?_⟩
    exact Nat.le_trans hw (Nat.add_le_add hw_emb (clauseWidth_selNegClause_le k m G.numV D))
  have hphase1 : ∀ (Ds' : List (SubsetFin m k)),
      ∃ d : DAGDerivation (relativizeCliqueCNF k m G),
        d.steps.length ≤ 2 * π.size * Ds'.length ∧
        (∀ D ∈ Ds', ∃ idx : Nat, d.clauses[idx]? = some (selNegClause k m G.numV D)) ∧
        (∀ s ∈ d.steps, clauseWidth s.clause ≤ π.width + k) := by
    intro Ds'
    induction Ds' with
    | nil => exact ⟨DAGDerivation.empty (relativizeCliqueCNF k m G),
        by simp [DAGDerivation.empty],
        (fun _ h => nomatch h),
        (fun _ h => by simp [DAGDerivation.empty] at h)⟩
    | cons D rest ih =>
        obtain ⟨d, hlen, hrest, hdW⟩ := ih
        obtain ⟨steps, hval, hne, hlast, hslen, hsw⟩ := hlift_D D
        let dOut := d.pushBlock steps hval
        refine ⟨dOut, ?_, ?_, ?_⟩
        · simp only [dOut, DAGDerivation.pushBlock, List.length_append, List.length_map,
            List.length_cons, Nat.mul_succ]
          omega
        · intro D' hD'
          rcases List.mem_cons.mp hD' with rfl | hD'r
          · refine ⟨d.steps.length + steps.length - 1, ?_⟩
            rw [d.getElem?_pushBlock_last steps hval hne, hlast]
          · obtain ⟨idx, hidx⟩ := hrest D' hD'r
            exact ⟨idx, d.getElem?_pushBlock_old steps hval hidx⟩
        · intro s hs
          simp only [dOut, DAGDerivation.pushBlock, List.mem_append, List.mem_map] at hs
          rcases hs with h1 | ⟨s₀, hs₀, rfl⟩
          · exact hdW s h1
          · rw [shiftDAGStep_clause]
            exact Nat.le_trans (clauseWidth_le_dagStepsWidth hs₀) hsw
  obtain ⟨d₀, hd₀_len, hd₀_sub, hd₀W⟩ := hphase1 Ds
  have hthr : ∀ C ∈ thrCNF k m G.numV, C ∈ relativizeCliqueCNF k m G := fun C hC =>
    List.mem_append.mpr (Or.inl hC)
  have hsub_all : ∀ D : SubsetFin m k, ∃ idx, d₀.clauses[idx]? = some (selNegClause k m G.numV D) :=
    fun D => hd₀_sub D (Finset.mem_toList.mpr (Finset.mem_univ D))
  obtain ⟨π', hsz, hw⟩ := thrCNF_resolve_subsets hm hthr d₀ hd₀W hsub_all
  refine ⟨π', hw, ?_⟩
  rw [hDs_len] at hd₀_len
  omega

/-! ## Section 3: Random Restrictions, `Observation 4.9`, `Lemma 4.10`, & `Theorem 4.11` -/

/-- Random restriction sample space `RelRestriction k m N`: a `k`-element subset `D ⊆ Fin m`
paired with random bits `β : Fin (cliqueN m N) → Bool` (used on slots `i ∉ D`). -/
abbrev RelRestriction (k m N : Nat) : Type :=
  SubsetFin m k × (Fin (cliqueN m N) → Bool)

/-- Cardinality of `RelRestriction k m N` is `Nat.choose m k * 2 ^ cliqueN m N`. -/
theorem card_relRestriction (k m N : Nat) :
    Fintype.card (RelRestriction k m N) = Nat.choose m k * 2 ^ cliqueN m N := by
  rw [Fintype.card_prod, card_subsetFin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Inverse lookup along `emb : Fin k ↪o Fin m`. -/
def embIdx? {k m : Nat} (emb : Fin k ↪o Fin m) (i : Fin m) : Option (Fin k) :=
  (List.finRange k).find? fun ℓ => decide (emb ℓ = i)

/-- `embIdx? emb i = some ℓ ↔ emb ℓ = i`. -/
theorem embIdx?_eq_some_iff {k m : Nat} (emb : Fin k ↪o Fin m) (i : Fin m) (ℓ : Fin k) :
    embIdx? emb i = some ℓ ↔ emb ℓ = i := by
  unfold embIdx?
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun ℓ => decide (emb ℓ = i)) h)
  · intro h
    cases hf : (List.finRange k).find? (fun ℓ' => decide (emb ℓ' = i)) with
    | none =>
        exfalso
        have hbad := List.find?_eq_none.mp hf ℓ (List.mem_finRange ℓ)
        simp [h] at hbad
    | some ℓ' =>
        have h' := of_decide_eq_true (List.find?_some (p := fun ℓ' => decide (emb ℓ' = i)) hf)
        have heq : ℓ' = ℓ := emb.injective (h'.trans h.symm)
        rw [heq]

/-- `embIdx? emb (emb ℓ) = some ℓ`. -/
@[simp] theorem embIdx?_emb {k m : Nat} (emb : Fin k ↪o Fin m) (ℓ : Fin k) :
    embIdx? emb (emb ℓ) = some ℓ :=
  (embIdx?_eq_some_iff emb (emb ℓ) ℓ).mpr rfl

/-- Variable action of a restriction `ρ : RelRestriction k m N`, mapping each variable in
`Fin (relN k m N)` either to a fixed Boolean constant or to a surviving variable in `Fin (cliqueN k N)`. -/
def relRestrictVar {k m N : Nat} (ρ : RelRestriction k m N) (v : Fin (relN k m N)) :
    Bool ⊕ Fin (cliqueN k N) :=
  let D := ρ.1.1
  let hD := (Finset.mem_powersetCard.mp ρ.1.2).2
  let emb := D.orderEmbOfFin hD
  match relVarDecode v with
  | .s i => .inl (decide (i ∈ D))
  | .p ℓ i => .inl (decide (emb ℓ = i))
  | .y ℓ j => .inl (decide (j.val ≤ (emb ℓ).val))
  | .c u =>
      match embIdx? emb (cliqueVarBlock u) with
      | some ℓ => .inr (cliqueVar ℓ (cliqueVarOffset u))
      | none => .inl (ρ.2 u)

/-- Map `relRestrictVar ρ` on `relSVar i`. -/
@[simp] theorem relRestrictVar_relSVar {k m N : Nat} (ρ : RelRestriction k m N) (i : Fin m) :
    relRestrictVar ρ (relSVar i) = .inl (decide (i ∈ ρ.1.1)) := by
  simp [relRestrictVar]

/-- Map `relRestrictVar ρ` on `relPVar ℓ i`. -/
@[simp] theorem relRestrictVar_relPVar {k m N : Nat} (ρ : RelRestriction k m N)
    (ℓ : Fin k) (i : Fin m) :
    relRestrictVar ρ (relPVar ℓ i) =
      .inl (decide ((ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2) ℓ = i)) := by
  simp [relRestrictVar]

/-- Map `relRestrictVar ρ` on `relYVar ℓ j`. -/
@[simp] theorem relRestrictVar_relYVar {k m N : Nat} (ρ : RelRestriction k m N)
    (ℓ : Fin k) (j : Fin (m + 1)) :
    relRestrictVar ρ (relYVar ℓ j) =
      .inl (decide (j.val ≤
        ((ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2) ℓ).val)) := by
  simp [relRestrictVar]

/-- Map `relRestrictVar ρ` on a selected `relXVar (emb ℓ) u`. -/
@[simp] theorem relRestrictVar_relXVar_emb {k m N : Nat} (ρ : RelRestriction k m N)
    (ℓ : Fin k) (u : Fin N) :
    relRestrictVar ρ
        (relXVar ((ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2) ℓ) u) =
      .inr (cliqueXVar ℓ u) := by
  simp [relRestrictVar, relXVar, cliqueXVar]

/-- Map `relRestrictVar ρ` on a selected `relZVar (emb ℓ) j`. -/
@[simp] theorem relRestrictVar_relZVar_emb {k m N : Nat} (ρ : RelRestriction k m N)
    (ℓ : Fin k) (j : Fin (N + 1)) :
    relRestrictVar ρ
        (relZVar ((ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2) ℓ) j) =
      .inr (cliqueZVar ℓ j) := by
  simp [relRestrictVar, relZVar, cliqueZVar]

/-- Extend an assignment `a : Assignment (cliqueN k N)` along restriction `ρ` to `Assignment (relN k m N)`. -/
def relExtendAssign {k m N : Nat} (ρ : RelRestriction k m N) (a : Assignment (cliqueN k N)) :
    Assignment (relN k m N) :=
  fun v =>
    match relRestrictVar ρ v with
    | .inl b => b
    | .inr w => a w

/-- Restrict a monomial `M : Monomial (relN k m N)` under `ρ : RelRestriction k m N`, returning
`none` if any variable in `M` is fixed to `false`, and `some M'` over surviving variables otherwise. -/
def relRestrictMono {k m N : Nat} (ρ : RelRestriction k m N) (M : Monomial (relN k m N)) :
    Option (Monomial (cliqueN k N)) :=
  if M.vars.any (fun v => decide (relRestrictVar ρ v = .inl false)) then
    none
  else
    some (Monomial.ofList (M.vars.filterMap fun v =>
      match relRestrictVar ρ v with
      | .inl _ => none
      | .inr w => some w))

/-- Soundness of `relRestrictMono` against `relExtendAssign`. -/
theorem eval_relRestrictMono {k m N : Nat} (ρ : RelRestriction k m N) (M : Monomial (relN k m N))
    (a : Assignment (cliqueN k N)) :
    (match relRestrictMono ρ M with
     | none => 0
     | some M' => monoEvalQ M' a) = monoEvalQ M (relExtendAssign ρ a) := by
  unfold relRestrictMono
  split_ifs with hzero
  · obtain ⟨v, hv, hv0⟩ := List.any_eq_true.mp hzero
    have hv' : relRestrictVar ρ v = .inl false := of_decide_eq_true hv0
    have hmf : M.eval (relExtendAssign ρ a) = false := by
      cases he : M.eval (relExtendAssign ρ a) with
      | false => rfl
      | true =>
          have ht := (monomial_eval_eq_true_iff M (relExtendAssign ρ a)).mp he v hv
          simp [relExtendAssign, hv'] at ht
    simp [monoEvalQ, hmf]
  · have hno : ∀ v ∈ M.vars, relRestrictVar ρ v ≠ .inl false := by
      intro v hv heq
      apply hzero
      exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true heq⟩
    have heqv : (Monomial.ofList (M.vars.filterMap fun v =>
        match relRestrictVar ρ v with | .inl _ => none | .inr w => some w)).eval a =
        M.eval (relExtendAssign ρ a) := by
      cases h1 : (Monomial.ofList (M.vars.filterMap fun v =>
          match relRestrictVar ρ v with | .inl _ => none | .inr w => some w)).eval a <;>
        cases h2 : M.eval (relExtendAssign ρ a)
      · rfl
      · exfalso
        have h1t : (Monomial.ofList (M.vars.filterMap fun v =>
            match relRestrictVar ρ v with | .inl _ => none | .inr w => some w)).eval a = true := by
          rw [monomial_eval_eq_true_iff]
          intro w hw
          rw [Monomial.mem_ofList, List.mem_filterMap] at hw
          rcases hw with ⟨v, hv, hvw⟩
          cases hr : relRestrictVar ρ v with
          | inl b => rw [hr] at hvw; cases hvw
          | inr w' =>
              rw [hr] at hvw
              have hweq : w' = w := Option.some.inj hvw
              subst hweq
              have ht := (monomial_eval_eq_true_iff M (relExtendAssign ρ a)).mp h2 v hv
              simpa [relExtendAssign, hr] using ht
        rw [h1] at h1t; cases h1t
      · exfalso
        have h2t : M.eval (relExtendAssign ρ a) = true := by
          rw [monomial_eval_eq_true_iff]
          intro v hv
          cases hr : relRestrictVar ρ v with
          | inl b =>
              cases b
              · exact absurd hr (hno v hv)
              · simp [relExtendAssign, hr]
          | inr w =>
              have hw : w ∈ (Monomial.ofList (M.vars.filterMap fun v =>
                  match relRestrictVar ρ v with | .inl _ => none | .inr w' => some w')).vars := by
                rw [Monomial.mem_ofList, List.mem_filterMap]
                exact ⟨v, hv, by simp [hr]⟩
              have ht := (monomial_eval_eq_true_iff _ a).mp h1 w hw
              simpa [relExtendAssign, hr] using ht
        rw [h2] at h2t; cases h2t
      · rfl
    simp [monoEvalQ, heqv]

/-- Restrict a rational multilinear polynomial `p : QMLPoly (relN k m N)` by first compressing
to its nonzero monomials `p.distinctMonos` and applying `relRestrictMono ρ`. -/
def relRestrictPoly {k m N : Nat} (ρ : RelRestriction k m N) (p : QMLPoly (relN k m N)) :
    QMLPoly (cliqueN k N) :=
  ⟨p.compress.terms.filterMap fun mc =>
    match relRestrictMono ρ mc.1 with
    | none => none
    | some m' => some (m', mc.2)⟩

/-- Evaluation of `relRestrictPoly ρ p` at `a` equals `p.evalQ (relExtendAssign ρ a)`. -/
@[simp] theorem evalQ_relRestrictPoly {k m N : Nat} (ρ : RelRestriction k m N)
    (p : QMLPoly (relN k m N)) (a : Assignment (cliqueN k N)) :
    (relRestrictPoly ρ p).evalQ a = p.evalQ (relExtendAssign ρ a) := by
  rw [← QMLPoly.evalQ_eq_of_equiv p.compress_equiv (relExtendAssign ρ a)]
  unfold QMLPoly.evalQ relRestrictPoly
  induction p.compress.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      simp only [List.filterMap_cons, ratSum_cons] at ih ⊢
      have hm := eval_relRestrictMono ρ mc.1 a
      cases hrm : relRestrictMono ρ mc.1 with
      | none =>
          rw [hrm] at hm
          dsimp only at hm
          rw [← hm, mul_zero, zero_add, ih]
      | some m' =>
          rw [hrm] at hm
          dsimp only at hm
          simp only [ratSum_cons, hm, ih]

/-- If every surviving monomial from `p.distinctMonos` has domain-degree `< ℓ` (`1 ≤ ℓ`), then
`polyDomainDeg (cliqueDom k N) (relRestrictPoly ρ p) ≤ ℓ - 1`. -/
theorem polyDomainDeg_relRestrictPoly_le_of_all {k m N ℓ : Nat} (_hℓ : 1 ≤ ℓ)
    (ρ : RelRestriction k m N) (p : QMLPoly (relN k m N))
    (h : ∀ M ∈ p.distinctMonos, ∀ M',
      relRestrictMono ρ M = some M' → monoDomainDeg (cliqueDom k N) M' < ℓ) :
    polyDomainDeg (cliqueDom k N) (relRestrictPoly ρ p) ≤ ℓ - 1 := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem _
  unfold relRestrictPoly at hmem
  rcases List.mem_filterMap.mp hmem with ⟨mc₀, hmem₀, hsome⟩
  simp only [QMLPoly.compress, List.mem_map] at hmem₀
  rcases hmem₀ with ⟨M, hM, rfl⟩
  cases hrm : relRestrictMono ρ M with
  | none => rw [hrm] at hsome; cases hsome
  | some M' =>
      rw [hrm] at hsome
      simp only [Option.some.injEq] at hsome
      have heq : mc = (M', p.coeff M) := hsome.symm
      subst heq
      exact Nat.le_sub_one_of_lt (h M hM M' hrm)

private theorem relExtendAssign_thrCNF_eval {k m N : Nat} (ρ : RelRestriction k m N)
    (a : Assignment (cliqueN k N)) :
    (thrCNF k m N).eval (relExtendAssign ρ a) = true := by
  let D := ρ.1.1
  let hD := (Finset.mem_powersetCard.mp ρ.1.2).2
  let emb := D.orderEmbOfFin hD
  let s : Fin m → Bool := fun i => decide (i ∈ D)
  have hs : ∀ ℓ : Fin k, s (emb ℓ) = true := fun ℓ =>
    decide_eq_true (D.orderEmbOfFin_mem hD ℓ)
  have hfn : relExtendAssign ρ a = thrExtAssign s emb (fun u =>
      match embIdx? emb (cliqueVarBlock u) with
      | some ℓ => a (cliqueVar ℓ (cliqueVarOffset u))
      | none => ρ.2 u) := by
    funext v
    unfold relExtendAssign relRestrictVar thrExtAssign
    cases hdec : relVarDecode v with
    | s i => rfl
    | p ℓ i => simp [emb, D]
    | y ℓ j => simp [emb, D]
    | c u =>
        dsimp only [emb, D]
        cases embIdx? (ρ.1.1.orderEmbOfFin hD) (cliqueVarBlock u) <;> rfl
  rw [hfn]
  exact thrCNF_eval_thrExtAssign s emb _ emb.injective hs

private theorem relExtendAssign_lit_const_of_dom_none {k m N : Nat} (ρ : RelRestriction k m N)
    (l : Lit (relN k m N)) (h : (relDom k m N l.var).isNone = true)
    (a₁ a₂ : Assignment (cliqueN k N)) :
    l.eval (relExtendAssign ρ a₁) = l.eval (relExtendAssign ρ a₂) := by
  have hvar : relExtendAssign ρ a₁ l.var = relExtendAssign ρ a₂ l.var := by
    unfold relDom at h
    unfold relExtendAssign relRestrictVar
    cases hdec : relVarDecode l.var with
    | s i => rfl
    | p ℓ i => rfl
    | y ℓ j => rfl
    | c u => simp [hdec] at h
  cases l with
  | mk v b => simp [Lit.eval, hvar]

private noncomputable def litRatTerm {n : Nat} (l : Lit n) (a : Assignment n) : ℚ :=
  if l.sign then (if a l.var then 1 else 0) else (if a l.var then 0 else 1)

private theorem lit_eval_rat_eq {n : Nat} (l : Lit n) (a : Assignment n)
    {inst : Decidable (l.eval a = true)} :
    (@ite ℚ (l.eval a = true) inst 1 0) = litRatTerm l a := by
  split_ifs with h
  · dsimp only [litRatTerm]
    by_cases hs : l.sign = true <;> by_cases hv : a l.var = true <;>
      simp [Lit.eval, hs, hv] at h ⊢
  · dsimp only [litRatTerm]
    by_cases hs : l.sign = true <;> by_cases hv : a l.var = true <;>
      simp [Lit.eval, hs, hv] at h ⊢

private theorem rat_ite_nonneg (P : Prop) [Decidable P] (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if P then a else b := by
  split_ifs <;> assumption

private theorem evalQ_ofClause_1 {n : Nat} (l₁ : Lit n) (a : Assignment n) :
    (QMLPoly.ofClause [l₁]).evalQ a = litRatTerm l₁ a - 1 := by
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  simp only [intSum_cons, intSum_nil, Int.add_zero]
  push_cast
  rw [lit_eval_rat_eq]

private theorem evalQ_ofClause_2 {n : Nat} (l₁ l₂ : Lit n) (a : Assignment n) :
    (QMLPoly.ofClause [l₁, l₂]).evalQ a = litRatTerm l₁ a + litRatTerm l₂ a - 1 := by
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  simp only [intSum_cons, intSum_nil, Int.add_zero]
  push_cast
  rw [lit_eval_rat_eq, lit_eval_rat_eq]

private theorem evalQ_ofClause_3 {n : Nat} (l₁ l₂ l₃ : Lit n) (a : Assignment n) :
    (QMLPoly.ofClause [l₁, l₂, l₃]).evalQ a =
      litRatTerm l₁ a + litRatTerm l₂ a + litRatTerm l₃ a - 1 := by
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  simp only [intSum_cons, intSum_nil, Int.add_zero]
  push_cast
  rw [lit_eval_rat_eq, lit_eval_rat_eq, lit_eval_rat_eq]
  ring

private theorem evalQ_ofClause_4 {n : Nat} (l₁ l₂ l₃ l₄ : Lit n) (a : Assignment n) :
    (QMLPoly.ofClause [l₁, l₂, l₃, l₄]).evalQ a =
      litRatTerm l₁ a + litRatTerm l₂ a + litRatTerm l₃ a + litRatTerm l₄ a - 1 := by
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  simp only [intSum_cons, intSum_nil, Int.add_zero]
  push_cast
  rw [lit_eval_rat_eq, lit_eval_rat_eq, lit_eval_rat_eq, lit_eval_rat_eq]
  ring

private theorem clausePoly_relRestrict_single_nonEdge {k m : Nat} (G : CliqueGraph)
    (ρ : RelRestriction k m G.numV) {i i' : Fin m} {u v : Fin G.numV}
    (hii : i ≠ i') (hadj : G.adj u v = false) :
    let C : Clause (relN k m G.numV) :=
      [⟨relSVar i, false⟩, ⟨relSVar i', false⟩, ⟨relXVar i u, false⟩, ⟨relXVar i' v, false⟩]
    ∃ sqs : List (SoSSquareTerm (cliqueN k G.numV)),
    ∃ axs : List (Clause (cliqueN k G.numV)),
      (∀ t ∈ sqs, t.poly = QMLPoly.one (cliqueN k G.numV) ∨
        ∃ l : Lit (cliqueN k G.numV), t.poly = QMLPoly.ofLit l) ∧
      (∀ C' ∈ axs, C' ∈ cliqueCNF k G ∧ clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2) ∧
      ∀ a : Assignment (cliqueN k G.numV),
        (QMLPoly.ofClause C).evalQ (relExtendAssign ρ a) =
          (sqs.map fun s => s.coeff * (s.poly.evalQ a * s.poly.evalQ a)).sum +
          (axs.map fun C' => (QMLPoly.ofClause C').evalQ a).sum := by
  intro C
  let emb := ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2
  have hC_ev : ∀ a : Assignment (cliqueN k G.numV),
      (QMLPoly.ofClause C).evalQ (relExtendAssign ρ a) =
        ((if (relExtendAssign ρ a) (relSVar i) then (0 : ℚ) else 1) +
         (if (relExtendAssign ρ a) (relSVar i') then (0 : ℚ) else 1) +
         (if (relExtendAssign ρ a) (relXVar i u) then (0 : ℚ) else 1) +
         (if (relExtendAssign ρ a) (relXVar i' v) then (0 : ℚ) else 1)) - 1 := fun a => by
    rw [evalQ_ofClause_4]; rfl
  have hS_ev : ∀ (j : Fin m) (a : Assignment (cliqueN k G.numV)),
      (relExtendAssign ρ a) (relSVar j) = decide (j ∈ ρ.1.1) := fun j a => by
    simp [relExtendAssign]
  have hX_emb : ∀ (ℓ : Fin k) (w : Fin G.numV) (a : Assignment (cliqueN k G.numV)),
      (relExtendAssign ρ a) (relXVar (emb ℓ) w) = a (cliqueXVar ℓ w) := fun ℓ w a => by
    dsimp only [relExtendAssign, emb]
    rw [relRestrictVar_relXVar_emb]
  have hX_none : ∀ (j : Fin m) (w : Fin G.numV) (a : Assignment (cliqueN k G.numV)),
      embIdx? emb j = none →
      (relExtendAssign ρ a) (relXVar j w) = ρ.2 (cliqueXVar j w) := fun j w a hj => by
    dsimp only [relExtendAssign, relRestrictVar, relXVar]
    simp only [relVarDecode_relCliqueVar]
    dsimp only [cliqueXVar]
    rw [cliqueVarBlock_cliqueVar]
    dsimp only [emb] at hj
    rw [hj]
  have hlit_sq : ∀ (l : Lit (cliqueN k G.numV)) (a : Assignment (cliqueN k G.numV)),
      (QMLPoly.ofLit l).evalQ a * (QMLPoly.ofLit l).evalQ a =
        if l.eval a then (1 : ℚ) else 0 := by
    intro l a
    dsimp only [QMLPoly.ofLit]
    rw [QMLPoly.evalQ_ofMLPoly, litPoly_eval]
    by_cases hl : l.eval a = true
    · simp [hl]
    · simp [hl]
  cases hi : embIdx? emb i with
  | some ℓ₁ =>
      cases hi' : embIdx? emb i' with
      | some ℓ₂ =>
          have h1 : emb ℓ₁ = i := (embIdx?_eq_some_iff emb i ℓ₁).mp hi
          have h2 : emb ℓ₂ = i' := (embIdx?_eq_some_iff emb i' ℓ₂).mp hi'
          have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ₁
          have hi'D : i' ∈ ρ.1.1 := h2 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ₂
          have hne : ℓ₁ ≠ ℓ₂ := fun e => hii (h1 ▸ h2 ▸ congrArg emb e)
          let C' : Clause (cliqueN k G.numV) :=
            [⟨cliqueXVar ℓ₁ u, false⟩, ⟨cliqueXVar ℓ₂ v, false⟩]
          have hC'mem : C' ∈ cliqueCNF k G := by
            simp only [cliqueCNF, List.mem_append]
            exact Or.inl (Or.inl (mem_cliqueNonEdgeClauses_iff.mpr ⟨ℓ₁, ℓ₂, u, v, hne, hadj, rfl⟩))
          have hC'w : clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2 := by
            unfold clauseDomainWidth clauseDomainSet
            exact Nat.le_trans (List.toFinset_card_le _)
              (Nat.le_trans (List.length_filterMap_le _ _) (by simp [C']))
          refine ⟨[], [C'], (fun _ h => nomatch h), fun X hX => ?_, fun a => ?_⟩
          · rcases List.mem_singleton.mp hX with rfl
            exact ⟨hC'mem, hC'w⟩
          · simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_cons,
              add_zero]
            have hc'_ev : (QMLPoly.ofClause C').evalQ a =
                ((if a (cliqueXVar ℓ₁ u) then (0 : ℚ) else 1) +
                 (if a (cliqueXVar ℓ₂ v) then (0 : ℚ) else 1)) - 1 := by
              rw [evalQ_ofClause_2]; rfl
            rw [hC_ev a, hS_ev i a, hS_ev i' a, ← h1, ← h2, hX_emb ℓ₁ u a, hX_emb ℓ₂ v a, hc'_ev]
            simp [hiD, hi'D, h1, h2]
      | none =>
          have h1 : emb ℓ₁ = i := (embIdx?_eq_some_iff emb i ℓ₁).mp hi
          have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ₁
          have hi'nD : i' ∉ ρ.1.1 := by
            intro hmem
            have hr : i' ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]
              exact hmem
            obtain ⟨r, hr'⟩ := hr
            have hsome := (embIdx?_eq_some_iff emb i' r).mpr hr'
            rw [hi'] at hsome; cases hsome
          let c₂ : ℚ := if ρ.2 (cliqueXVar i' v) then 0 else 1
          let l : Lit (cliqueN k G.numV) := ⟨cliqueXVar ℓ₁ u, false⟩
          let t0 : SoSSquareTerm (cliqueN k G.numV) :=
            ⟨c₂, by dsimp [c₂]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩
          let t1 : SoSSquareTerm (cliqueN k G.numV) :=
            ⟨1, by norm_num, QMLPoly.ofLit l⟩
          refine ⟨[t0, t1], [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_cons.mp ht with rfl | h2
            · exact Or.inl rfl
            · rcases List.mem_singleton.mp h2 with rfl
              exact Or.inr ⟨l, rfl⟩
          · rw [hC_ev a, hS_ev i a, hS_ev i' a, ← h1, hX_emb ℓ₁ u a, hX_none i' v a hi']
            simp only [h1, decide_eq_true hiD, decide_eq_false hi'nD, Bool.false_eq_true,
              ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              QMLPoly.evalQ_one, mul_one, hlit_sq l a, t0, t1, l, c₂]
            by_cases hb1 : ρ.2 (cliqueXVar i' v) = true <;>
              by_cases hb2 : a (cliqueXVar ℓ₁ u) = true <;>
              simp [hb1, hb2, Lit.eval]
  | none =>
      have hinD : i ∉ ρ.1.1 := by
        intro hmem
        have hr : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact hmem
        obtain ⟨r, hr'⟩ := hr
        have hsome := (embIdx?_eq_some_iff emb i r).mpr hr'
        rw [hi] at hsome; cases hsome
      cases hi' : embIdx? emb i' with
      | some ℓ₂ =>
          have h2 : emb ℓ₂ = i' := (embIdx?_eq_some_iff emb i' ℓ₂).mp hi'
          have hi'D : i' ∈ ρ.1.1 := h2 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ₂
          let c₁ : ℚ := if ρ.2 (cliqueXVar i u) then 0 else 1
          let l : Lit (cliqueN k G.numV) := ⟨cliqueXVar ℓ₂ v, false⟩
          let t0 : SoSSquareTerm (cliqueN k G.numV) :=
            ⟨c₁, by dsimp [c₁]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩
          let t1 : SoSSquareTerm (cliqueN k G.numV) :=
            ⟨1, by norm_num, QMLPoly.ofLit l⟩
          refine ⟨[t0, t1], [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_cons.mp ht with rfl | h2'
            · exact Or.inl rfl
            · rcases List.mem_singleton.mp h2' with rfl
              exact Or.inr ⟨l, rfl⟩
          · rw [hC_ev a, hS_ev i a, hS_ev i' a, ← h2, hX_emb ℓ₂ v a, hX_none i u a hi]
            simp only [h2, decide_eq_false hinD, decide_eq_true hi'D, Bool.false_eq_true,
              ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              QMLPoly.evalQ_one, mul_one, hlit_sq l a, t0, t1, l, c₁]
            by_cases hb1 : ρ.2 (cliqueXVar i u) = true <;>
              by_cases hb2 : a (cliqueXVar ℓ₂ v) = true <;>
              simp [hb1, hb2, Lit.eval]
      | none =>
          have hi'nD : i' ∉ ρ.1.1 := by
            intro hmem
            have hr : i' ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]
              exact hmem
            obtain ⟨r, hr'⟩ := hr
            have hsome := (embIdx?_eq_some_iff emb i' r).mpr hr'
            rw [hi'] at hsome; cases hsome
          let c₀ : ℚ := 1 + (if ρ.2 (cliqueXVar i u) then 0 else 1) +
            (if ρ.2 (cliqueXVar i' v) then 0 else 1)
          let t0 : SoSSquareTerm (cliqueN k G.numV) :=
            ⟨c₀, by dsimp [c₀]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩
          refine ⟨[t0], [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_singleton.mp ht with rfl
            exact Or.inl rfl
          · rw [hC_ev a, hS_ev i a, hS_ev i' a, hX_none i u a hi, hX_none i' v a hi']
            simp only [decide_eq_false hinD, decide_eq_false hi'nD, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, QMLPoly.evalQ_one,
              mul_one, t0, c₀]
            ring

private theorem mem_iff_emb_none_not_mem {k m : Nat} {D : SubsetFin m k} {i : Fin m} :
    embIdx? (D.1.orderEmbOfFin (Finset.mem_powersetCard.mp D.2).2) i = none → i ∉ D.1 := by
  intro hnone hmem
  have hDc := (Finset.mem_powersetCard.mp D.2).2
  let emb := D.1.orderEmbOfFin hDc
  have hr : i ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  obtain ⟨r, hr'⟩ := hr
  have hs := (embIdx?_eq_some_iff emb i r).mpr hr'
  rw [hnone] at hs; cases hs

private theorem clausePoly_relRestrict_single {k m : Nat} (G : CliqueGraph)
    (ρ : RelRestriction k m G.numV) {C : Clause (relN k m G.numV)}
    (hC : C ∈ relativizeCliqueCNF k m G) :
    ∃ sqs : List (SoSSquareTerm (cliqueN k G.numV)),
    ∃ axs : List (Clause (cliqueN k G.numV)),
      (∀ t ∈ sqs, t.poly = QMLPoly.one (cliqueN k G.numV) ∨
        ∃ l : Lit (cliqueN k G.numV), t.poly = QMLPoly.ofLit l) ∧
      (∀ C' ∈ axs, C' ∈ cliqueCNF k G ∧ clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2) ∧
      ∀ a : Assignment (cliqueN k G.numV),
        (QMLPoly.ofClause C).evalQ (relExtendAssign ρ a) =
          (sqs.map fun s => s.coeff * (s.poly.evalQ a * s.poly.evalQ a)).sum +
          (axs.map fun C' => (QMLPoly.ofClause C').evalQ a).sum := by
  let emb := ρ.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp ρ.1.2).2
  have hS_ev : ∀ (j : Fin m) (a : Assignment (cliqueN k G.numV)),
      (relExtendAssign ρ a) (relSVar j) = decide (j ∈ ρ.1.1) := fun j a => by
    simp [relExtendAssign]
  have hX_emb : ∀ (ℓ : Fin k) (w : Fin G.numV) (a : Assignment (cliqueN k G.numV)),
      (relExtendAssign ρ a) (relXVar (emb ℓ) w) = a (cliqueXVar ℓ w) := fun ℓ w a => by
    dsimp only [relExtendAssign, emb]
    rw [relRestrictVar_relXVar_emb]
  have hZ_emb : ∀ (ℓ : Fin k) (w : Fin (G.numV + 1)) (a : Assignment (cliqueN k G.numV)),
      (relExtendAssign ρ a) (relZVar (emb ℓ) w) = a (cliqueZVar ℓ w) := fun ℓ w a => by
    dsimp only [relExtendAssign, emb]
    rw [relRestrictVar_relZVar_emb]
  have hC_none : ∀ (u : Fin (cliqueN m G.numV)) (a : Assignment (cliqueN k G.numV)),
      embIdx? emb (cliqueVarBlock u) = none →
      (relExtendAssign ρ a) (relCliqueVar u) = ρ.2 u := fun u a hu => by
    dsimp only [relExtendAssign, relRestrictVar]
    simp only [relVarDecode_relCliqueVar]
    dsimp only [emb] at hu
    rw [hu]
  simp only [relativizeCliqueCNF, relCliqueClauses, List.mem_append] at hC
  rcases hC with hthr | ((h1 | h2) | h3)
  · let a₀ : Assignment (cliqueN k G.numV) := fun _ => false
    have hsat : C.eval (relExtendAssign ρ a₀) = true :=
      (CNF.eval_eq_true_iff _ _).mp (relExtendAssign_thrCNF_eval ρ a₀) C hthr
    have hc_nn : 0 ≤ (QMLPoly.ofClause C).evalQ (relExtendAssign ρ a₀) :=
      (QMLPoly.evalQ_ofClause_nonneg C _).mpr hsat
    have hdom_none : ∀ l ∈ C, (relDom k m G.numV l.var).isNone = true := by
      intro l hl
      rcases mem_thrCNF_iff.mp hthr with
        ⟨ℓ, rfl⟩ | ⟨ℓ, i, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ, ℓ', i, _, rfl⟩ | ⟨ℓ, i, rfl⟩
      · rcases List.mem_singleton.mp hl with rfl; simp
      · rcases List.mem_cons.mp hl with rfl | hr
        · simp
        · rcases List.mem_cons.mp hr with rfl | hr2
          · simp
          · rcases List.mem_singleton.mp hr2 with rfl; simp
      · rcases List.mem_singleton.mp hl with rfl; simp
      · rcases List.mem_cons.mp hl with rfl | hr
        · simp
        · rcases List.mem_singleton.mp hr with rfl; simp
      · rcases List.mem_cons.mp hl with rfl | hr
        · simp
        · rcases List.mem_singleton.mp hr with rfl; simp
    refine ⟨[⟨(QMLPoly.ofClause C).evalQ (relExtendAssign ρ a₀), hc_nn,
        QMLPoly.one (cliqueN k G.numV)⟩], [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
    · rcases List.mem_singleton.mp ht with rfl
      exact Or.inl rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        QMLPoly.evalQ_one, mul_one]
      have hcongr : ∀ xs : Clause (relN k m G.numV),
          (∀ l ∈ xs, (relDom k m G.numV l.var).isNone = true) →
          intSum xs (fun l => if l.eval (relExtendAssign ρ a) then (1 : Int) else 0) =
          intSum xs (fun l => if l.eval (relExtendAssign ρ a₀) then (1 : Int) else 0) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons l rest ih =>
            rw [intSum_cons, intSum_cons,
              relExtendAssign_lit_const_of_dom_none ρ l (hxs l List.mem_cons_self) a a₀,
              ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
      simp only [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
      rw [hcongr C hdom_none]
  · obtain ⟨i, i', u, v, hii, hadj, rfl⟩ := mem_relNonEdgeClauses_iff.mp h1
    exact clausePoly_relRestrict_single_nonEdge G ρ hii hadj
  · obtain ⟨i, u, v, huv, rfl⟩ := mem_relUniqueClauses_iff.mp h2
    have hC_ev : ∀ a : Assignment (cliqueN k G.numV),
        (QMLPoly.ofClause ([⟨relSVar i, false⟩, ⟨relXVar i u, false⟩,
            ⟨relXVar i v, false⟩] : Clause (relN k m G.numV))).evalQ (relExtendAssign ρ a) =
          ((if (relExtendAssign ρ a) (relSVar i) then (0 : ℚ) else 1) +
           (if (relExtendAssign ρ a) (relXVar i u) then (0 : ℚ) else 1) +
           (if (relExtendAssign ρ a) (relXVar i v) then (0 : ℚ) else 1)) - 1 := fun a => by
      rw [evalQ_ofClause_3]; rfl
    cases hi : embIdx? emb i with
    | some ℓ =>
        have h1 : emb ℓ = i := (embIdx?_eq_some_iff emb i ℓ).mp hi
        have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ
        let C' : Clause (cliqueN k G.numV) := [⟨cliqueXVar ℓ u, false⟩, ⟨cliqueXVar ℓ v, false⟩]
        have hC'mem : C' ∈ cliqueCNF k G := by
          simp only [cliqueCNF, List.mem_append]
          exact Or.inl (Or.inr (mem_cliqueUniqueClauses_iff.mpr ⟨ℓ, u, v, huv, rfl⟩))
        have hC'w : clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2 := by
          unfold clauseDomainWidth clauseDomainSet
          exact Nat.le_trans (List.toFinset_card_le _)
            (Nat.le_trans (List.length_filterMap_le _ _) (by simp [C']))
        refine ⟨[], [C'], (fun _ h => nomatch h), fun X hX => ?_, fun a => ?_⟩
        · rcases List.mem_singleton.mp hX with rfl; exact ⟨hC'mem, hC'w⟩
        · simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_cons,
            add_zero]
          have hc'_ev : (QMLPoly.ofClause C').evalQ a =
              ((if a (cliqueXVar ℓ u) then (0 : ℚ) else 1) +
               (if a (cliqueXVar ℓ v) then (0 : ℚ) else 1)) - 1 := by
            rw [evalQ_ofClause_2]; rfl
          rw [hC_ev a, hS_ev i a, ← h1, hX_emb ℓ u a, hX_emb ℓ v a, hc'_ev]
          simp [h1, hiD]
    | none =>
        have hinD : i ∉ ρ.1.1 := mem_iff_emb_none_not_mem hi
        have hxu : ∀ a, (relExtendAssign ρ a) (relXVar i u) = ρ.2 (cliqueXVar i u) :=
          fun a => hC_none (cliqueXVar i u) a (by simp [cliqueXVar, hi])
        have hxv : ∀ a, (relExtendAssign ρ a) (relXVar i v) = ρ.2 (cliqueXVar i v) :=
          fun a => hC_none (cliqueXVar i v) a (by simp [cliqueXVar, hi])
        let c₀ : ℚ := (if ρ.2 (cliqueXVar i u) then 0 else 1) +
          (if ρ.2 (cliqueXVar i v) then 0 else 1)
        refine ⟨[⟨c₀, by dsimp [c₀]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩],
          [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
        · rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl
        · rw [hC_ev a, hS_ev i a, hxu a, hxv a]
          simp [hinD, c₀]
          ring
  · rcases mem_relChainClauses_iff.mp h3 with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
    · have hC_ev : ∀ a : Assignment (cliqueN k G.numV),
          (QMLPoly.ofClause ([⟨relSVar i, false⟩,
              ⟨relZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] : Clause (relN k m G.numV))).evalQ
              (relExtendAssign ρ a) =
            ((if (relExtendAssign ρ a) (relSVar i) then (0 : ℚ) else 1) +
             (if (relExtendAssign ρ a) (relZVar i ⟨0, Nat.zero_lt_succ _⟩) then (1 : ℚ) else 0)) -
               1 := fun a => by
        rw [evalQ_ofClause_2]; rfl
      cases hi : embIdx? emb i with
      | some ℓ =>
          have h1 : emb ℓ = i := (embIdx?_eq_some_iff emb i ℓ).mp hi
          have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ
          let C' : Clause (cliqueN k G.numV) := [⟨cliqueZVar ℓ ⟨0, Nat.zero_lt_succ _⟩, true⟩]
          have hC'mem : C' ∈ cliqueCNF k G := by
            simp only [cliqueCNF, List.mem_append]
            exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inl ⟨ℓ, rfl⟩))
          have hC'w : clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2 := by
            unfold clauseDomainWidth clauseDomainSet
            exact Nat.le_trans (List.toFinset_card_le _)
              (Nat.le_trans (List.length_filterMap_le _ _) (by simp [C']))
          refine ⟨[], [C'], (fun _ h => nomatch h), fun X hX => ?_, fun a => ?_⟩
          · rcases List.mem_singleton.mp hX with rfl; exact ⟨hC'mem, hC'w⟩
          · simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_cons,
              add_zero]
            have hc'_ev : (QMLPoly.ofClause C').evalQ a =
                (if a (cliqueZVar ℓ ⟨0, Nat.zero_lt_succ _⟩) then (1 : ℚ) else 0) - 1 := by
              rw [evalQ_ofClause_1]; rfl
            rw [hC_ev a, hS_ev i a, ← h1, hZ_emb ℓ _ a, hc'_ev]
            simp [h1, hiD]
      | none =>
          have hinD : i ∉ ρ.1.1 := mem_iff_emb_none_not_mem hi
          have hz0 : ∀ a, (relExtendAssign ρ a) (relZVar i ⟨0, Nat.zero_lt_succ _⟩) =
              ρ.2 (cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩) :=
            fun a => hC_none _ a (by simp [cliqueZVar, hi])
          let c₀ : ℚ := if ρ.2 (cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩) then 1 else 0
          refine ⟨[⟨c₀, rat_ite_nonneg _ 1 0 zero_le_one (le_refl 0),
            QMLPoly.one (cliqueN k G.numV)⟩],
            [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl
          · rw [hC_ev a, hS_ev i a, hz0 a]; simp [hinD, c₀]
    · have hC_ev : ∀ a : Assignment (cliqueN k G.numV),
          (QMLPoly.ofClause ([⟨relSVar i, false⟩,
              ⟨relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
              ⟨relXVar i j, true⟩,
              ⟨relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] :
                Clause (relN k m G.numV))).evalQ (relExtendAssign ρ a) =
            ((if (relExtendAssign ρ a) (relSVar i) then (0 : ℚ) else 1) +
             (if (relExtendAssign ρ a) (relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) then
                (0 : ℚ) else 1) +
             (if (relExtendAssign ρ a) (relXVar i j) then (1 : ℚ) else 0) +
             (if (relExtendAssign ρ a) (relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) then
                (1 : ℚ) else 0)) - 1 := fun a => by
        rw [evalQ_ofClause_4]; rfl
      cases hi : embIdx? emb i with
      | some ℓ =>
          have h1 : emb ℓ = i := (embIdx?_eq_some_iff emb i ℓ).mp hi
          have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ
          let C' : Clause (cliqueN k G.numV) :=
            [⟨cliqueZVar ℓ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
             ⟨cliqueXVar ℓ j, true⟩,
             ⟨cliqueZVar ℓ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]
          have hC'mem : C' ∈ cliqueCNF k G := by
            simp only [cliqueCNF, List.mem_append]
            exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inl ⟨ℓ, j, rfl⟩)))
          have hC'w : clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2 := by
            have hsub : clauseDomainSet (cliqueDom k G.numV) C' ⊆ ({ℓ} : Finset (Fin k)) := by
              intro x hx
              simp only [clauseDomainSet, List.mem_toFinset, List.mem_filterMap] at hx
              obtain ⟨l, hl, hdl⟩ := hx
              rcases List.mem_cons.mp hl with rfl | hr
              · simp only [cliqueDom, Option.some.injEq] at hdl
                dsimp only [cliqueZVar] at hdl; rw [cliqueVarBlock_cliqueVar] at hdl
                exact hdl ▸ Finset.mem_singleton_self ℓ
              · rcases List.mem_cons.mp hr with rfl | hr2
                · simp only [cliqueDom, Option.some.injEq] at hdl
                  dsimp only [cliqueXVar] at hdl; rw [cliqueVarBlock_cliqueVar] at hdl
                  exact hdl ▸ Finset.mem_singleton_self ℓ
                · rcases List.mem_singleton.mp hr2 with rfl
                  simp only [cliqueDom, Option.some.injEq] at hdl
                  dsimp only [cliqueZVar] at hdl; rw [cliqueVarBlock_cliqueVar] at hdl
                  exact hdl ▸ Finset.mem_singleton_self ℓ
            exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
          refine ⟨[], [C'], (fun _ h => nomatch h), fun X hX => ?_, fun a => ?_⟩
          · rcases List.mem_singleton.mp hX with rfl; exact ⟨hC'mem, hC'w⟩
          · simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_cons,
              add_zero]
            have hc'_ev : (QMLPoly.ofClause C').evalQ a =
                ((if a (cliqueZVar ℓ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) then (0 : ℚ) else 1) +
                 (if a (cliqueXVar ℓ j) then (1 : ℚ) else 0) +
                 (if a (cliqueZVar ℓ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) then
                    (1 : ℚ) else 0)) - 1 := by
              rw [evalQ_ofClause_3]; rfl
            rw [hC_ev a, hS_ev i a, ← h1, hZ_emb ℓ _ a, hX_emb ℓ j a, hZ_emb ℓ _ a, hc'_ev]
            simp [h1, hiD]
      | none =>
          have hinD : i ∉ ρ.1.1 := mem_iff_emb_none_not_mem hi
          have hz1 : ∀ a, (relExtendAssign ρ a) (relZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
              ρ.2 (cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
            fun a => hC_none _ a (by simp [cliqueZVar, hi])
          have hx1 : ∀ a, (relExtendAssign ρ a) (relXVar i j) = ρ.2 (cliqueXVar i j) :=
            fun a => hC_none _ a (by simp [cliqueXVar, hi])
          have hz2 : ∀ a, (relExtendAssign ρ a) (relZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
              ρ.2 (cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
            fun a => hC_none _ a (by simp [cliqueZVar, hi])
          let c₀ : ℚ :=
            (if ρ.2 (cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) then 0 else 1) +
            (if ρ.2 (cliqueXVar i j) then 1 else 0) +
            (if ρ.2 (cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) then 1 else 0)
          refine ⟨[⟨c₀, by dsimp [c₀]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩],
            [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl
          · rw [hC_ev a, hS_ev i a, hz1 a, hx1 a, hz2 a]; simp [hinD, c₀]; ring
    · have hC_ev : ∀ a : Assignment (cliqueN k G.numV),
          (QMLPoly.ofClause ([⟨relSVar i, false⟩,
              ⟨relZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩] : Clause (relN k m G.numV))).evalQ
              (relExtendAssign ρ a) =
            ((if (relExtendAssign ρ a) (relSVar i) then (0 : ℚ) else 1) +
             (if (relExtendAssign ρ a) (relZVar i ⟨G.numV, Nat.lt_succ_self _⟩) then
                (0 : ℚ) else 1)) - 1 := fun a => by
        rw [evalQ_ofClause_2]; rfl
      cases hi : embIdx? emb i with
      | some ℓ =>
          have h1 : emb ℓ = i := (embIdx?_eq_some_iff emb i ℓ).mp hi
          have hiD : i ∈ ρ.1.1 := h1 ▸ ρ.1.1.orderEmbOfFin_mem _ ℓ
          let C' : Clause (cliqueN k G.numV) :=
            [⟨cliqueZVar ℓ ⟨G.numV, Nat.lt_succ_self _⟩, false⟩]
          have hC'mem : C' ∈ cliqueCNF k G := by
            simp only [cliqueCNF, List.mem_append]
            exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inr ⟨ℓ, rfl⟩)))
          have hC'w : clauseDomainWidth (cliqueDom k G.numV) C' ≤ 2 := by
            unfold clauseDomainWidth clauseDomainSet
            exact Nat.le_trans (List.toFinset_card_le _)
              (Nat.le_trans (List.length_filterMap_le _ _) (by simp [C']))
          refine ⟨[], [C'], (fun _ h => nomatch h), fun X hX => ?_, fun a => ?_⟩
          · rcases List.mem_singleton.mp hX with rfl; exact ⟨hC'mem, hC'w⟩
          · simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_cons,
              add_zero]
            have hc'_ev : (QMLPoly.ofClause C').evalQ a =
                (if a (cliqueZVar ℓ ⟨G.numV, Nat.lt_succ_self _⟩) then (0 : ℚ) else 1) - 1 := by
              rw [evalQ_ofClause_1]; rfl
            rw [hC_ev a, hS_ev i a, ← h1, hZ_emb ℓ _ a, hc'_ev]
            simp [h1, hiD]
      | none =>
          have hinD : i ∉ ρ.1.1 := mem_iff_emb_none_not_mem hi
          have hzN : ∀ a, (relExtendAssign ρ a) (relZVar i ⟨G.numV, Nat.lt_succ_self _⟩) =
              ρ.2 (cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩) :=
            fun a => hC_none _ a (by simp [cliqueZVar, hi])
          let c₀ : ℚ := if ρ.2 (cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩) then 0 else 1
          refine ⟨[⟨c₀, by dsimp [c₀]; split_ifs <;> norm_num, QMLPoly.one (cliqueN k G.numV)⟩],
            [], fun t ht => ?_, (fun _ h => nomatch h), fun a => ?_⟩
          · rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl
          · rw [hC_ev a, hS_ev i a, hzN a]; simp [hinD, c₀]

private theorem sosCombPoly_append_evalQ_local {n : Nat}
    (sq₁ sq₂ : List (SoSSquareTerm n)) (ax₁ ax₂ : List (SoSAxiomTerm n))
    (a : Assignment n) :
    (sosCombPoly (sq₁ ++ sq₂) (ax₁ ++ ax₂)).evalQ a =
      (sosCombPoly sq₁ ax₁).evalQ a + (sosCombPoly sq₂ ax₂).evalQ a := by
  have hsq : ∀ (l₁ l₂ : List (SoSSquareTerm n)),
      ((l₁ ++ l₂).foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a =
      (l₁.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a +
      (l₂.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a := by
    intro l₁ l₂; induction l₁ with
    | nil => simp
    | cons x xs ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]; ring
  have hax : ∀ (l₁ l₂ : List (SoSAxiomTerm n)),
      ((l₁ ++ l₂).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a =
      (l₁.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a +
      (l₂.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a := by
    intro l₁ l₂; induction l₁ with
    | nil => simp
    | cons x xs ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]; ring
  unfold sosCombPoly
  rw [QMLPoly.evalQ_add, hsq, hax, QMLPoly.evalQ_add, QMLPoly.evalQ_add]
  ring

/-- All distinct nonzero monomials across square polynomials and axiom multipliers of `π`. -/
def sosProofMonos {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : List (Monomial n) :=
  (π.sqTerms.flatMap fun t => t.poly.distinctMonos) ++
    (π.axTerms.flatMap fun t => t.mult.distinctMonos)

/-- The length of `sosProofMonos π` equals `π.monomialSize`. -/
theorem length_sosProofMonos {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    (sosProofMonos π).length = π.monomialSize := by
  have hsq : ∀ ts : List (SoSSquareTerm n),
      (ts.flatMap fun t => t.poly.distinctMonos).length =
        ts.foldl (fun s t => s + t.poly.distinctMonoCount) 0 := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add, ih]
        rw [foldl_add_shift rest _ t.poly.distinctMonoCount]
        rfl
  have hax : ∀ ts : List (SoSAxiomTerm n),
      (ts.flatMap fun t => t.mult.distinctMonos).length =
        ts.foldl (fun s t => s + t.mult.distinctMonoCount) 0 := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add, ih]
        rw [foldl_add_shift rest _ t.mult.distinctMonoCount]
        rfl
  unfold sosProofMonos SoSProof.monomialSize
  rw [List.length_append, hsq, hax]

/-- **Observation 4.9 (`restrictSoSProof`):** any restriction `ρ : RelRestriction k m G.numV`
turns a `SoSProof (relativizeCliqueCNF k m G)` into a `SoSProof (cliqueCNF k G)`. Moreover,
whenever `1 ≤ ℓ` and every surviving monomial from `sosProofMonos π` has domain-degree `< ℓ`,
the restricted proof satisfies `sosProofDomainDeg (cliqueDom k G.numV) π' ≤ 2 * ℓ`. -/
theorem restrictSoSProof {k m ℓ : Nat} (hℓ : 1 ≤ ℓ) {G : CliqueGraph}
    (ρ : RelRestriction k m G.numV) (π : SoSProof (relativizeCliqueCNF k m G))
    (hlow : ∀ M ∈ sosProofMonos π, ∀ M',
      relRestrictMono ρ M = some M' → monoDomainDeg (cliqueDom k G.numV) M' < ℓ) :
    ∃ π' : SoSProof (cliqueCNF k G), sosProofDomainDeg (cliqueDom k G.numV) π' ≤ 2 * ℓ := by
  let sqBase : List (SoSSquareTerm (cliqueN k G.numV)) :=
    π.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, relRestrictPoly ρ t.poly⟩
  let transAx (t : SoSAxiomTerm (relN k m G.numV)) :
      List (SoSSquareTerm (cliqueN k G.numV)) × List (SoSAxiomTerm (cliqueN k G.numV)) :=
    if hmem : t.clause ∈ relativizeCliqueCNF k m G then
      let w := clausePoly_relRestrict_single G ρ hmem
      let sqs := Classical.choose w
      let axs := Classical.choose (Classical.choose_spec w)
      let r' := relRestrictPoly ρ t.mult
      (sqs.map fun s => ⟨t.coeff * s.coeff, mul_nonneg t.coeff_nonneg s.coeff_nonneg, r'.mul s.poly⟩,
       axs.map fun C' => ⟨t.coeff, t.coeff_nonneg, r', C'⟩)
    else ([], [])
  have htransAx_spec : ∀ t ∈ π.axTerms,
      (∀ s ∈ (transAx t).1, ∃ (p₀ : QMLPoly (cliqueN k G.numV)),
        (p₀ = QMLPoly.one (cliqueN k G.numV) ∨
          ∃ l : Lit (cliqueN k G.numV), p₀ = QMLPoly.ofLit l) ∧
        s.poly = (relRestrictPoly ρ t.mult).mul p₀) ∧
      (∀ a ∈ (transAx t).2,
        a.clause ∈ cliqueCNF k G ∧ clauseDomainWidth (cliqueDom k G.numV) a.clause ≤ 2 ∧
        a.mult = relRestrictPoly ρ t.mult) ∧
      ∀ z : Assignment (cliqueN k G.numV),
        (sosCombPoly (transAx t).1 (transAx t).2).evalQ z =
          t.coeff * ((relExtendAssign ρ z |> fun zext =>
            (t.mult.evalQ zext * t.mult.evalQ zext) * (QMLPoly.ofClause t.clause).evalQ zext)) := by
    intro t ht
    have hmem : t.clause ∈ relativizeCliqueCNF k m G :=
      of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
    dsimp only [transAx]
    simp only [hmem, ↓reduceDIte]
    set w := clausePoly_relRestrict_single G ρ hmem
    set sqs := Classical.choose w
    set axs := Classical.choose (Classical.choose_spec w)
    have hspec := Classical.choose_spec (Classical.choose_spec w)
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact ⟨s₀.poly, hspec.1 s₀ hs₀, rfl⟩
    · intro a ha
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp ha
      obtain ⟨hcm, hcw⟩ := hspec.2.1 C' hC'
      exact ⟨hcm, hcw, rfl⟩
    · intro z
      have hsq_sum : ∀ ts : List (SoSSquareTerm (cliqueN k G.numV)),
          ((ts.map fun s => (⟨t.coeff * s.coeff, mul_nonneg t.coeff_nonneg s.coeff_nonneg,
            (relRestrictPoly ρ t.mult).mul s.poly⟩ : SoSSquareTerm (cliqueN k G.numV))).foldr
            (fun s acc => ((s.poly.mul s.poly).scale s.coeff).add acc)
            (QMLPoly.zero (cliqueN k G.numV))).evalQ z =
          t.coeff * ((relRestrictPoly ρ t.mult).evalQ z * (relRestrictPoly ρ t.mult).evalQ z) *
            (ts.map fun s => s.coeff * (s.poly.evalQ z * s.poly.evalQ z)).sum := by
        intro ts
        induction ts with
        | nil => simp
        | cons s rest ih =>
            simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
              QMLPoly.evalQ_mul, List.sum_cons, ih]
            ring
      have hax_sum : ∀ cs : List (Clause (cliqueN k G.numV)),
          ((cs.map fun C' => (⟨t.coeff, t.coeff_nonneg, relRestrictPoly ρ t.mult, C'⟩ :
            SoSAxiomTerm (cliqueN k G.numV))).foldr
            (fun a acc => (((a.mult.mul a.mult).mul (QMLPoly.ofClause a.clause)).scale a.coeff).add acc)
            (QMLPoly.zero (cliqueN k G.numV))).evalQ z =
          t.coeff * ((relRestrictPoly ρ t.mult).evalQ z * (relRestrictPoly ρ t.mult).evalQ z) *
            (cs.map fun C' => (QMLPoly.ofClause C').evalQ z).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons C' rest ih =>
            simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
              QMLPoly.evalQ_mul, List.sum_cons, ih]
            ring
      unfold sosCombPoly
      rw [QMLPoly.evalQ_add, hsq_sum, hax_sum]
      rw [← mul_add, ← hspec.2.2 z, evalQ_relRestrictPoly]
      ring
  let axPairs := π.axTerms.map transAx
  let sqAll := sqBase ++ axPairs.flatMap Prod.fst
  let axAll := axPairs.flatMap Prod.snd
  have hclauses : axAll.all (fun a => decide (a.clause ∈ cliqueCNF k G)) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true ((htransAx_spec t ht).2.1 a ha').1
  have href : (sosCombPoly sqAll axAll).equivBool (QMLPoly.const (cliqueN k G.numV) (-1)) = true := by
    rw [QMLPoly.equivBool_eq_true_iff]
    apply qmlPoly_equiv_of_evalQ_eq
    intro z
    rw [QMLPoly.evalQ_const]
    have hπ_ref : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const (relN k m G.numV) (-1)) :=
      (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hev_orig : (sosCombPoly π.sqTerms π.axTerms).evalQ (relExtendAssign ρ z) = -1 := by
      simpa using QMLPoly.evalQ_eq_of_equiv hπ_ref (relExtendAssign ρ z)
    have hsq_eq : (sosCombPoly sqBase []).evalQ z =
        (π.sqTerms.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero (relN k m G.numV))).evalQ (relExtendAssign ρ z) := by
      dsimp only [sqBase, sosCombPoly]
      rw [QMLPoly.evalQ_add]
      simp only [List.foldr_nil, QMLPoly.evalQ_zero, add_zero]
      induction π.sqTerms with
      | nil => simp
      | cons t rest ih =>
          simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            QMLPoly.evalQ_mul, evalQ_relRestrictPoly] at ih ⊢
          rw [ih]
    have hax_eq : (sosCombPoly (axPairs.flatMap Prod.fst) axAll).evalQ z =
        (π.axTerms.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
          (QMLPoly.zero (relN k m G.numV))).evalQ (relExtendAssign ρ z) := by
      have hlist : ∀ ts : List (SoSAxiomTerm (relN k m G.numV)),
          (∀ t ∈ ts, (sosCombPoly (transAx t).1 (transAx t).2).evalQ z =
            t.coeff * ((t.mult.evalQ (relExtendAssign ρ z) * t.mult.evalQ (relExtendAssign ρ z)) *
              (QMLPoly.ofClause t.clause).evalQ (relExtendAssign ρ z))) →
          (sosCombPoly ((ts.map transAx).flatMap Prod.fst)
            ((ts.map transAx).flatMap Prod.snd)).evalQ z =
          (ts.foldr
            (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
            (QMLPoly.zero (relN k m G.numV))).evalQ (relExtendAssign ρ z) := by
        intro ts hts
        induction ts with
        | nil => simp [sosCombPoly]
        | cons t rest ih =>
            simp only [List.map_cons, List.flatMap_cons, List.foldr_cons]
            rw [sosCombPoly_append_evalQ_local, hts t List.mem_cons_self,
              ih fun x hx => hts x (List.mem_cons_of_mem _ hx), QMLPoly.evalQ_add,
              QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul]
      exact hlist π.axTerms fun t ht => (htransAx_spec t ht).2.2 z
    rw [show sqAll = sqBase ++ axPairs.flatMap Prod.fst from rfl,
      show axAll = [] ++ axAll from rfl, sosCombPoly_append_evalQ_local, hsq_eq, hax_eq]
    dsimp only [sosCombPoly] at hev_orig
    rw [QMLPoly.evalQ_add] at hev_orig
    exact hev_orig
  refine ⟨⟨sqAll, axAll, hclauses, href⟩, ?_⟩
  rw [sosProofDomainDeg_le_iff]
  have hsq_deg_le : ∀ t ∈ π.sqTerms,
      polyDomainDeg (cliqueDom k G.numV) (relRestrictPoly ρ t.poly) ≤ ℓ - 1 := fun t ht =>
    polyDomainDeg_relRestrictPoly_le_of_all hℓ ρ t.poly fun M hM =>
      hlow M (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hM⟩))
  have hax_deg_le : ∀ t ∈ π.axTerms,
      polyDomainDeg (cliqueDom k G.numV) (relRestrictPoly ρ t.mult) ≤ ℓ - 1 := fun t ht =>
    polyDomainDeg_relRestrictPoly_le_of_all hℓ ρ t.mult fun M hM =>
      hlow M (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hM⟩))
  refine ⟨fun s hs => ?_, fun a ha => ?_⟩
  · rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
      dsimp only
      have := hsq_deg_le t ht
      omega
    · obtain ⟨p, hp, hs'⟩ := List.mem_flatMap.mp h2
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      obtain ⟨p₀, hp₀, hs_eq⟩ := (htransAx_spec t ht).1 s hs'
      rw [hs_eq]
      have hp0_deg : polyDomainDeg (cliqueDom k G.numV) p₀ ≤ 1 := by
        rcases hp₀ with rfl | ⟨l, rfl⟩
        · simp [polyDomainDeg_one]
        · exact polyDomainDeg_ofLit_le _ l
      have hmul := polyDomainDeg_mul_le (cliqueDom k G.numV) (relRestrictPoly ρ t.mult) p₀
      have hmult := hax_deg_le t ht
      omega
  · obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, hcw, heqm⟩ := (htransAx_spec t ht).2.1 a ha'
    rw [heqm]
    have hmult := hax_deg_le t ht
    omega

/-- Restriction `ρ` is `BadRel ℓ M` when `M` survives with domain-degree `≥ ℓ`. -/
def BadRel {k m N : Nat} (ℓ : Nat) (M : Monomial (relN k m N)) (ρ : RelRestriction k m N) :
    Prop :=
  ∃ M' : Monomial (cliqueN k N),
    relRestrictMono ρ M = some M' ∧ ℓ ≤ monoDomainDeg (cliqueDom k N) M'

/-- Finset of restrictions in `RelRestriction k m N` that are `BadRel ℓ M`. -/
noncomputable def badRelSet {k m N : Nat} (ℓ : Nat) (M : Monomial (relN k m N)) :
    Finset (RelRestriction k m N) :=
  Finset.univ.filter fun ρ => BadRel ℓ M ρ

private theorem badRel_domain_props {k m N ℓ : Nat} {M : Monomial (relN k m N)}
    {ρ : RelRestriction k m N} (hbad : BadRel ℓ M ρ) :
    ℓ ≤ (monoDomainSet (relDom k m N) M ∩ ρ.1.1).card ∧
    ∀ u : Fin (cliqueN m N), relCliqueVar u ∈ M.vars → cliqueVarBlock u ∉ ρ.1.1 → ρ.2 u = true := by
  obtain ⟨M', hrm, hdeg⟩ := hbad
  let hDc : ρ.1.1.card = k := (Finset.mem_powersetCard.mp ρ.1.2).2
  let emb := ρ.1.1.orderEmbOfFin hDc
  have hno : ∀ v ∈ M.vars, relRestrictVar ρ v ≠ .inl false := by
    intro v hv h0
    unfold relRestrictMono at hrm
    have hany : M.vars.any (fun v => decide (relRestrictVar ρ v = .inl false)) = true :=
      List.any_eq_true.mpr ⟨v, hv, decide_eq_true h0⟩
    simp [hany] at hrm
  have hany_f : (M.vars.any fun v => decide (relRestrictVar ρ v = .inl false)) = false := by
    simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact hno
  have hM'_eq : M' = Monomial.ofList (M.vars.filterMap fun v =>
      match relRestrictVar ρ v with | .inl _ => none | .inr w => some w) := by
    unfold relRestrictMono at hrm
    rw [hany_f] at hrm
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrm
    exact hrm.symm
  constructor
  · have hmap_sub : (monoDomainSet (cliqueDom k N) M').image (fun r => emb r) ⊆
        monoDomainSet (relDom k m N) M ∩ ρ.1.1 := by
      intro i hi
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
      rw [mem_monoDomainSet_iff] at hr
      obtain ⟨w, hw, hdw⟩ := hr
      rw [hM'_eq, Monomial.mem_ofList, List.mem_filterMap] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      unfold relRestrictVar at hvw
      cases hdec : relVarDecode v with
      | s j => simp [hdec] at hvw
      | p _ _ => simp [hdec] at hvw
      | y _ _ => simp [hdec] at hvw
      | c u =>
          rw [hdec] at hvw
          dsimp only at hvw
          cases hemb : embIdx? emb (cliqueVarBlock u) with
          | none =>
              have hemb' : embIdx? (ρ.1.1.orderEmbOfFin hDc) (cliqueVarBlock u) = none := hemb
              rw [hemb'] at hvw; cases hvw
          | some r' =>
              have hemb' : embIdx? (ρ.1.1.orderEmbOfFin hDc) (cliqueVarBlock u) = some r' := hemb
              rw [hemb'] at hvw
              simp only [Option.some.injEq] at hvw
              have hweq : cliqueVar r' (cliqueVarOffset u) = w := hvw
              have hrr' : r = r' := by
                have hc := hdw
                simp only [cliqueDom, Option.some.injEq] at hc
                rw [← hweq, cliqueVarBlock_cliqueVar] at hc
                exact hc.symm
              have hblk : cliqueVarBlock u = emb r := by
                have := (embIdx?_eq_some_iff emb (cliqueVarBlock u) r').mp hemb
                rw [hrr', this]
              have hv_dom : relDom k m N v = some (emb r) := by
                simp [relDom, hdec, hblk]
              exact Finset.mem_inter.mpr
                ⟨(mem_monoDomainSet_iff _ _ _).mpr ⟨v, hv, hv_dom⟩,
                 ρ.1.1.orderEmbOfFin_mem hDc r⟩
    have hcard_img : ((monoDomainSet (cliqueDom k N) M').image (fun r => emb r)).card =
        monoDomainDeg (cliqueDom k N) M' :=
      Finset.card_image_of_injective _ emb.injective
    exact Nat.le_trans hdeg (hcard_img ▸ Finset.card_le_card hmap_sub)
  · intro u huM hinD
    have hnone : embIdx? emb (cliqueVarBlock u) = none := by
      by_contra hsome
      cases hopt : embIdx? emb (cliqueVarBlock u) with
      | none => exact hsome hopt
      | some r =>
          have hr := (embIdx?_eq_some_iff emb (cliqueVarBlock u) r).mp hopt
          exact hinD (hr ▸ ρ.1.1.orderEmbOfFin_mem hDc r)
    have hr_var : relRestrictVar ρ (relCliqueVar u) = .inl (ρ.2 u) := by
      unfold relRestrictVar
      simp only [relVarDecode_relCliqueVar]
      dsimp only [emb] at hnone
      rw [hnone]
    cases hb : ρ.2 u with
    | true => rfl
    | false => exact absurd (by simpa [hb] using hr_var) (hno (relCliqueVar u) huM)

private theorem log2_ge_four_of_sixteen_le {m : Nat} (hm : 16 ≤ m) : 4 ≤ Nat.log2 m := by
  by_contra hlt
  have h1 : m < 2 ^ (Nat.log2 m + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
  have h2 : Nat.log2 m + 1 ≤ 4 := by omega
  have h3 : 2 ^ (Nat.log2 m + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) h2
  omega

private theorem descFactorial_bound_step {m ℓ k : Nat} (hm : 16 * k ≤ m) (hℓk : ℓ ≤ k) :
    15 ^ ℓ * m ^ ℓ ≤ 16 ^ ℓ * Nat.descFactorial m ℓ := by
  induction ℓ with
  | zero => simp
  | succ r ih =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.descFactorial_succ]
      have hfactor : 15 * m ≤ 16 * (m - r) := by omega
      calc (15 ^ r * 15) * (m ^ r * m) = (15 ^ r * m ^ r) * (15 * m) := by ring
        _ ≤ (16 ^ r * Nat.descFactorial m r) * (16 * (m - r)) := Nat.mul_le_mul ih' hfactor
        _ = (16 ^ r * 16) * ((m - r) * Nat.descFactorial m r) := by ring

private theorem choose_case2_arith {m k ℓ ℓ' : Nat} (hm : 16 ≤ m) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkm : k ≤ m / (4 * Nat.log2 m)) (hℓ' : ℓ' ≤ k + ℓ * (Nat.log2 m + 1)) :
    Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * m ^ ℓ ≤
      (4 * k * Nat.log2 m) ^ k * Nat.choose m k := by
  have hlog4 : 4 ≤ Nat.log2 m := log2_ge_four_of_sixteen_le hm
  have hk_mul : k * (4 * Nat.log2 m) ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Nat.log2 m)).mp hkm
  have h16k : 16 * k ≤ m := by nlinarith
  have hkm_le : k ≤ m := by omega
  have hkpos : 1 ≤ k := by omega
  by_cases hℓ'lt : ℓ' < ℓ
  · rw [Nat.choose_eq_zero_of_lt hℓ'lt]
    simp
  have hℓℓ' : ℓ ≤ ℓ' := Nat.le_of_not_lt hℓ'lt
  have h16ℓ' : 16 * ℓ' ≤ 15 * (2 * k * Nat.log2 m) := by nlinarith
  have hpow16ℓ' : (16 * ℓ') ^ ℓ ≤ (15 * (2 * k * Nat.log2 m)) ^ ℓ :=
    Nat.pow_le_pow_left h16ℓ' ℓ
  have hdesc := descFactorial_bound_step h16k hℓk
  have hcore16 : 16 ^ ℓ * (ℓ' ^ ℓ * m ^ ℓ) ≤
      16 ^ ℓ * ((2 * k * Nat.log2 m) ^ ℓ * Nat.descFactorial m ℓ) := by
    calc 16 ^ ℓ * (ℓ' ^ ℓ * m ^ ℓ)
        = (16 * ℓ') ^ ℓ * m ^ ℓ := by rw [Nat.mul_pow]; ring
      _ ≤ (15 * (2 * k * Nat.log2 m)) ^ ℓ * m ^ ℓ := Nat.mul_le_mul_right _ hpow16ℓ'
      _ = (2 * k * Nat.log2 m) ^ ℓ * (15 ^ ℓ * m ^ ℓ) := by rw [Nat.mul_pow]; ring
      _ ≤ (2 * k * Nat.log2 m) ^ ℓ * (16 ^ ℓ * Nat.descFactorial m ℓ) :=
          Nat.mul_le_mul_left _ hdesc
      _ = 16 ^ ℓ * ((2 * k * Nat.log2 m) ^ ℓ * Nat.descFactorial m ℓ) := by ring
  have hcore : ℓ' ^ ℓ * m ^ ℓ ≤ (2 * k * Nat.log2 m) ^ ℓ * Nat.descFactorial m ℓ :=
    Nat.le_of_mul_le_mul_left hcore16 (by positivity)
  have hpow2k : (2 * k * Nat.log2 m) ^ ℓ ≤ (2 * k * Nat.log2 m) ^ k :=
    Nat.pow_le_pow_right (by nlinarith) hℓk
  have h4k_eq : (4 * k * Nat.log2 m) ^ k = 2 ^ k * (2 * k * Nat.log2 m) ^ k := by
    rw [← Nat.mul_pow]; congr 1; ring
  have h2ℓ_le_2k : Nat.choose k ℓ ≤ 2 ^ k := by
    calc Nat.choose k ℓ
        = (Finset.powersetCard ℓ (Finset.univ : Finset (Fin k))).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Finset.univ : Finset (Fin k)).powerset.card :=
          Finset.card_le_card (fun s _ => Finset.mem_powerset.mpr (Finset.subset_univ s))
      _ = 2 ^ k := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hdesc_ℓ' : Nat.choose ℓ' ℓ * ℓ.factorial ≤ ℓ' ^ ℓ := by
    rw [Nat.mul_comm (Nat.choose ℓ' ℓ) ℓ.factorial, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow ℓ' ℓ
  have hm_fac : (m - k).factorial * k.factorial * Nat.choose m k = m.factorial := by
    calc (m - k).factorial * k.factorial * Nat.choose m k
        = Nat.choose m k * k.factorial * (m - k).factorial := by ring
      _ = m.factorial := Nat.choose_mul_factorial_mul_factorial hkm_le
  have hmℓ_fac : Nat.choose (m - ℓ) (k - ℓ) * (k - ℓ).factorial * (m - k).factorial =
      (m - ℓ).factorial := by
    have hsub : (m - ℓ) - (k - ℓ) = m - k := by omega
    have := Nat.choose_mul_factorial_mul_factorial (show k - ℓ ≤ m - ℓ by omega)
    rwa [hsub] at this
  have hdesc_m : Nat.descFactorial m ℓ * (m - ℓ).factorial = m.factorial := by
    calc Nat.descFactorial m ℓ * (m - ℓ).factorial
        = (m - ℓ).factorial * Nat.descFactorial m ℓ := Nat.mul_comm _ _
      _ = m.factorial := Nat.factorial_mul_descFactorial (show ℓ ≤ m by omega)
  have hdesc_k : Nat.choose k ℓ * ℓ.factorial * (k - ℓ).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hℓk
  have hmain_fac :
      Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * m ^ ℓ * ((m - k).factorial * k.factorial) ≤
        ((4 * k * Nat.log2 m) ^ k * Nat.choose m k) * ((m - k).factorial * k.factorial) := by
    calc Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * m ^ ℓ * ((m - k).factorial * k.factorial)
        = (Nat.choose ℓ' ℓ * ℓ.factorial) * Nat.choose k ℓ *
            (Nat.choose (m - ℓ) (k - ℓ) * (k - ℓ).factorial * (m - k).factorial) * m ^ ℓ := by
          rw [← hdesc_k]; ring
      _ = (Nat.choose ℓ' ℓ * ℓ.factorial) * Nat.choose k ℓ * (m - ℓ).factorial * m ^ ℓ := by
          rw [hmℓ_fac]
      _ ≤ ℓ' ^ ℓ * 2 ^ k * (m - ℓ).factorial * m ^ ℓ := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hdesc_ℓ' h2ℓ_le_2k))
      _ = 2 ^ k * (ℓ' ^ ℓ * m ^ ℓ) * (m - ℓ).factorial := by ring
      _ ≤ 2 ^ k * ((2 * k * Nat.log2 m) ^ ℓ * Nat.descFactorial m ℓ) * (m - ℓ).factorial := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcore)
      _ ≤ 2 ^ k * ((2 * k * Nat.log2 m) ^ k * Nat.descFactorial m ℓ) * (m - ℓ).factorial := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow2k))
      _ = (4 * k * Nat.log2 m) ^ k * (Nat.descFactorial m ℓ * (m - ℓ).factorial) := by
          rw [h4k_eq]; ring
      _ = (4 * k * Nat.log2 m) ^ k * m.factorial := by rw [hdesc_m]
      _ = ((4 * k * Nat.log2 m) ^ k * Nat.choose m k) * ((m - k).factorial * k.factorial) := by
          rw [← hm_fac]; ring
  have hfac_pos : 0 < (m - k).factorial * k.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact Nat.le_of_mul_le_mul_right hmain_fac hfac_pos

/-- **Lemma 4.10 (`card_badRelSet_mul_pow_le`):** for `16 ≤ m`, `1 ≤ ℓ ≤ k ≤ m / (4 * Nat.log2 m)`,
and any monomial `M : Monomial (relN k m N)`, at most `(4 * k * Nat.log2 m) ^ k / m ^ ℓ` fraction
of restrictions in `RelRestriction k m N` leave `M` with domain-degree `≥ ℓ`. -/
theorem card_badRelSet_mul_pow_le {k m N ℓ : Nat} (hm : 16 ≤ m) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkm : k ≤ m / (4 * Nat.log2 m)) (M : Monomial (relN k m N)) :
    (badRelSet ℓ M).card * m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m N) := by
  let S := monoDomainSet (relDom k m N) M
  let ℓ' := S.card
  have hlog4 : 4 ≤ Nat.log2 m := log2_ge_four_of_sixteen_le hm
  have h1_4k : 1 ≤ (4 * k * Nat.log2 m) ^ k :=
    Nat.one_le_pow k _ (by nlinarith)
  rw [card_relRestriction]
  by_cases hcase : k + ℓ * (Nat.log2 m + 1) < ℓ'
  · have hm_lt : m < 2 ^ (Nat.log2 m + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have hmℓ_le : m ^ ℓ ≤ 2 ^ (ℓ * (Nat.log2 m + 1)) := by
      rw [Nat.mul_comm ℓ, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) ℓ
    have hforD : ∀ D : SubsetFin m k,
        (Finset.univ.filter fun β : Fin (cliqueN m N) → Bool => BadRel ℓ M (D, β)).card * m ^ ℓ ≤
          2 ^ cliqueN m N := by
      intro D
      have hSD_le : ℓ * (Nat.log2 m + 1) ≤ (S \ D.1).card := by
        have h1 : S.card ≤ (S \ D.1).card + D.1.card := by
          have hs : S ⊆ (S \ D.1) ∪ D.1 := fun x hx =>
            if hxd : x ∈ D.1 then Finset.mem_union_right _ hxd
            else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxd⟩)
          exact Nat.le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)
        have hDc : D.1.card = k := (Finset.mem_powersetCard.mp D.2).2
        change ℓ' ≤ (S \ D.1).card + D.1.card at h1
        omega
      have hex_u : ∀ i : ↥(S \ D.1),
          ∃ u : Fin (cliqueN m N), relCliqueVar u ∈ M.vars ∧ cliqueVarBlock u = i.1 := by
        intro i
        have hiS := (Finset.mem_sdiff.mp i.2).1
        obtain ⟨v, hv, hdv⟩ := (mem_monoDomainSet_iff _ _ _).mp hiS
        unfold relDom at hdv
        cases hdec : relVarDecode v with
        | s _ => simp [hdec] at hdv
        | p _ _ => simp [hdec] at hdv
        | y _ _ => simp [hdec] at hdv
        | c u =>
            rw [hdec] at hdv
            simp only [Option.some.injEq] at hdv
            have hv_eq : relCliqueVar u = v := by
              have := relVarEncode_relVarDecode v
              rw [hdec] at this; exact this
            exact ⟨u, hv_eq ▸ hv, hdv⟩
      let witness : ↥(S \ D.1) → Fin (cliqueN m N) := fun i => Classical.choose (hex_u i)
      have hw_spec : ∀ i, relCliqueVar (witness i) ∈ M.vars ∧ cliqueVarBlock (witness i) = i.1 :=
        fun i => Classical.choose_spec (hex_u i)
      have hw_inj : Function.Injective witness := by
        intro i₁ i₂ h
        ext
        rw [← (hw_spec i₁).2, ← (hw_spec i₂).2, h]
      let T : Finset (Fin (cliqueN m N)) := Finset.univ.image witness
      have hTcard : T.card = (S \ D.1).card := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_coe]
      let goodβ : Finset (Fin (cliqueN m N) → Bool) :=
        Fintype.piFinset fun w => if w ∈ T then {true} else Finset.univ
      have hβ_sub : (Finset.univ.filter fun β => BadRel ℓ M (D, β)) ⊆ goodβ := by
        intro β hβ
        have hbad := (Finset.mem_filter.mp hβ).2
        have hprop := (badRel_domain_props hbad).2
        rw [Fintype.mem_piFinset]
        intro w
        split_ifs with hwT
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwT
          have hinD : cliqueVarBlock (witness i) ∉ D.1 := by
            rw [(hw_spec i).2]
            exact (Finset.mem_sdiff.mp i.2).2
          exact Finset.mem_singleton.mpr (hprop (witness i) (hw_spec i).1 hinD)
        · exact Finset.mem_univ _
      have hcard_good : goodβ.card * 2 ^ T.card = 2 ^ cliqueN m N := by
        have hg : goodβ.card = ∏ w : Fin (cliqueN m N), (if w ∈ T then 1 else 2) := by
          simp only [goodβ, Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun w _ => ?_
          split <;> simp
        have h2T : 2 ^ T.card = ∏ w : Fin (cliqueN m N), (if w ∈ T then 2 else 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          have hfilt : (Finset.univ.filter fun w : Fin (cliqueN m N) => w ∈ T) = T := by
            ext w; simp
          rw [hfilt]
        rw [hg, h2T, ← Finset.prod_mul_distrib]
        have hpt : ∀ w : Fin (cliqueN m N),
            (if w ∈ T then 1 else 2) * (if w ∈ T then 2 else 1) = 2 := fun w => by
          split <;> rfl
        simp only [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hm_le_2T : m ^ ℓ ≤ 2 ^ T.card := by
        rw [hTcard]
        exact Nat.le_trans hmℓ_le (Nat.pow_le_pow_right (by omega) hSD_le)
      calc (Finset.univ.filter fun β => BadRel ℓ M (D, β)).card * m ^ ℓ
          ≤ goodβ.card * m ^ ℓ := Nat.mul_le_mul_right _ (Finset.card_le_card hβ_sub)
        _ ≤ goodβ.card * 2 ^ T.card := Nat.mul_le_mul_left _ hm_le_2T
        _ = 2 ^ cliqueN m N := hcard_good
    have hsub_all : badRelSet ℓ M ⊆ (Finset.univ : Finset (SubsetFin m k)).biUnion
        (fun D => (Finset.univ.filter fun β : Fin (cliqueN m N) → Bool => BadRel ℓ M (D, β)).image
          (fun β => (D, β))) := by
      intro ρ hρ
      simp only [badRelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine Finset.mem_biUnion.mpr ⟨ρ.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨ρ.2, ?_, rfl⟩⟩
      simp [hρ]
    calc (badRelSet ℓ M).card * m ^ ℓ
        ≤ (∑ D ∈ (Finset.univ : Finset (SubsetFin m k)),
            (Finset.univ.filter fun β : Fin (cliqueN m N) → Bool => BadRel ℓ M (D, β)).card) *
              m ^ ℓ := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_le_card hsub_all).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun D _ => Finset.card_image_le))
      _ = ∑ D ∈ (Finset.univ : Finset (SubsetFin m k)),
            (Finset.univ.filter fun β : Fin (cliqueN m N) → Bool => BadRel ℓ M (D, β)).card *
              m ^ ℓ := Finset.sum_mul _ _ _
      _ ≤ ∑ _D ∈ (Finset.univ : Finset (SubsetFin m k)), 2 ^ cliqueN m N :=
          Finset.sum_le_sum fun D _ => hforD D
      _ = Nat.choose m k * 2 ^ cliqueN m N := by
          rw [Finset.sum_const, Finset.card_univ, card_subsetFin, smul_eq_mul]
      _ ≤ (4 * k * Nat.log2 m) ^ k * (Nat.choose m k * 2 ^ cliqueN m N) :=
          Nat.le_mul_of_pos_left _ h1_4k
  · have hℓ' : ℓ' ≤ k + ℓ * (Nat.log2 m + 1) := Nat.le_of_not_lt hcase
    let badD : Finset (SubsetFin m k) :=
      Finset.univ.filter fun D => ℓ ≤ (S ∩ D.1).card
    have hsub_prod : badRelSet ℓ M ⊆ badD ×ˢ (Finset.univ : Finset (Fin (cliqueN m N) → Bool)) := by
      intro ρ hρ
      have hbad := (Finset.mem_filter.mp hρ).2
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (badRel_domain_props hbad).1⟩,
        Finset.mem_univ _⟩
    have hbadD_sub : badD ⊆ (Finset.powersetCard ℓ S).biUnion
        (fun U => (Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1) := by
      intro D hD
      have hcard := (Finset.mem_filter.mp hD).2
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcard
      refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.trans hUsub Finset.inter_subset_left, hUcard⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.trans hUsub Finset.inter_subset_right⟩
    have hforU : ∀ U ∈ Finset.powersetCard ℓ S,
        ((Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1).card ≤
          Nat.choose (m - ℓ) (k - ℓ) := by
      intro U hU
      have hUcard : U.card = ℓ := (Finset.mem_powersetCard.mp hU).2
      let tgt : Finset (Finset (Fin m)) :=
        Finset.powersetCard (k - ℓ) ((Finset.univ : Finset (Fin m)) \ U)
      have hmap : Set.MapsTo (fun D : SubsetFin m k => D.1 \ U)
          ↑((Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1) ↑tgt := by
        intro D hD
        have hUD : U ⊆ D.1 := (Finset.mem_filter.mp hD).2
        have hDc : D.1.card = k := (Finset.mem_powersetCard.mp D.2).2
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hUD, hDc, hUcard]
      have hinj : Set.InjOn (fun D : SubsetFin m k => D.1 \ U)
          ↑((Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1) := by
        intro D₁ hD₁ D₂ hD₂ heq
        have h1 : U ⊆ D₁.1 := (Finset.mem_filter.mp hD₁).2
        have h2 : U ⊆ D₂.1 := (Finset.mem_filter.mp hD₂).2
        ext1
        have hs1 := Finset.sdiff_union_of_subset h1
        have hs2 := Finset.sdiff_union_of_subset h2
        dsimp only at heq
        rw [← hs1, ← hs2, heq]
      calc ((Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1).card
          ≤ tgt.card := Finset.card_le_card_of_injOn (fun D => D.1 \ U) hmap hinj
        _ = Nat.choose (m - ℓ) (k - ℓ) := by
            dsimp only [tgt]
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
              Finset.card_univ, Fintype.card_fin, hUcard]
    have hbadD_card : badD.card ≤ Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) := by
      calc badD.card
          ≤ ∑ U ∈ Finset.powersetCard ℓ S,
              ((Finset.univ : Finset (SubsetFin m k)).filter fun D => U ⊆ D.1).card :=
            (Finset.card_le_card hbadD_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Finset.powersetCard ℓ S, Nat.choose (m - ℓ) (k - ℓ) :=
            Finset.sum_le_sum hforU
        _ = Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    have hbadRel_card : (badRelSet ℓ M).card ≤
        Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * 2 ^ cliqueN m N := by
      calc (badRelSet ℓ M).card
          ≤ (badD ×ˢ (Finset.univ : Finset (Fin (cliqueN m N) → Bool))).card :=
            Finset.card_le_card hsub_prod
        _ = badD.card * 2 ^ cliqueN m N := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool]
        _ ≤ (Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ)) * 2 ^ cliqueN m N :=
            Nat.mul_le_mul_right _ hbadD_card
    have harith := choose_case2_arith hm hℓ hℓk hkm hℓ'
    calc (badRelSet ℓ M).card * m ^ ℓ
        ≤ (Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * 2 ^ cliqueN m N) * m ^ ℓ :=
          Nat.mul_le_mul_right _ hbadRel_card
      _ = (Nat.choose ℓ' ℓ * Nat.choose (m - ℓ) (k - ℓ) * m ^ ℓ) * 2 ^ cliqueN m N := by ring
      _ ≤ ((4 * k * Nat.log2 m) ^ k * Nat.choose m k) * 2 ^ cliqueN m N :=
          Nat.mul_le_mul_right _ harith
      _ = (4 * k * Nat.log2 m) ^ k * (Nat.choose m k * 2 ^ cliqueN m N) := by ring

/-- **Theorem 4.11 (`relativizeClique_sos_size_of_domainDeg_lb`):**
if `16 ≤ m`, `1 ≤ ℓ ≤ k ≤ m / (4 * Nat.log2 m)`, and every `SoSProof (cliqueCNF k G)` requires
`2 * ℓ < sosProofDomainDeg (cliqueDom k G.numV) π'`, then every `SoSProof (relativizeCliqueCNF k m G)`
satisfies `m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize` (and hence `≤ ... * π.size`). -/
theorem relativizeClique_sos_size_of_domainDeg_lb {k m ℓ : Nat} {G : CliqueGraph}
    (hm : 16 ≤ m) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkm : k ≤ m / (4 * Nat.log2 m))
    (hdeg : ∀ π' : SoSProof (cliqueCNF k G), 2 * ℓ < sosProofDomainDeg (cliqueDom k G.numV) π')
    (π : SoSProof (relativizeCliqueCNF k m G)) :
    m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize ∧
    m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * π.size := by
  have hmono_lb : m ^ ℓ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize := by
    by_contra hlt
    simp only [not_le] at hlt
    have hlog4 : 4 ≤ Nat.log2 m := log2_ge_four_of_sixteen_le hm
    have hk_mul : k * (4 * Nat.log2 m) ≤ m :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Nat.log2 m)).mp hkm
    have hk_le_m : k ≤ m := by nlinarith
    have hΩ : 0 < Fintype.card (RelRestriction k m G.numV) := by
      rw [card_relRestriction]
      exact Nat.mul_pos (Nat.choose_pos hk_le_m) (Nat.two_pow_pos _)
    let allBad : Finset (RelRestriction k m G.numV) :=
      (sosProofMonos π).toFinset.biUnion (badRelSet ℓ)
    have hsum : allBad.card * m ^ ℓ ≤
        π.monomialSize * ((4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m G.numV)) :=
      calc allBad.card * m ^ ℓ
          ≤ (∑ M ∈ (sosProofMonos π).toFinset, (badRelSet ℓ M).card) * m ^ ℓ :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ M ∈ (sosProofMonos π).toFinset, (badRelSet ℓ M).card * m ^ ℓ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _M ∈ (sosProofMonos π).toFinset,
              (4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m G.numV) :=
            Finset.sum_le_sum fun M _ => card_badRelSet_mul_pow_le hm hℓ hℓk hkm M
        _ = (sosProofMonos π).toFinset.card *
              ((4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m G.numV)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ π.monomialSize *
              ((4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m G.numV)) := by
            rw [← length_sosProofMonos π]
            exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    have hstrict : allBad.card * m ^ ℓ < Fintype.card (RelRestriction k m G.numV) * m ^ ℓ :=
      calc allBad.card * m ^ ℓ
          ≤ π.monomialSize * ((4 * k * Nat.log2 m) ^ k * Fintype.card (RelRestriction k m G.numV)) :=
            hsum
        _ = ((4 * k * Nat.log2 m) ^ k * π.monomialSize) * Fintype.card (RelRestriction k m G.numV) := by
            ring
        _ < m ^ ℓ * Fintype.card (RelRestriction k m G.numV) := Nat.mul_lt_mul_of_pos_right hlt hΩ
        _ = Fintype.card (RelRestriction k m G.numV) * m ^ ℓ := Nat.mul_comm _ _
    have hcard : allBad.card < Fintype.card (RelRestriction k m G.numV) :=
      Nat.lt_of_mul_lt_mul_right hstrict
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ ∉ allBad := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have hsub_u : (Finset.univ : Finset (RelRestriction k m G.numV)) ⊆ allBad := fun ρ _ => hall ρ
      have := Finset.card_le_card hsub_u
      rw [Finset.card_univ] at this
      omega
    have hlow : ∀ M ∈ sosProofMonos π, ∀ M',
        relRestrictMono ρ M = some M' → monoDomainDeg (cliqueDom k G.numV) M' < ℓ := by
      intro M hM M' hrm
      by_contra hge
      exact hρ (Finset.mem_biUnion.mpr ⟨M, List.mem_toFinset.mpr hM,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M', hrm, Nat.le_of_not_lt hge⟩⟩⟩)
    obtain ⟨π', hπ'⟩ := restrictSoSProof hℓ ρ π hlow
    have hlb := hdeg π'
    omega
  exact ⟨hmono_lb, Nat.le_trans hmono_lb (Nat.mul_le_mul_left _ π.monomialSize_le_size)⟩

/-! ## Section 4: `Theorem 4.12` Tight `m^{Ω(k)}` `SoS` Size LB vs. `DAGRes` UB -/

private theorem nat_mul_succ_le_two_pow_self {B : Nat} (hB : 8 ≤ B) :
    ∀ q : Nat, B ≤ q → B * (q + 1) ≤ 2 ^ q := by
  have hbase : ∀ b : Nat, 8 ≤ b → b * (b + 1) ≤ 2 ^ b := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
        by_cases h8 : b < 8
        · have hb7 : b = 7 := by omega
          subst hb7; decide
        · have ih' := ih (by omega)
          have hstep : (b + 1) * (b + 2) ≤ 2 * (b * (b + 1)) := by nlinarith
          calc (b + 1) * (b + 1 + 1) = (b + 1) * (b + 2) := by ring
            _ ≤ 2 * (b * (b + 1)) := hstep
            _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih'
            _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases hqB : q < B
      · have hqeq : q + 1 = B := by omega
        rw [hqeq]
        exact hbase B hB
      · have ih' := ih (by omega)
        have hstep : B * (q + 2) ≤ 2 * (B * (q + 1)) := by nlinarith
        calc B * (q + 1 + 1) = B * (q + 2) := by ring
          _ ≤ 2 * (B * (q + 1)) := hstep
          _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Pure `Nat` asymptotic threshold: for any fixed exponent `C`, `(4 * Nat.log2 m) ^ C ≤ m` for all
sufficiently large `m`. -/
theorem log2_pow_eventually_le (C : Nat) :
    ∃ m₀ : Nat, 16 ≤ m₀ ∧ ∀ m : Nat, m₀ ≤ m → (4 * Nat.log2 m) ^ C ≤ m := by
  let C' := max C 1
  let B := 4 * (C' + 1)
  have hB : 8 ≤ B := by dsimp [B, C']; omega
  refine ⟨max 16 (2 ^ ((C' + 1) * B)), Nat.le_max_left _ _, fun m hm => ?_⟩
  have hm_pow : 2 ^ ((C' + 1) * B) ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hm16 : 16 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hm0 : 0 < m := by omega
  let r := Nat.log2 m
  have hr_lt : m < 2 ^ (r + 1) := by
    dsimp [r]; rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
  have h2r_le : 2 ^ r ≤ m := Nat.log2_self_le (Nat.ne_of_gt hm0)
  have hr_ge : (C' + 1) * B ≤ r := by
    by_contra hlt
    have hpow : 2 ^ (r + 1) ≤ 2 ^ ((C' + 1) * B) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let q := r / (C' + 1)
  have hqB : B ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < C' + 1), Nat.mul_comm]
    exact hr_ge
  have hrem : r < (C' + 1) * (q + 1) := by
    have := Nat.lt_div_mul_add (a := r) (b := C' + 1) (by omega)
    dsimp [q]; nlinarith
  have h4r : 4 * r ≤ 2 ^ q := by
    have h1 : 4 * r ≤ B * (q + 1) := by dsimp [B]; nlinarith
    exact Nat.le_trans h1 (nat_mul_succ_le_two_pow_self hB q hqB)
  have hC_le : C ≤ C' := Nat.le_max_left _ _
  have hpowC : (4 * r) ^ C ≤ (4 * r) ^ C' := Nat.pow_le_pow_right (by
    have := log2_ge_four_of_sixteen_le hm16; omega) hC_le
  have hpow2 : (4 * r) ^ C' ≤ (2 ^ q) ^ C' := Nat.pow_le_pow_left h4r C'
  have hq_mul : q * C' ≤ r := by
    calc q * C' ≤ q * (C' + 1) := Nat.mul_le_mul_left q (by omega)
      _ ≤ r := Nat.div_mul_le_self r (C' + 1)
  calc (4 * Nat.log2 m) ^ C ≤ (4 * r) ^ C' := hpowC
    _ ≤ (2 ^ q) ^ C' := hpow2
    _ = 2 ^ (q * C') := (Nat.pow_mul 2 q C').symm
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hq_mul
    _ ≤ m := h2r_le

/-- **Theorem 4.12 (`relativized_expanderClique_tight_size_degree`, `[P2-TR15-KMIN]`):**
Given `16 ≤ m`, `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, and any unsatisfiable right-hand side `b` of
`explicitExpanderMat (expN₀ * k)`:
1. `relativizeCliqueCNF k m (expanderPartiteGraph k b).toCliqueGraph` is an unsatisfiable `4`-CNF
   with `O(k * m)` variables and `O(k^2 * m^2)` clauses (`[TR15-E3]`).
2. General `DAGRes` refutes it in width `≤ 2 * k + 1` and size `k^{O(k)} · m^k`.
3. Every `SoSProof` satisfies the exact size lower bound
   `m ^ ((k / 40000 - 1) / 2) ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize`
   (with `2 ≤ (k / 40000 - 1) / 2` and `k / 100000 ≤ (k / 40000 - 1) / 2`).
4. In the polynomial-growth regime `k ^ q ≤ m ^ p` with `80000 * p < q` (`480000 * q ≤ k`,
   `m ≥ m₀(q)`), `SoS` requires `m^{k / (320000 * q)}` monomials while `DAGRes` refutes in size
   `m ^ (4 * k)` and width `2 * k + 1`. -/
theorem relativized_expanderClique_tight_size_degree {k m : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m))
    (b : Fin (2 * (expN₀ * k)) → Bool)
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    let G := (expanderPartiteGraph k b).toCliqueGraph
    let F := relativizeCliqueCNF k m G
    let ℓ₀ := (k / 40000 - 1) / 2
    -- (1) Unsatisfiability, 4-CNF width, O(k*m) variables, O(k^2*m^2) clauses (`[TR15-E3]`):
    F.Unsatisfiable ∧
    cnfWidth F ≤ 4 ∧
    relN k m G.numV ≤ (5 + 2 * expBlockSize) * k * m ∧
    F.length ≤ (7 + 3 * expBlockSize * expBlockSize) * k * k * m * m ∧
    -- (2) Simultaneous `DAGRes` upper bound: width `≤ 2k + 1`, size `≤ (64 * k^2 * expBlockSize * m)^k`:
    (∃ π_res : DAGResProof F,
      π_res.width ≤ 2 * k + 1 ∧
      π_res.size ≤ (64 * k * k * expBlockSize * m) ^ k) ∧
    -- (3) Exact `SoS` monomial-size and size lower bound (`2 ≤ ℓ₀`, `k / 100000 ≤ ℓ₀`):
    (2 ≤ ℓ₀ ∧ k / 100000 ≤ ℓ₀ ∧
      ∀ π : SoSProof F,
        m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize ∧
        m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.size) ∧
    -- (4) Asymptotic `m^{Ω(k)}` lower bound vs. `m^{O(k)}` upper bound when `k^q ≤ m^p`, `80000 * p < q`:
    (∀ p q : Nat, 80000 * p < q → 480000 * q ≤ k → k ^ q ≤ m ^ p →
      (4 * Nat.log2 m) ^ (160000 * q) ≤ m → 64 * expBlockSize ≤ m →
      (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
      ∀ π : SoSProof F,
        m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size) := by
  intro G F ℓ₀
  have hlog4 : 4 ≤ Nat.log2 m := log2_ge_four_of_sixteen_le hm
  have hk_mul : k * (4 * Nat.log2 m) ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Nat.log2 m)).mp hk_max
  have hk_le_m : k ≤ m := by nlinarith
  have hGnumV : G.numV = k * expBlockSize := rfl
  have hNpos : 1 ≤ G.numV := Nat.mul_pos (by omega) one_le_expBlockSize
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  -- Size bounds (`4`-CNF, `O(k * m)` variables, `O(k^2 * m^2)` clauses):
  have hvar_b' : relN k m G.numV ≤ (5 + 2 * expBlockSize) * k * m := by
    have hv := (relativizeCliqueCNF_size_bounds k m hk1 hm1 G hNpos).1
    rw [hGnumV] at hv
    calc relN k m G.numV ≤ 5 * k * m + 2 * (k * expBlockSize) * m := hv
      _ = (5 + 2 * expBlockSize) * k * m := by ring
  have hcl_b' : F.length ≤ (7 + 3 * expBlockSize * expBlockSize) * k * k * m * m := by
    have hcl_raw := (relativizeCliqueCNF_size_bounds k m hk1 hm1 G hNpos).2
    calc F.length ≤ (7 * k * k + 3 * G.numV * G.numV) * m * m := hcl_raw
      _ = (7 * k * k + 3 * (k * expBlockSize) * (k * expBlockSize)) * m * m := by rw [hGnumV]
      _ = (7 + 3 * expBlockSize * expBlockSize) * k * k * m * m := by ring
  -- `DAGRes` upper bound (`Proposition 4.7` + `Proposition 3.2`):
  obtain ⟨π_base, hw_base, hsz_base⟩ := expanderClique_unsat_and_dagRes_ub hk2 b hunsat
  obtain ⟨π_res, hw_res, hsz_res⟩ := relativizeClique_dagRes_ub hm1 π_base
  have hw_res' : π_res.width ≤ 2 * k + 1 := by omega
  have hsz_res' : π_res.size ≤ (64 * k * k * expBlockSize * m) ^ k := by
    have hch : Nat.choose m k ≤ m ^ k := by
      have h1 : Nat.choose m k * k.factorial ≤ m ^ k * k.factorial :=
        calc Nat.choose m k * k.factorial
            = k.factorial * Nat.choose m k := Nat.mul_comm _ _
          _ = Nat.descFactorial m k := (Nat.descFactorial_eq_factorial_mul_choose m k).symm
          _ ≤ m ^ k := Nat.descFactorial_le_pow m k
          _ ≤ m ^ k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
      exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos k)
    let B := 16 * k * (k * expBlockSize)
    have hB2 : 3 ≤ B := by
      dsimp [B]
      have := one_le_expBlockSize
      nlinarith
    have hBk_3 : 3 ≤ B ^ k := Nat.le_trans hB2 (Nat.le_self_pow (by omega) B)
    have hbase_le : π_base.size ≤ 2 * B ^ k := by
      change π_base.size ≤ B ^ k + 3 at hsz_base
      omega
    have hB10 : 10 * k + 2 ≤ B := by
      dsimp [B]
      have := one_le_expBlockSize
      nlinarith
    have h10k : 10 * k + 2 ≤ 2 * B ^ k :=
      calc 10 * k + 2 ≤ B := hB10
        _ ≤ B ^ k := Nat.le_self_pow (by omega) B
        _ ≤ 2 * B ^ k := by omega
    have h2k_le : 6 ≤ 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc π_res.size ≤ 2 * π_base.size * Nat.choose m k + (10 * k + 2) * m ^ k := hsz_res
      _ ≤ 2 * (2 * B ^ k) * m ^ k + 2 * B ^ k * m ^ k :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hbase_le) hch)
            (Nat.mul_le_mul_right _ h10k)
      _ = 6 * (B ^ k * m ^ k) := by ring
      _ ≤ 2 ^ k * (B ^ k * m ^ k) := Nat.mul_le_mul_right _ h2k_le
      _ ≤ 4 ^ k * (B ^ k * m ^ k) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
      _ = (4 * B * m) ^ k := by rw [← Nat.mul_pow, ← Nat.mul_pow]; ring
      _ = (64 * k * k * expBlockSize * m) ^ k := by dsimp [B]; congr 1; ring
  -- `ℓ₀` invariants & `SoS` lower bound (`Theorem 4.11` + `Theorem 3.9`):
  have hℓ₀_ge2 : 2 ≤ ℓ₀ := by dsimp [ℓ₀]; omega
  have hℓ₀_100 : k / 100000 ≤ ℓ₀ := by dsimp [ℓ₀]; omega
  have hℓ₀_le_k : ℓ₀ ≤ k := by dsimp [ℓ₀]; omega
  have hℓ₀_2lt : 2 * ℓ₀ < k / 40000 := by dsimp [ℓ₀]; omega
  have hdeg_lb := (expanderClique_sos_domainDeg_lb hk2 b hunsat).2
  have hsos_lb : ∀ π : SoSProof F,
      m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize ∧
      m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.size := fun π =>
    relativizeClique_sos_size_of_domainDeg_lb hm (by omega : 1 ≤ ℓ₀) hℓ₀_le_k hk_max
      (fun π' => Nat.lt_of_lt_of_le hℓ₀_2lt (hdeg_lb π').1) π
  refine ⟨dagRes_sound π_res, relativizeCliqueCNF_width_le_four k m G, hvar_b', hcl_b',
    ⟨π_res, hw_res', hsz_res'⟩, ⟨hℓ₀_ge2, hℓ₀_100, hsos_lb⟩, ?_⟩
  intro p q hpq hkq hkmp hlogm hexp
  have hq_pos : 1 ≤ q := by omega
  have hkm4 : 64 * k * k * expBlockSize * m ≤ m ^ 4 := by
    have h64 : 64 * expBlockSize ≤ m := hexp
    calc 64 * k * k * expBlockSize * m = (64 * expBlockSize) * k * k * m := by ring
      _ ≤ m * m * m * m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h64 hk_le_m) hk_le_m) (le_refl m)
      _ = m ^ 4 := by ring
  refine ⟨⟨π_res, hw_res',
    calc π_res.size ≤ (64 * k * k * expBlockSize * m) ^ k := hsz_res'
      _ ≤ (m ^ 4) ^ k := Nat.pow_le_pow_left hkm4 k
      _ = m ^ (4 * k) := by rw [← Nat.pow_mul]⟩, fun π => ?_⟩
  obtain ⟨hm_lb, hsz_lb⟩ := hsos_lb π
  have hMpos : 0 < m ^ (160000 * p * k + k) := Nat.pow_pos (by omega : 0 < m)
  have hpow_main : (m ^ ℓ₀) ^ (160000 * q) ≤
      m ^ (160000 * p * k + k) * π.monomialSize ^ (160000 * q) := by
    have hpow_split : (4 * k * Nat.log2 m) ^ (k * (160000 * q)) =
        ((4 * Nat.log2 m) ^ (160000 * q)) ^ k * (k ^ q) ^ (160000 * k) := by
      have h4km : 4 * k * Nat.log2 m = (4 * Nat.log2 m) * k := by ring
      rw [h4km, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      · rw [Nat.mul_comm k (160000 * q)]
      · congr 1; ring
    calc (m ^ ℓ₀) ^ (160000 * q)
        ≤ ((4 * k * Nat.log2 m) ^ k * π.monomialSize) ^ (160000 * q) :=
          Nat.pow_le_pow_left hm_lb _
      _ = (4 * k * Nat.log2 m) ^ (k * (160000 * q)) * π.monomialSize ^ (160000 * q) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
      _ = ((4 * Nat.log2 m) ^ (160000 * q)) ^ k * (k ^ q) ^ (160000 * k) *
            π.monomialSize ^ (160000 * q) := by
          rw [hpow_split]
      _ ≤ m ^ k * (m ^ p) ^ (160000 * k) * π.monomialSize ^ (160000 * q) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hlogm k)
            (Nat.pow_le_pow_left hkmp _))
      _ = m ^ (160000 * p * k + k) * π.monomialSize ^ (160000 * q) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have hexp_gap : 160000 * p * k + k + k / 2 ≤ ℓ₀ * (160000 * q) := by
    have h1 : 2 * k ≤ 160000 * ℓ₀ + 240000 := by dsimp [ℓ₀]; omega
    have hq1 : 2 * q * k ≤ ℓ₀ * (160000 * q) + 240000 * q := by
      calc 2 * q * k = q * (2 * k) := by ring
        _ ≤ q * (160000 * ℓ₀ + 240000) := Nat.mul_le_mul_left q h1
        _ = ℓ₀ * (160000 * q) + 240000 * q := by ring
    have hq2 : (80000 * p + 1) * (2 * k) ≤ q * (2 * k) := Nat.mul_le_mul_right (2 * k) hpq
    have hlin1 : 160000 * p * k + 2 * k ≤ 2 * q * k := by
      calc 160000 * p * k + 2 * k = (80000 * p + 1) * (2 * k) := by ring
        _ ≤ q * (2 * k) := hq2
        _ = 2 * q * k := by ring
    omega
  have hm_lhs : m ^ (160000 * p * k + k) * m ^ (k / 2) ≤ (m ^ ℓ₀) ^ (160000 * q) := by
    rw [← Nat.pow_add, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp_gap
  have hcancel : m ^ (k / 2) ≤ π.monomialSize ^ (160000 * q) :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hm_lhs hpow_main) hMpos
  have hdiv_pow : (k / (320000 * q)) * (160000 * q) ≤ k / 2 := by
    have h1 : 2 * ((k / (320000 * q)) * (160000 * q)) =
        (k / (320000 * q)) * (320000 * q) := by ring
    have hdm := Nat.div_mul_le_self k (320000 * q)
    omega
  have hroot_pow : (m ^ (k / (320000 * q))) ^ (160000 * q) ≤ π.monomialSize ^ (160000 * q) := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv_pow) hcancel
  have hfinal_mono : m ^ (k / (320000 * q)) ≤ π.monomialSize :=
    (Nat.pow_le_pow_iff_left (by omega : 160000 * q ≠ 0)).mp hroot_pow
  exact ⟨hfinal_mono, Nat.le_trans hfinal_mono π.monomialSize_le_size⟩

/-- **Existential Family Form of `Theorem 4.12` (`relativized_expanderClique_exists_family`):**
for all `16 ≤ m` and `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, there explicitly exists an unsatisfiable
`4`-CNF `F` of `O(k * m)` variables and `O(k^2 * m^2)` clauses (`[TR15-E3]`) admitting `DAGRes`
refutation in width `2k + 1` and size `k^{O(k)} · m^k` while requiring `SoS` monomial size
`m^{Ω(k)}` whenever `k^q ≤ m^p` (`80000 * p < q`) and `m ≥ m₀(q)`. -/
theorem relativized_expanderClique_exists_family {k m : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m)) :
    ∃ (b : Fin (2 * (expN₀ * k)) → Bool),
      let G := (expanderPartiteGraph k b).toCliqueGraph
      let F := relativizeCliqueCNF k m G
      let ℓ₀ := (k / 40000 - 1) / 2
      F.Unsatisfiable ∧
      cnfWidth F ≤ 4 ∧
      relN k m G.numV ≤ (5 + 2 * expBlockSize) * k * m ∧
      F.length ≤ (7 + 3 * expBlockSize * expBlockSize) * k * k * m * m ∧
      (∃ π_res : DAGResProof F,
        π_res.width ≤ 2 * k + 1 ∧
        π_res.size ≤ (64 * k * k * expBlockSize * m) ^ k) ∧
      (2 ≤ ℓ₀ ∧ k / 100000 ≤ ℓ₀ ∧
        ∀ π : SoSProof F,
          m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.monomialSize ∧
          m ^ ℓ₀ ≤ (4 * k * Nat.log2 m) ^ k * π.size) ∧
      (∀ p q : Nat, 80000 * p < q → 480000 * q ≤ k → k ^ q ≤ m ^ p →
        (4 * Nat.log2 m) ^ (160000 * q) ≤ m → 64 * expBlockSize ≤ m →
        (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
        ∀ π : SoSProof F,
          m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size) := by
  have hn : 1 ≤ expN₀ * k := by dsimp [expN₀]; omega
  obtain ⟨b, hb⟩ := exists_unsat_f2_rhs (expN₀ * k) hn (explicitExpanderMat (expN₀ * k))
  exact ⟨b, relativized_expanderClique_tight_size_degree hm hk_min hk_max b hb⟩

end PNP.RelativizedSoSSizeLB


