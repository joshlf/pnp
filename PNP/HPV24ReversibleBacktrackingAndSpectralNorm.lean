/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore

/-!
# Reversible Backtracking, Error Accumulation, & Spectral-Norm Lower Bounds (`HPV '21/'24`)

This module formalizes Section 4 of William M. Hoza, Edward Pyne, and Salil Vadhan, *Limitations
of the Impagliazzo–Nisan–Wigderson Pseudorandom Generator Against Permutation Branching Programs*
(*COCOON 2021*, LNCS 13025, `doi:10.1007/978-3-030-89543-3_1`; *Algorithmica* 86:3153–3185,
2024, `doi:10.1007/s00453-024-01251-2`), establishing error accumulation across INW levels via
reversible backtracking and proving both the large-alphabet width-2 lower bound (`Theorem 4.9`)
and the binary-alphabet spectral-norm lower bound (`Theorem 4.12`).

## Main Contents

1. **Consistently Labeled & Reversible Graphs (`Section 1`, Defs. 4.1–4.3, Rem. 4.2, Lem. 4.4):**
   - `IsConsistentlyLabeled`, `constGraphProg` (constant-transition permutation ROBP `G^{(2^k)}`),
     `IsReversible`, `wordInv`, and `hpv24_lemma4_4` (`G^{2m}[v, (σ, π(σ))] = v`).
2. **`π`-Balanced Backtracking Tower & Branching Process (`Section 2`, Def. 4.6, Claims 4.7–4.8,
   Lemma 4.5):**
   - Constructs a genuinely undirected (`IsSymmetricWalk`) fiber-swapping involution on each seed
     level (`exists_balanced_involution`), maintains `IsBalanced π` inductively (`Claim 4.7`),
     proves the exact matrix squaring recurrence `W_{G^{2^{k+1}}} ◦ INW_{k+1} = q_k I + (1 - q_k)
     (W_{G^{2^k}} ◦ INW_k)²` (`Claim 4.8`), and bounds the branching-process distribution
     `branchWeight` via Markov's inequality (`hpv24_lemma4_5`, handling both `∃ i, 1 ≤ lam i`
     and irrational `lam i < 1` via exact rational approximation).
3. **Large-Alphabet Width-2 Lower Bound (`Section 3`, Lem. 4.10, Repaired Claim 4.11, Thm. 4.9):**
   - Instantiates `Lemma 4.5` on lazy `ℤ₂` (`lazyZ2Graph`, exact `(1 + (1 - 2 δ)^m) / 2` power
     formula) for `hpv24_lemma4_10`, plus the explicit `ℓ = 2` boundary witness (`297 / 400 < 3 / 4`,
     confirming `ℓ ≥ 4` is load-bearing).
   - Constructs unified block-embedding machinery (`embedSubTower`, `embedSubProg`) with repaired
     tail index `j ≥ i + t` and ignored suffix `2^ℓ - 2^{i+t}` (fixing the published `j ≥ t`
     block-overwrite bug, witnessed explicitly at `ℓ = 6, t = 3, i = 2` in
     `hpv24_erratum_f4_overwrite_witness`), proving `hpv24_claim4_11` and `hpv24_theorem4_9`.
4. **Spectral-Norm Lower Bound on Undirected Cycles (`Section 4`, Defs. 4.13–4.14, Lem. 4.15,
   Claim 4.16, Thm. 4.12):**
   - Proves the Rayleigh lower bound for `SpecNormLe`, constructs the 2-regular undirected cycle
     `cycleGraph m` with exact eigenvector `v₂(k) = cos(2 π k / m)` and eigenvalue `cos(2 π / m)`,
     proves existence of a mixing-threshold width `m = Θ(√n)` (`4 ≤ m ≤ 7 √n + 7`,
     `1 / 9 ≤ cos(2 π / m)^n < 1 / 3`), establishes `hpv24_lemma4_15` (`> 42 / 100 > 1 / 3` gap),
     and lifts via `embedSubTower` + `padWidthPermProg` to `hpv24_claim4_16` and `hpv24_theorem4_12`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.HPV24ReversibleBacktrackingAndSpectralNorm

open scoped BigOperators Matrix
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore

/-! ## Section 1: Consistently Labeled & Reversible Graphs (Defs. 4.1–4.3, Rem. 4.2, Lem. 4.4) -/

section ReversibleGraphs

/-- **Consistently labeled graph (`Definition 4.1`):**
every edge label `a : Fin d` induces a bijection on vertices `Fin w`. -/
def IsConsistentlyLabeled {w d : ℕ} (G : LabelledGraph (Fin w) (Fin d)) : Prop :=
  ∀ a : Fin d, Function.Bijective (fun v : Fin w => G.nbr v a)

/-- The constant-transition branching program `G^{(2^k)}` of length `2 ^ k`, width `w`, and
alphabet size `d` that applies `G.nbr` at every layer (`Remark 4.2`). -/
def constGraphProg {w d : ℕ} (G : LabelledGraph (Fin w) (Fin d)) : (k : ℕ) → Prog w (Fin d) k
  | 0 => G.nbr
  | k + 1 => ((constGraphProg G k, constGraphProg G k) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- **Remark 4.2:** If `G` is consistently labeled, then `constGraphProg G k` is a permutation
branching program. -/
theorem constGraphProg_isPermProg {w d : ℕ} {G : LabelledGraph (Fin w) (Fin d)}
    (hG : IsConsistentlyLabeled G) : ∀ k : ℕ, IsPermProg (constGraphProg G k)
  | 0 => (isPermProg_zero_iff G.nbr).mpr hG
  | k + 1 => (isPermProg_succ_iff _ _).mpr
      ⟨constGraphProg_isPermProg hG k, constGraphProg_isPermProg hG k⟩

/-- The uniform expected transition matrix of `constGraphProg G k` equals `(walkMat G) ^ (2 ^ k)`. -/
theorem uniMat_constGraphProg {w d : ℕ} (G : LabelledGraph (Fin w) (Fin d)) :
    ∀ k : ℕ, uniMat (constGraphProg G k) = (walkMat G) ^ (2 ^ k)
  | 0 => by
    ext u v
    simp only [pow_zero, pow_one, uniMat, avgMat, transMat, walkMat, constGraphProg, run]
    rfl
  | k + 1 => by
    have hsucc : uniMat (constGraphProg G (k + 1)) =
        uniMat (constGraphProg G k) * uniMat (constGraphProg G k) :=
      uniMat_succ (constGraphProg G k) (constGraphProg G k)
    rw [hsucc, uniMat_constGraphProg G k, pow_succ, pow_mul, sq]

/-- **Reversible labelled graph (`Definition 4.3`):**
there exists an involution `π : Fin d → Fin d` such that following label `a` then `π a` returns
every vertex `v` to itself. -/
def IsReversible {w d : ℕ} (G : LabelledGraph (Fin w) (Fin d)) (π : Fin d → Fin d) : Prop :=
  (∀ a : Fin d, π (π a) = a) ∧ ∀ (v : Fin w) (a : Fin d), G.nbr (G.nbr v a) (π a) = v

/-- Every reversible graph is consistently labeled (since `G.nbr · (π a)` inverts `G.nbr · a`). -/
theorem IsReversible.consistentlyLabeled {w d : ℕ} {G : LabelledGraph (Fin w) (Fin d)}
    {π : Fin d → Fin d} (hG : IsReversible G π) : IsConsistentlyLabeled G := by
  intro a
  refine ⟨fun u v huv => ?_, fun v => ⟨G.nbr v (π a), ?_⟩⟩
  · have := congrArg (fun x => G.nbr x (π a)) huv
    simpa only [hG.2 u a, hG.2 v a] using this
  · have h1 := hG.2 v (π a)
    rwa [hG.1 a] at h1

/-- Reversal-involution `π(σ) = (π(σ_m), ..., π(σ_1))` on balanced-tree words `Word (Fin d) k`. -/
def wordInv {d : ℕ} (π : Fin d → Fin d) : {k : ℕ} → Word (Fin d) k → Word (Fin d) k
  | 0, a => π a
  | k + 1, x =>
    let p : Word (Fin d) k × Word (Fin d) k := x
    ((wordInv π p.2, wordInv π p.1) : Word (Fin d) k × Word (Fin d) k)

/-- `wordInv π` is an involution whenever `π` is an involution. -/
theorem wordInv_involutive {d : ℕ} {π : Fin d → Fin d} (hπ : ∀ a, π (π a) = a) :
    ∀ {k : ℕ} (x : Word (Fin d) k), wordInv π (wordInv π x) = x
  | 0, a => hπ a
  | k + 1, x => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change (wordInv π (wordInv π x₁), wordInv π (wordInv π x₂)) = (x₁, x₂)
    rw [wordInv_involutive hπ x₁, wordInv_involutive hπ x₂]

/-- **Lemma 4.4 (`hpv24_lemma4_4`):**
For any `π`-reversible graph `G`, following any word `x : Word (Fin d) k` and then its reverse
involution `wordInv π x` returns every vertex `v` to itself. -/
theorem hpv24_lemma4_4 {w d : ℕ} {G : LabelledGraph (Fin w) (Fin d)} {π : Fin d → Fin d}
    (hG : IsReversible G π) :
    ∀ {k : ℕ} (v : Fin w) (x : Word (Fin d) k),
      run (constGraphProg G k) (run (constGraphProg G k) v x) (wordInv π x) = v
  | 0, v, a => hG.2 v a
  | k + 1, v, x => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change run (constGraphProg G k) (run (constGraphProg G k)
      (run (constGraphProg G k) (run (constGraphProg G k) v x₁) x₂)
      (wordInv π x₂)) (wordInv π x₁) = v
    rw [hpv24_lemma4_4 hG _ x₂, hpv24_lemma4_4 hG v x₁]

/-- Matrix form of Lemma 4.4: `transMat (constGraphProg G (k + 1)) (x, wordInv π x) = 1`. -/
theorem transMat_constGraphProg_backtrack {w d : ℕ} {G : LabelledGraph (Fin w) (Fin d)}
    {π : Fin d → Fin d} (hG : IsReversible G π) {k : ℕ} (x : Word (Fin d) k) :
    transMat (constGraphProg G (k + 1)) ((x, wordInv π x) : Word (Fin d) k × Word (Fin d) k) =
      (1 : Matrix (Fin w) (Fin w) ℝ) := by
  ext s t
  simp only [transMat, Matrix.one_apply]
  have hrun : run (constGraphProg G (k + 1)) s
      ((x, wordInv π x) : Word (Fin d) k × Word (Fin d) k) = s := hpv24_lemma4_4 hG s x
  rw [hrun]

end ReversibleGraphs

/-! ## Section 2: `π`-Balanced Backtracking Tower, Branching Process, & Lemma 4.5 -/

section BacktrackingAndLemma45

/-- **Balanced generator with respect to `π` (`Definition 4.6`):**
every output word `y` and its reverse-involution `wordInv π y` have equal preimage cardinalities. -/
def IsBalanced {d : ℕ} (π : Fin d → Fin d) {X : Type} [Fintype X] {k : ℕ}
    (gen : X → Word (Fin d) k) : Prop :=
  ∀ y : Word (Fin d) k,
    (Finset.univ.filter fun x : X => gen x = y).card =
      (Finset.univ.filter fun x : X => gen x = wordInv π y).card

/-- The 1-regular graph induced by a vertex map `σ : V → V`. -/
def involutionGraph {V : Type} (σ : V → V) : LabelledGraph V (Fin 1) :=
  ⟨fun u _ => σ u⟩

/-- The walk operator of `involutionGraph σ` evaluates `g ∘ σ`. -/
theorem walk_involutionGraph {V : Type} (σ : V → V) (g : V → ℝ) (u : V) :
    walk (involutionGraph σ) g u = g (σ u) :=
  avg_const (α := Fin 1) (g (σ u))

/-- When `σ` is an involution (`σ (σ u) = u`), `involutionGraph σ` is an undirected `1`-spectral
expander. -/
theorem involutionGraph_isUndirectedSpectral {V : Type} [Fintype V] [DecidableEq V]
    {σ : V → V} (hσ : ∀ u, σ (σ u) = u) :
    IsUndirectedSpectral (involutionGraph σ) 1 := by
  have hsym : IsSymmetricWalk (involutionGraph σ) := by
    intro u v
    unfold walkMat involutionGraph avg
    have hiff : σ u = v ↔ σ v = u :=
      ⟨fun h => by rw [← h, hσ u], fun h => by rw [← h, hσ v]⟩
    simp only [hiff, Fintype.card_fin, Nat.cast_one, div_one, Fin.sum_univ_one]
  exact hsym.isUndirectedSpectral_one

/-- **Fiber-swapping undirected involution:**
Given any `π`-balanced map `gen : X → Word (Fin d) k`, constructs an involution `σ : X → X`
(`σ (σ x) = x`) satisfying `gen (σ x) = wordInv π (gen x)` for every `x : X`. Using an actual
involution ensures the 1-regular matching graph `M` in Lemma 4.5 is genuinely undirected. -/
theorem exists_balanced_involution {d k : ℕ} {π : Fin d → Fin d} (hπ : ∀ a, π (π a) = a)
    {X : Type} [Fintype X] [DecidableEq X] {gen : X → Word (Fin d) k} (hbal : IsBalanced π gen) :
    ∃ σ : X → X, (∀ x, σ (σ x) = x) ∧ (∀ x, gen (σ x) = wordInv π (gen x)) := by
  classical
  let eW : Word (Fin d) k ≃ Fin (Fintype.card (Word (Fin d) k)) := Fintype.equivFin _
  let ord : Word (Fin d) k → ℕ := fun y => (eW y).1
  have hord_inj : Function.Injective ord := fun y₁ y₂ h => eW.injective (Fin.ext h)
  let fib : Word (Fin d) k → Type := fun y => { x : X // gen x = y }
  have hcard : ∀ y : Word (Fin d) k, Fintype.card (fib y) = Fintype.card (fib (wordInv π y)) := by
    intro y
    simp only [fib, Fintype.card_subtype]
    exact hbal y
  let eFib : ∀ y : Word (Fin d) k, fib y ≃ fib (wordInv π y) :=
    fun y => Fintype.equivOfCardEq (hcard y)
  let σ : X → X := fun x =>
    if ord (gen x) < ord (wordInv π (gen x)) then
      (eFib (gen x) ⟨x, rfl⟩).1
    else if ord (wordInv π (gen x)) < ord (gen x) then
      ((eFib (wordInv π (gen x))).symm ⟨x, by rw [wordInv_involutive hπ]⟩).1
    else x
  have hgen_σ : ∀ x : X, gen (σ x) = wordInv π (gen x) := by
    intro x
    simp only [σ]
    split_ifs with h1 h2
    · exact (eFib (gen x) ⟨x, rfl⟩).2
    · exact ((eFib (wordInv π (gen x))).symm ⟨x, by rw [wordInv_involutive hπ]⟩).2
    · have heq : ord (gen x) = ord (wordInv π (gen x)) := by omega
      exact hord_inj heq
  refine ⟨σ, fun x => ?_, hgen_σ⟩
  have hg : gen (σ x) = wordInv π (gen x) := hgen_σ x
  have hgg : wordInv π (gen (σ x)) = gen x := by rw [hg, wordInv_involutive hπ]
  by_cases h1 : ord (gen x) < ord (wordInv π (gen x))
  · have hσx : σ x = (eFib (gen x) ⟨x, rfl⟩).1 := by simp only [σ, h1, ↓reduceIte]
    have hnot1 : ¬ (ord (gen (σ x)) < ord (wordInv π (gen (σ x)))) := by
      rw [hg, wordInv_involutive hπ]; omega
    have h2' : ord (wordInv π (gen (σ x))) < ord (gen (σ x)) := by
      rw [hg, wordInv_involutive hπ]; exact h1
    have hstep : σ (σ x) =
        ((eFib (wordInv π (gen (σ x)))).symm ⟨σ x, by rw [wordInv_involutive hπ]⟩).1 := by
      simp only [σ, hnot1, h2', ↓reduceIte]
    rw [hstep]
    have htr : ∀ {y₁ y₂ : Word (Fin d) k} (heq : y₁ = y₂) (p : fib (wordInv π y₁)),
        ((eFib y₂).symm (cast (congrArg (fun z => fib (wordInv π z)) heq) p)).1 =
          ((eFib y₁).symm p).1 := by
      rintro y₁ _ rfl p; rfl
    have hval : ∀ {y₁ y₂ : Word (Fin d) k} (heq : y₁ = y₂) (p : fib (wordInv π y₁)),
        (cast (congrArg (fun z => fib (wordInv π z)) heq) p).1 = p.1 := by
      rintro y₁ _ rfl p; rfl
    have hfin := htr hgg.symm (eFib (gen x) ⟨x, rfl⟩)
    have harg : (⟨σ x, by rw [wordInv_involutive hπ]⟩ :
        fib (wordInv π (wordInv π (gen (σ x))))) =
        cast (congrArg (fun z => fib (wordInv π z)) hgg.symm) (eFib (gen x) ⟨x, rfl⟩) := by
      apply Subtype.ext
      change σ x = (cast (congrArg (fun z => fib (wordInv π z)) hgg.symm) (eFib (gen x) ⟨x, rfl⟩)).1
      rw [hval hgg.symm]
      exact hσx
    rw [harg, hfin, Equiv.symm_apply_apply]
  · by_cases h2 : ord (wordInv π (gen x)) < ord (gen x)
    · have hσx : σ x = ((eFib (wordInv π (gen x))).symm
          ⟨x, by rw [wordInv_involutive hπ]⟩).1 := by simp only [σ, h1, h2, ↓reduceIte]
      have h1' : ord (gen (σ x)) < ord (wordInv π (gen (σ x))) := by
        rw [hg, wordInv_involutive hπ]; exact h2
      have hstep : σ (σ x) = (eFib (gen (σ x)) ⟨σ x, rfl⟩).1 := by
        simp only [σ, h1', ↓reduceIte]
      rw [hstep]
      have htr : ∀ {y₁ y₂ : Word (Fin d) k} (heq : y₁ = y₂) (p : fib y₁),
          (eFib y₂ (cast (congrArg fib heq) p)).1 = (eFib y₁ p).1 := by
        rintro y₁ _ rfl p; rfl
      have hval : ∀ {y₁ y₂ : Word (Fin d) k} (heq : y₁ = y₂) (p : fib y₁),
          (cast (congrArg fib heq) p).1 = p.1 := by
        rintro y₁ _ rfl p; rfl
      have harg : (⟨σ x, rfl⟩ : fib (gen (σ x))) =
          cast (congrArg fib hg.symm)
            ((eFib (wordInv π (gen x))).symm ⟨x, by rw [wordInv_involutive hπ]⟩) := by
        apply Subtype.ext
        change σ x = (cast (congrArg fib hg.symm)
          ((eFib (wordInv π (gen x))).symm ⟨x, by rw [wordInv_involutive hπ]⟩)).1
        rw [hval hg.symm]
        exact hσx
      rw [harg, htr hg.symm, Equiv.apply_symm_apply]
    · have hσx : σ x = x := by simp only [σ, h1, h2, ↓reduceIte]
      rw [hσx, hσx]

/-- Seed cardinality recurrence for the backtracking tower driven by denominators `b : Fin ℓ → ℕ`:
`btSeedCard d b 0 = d`, and `btSeedCard d b (k + 1) = btSeedCard d b k * (btSeedCard d b k * b k)`. -/
def btSeedCard (d ℓ : ℕ) (b : Fin ℓ → ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 =>
    if h : k < ℓ then btSeedCard d ℓ b k * (1 * btSeedCard d ℓ b k * b ⟨k, h⟩)
    else btSeedCard d ℓ b k

/-- Level-`i` degree of the backtracking tower (`1 * btSeedCard i * b i`). -/
def btDeg (d ℓ : ℕ) (b : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  1 * btSeedCard d ℓ b i.1 * b i

/-- `btSeedCard` is positive whenever `0 < d` and every `0 < b i`. -/
theorem btSeedCard_pos {d ℓ : ℕ} (hd : 0 < d) {b : Fin ℓ → ℕ} (hb : ∀ i, 0 < b i) :
    ∀ k : ℕ, 0 < btSeedCard d ℓ b k
  | 0 => hd
  | k + 1 => by
    unfold btSeedCard
    split_ifs with h
    · exact Nat.mul_pos (btSeedCard_pos hd hb k)
        (Nat.mul_pos (Nat.mul_pos Nat.one_pos (btSeedCard_pos hd hb k)) (hb ⟨k, h⟩))
    · exact btSeedCard_pos hd hb k

/-- `btDeg` is positive whenever `0 < d` and every `0 < b i`. -/
theorem btDeg_pos {d ℓ : ℕ} (hd : 0 < d) {b : Fin ℓ → ℕ} (hb : ∀ i, 0 < b i) (i : Fin ℓ) :
    0 < btDeg d ℓ b i :=
  Nat.mul_pos (Nat.mul_pos Nat.one_pos (btSeedCard_pos hd hb i.1)) (hb i)

/-- Actual seed-type cardinality matches `btSeedCard` for every `k ≤ ℓ`. -/
theorem card_seed_btDeg {d ℓ : ℕ} (b : Fin ℓ → ℕ) :
    ∀ k : ℕ, k ≤ ℓ →
      Fintype.card (Seed (Fin d) (extLab ℓ (btDeg d ℓ b)) k) = btSeedCard d ℓ b k
  | 0, _ => by simp [Seed.card_zero, btSeedCard]
  | k + 1, hk => by
    have hk' : k < ℓ := by omega
    rw [Seed.card_succ, card_seed_btDeg b k (by omega), card_extLab_of_lt (btDeg d ℓ b) ⟨k, hk'⟩]
    simp [btSeedCard, btDeg, hk']

/-- **Claim 4.7 (one-step balance preservation):**
If `gen : X → Word (Fin d) k` is `π`-balanced and `σ : X → X` satisfies `gen (σ x) = wordInv π (gen x)`
and `σ (σ x) = x`, then the level-`(k + 1)` pairing via `H = convexCombGraph (involutionGraph σ)
(completeGraph X) a b` is also `π`-balanced. -/
theorem claim4_7_balanced_step {d k : ℕ} {π : Fin d → Fin d} (hπ : ∀ a, π (π a) = a)
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {gen : X → Word (Fin d) k} (hbal : IsBalanced π gen)
    {σ : X → X} (hσ_gen : ∀ x, gen (σ x) = wordInv π (gen x))
    {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    let H := convexCombGraph (involutionGraph σ) (completeGraph X) a b
    IsBalanced π (k := k + 1) (fun p : X × Fin (1 * Fintype.card X * b) =>
      ((gen p.1, gen (H.nbr p.1 p.2)) : Word (Fin d) (k + 1))) := by
  classical
  intro H y
  obtain ⟨y₁, y₂⟩ := (y : Word (Fin d) k × Word (Fin d) k)
  let N : ℝ := (Fintype.card (X × Fin (1 * Fintype.card X * b)) : ℝ)
  have hNpos : 0 < N := by
    haveI : Nonempty (Fin (1 * Fintype.card X * b)) :=
      ⟨⟨0, Nat.mul_pos (Nat.mul_pos Nat.one_pos Fintype.card_pos) hb⟩⟩
    show (0 : ℝ) < (Fintype.card (X × Fin (1 * Fintype.card X * b)) : ℝ)
    exact_mod_cast Fintype.card_pos (α := X × Fin (1 * Fintype.card X * b))
  -- Compare via `avg` of indicator functions, which splits via `walk_convexCombGraph`.
  have havg_eq : ∀ u₁ u₂ : Word (Fin d) k,
      avg (fun p : X × Fin (1 * Fintype.card X * b) =>
        if (gen p.1, gen (H.nbr p.1 p.2)) = (u₁, u₂) then (1 : ℝ) else 0) =
      ((a : ℝ) / (b : ℝ)) *
        avg (fun x : X => if gen x = u₁ ∧ wordInv π (gen x) = u₂ then (1 : ℝ) else 0) +
      (1 - (a : ℝ) / (b : ℝ)) *
        (avg (fun x : X => if gen x = u₁ then (1 : ℝ) else 0) *
         avg (fun x : X => if gen x = u₂ then (1 : ℝ) else 0)) := by
    intro u₁ u₂
    rw [avg_prod]
    have hinner : ∀ x : X,
        avg (fun e : Fin (1 * Fintype.card X * b) =>
          if (gen x, gen (H.nbr x e)) = (u₁, u₂) then (1 : ℝ) else 0) =
        ((a : ℝ) / (b : ℝ)) *
          (if gen x = u₁ ∧ wordInv π (gen x) = u₂ then (1 : ℝ) else 0) +
        (1 - (a : ℝ) / (b : ℝ)) *
          ((if gen x = u₁ then (1 : ℝ) else 0) *
            avg (fun z : X => if gen z = u₂ then (1 : ℝ) else 0)) := by
      intro x
      let g : X → ℝ := fun z => if (gen x, gen z) = (u₁, u₂) then (1 : ℝ) else 0
      change walk H g x = _
      rw [walk_convexCombGraph Nat.one_pos Fintype.card_pos hab hb,
        walk_involutionGraph, walk_completeGraph]
      congr 1
      · congr 1
        simp only [g, Prod.mk.injEq, hσ_gen x]
      · congr 1
        have hg_split : g = fun z => (if gen x = u₁ then (1 : ℝ) else 0) *
            (if gen z = u₂ then (1 : ℝ) else 0) := funext fun z => by
          simp only [g, Prod.mk.injEq]; by_cases h1 : gen x = u₁ <;> by_cases h2 : gen z = u₂ <;> simp [h1, h2]
        rw [hg_split, avg_const_mul]
    simp_rw [hinner]
    rw [avg_add, avg_const_mul, avg_const_mul, avg_mul_const]
  have h1 := havg_eq y₁ y₂
  have h2 := havg_eq (wordInv π y₂) (wordInv π y₁)
  have hprob : ∀ u : Word (Fin d) k,
      avg (fun x : X => if gen x = u then (1 : ℝ) else 0) =
      avg (fun x : X => if gen x = wordInv π u then (1 : ℝ) else 0) := by
    intro u
    unfold avg
    rw [Finset.sum_boole, Finset.sum_boole, hbal u]
  have halpha :
      avg (fun x : X => if gen x = y₁ ∧ wordInv π (gen x) = y₂ then (1 : ℝ) else 0) =
      avg (fun x : X => if gen x = wordInv π y₂ ∧ wordInv π (gen x) = wordInv π y₁
        then (1 : ℝ) else 0) := by
    by_cases heq : wordInv π y₁ = y₂
    · subst heq
      have heq2 : wordInv π (wordInv π y₁) = y₁ := wordInv_involutive hπ y₁
      simp [heq2]
    · have hzero1 : (fun x : X => if gen x = y₁ ∧ wordInv π (gen x) = y₂ then (1 : ℝ) else 0) =
          fun _ => 0 := funext fun x => by
        by_cases hx : gen x = y₁
        · subst hx; simp [heq]
        · simp [hx]
      have hne2 : wordInv π (wordInv π y₂) ≠ wordInv π y₁ := by
        rw [wordInv_involutive hπ]
        intro h; exact heq h.symm
      have hzero2 : (fun x : X =>
          if gen x = wordInv π y₂ ∧ wordInv π (gen x) = wordInv π y₁ then (1 : ℝ) else 0) =
          fun _ => 0 := funext fun x => by
        by_cases hx : gen x = wordInv π y₂
        · rw [hx]; simp [hne2]
        · simp [hx]
      rw [hzero1, hzero2]
  have heq_avg :
      avg (fun p : X × Fin (1 * Fintype.card X * b) =>
        if (gen p.1, gen (H.nbr p.1 p.2)) = (y₁, y₂) then (1 : ℝ) else 0) =
      avg (fun p : X × Fin (1 * Fintype.card X * b) =>
        if (gen p.1, gen (H.nbr p.1 p.2)) = (wordInv π y₂, wordInv π y₁) then (1 : ℝ) else 0) := by
    rw [h1, h2, halpha, ← hprob y₂, ← hprob y₁]
    ring
  have hcast : ∀ u : Word (Fin d) k × Word (Fin d) k,
      ((Finset.univ.filter fun p : X × Fin (1 * Fintype.card X * b) =>
          (gen p.1, gen (H.nbr p.1 p.2)) = u).card : ℝ) =
      N * avg (fun p : X × Fin (1 * Fintype.card X * b) =>
        if (gen p.1, gen (H.nbr p.1 p.2)) = u then (1 : ℝ) else 0) := by
    intro u
    unfold avg
    rw [Finset.sum_boole]
    exact (mul_div_cancel₀ _ hNpos.ne').symm
  have hreal :
      ((Finset.univ.filter fun p : X × Fin (1 * Fintype.card X * b) =>
          (gen p.1, gen (H.nbr p.1 p.2)) = (y₁, y₂)).card : ℝ) =
      ((Finset.univ.filter fun p : X × Fin (1 * Fintype.card X * b) =>
          (gen p.1, gen (H.nbr p.1 p.2)) = (wordInv π y₂, wordInv π y₁)).card : ℝ) := by
    rw [hcast (y₁, y₂), hcast (wordInv π y₂, wordInv π y₁)]
    exact congrArg (N * ·) heq_avg
  exact_mod_cast hreal

/-- **Claim 4.8 (one-step matrix squaring recurrence):**
For a `π`-reversible graph `G`, if level `k` of a tower `T` uses
`convexCombGraph (involutionGraph σ) (completeGraph _) a b` where
`T.genAt k (σ x) = wordInv π (T.genAt k x)`, then `T.genMatAt (k + 1) (constGraphProg G (k + 1))`
equals `(a / b) • 1 + (1 - a / b) • (T.genMatAt k (constGraphProg G k)) ^ 2`. -/
theorem claim4_8_matrix_recurrence {w d ℓ : ℕ} (hd : 0 < d) {G : LabelledGraph (Fin w) (Fin d)}
    {π : Fin d → Fin d} (hG : IsReversible G π) (T : INWGraphTower d ℓ)
    (k : ℕ) (hk : k + 1 ≤ ℓ) (a b : ℕ)
    (σ : Seed (Fin d) (extLab ℓ T.deg) k → Seed (Fin d) (extLab ℓ T.deg) k)
    (hσ_gen : ∀ z, T.genAt k (by omega) (σ z) = wordInv π (T.genAt k (by omega) z))
    (hwalk : ∀ (g : Seed (Fin d) (extLab ℓ T.deg) k → ℝ) (z : Seed (Fin d) (extLab ℓ T.deg) k),
      walk (T.graph ⟨k, by omega⟩) g z =
        ((a : ℝ) / (b : ℝ)) * g (σ z) + (1 - (a : ℝ) / (b : ℝ)) * avg g) :
    T.genMatAt (k + 1) hk (constGraphProg G (k + 1)) =
      ((a : ℝ) / (b : ℝ)) • (1 : Matrix (Fin w) (Fin w) ℝ) +
      (1 - (a : ℝ) / (b : ℝ)) • (T.genMatAt k (by omega) (constGraphProg G k) ^ 2) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : ∀ j, Nonempty (extLab ℓ T.deg j) := extLabNonempty T.deg_pos
  haveI : Nonempty (Seed (Fin d) (extLab ℓ T.deg) k) := inferInstance
  ext s t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq, Matrix.mul_apply]
  unfold INWGraphTower.genMatAt avgMat
  change avg (fun z : Seed (Fin d) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
    transMat (constGraphProg G (k + 1))
      ((T.genAt k (by omega) z.1,
        T.genAt k (by omega) ((T.graph ⟨k, by omega⟩).nbr z.1 (extLabEquiv T.deg ⟨k, by omega⟩ z.2))) :
        Word (Fin d) k × Word (Fin d) k) s t) = _
  rw [avg_prod]
  have hstep : ∀ z₁ : Seed (Fin d) (extLab ℓ T.deg) k,
      avg (fun e : extLab ℓ T.deg k =>
        transMat (constGraphProg G (k + 1))
          ((T.genAt k (by omega) z₁,
            T.genAt k (by omega) ((T.graph ⟨k, by omega⟩).nbr z₁ (extLabEquiv T.deg ⟨k, by omega⟩ e))) :
            Word (Fin d) k × Word (Fin d) k) s t) =
      ((a : ℝ) / (b : ℝ)) * (1 : Matrix (Fin w) (Fin w) ℝ) s t +
      (1 - (a : ℝ) / (b : ℝ)) *
        ∑ m : Fin w, transMat (constGraphProg G k) (T.genAt k (by omega) z₁) s m *
          avg (fun z₂ : Seed (Fin d) (extLab ℓ T.deg) k =>
            transMat (constGraphProg G k) (T.genAt k (by omega) z₂) m t) := by
    intro z₁
    let g : Seed (Fin d) (extLab ℓ T.deg) k → ℝ := fun z₂ =>
      transMat (constGraphProg G (k + 1))
        ((T.genAt k (by omega) z₁, T.genAt k (by omega) z₂) : Word (Fin d) k × Word (Fin d) k) s t
    change avg (fun e : extLab ℓ T.deg k =>
      g ((T.graph ⟨k, by omega⟩).nbr z₁ (extLabEquiv T.deg ⟨k, by omega⟩ e))) = _
    rw [avg_equiv (extLabEquiv T.deg ⟨k, by omega⟩) (fun l => g ((T.graph ⟨k, by omega⟩).nbr z₁ l))]
    change walk (T.graph ⟨k, by omega⟩) g z₁ = _
    rw [hwalk g z₁]
    congr 1
    · congr 1
      simp only [g, hσ_gen z₁, transMat_constGraphProg_backtrack hG]
    · congr 1
      have hg_mul : g = fun z₂ => ∑ m : Fin w,
          transMat (constGraphProg G k) (T.genAt k (by omega) z₁) s m *
            transMat (constGraphProg G k) (T.genAt k (by omega) z₂) m t := funext fun z₂ => by
        have htm := transMat_succ (constGraphProg G k) (constGraphProg G k)
          (T.genAt k (by omega) z₁) (T.genAt k (by omega) z₂)
        exact (congrArg (fun M => M s t) htm).trans Matrix.mul_apply
      rw [hg_mul, avg_sum]
      refine Finset.sum_congr rfl fun m _ => avg_const_mul _ _
  simp_rw [hstep]
  rw [avg_add, avg_const, avg_const_mul, avg_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m _ => avg_mul_const _ _

/-- Existence of a full `π`-balanced backtracking tower `T : INWGraphTower d ℓ` realizing any
rational schedule `q_i = a_i / b_i ∈ [0, 1]`, satisfying both `Claim 4.7` and `Claim 4.8`. -/
theorem exists_backtrack_tower {d ℓ : ℕ} (hd : 0 < d) {π : Fin d → Fin d}
    (hπ : ∀ x, π (π x) = x) (a b : Fin ℓ → ℕ) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, 0 < b i) :
    ∃ T : INWGraphTower d ℓ,
      SatisfiesConstraint T (fun i => (a i : ℝ) / (b i : ℝ)) ∧
      ∀ {w : ℕ} (G : LabelledGraph (Fin w) (Fin d)), IsReversible G π →
        ∀ (k : ℕ) (hk : k + 1 ≤ ℓ),
          T.genMatAt (k + 1) hk (constGraphProg G (k + 1)) =
            ((a ⟨k, by omega⟩ : ℝ) / (b ⟨k, by omega⟩ : ℝ)) • (1 : Matrix (Fin w) (Fin w) ℝ) +
            (1 - (a ⟨k, by omega⟩ : ℝ) / (b ⟨k, by omega⟩ : ℝ)) •
              (T.genMatAt k (by omega) (constGraphProg G k) ^ 2) := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : ∀ k, Nonempty (extLab ℓ (btDeg d ℓ b) k) := extLabNonempty (btDeg_pos hd hb)
  -- Build the tower level-by-level by recursion on `k ≤ ℓ`.
  let build : ∀ (k : ℕ) (hk : k ≤ ℓ),
      { T : INWGraphTower d k //
        T.deg = (fun j : Fin k => btDeg d ℓ b ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
        SatisfiesConstraint T (fun j : Fin k => (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) /
          (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ)) ∧
        IsBalanced π T.gen ∧
        ∀ {w : ℕ} (G : LabelledGraph (Fin w) (Fin d)), IsReversible G π →
          ∀ (j : ℕ) (hj : j + 1 ≤ k),
            T.genMatAt (j + 1) hj (constGraphProg G (j + 1)) =
              ((a ⟨j, by omega⟩ : ℝ) / (b ⟨j, by omega⟩ : ℝ)) • (1 : Matrix (Fin w) (Fin w) ℝ) +
              (1 - (a ⟨j, by omega⟩ : ℝ) / (b ⟨j, by omega⟩ : ℝ)) •
                (T.genMatAt j (by omega) (constGraphProg G j) ^ 2) } := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩,
        funext fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, ?_⟩
      · intro y
        have h1 : ∀ u : Fin d, (Finset.univ.filter fun x : Fin d => x = u).card = 1 :=
          fun u => Finset.card_eq_one.mpr ⟨u, by ext x; simp⟩
        exact (h1 y).trans (h1 (π y)).symm
      · intro _ _ _ j hj; omega
    | succ k ih =>
      obtain ⟨Tk, hdeg_k, hsat_k, hbal_k, hrec_k⟩ := ih (by omega)
      -- Construct the fiber-swapping involution on `Seed_k` of `Tk`.
      have hσ_ex := exists_balanced_involution hπ hbal_k
      let σ : Seed (Fin d) (extLab k Tk.deg) k → Seed (Fin d) (extLab k Tk.deg) k :=
        Classical.choose hσ_ex
      have hσ_inv : ∀ x, σ (σ x) = x := (Classical.choose_spec hσ_ex).1
      have hσ_gen : ∀ x, Tk.gen (σ x) = wordInv π (Tk.gen x) := (Classical.choose_spec hσ_ex).2
      let deg' : Fin (k + 1) → ℕ := fun j => btDeg d ℓ b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have hdeg_eq : ∀ (j : ℕ) (hj : j < k),
          extLab (k + 1) deg' j = extLab k Tk.deg j := by
        intro j hj
        unfold extLab
        simp only [Nat.lt_succ_of_lt hj, hj, ↓reduceDIte]
        have hdj : deg' ⟨j, Nat.lt_succ_of_lt hj⟩ = Tk.deg ⟨j, hj⟩ := by
          rw [hdeg_k]
        rw [hdj]
      -- Canonical cast equivalence between level-`m` seeds of `deg'` and `Tk.deg` for `m ≤ k`.
      let seedCast : ∀ (m : ℕ) (hm : m ≤ k),
          Seed (Fin d) (extLab (k + 1) deg') m ≃ Seed (Fin d) (extLab k Tk.deg) m := by
        intro m hm
        induction m with
        | zero => exact Equiv.refl _
        | succ m ihm =>
          exact Equiv.prodCongr (ihm (by omega)) (Equiv.cast (hdeg_eq m (by omega)))
      have hcard_k : Fintype.card (Seed (Fin d) (extLab (k + 1) deg') k) =
          btSeedCard d ℓ b k := by
        have hEq_bt : ∀ (m : ℕ) (hm : m ≤ k),
            Fintype.card (Seed (Fin d) (extLab (k + 1) deg') m) = btSeedCard d ℓ b m := by
          intro m hm
          induction m with
          | zero => simp [Seed.card_zero, btSeedCard]
          | succ m ihm =>
            have hm' : m < k := by omega
            have hmℓ : m < ℓ := lt_of_lt_of_le (Nat.lt_succ_of_lt hm') hk
            rw [Seed.card_succ, ihm (by omega), card_extLab_of_lt deg' ⟨m, Nat.lt_succ_of_lt hm'⟩]
            simp [deg', btSeedCard, btDeg, hmℓ]
        exact hEq_bt k le_rfl
      let ak := a ⟨k, by omega⟩
      let bk := b ⟨k, by omega⟩
      have hab_k : ak ≤ bk := hab ⟨k, by omega⟩
      have hbk_pos : 0 < bk := hb ⟨k, by omega⟩
      let σ' : Seed (Fin d) (extLab (k + 1) deg') k → Seed (Fin d) (extLab (k + 1) deg') k :=
        fun z => (seedCast k le_rfl).symm (σ (seedCast k le_rfl z))
      have hσ'_inv : ∀ z, σ' (σ' z) = z := fun z => by simp [σ', hσ_inv]
      have hcard_deg : 1 * Fintype.card (Seed (Fin d) (extLab (k + 1) deg') k) * bk =
          deg' ⟨k, Nat.lt_succ_self k⟩ := by
        rw [hcard_k]; rfl
      let Htop : LabelledGraph (Seed (Fin d) (extLab (k + 1) deg') k)
          (Fin (deg' ⟨k, Nat.lt_succ_self k⟩)) :=
        relabelEdges (convexCombGraph (involutionGraph σ') (completeGraph _) ak bk)
          (finCongr hcard_deg.symm)
      let T' : INWGraphTower d (k + 1) := {
        deg := deg'
        deg_pos := fun j => btDeg_pos hd hb ⟨j.1, lt_of_lt_of_le j.2 hk⟩
        graph := fun j =>
          if hj : j.1 < k then
            have hdj : Tk.deg ⟨j.1, hj⟩ = deg' j := by rw [hdeg_k]
            relabelEdges ((Tk.graph ⟨j.1, hj⟩).transport (seedCast j.1 hj.le).symm)
              (finCongr hdj.symm)
          else
            have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.1 = k by have := j.2; omega)
            hjk ▸ Htop
      }
      -- Verify `T'.genAt m` agrees with `Tk.genAt m ∘ seedCast m` for all `m ≤ k`.
      have hgen_agree : ∀ (m : ℕ) (hm : m ≤ k) (z : Seed (Fin d) (extLab (k + 1) deg') m),
          T'.genAt m (by omega) z = Tk.genAt m hm (seedCast m hm z) := by
        intro m hm
        induction m with
        | zero => intro z; rfl
        | succ m ihm =>
          intro z
          have hm' : m < k := by omega
          obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab (k + 1) deg') m × extLab (k + 1) deg' m)
          have hleft := ihm (by omega) z₁
          have hcast_e : extLabEquiv Tk.deg ⟨m, hm'⟩ (cast (hdeg_eq m hm') e) =
              finCongr (by dsimp only [deg']; rw [hdeg_k] :
                Tk.deg ⟨m, hm'⟩ = deg' ⟨m, Nat.lt_succ_of_lt hm'⟩).symm
                (extLabEquiv deg' ⟨m, Nat.lt_succ_of_lt hm'⟩ e) := by
            apply Fin.ext
            -- Direct cast equality: both `extLabEquiv` are `Equiv.cast` to `Fin _`.
            have h1 : extLabEquiv deg' ⟨m, Nat.lt_succ_of_lt hm'⟩ e =
                cast (by unfold extLab; simp [Nat.lt_succ_of_lt hm']) e := rfl
            have h2 : extLabEquiv Tk.deg ⟨m, hm'⟩ (cast (hdeg_eq m hm') e) =
                cast (by unfold extLab; simp [hm']) (cast (hdeg_eq m hm') e) := rfl
            simp only [finCongr_apply, Fin.val_cast, h1, h2]
            have hc : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₁), (cast (congrArg Fin h) x).1 = x.1 := by
              rintro n₁ _ rfl x; rfl
            have h3 : cast (by unfold extLab; simp [hm'] : extLab k Tk.deg m = Fin (Tk.deg ⟨m, hm'⟩))
                (cast (hdeg_eq m hm') e) =
                cast (congrArg Fin (by dsimp only [deg']; rw [hdeg_k] :
                    deg' ⟨m, Nat.lt_succ_of_lt hm'⟩ = Tk.deg ⟨m, hm'⟩))
                  (cast (by unfold extLab; simp [Nat.lt_succ_of_lt hm'] :
                    extLab (k + 1) deg' m = Fin (deg' ⟨m, Nat.lt_succ_of_lt hm'⟩)) e) := by
              rw [cast_cast, cast_cast]
            rw [h3, hc (by dsimp only [deg']; rw [hdeg_k])]
          have hnbr : (T'.graph ⟨m, Nat.lt_succ_of_lt hm'⟩).nbr z₁
              (extLabEquiv deg' ⟨m, Nat.lt_succ_of_lt hm'⟩ e) =
              (seedCast m hm'.le).symm ((Tk.graph ⟨m, hm'⟩).nbr (seedCast m hm'.le z₁)
                (extLabEquiv Tk.deg ⟨m, hm'⟩ (cast (hdeg_eq m hm') e))) := by
            dsimp only [T']
            simp only [hm', ↓reduceDIte]
            rw [hcast_e]
            simp [relabelEdges, LabelledGraph.transport]
          change (T'.genAt m (by omega) z₁,
            T'.genAt m (by omega) ((T'.graph ⟨m, Nat.lt_succ_of_lt hm'⟩).nbr z₁
              (extLabEquiv deg' ⟨m, Nat.lt_succ_of_lt hm'⟩ e))) =
            (Tk.genAt m (by omega) (seedCast m hm'.le z₁),
              Tk.genAt m (by omega) ((Tk.graph ⟨m, hm'⟩).nbr (seedCast m hm'.le z₁)
                (extLabEquiv Tk.deg ⟨m, hm'⟩ (cast (hdeg_eq m hm') e))))
          rw [hleft, hnbr, ihm (by omega), Equiv.apply_symm_apply]
      have hσ'_gen : ∀ z, T'.genAt k (by omega) (σ' z) = wordInv π (T'.genAt k (by omega) z) := by
        intro z
        rw [hgen_agree k le_rfl (σ' z), hgen_agree k le_rfl z]
        simp only [σ', Equiv.apply_symm_apply]
        exact hσ_gen (seedCast k le_rfl z)
      have hbal_k' : IsBalanced π (T'.genAt k (by omega)) := by
        intro y
        simp_rw [hgen_agree k le_rfl]
        have hbij : ∀ u : Word (Fin d) k,
            (Finset.univ.filter fun z => Tk.genAt k le_rfl (seedCast k le_rfl z) = u).card =
            (Finset.univ.filter fun z => Tk.genAt k le_rfl z = u).card := fun u => by
          have heq := Fintype.card_congr (Equiv.subtypeEquiv (seedCast k le_rfl) fun _ => Iff.rfl
            : { z // Tk.genAt k le_rfl (seedCast k le_rfl z) = u } ≃
              { z // Tk.genAt k le_rfl z = u })
          simpa [Fintype.card_subtype] using heq
        rw [hbij y, hbij (wordInv π y)]
        exact hbal_k y
      have hsat' : SatisfiesConstraint T' (fun j : Fin (k + 1) =>
          (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) / (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ)) := by
        intro j
        haveI : ∀ m, Nonempty (extLab (k + 1) deg' m) :=
          extLabNonempty fun i => btDeg_pos hd hb ⟨i.1, lt_of_lt_of_le i.2 hk⟩
        haveI : Nonempty (Seed (Fin d) (extLab (k + 1) deg') j.1) := inferInstance
        dsimp only [T']
        by_cases hj : j.1 < k
        · simp only [hj, ↓reduceDIte]
          exact ((hsat_k ⟨j.1, hj⟩).transport _).relabelEdges _
        · simp only [hj, ↓reduceDIte]
          have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.1 = k by have := j.2; omega)
          subst hjk
          have hspec_top := convexCombGraph_isUndirectedSpectral Nat.one_pos Fintype.card_pos
            hab_k hbk_pos (involutionGraph_isUndirectedSpectral hσ'_inv)
            (completeGraph_isUndirectedSpectral _)
          simpa only [mul_one, mul_zero, add_zero, Htop] using hspec_top.relabelEdges _
      have hbal' : IsBalanced π T'.gen := by
        haveI : ∀ m, Nonempty (extLab (k + 1) deg' m) :=
          extLabNonempty fun i => btDeg_pos hd hb ⟨i.1, lt_of_lt_of_le i.2 hk⟩
        haveI : Nonempty (Seed (Fin d) (extLab (k + 1) deg') k) := inferInstance
        have hstep_bal := claim4_7_balanced_step hπ hbal_k' hσ'_gen hab_k hbk_pos
        intro y
        let eTop : Seed (Fin d) (extLab (k + 1) deg') (k + 1) ≃
            Seed (Fin d) (extLab (k + 1) deg') k ×
              Fin (1 * Fintype.card (Seed (Fin d) (extLab (k + 1) deg') k) * bk) :=
          Equiv.prodCongr (Equiv.refl _) ((extLabEquiv deg' ⟨k, Nat.lt_succ_self k⟩).trans
            (finCongr hcard_deg.symm))
        have hgen_top : ∀ z : Seed (Fin d) (extLab (k + 1) deg') (k + 1),
            T'.gen z = ((T'.genAt k (by omega) (eTop z).1,
              T'.genAt k (by omega) ((convexCombGraph (involutionGraph σ') (completeGraph _) ak bk).nbr
                (eTop z).1 (eTop z).2)) : Word (Fin d) (k + 1)) := by
          intro z
          obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab (k + 1) deg') k × extLab (k + 1) deg' k)
          change (T'.genAt k (by omega) z₁,
            T'.genAt k (by omega) ((T'.graph ⟨k, Nat.lt_succ_self k⟩).nbr z₁
              (extLabEquiv deg' ⟨k, Nat.lt_succ_self k⟩ e))) = _
          have hnotlt : ¬ (k < k) := lt_irrefl k
          dsimp only [T', Htop, relabelEdges, eTop]
          simp only [hnotlt, ↓reduceDIte, Equiv.prodCongr_apply, Equiv.refl_apply,
            Equiv.trans_apply, finCongr_apply, Prod.map_apply, id_eq]
          rfl
        have hbij : ∀ u : Word (Fin d) (k + 1),
            (Finset.univ.filter fun z => T'.gen z = u).card =
            (Finset.univ.filter fun p : Seed (Fin d) (extLab (k + 1) deg') k ×
                Fin (1 * Fintype.card (Seed (Fin d) (extLab (k + 1) deg') k) * bk) =>
              ((T'.genAt k (by omega) p.1,
                T'.genAt k (by omega) ((convexCombGraph (involutionGraph σ') (completeGraph _) ak bk).nbr
                  p.1 p.2)) : Word (Fin d) (k + 1)) = u).card := by
          intro u
          simp_rw [hgen_top]
          have heq_c := Fintype.card_congr (Equiv.subtypeEquiv eTop fun _ => Iff.rfl
            : { z // ((T'.genAt k (by omega) (eTop z).1,
                T'.genAt k (by omega) ((convexCombGraph (involutionGraph σ') (completeGraph _) ak bk).nbr
                  (eTop z).1 (eTop z).2)) : Word (Fin d) (k + 1)) = u } ≃
              { p : Seed (Fin d) (extLab (k + 1) deg') k ×
                  Fin (1 * Fintype.card (Seed (Fin d) (extLab (k + 1) deg') k) * bk) //
                ((T'.genAt k (by omega) p.1,
                  T'.genAt k (by omega) ((convexCombGraph (involutionGraph σ') (completeGraph _) ak bk).nbr
                    p.1 p.2)) : Word (Fin d) (k + 1)) = u })
          simp only [Fintype.card_subtype] at heq_c
          convert heq_c using 1
          congr 1
        rw [hbij y, hbij (wordInv π y)]
        have hsb := hstep_bal y
        dsimp only at hsb
        exact (congrArg Finset.card (by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).trans
          (hsb.trans (congrArg Finset.card (by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)))
      have hrec' : ∀ {w : ℕ} (G : LabelledGraph (Fin w) (Fin d)), IsReversible G π →
          ∀ (j : ℕ) (hj : j + 1 ≤ k + 1),
            T'.genMatAt (j + 1) hj (constGraphProg G (j + 1)) =
              ((a ⟨j, by omega⟩ : ℝ) / (b ⟨j, by omega⟩ : ℝ)) • (1 : Matrix (Fin w) (Fin w) ℝ) +
              (1 - (a ⟨j, by omega⟩ : ℝ) / (b ⟨j, by omega⟩ : ℝ)) •
                (T'.genMatAt j (by omega) (constGraphProg G j) ^ 2) := by
        intro w G hG j hj
        by_cases hjk : j < k
        · have hmat_eq : ∀ (m : ℕ) (hm : m ≤ k),
              T'.genMatAt m (by omega) (constGraphProg G m) =
                Tk.genMatAt m hm (constGraphProg G m) := by
            intro m hm
            ext s t
            unfold INWGraphTower.genMatAt avgMat
            have hfn : (fun z => transMat (constGraphProg G m) (T'.genAt m (by omega) z) s t) =
                fun z => transMat (constGraphProg G m) (Tk.genAt m hm (seedCast m hm z)) s t :=
              funext fun z => by rw [hgen_agree m hm z]
            rw [hfn]
            exact avg_equiv (seedCast m hm)
              (fun z => transMat (constGraphProg G m) (Tk.genAt m hm z) s t)
          rw [hmat_eq (j + 1) (by omega), hmat_eq j (by omega)]
          exact hrec_k G hG j (by omega)
        · have hjeq : j = k := by omega
          subst j
          haveI : ∀ m, Nonempty (extLab (k + 1) deg' m) :=
            extLabNonempty fun i => btDeg_pos hd hb ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          haveI : Nonempty (Seed (Fin d) (extLab (k + 1) deg') k) := inferInstance
          have hwalk_top : ∀ (g : Seed (Fin d) (extLab (k + 1) deg') k → ℝ)
              (z : Seed (Fin d) (extLab (k + 1) deg') k),
              walk (T'.graph ⟨k, Nat.lt_succ_self k⟩) g z =
                ((ak : ℝ) / (bk : ℝ)) * g (σ' z) + (1 - (ak : ℝ) / (bk : ℝ)) * avg g := by
            intro g z
            dsimp only [T']
            have hnotlt : ¬ (k < k) := lt_irrefl k
            simp only [hnotlt, ↓reduceDIte]
            change walk Htop g z = _
            rw [walk_relabelEdges, walk_convexCombGraph Nat.one_pos Fintype.card_pos hab_k hbk_pos,
              walk_involutionGraph, walk_completeGraph]
          exact claim4_8_matrix_recurrence hd hG T' k le_rfl ak bk σ' hσ'_gen hwalk_top
      exact ⟨T', rfl, hsat', hbal', hrec'⟩
  obtain ⟨T, _, hsat, _, hrec⟩ := build ℓ le_rfl
  exact ⟨T, hsat, hrec⟩

/-- Deterministic branching-process distribution `Pr[K_k = m]` governing Lemma 4.5:
`K_0 = 1` with probability `1`; at step `k + 1`, with probability `q k`, `K_{k+1} = 0`, and with
probability `1 - q k`, `K_{k+1}` is the sum of two independent copies of `K_k`. -/
def branchWeight (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 1 then 1 else 0
  | k + 1, m =>
    (if m = 0 then q k else 0) +
    (1 - q k) * ∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j)

/-- `branchWeight q k m ≥ 0` whenever `q j ∈ [0, 1]` for all `j < k`. -/
theorem branchWeight_nonneg {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) :
    ∀ k m : ℕ, 0 ≤ branchWeight q k m
  | 0, m => by unfold branchWeight; split_ifs <;> norm_num
  | k + 1, m => by
    unfold branchWeight
    have h1 : 0 ≤ if m = 0 then q k else 0 := by split_ifs; exact (hq k).1; exact le_rfl
    have h2 : 0 ≤ 1 - q k := by linarith [(hq k).2]
    have h3 : 0 ≤ ∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (branchWeight_nonneg hq k j) (branchWeight_nonneg hq k (m - j))
    exact add_nonneg h1 (mul_nonneg h2 h3)

/-- `branchWeight q k` is supported on `{0, ..., 2 ^ k}`. -/
theorem branchWeight_eq_zero_of_gt {q : ℕ → ℝ} :
    ∀ (k m : ℕ), 2 ^ k < m → branchWeight q k m = 0
  | 0, m, hm => by
    have hne : m ≠ 1 := by simp at hm; omega
    simp [branchWeight, hne]
  | k + 1, m, hm => by
    have hpow_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hne0 : m ≠ 0 := by omega
    simp only [branchWeight, hne0, ↓reduceIte, zero_add]
    have hsum : ∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h1 : 2 ^ k < j
      · rw [branchWeight_eq_zero_of_gt k j h1, zero_mul]
      · have h2 : 2 ^ k < m - j := by rw [pow_succ] at hm; omega
        rw [branchWeight_eq_zero_of_gt k (m - j) h2, mul_zero]
    rw [hsum, mul_zero]

/-- Double-sum identity for Cauchy convolution of supported sequences (`f m = g m = 0` for `m > N`). -/
theorem sum_range_convolution (f g : ℕ → ℝ) (N : ℕ)
    (hf : ∀ m, N < m → f m = 0) (hg : ∀ m, N < m → g m = 0) (φ : ℕ → ℝ) :
    ∑ m ∈ Finset.range (2 * N + 1),
        (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) * φ m =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), f a * g b * φ (a + b) := by
  have hlhs : ∑ m ∈ Finset.range (2 * N + 1),
      (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) * φ m =
      ∑ m ∈ Finset.range (2 * N + 1),
        ∑ j ∈ Finset.range (m + 1), f j * g (m - j) * φ m :=
    Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
  have hsigma : ∑ m ∈ Finset.range (2 * N + 1),
      ∑ j ∈ Finset.range (m + 1), f j * g (m - j) * φ m =
      ∑ q ∈ (Finset.range (2 * N + 1)).sigma (fun m => Finset.range (m + 1)),
        f q.2 * g (q.1 - q.2) * φ q.1 :=
    (Finset.sum_sigma (Finset.range (2 * N + 1)) (fun m => Finset.range (m + 1))
      (fun q => f q.2 * g (q.1 - q.2) * φ q.1)).symm
  have hprod : ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), f a * g b * φ (a + b) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), f p.1 * g p.2 * φ (p.1 + p.2) :=
    (Finset.sum_product' (Finset.range (N + 1)) (Finset.range (N + 1))
      (fun a b => f a * g b * φ (a + b))).symm
  rw [hlhs, hsigma, hprod]
  let s1 := (Finset.range (2 * N + 1)).sigma fun m => Finset.range (m + 1)
  let s1' := s1.filter fun q => q.2 ≤ N ∧ q.1 - q.2 ≤ N
  let s2 := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hsub : ∑ q ∈ s1, f q.2 * g (q.1 - q.2) * φ q.1 =
      ∑ q ∈ s1', f q.2 * g (q.1 - q.2) * φ q.1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    simp only [s1', Finset.mem_filter, hq, true_and, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [hf q.2 h1, zero_mul, zero_mul]
    · rw [hg (q.1 - q.2) h2, mul_zero, zero_mul]
  rw [hsub]
  symm
  refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [s2, Finset.mem_product, Finset.mem_range] at hp
    simp only [s1', s1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    omega
  · intro q hq
    simp only [s1', s1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
    simp only [s2, Finset.mem_product, Finset.mem_range]
    omega
  · intro p _
    ext <;> simp
  · intro q hq
    simp only [s1', s1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
    ext
    · simp; omega
    · simp
  · intro p _
    simp

/-- The branching-process probabilities sum to `1` over `{0, ..., 2 ^ k}`. -/
theorem branchWeight_sum_eq_one (q : ℕ → ℝ) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (2 ^ k + 1), branchWeight q k m = 1
  | 0 => by simp [branchWeight, Finset.sum_range_succ]
  | k + 1 => by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [h2]
    simp_rw [branchWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ m ∈ Finset.range (2 * 2 ^ k + 1), (if m = 0 then q k else 0) = q k := by
      rw [Finset.sum_ite_eq']
      simp
    have hconv := sum_range_convolution (branchWeight q k) (branchWeight q k) (2 ^ k)
      (branchWeight_eq_zero_of_gt k) (branchWeight_eq_zero_of_gt k) (fun _ => 1)
    simp only [mul_one] at hconv
    rw [h0, hconv]
    have hprod : ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
        branchWeight q k a * branchWeight q k b =
        (∑ a ∈ Finset.range (2 ^ k + 1), branchWeight q k a) *
          (∑ b ∈ Finset.range (2 ^ k + 1), branchWeight q k b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hprod, branchWeight_sum_eq_one q k]
    ring

/-- Exact expectation of `K_k`: `𝔼[K_k] = 2 ^ k * ∏_{j < k} (1 - q j)`. -/
theorem branchWeight_expect (q : ℕ → ℝ) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (2 ^ k + 1), (m : ℝ) * branchWeight q k m =
      (2 : ℝ) ^ k * ∏ j ∈ Finset.range k, (1 - q j)
  | 0 => by simp [branchWeight, Finset.sum_range_succ]
  | k + 1 => by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [h2]
    have hsplit : ∑ m ∈ Finset.range (2 * 2 ^ k + 1), (m : ℝ) * branchWeight q (k + 1) m =
        (1 - q k) * ∑ m ∈ Finset.range (2 * 2 ^ k + 1),
          (∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j)) * (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show branchWeight q (k + 1) m = (if m = 0 then q k else 0) +
        (1 - q k) * ∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j) from rfl]
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ↓reduceIte, zero_add]; ring
    rw [hsplit]
    have hconv := sum_range_convolution (branchWeight q k) (branchWeight q k) (2 ^ k)
      (branchWeight_eq_zero_of_gt k) (branchWeight_eq_zero_of_gt k) (fun m => (m : ℝ))
    rw [hconv]
    have hlin : ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
        branchWeight q k a * branchWeight q k b * ((a + b : ℕ) : ℝ) =
        2 * (∑ a ∈ Finset.range (2 ^ k + 1), (a : ℝ) * branchWeight q k a) *
          (∑ b ∈ Finset.range (2 ^ k + 1), branchWeight q k b) := by
      have hterm : ∀ a b : ℕ,
          branchWeight q k a * branchWeight q k b * ((a + b : ℕ) : ℝ) =
            ((a : ℝ) * branchWeight q k a) * branchWeight q k b +
              branchWeight q k a * ((b : ℝ) * branchWeight q k b) := fun a b => by
        push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
          ((a : ℝ) * branchWeight q k a) * branchWeight q k b =
          (∑ a ∈ Finset.range (2 ^ k + 1), (a : ℝ) * branchWeight q k a) *
            (∑ b ∈ Finset.range (2 ^ k + 1), branchWeight q k b) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      have h2' : ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
          branchWeight q k a * ((b : ℝ) * branchWeight q k b) =
          (∑ a ∈ Finset.range (2 ^ k + 1), branchWeight q k a) *
            (∑ b ∈ Finset.range (2 ^ k + 1), (b : ℝ) * branchWeight q k b) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, h2']
      ring
    rw [hlin, branchWeight_sum_eq_one q k, branchWeight_expect q k, Finset.prod_range_succ, pow_succ]
    ring

/-- Matrix expansion of the backtracking recurrence (`Claim 4.8` iterated up to horizon `ℓ`):
if `M 0 = W` and `M (k + 1) = q k • 1 + (1 - q k) • (M k)^2` for all `k + 1 ≤ ℓ`, then
`M k = ∑ m ∈ Finset.range (2 ^ k + 1), branchWeight q k m • W ^ m` for every `k ≤ ℓ`. -/
theorem matrix_rec_eq_sum_branchWeight {w : ℕ} (W : Matrix (Fin w) (Fin w) ℝ) (q : ℕ → ℝ)
    (ℓ : ℕ) (M : ℕ → Matrix (Fin w) (Fin w) ℝ) (h0 : M 0 = W)
    (hrec : ∀ k, k + 1 ≤ ℓ →
      M (k + 1) = q k • (1 : Matrix (Fin w) (Fin w) ℝ) + (1 - q k) • (M k ^ 2)) :
    ∀ k : ℕ, k ≤ ℓ → M k = ∑ m ∈ Finset.range (2 ^ k + 1), branchWeight q k m • (W ^ m)
  | 0, _ => by
    rw [h0]
    simp [branchWeight, Finset.sum_range_succ]
  | k + 1, hk => by
    rw [hrec k hk, matrix_rec_eq_sum_branchWeight W q ℓ M h0 hrec k (by omega)]
    ext s t
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq, Matrix.mul_apply,
      Matrix.sum_apply]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [h2]
    have hsq : ∑ u : Fin w,
        (∑ a ∈ Finset.range (2 ^ k + 1), branchWeight q k a * (W ^ a) s u) *
        (∑ b ∈ Finset.range (2 ^ k + 1), branchWeight q k b * (W ^ b) u t) =
        ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
          branchWeight q k a * branchWeight q k b * (W ^ (a + b)) s t := by
      have hexp : ∀ u : Fin w,
          (∑ a ∈ Finset.range (2 ^ k + 1), branchWeight q k a * (W ^ a) s u) *
          (∑ b ∈ Finset.range (2 ^ k + 1), branchWeight q k b * (W ^ b) u t) =
          ∑ a ∈ Finset.range (2 ^ k + 1), ∑ b ∈ Finset.range (2 ^ k + 1),
            branchWeight q k a * branchWeight q k b * ((W ^ a) s u * (W ^ b) u t) := by
        intro u
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, pow_add, Matrix.mul_apply]
    rw [hsq, ← sum_range_convolution (branchWeight q k) (branchWeight q k) (2 ^ k)
      (branchWeight_eq_zero_of_gt k) (branchWeight_eq_zero_of_gt k) (fun m => (W ^ m) s t)]
    have hrhs : ∑ m ∈ Finset.range (2 * 2 ^ k + 1), branchWeight q (k + 1) m * (W ^ m) s t =
        q k * (1 : Matrix (Fin w) (Fin w) ℝ) s t +
        (1 - q k) * ∑ m ∈ Finset.range (2 * 2 ^ k + 1),
          (∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j)) *
            (W ^ m) s t := by
      have hterm : ∀ m : ℕ, branchWeight q (k + 1) m * (W ^ m) s t =
          (if m = 0 then q k * (W ^ 0) s t else 0) +
          (1 - q k) * ((∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j)) *
            (W ^ m) s t) := by
        intro m
        rw [show branchWeight q (k + 1) m = (if m = 0 then q k else 0) +
          (1 - q k) * ∑ j ∈ Finset.range (m + 1), branchWeight q k j * branchWeight q k (m - j) from rfl]
        by_cases hm : m = 0
        · subst hm; simp only [↓reduceIte]; ring
        · simp only [hm, ↓reduceIte, zero_add]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp [pow_zero]
    rw [hrhs]

/-- Markov tail bound for `branchWeight`: if `q j ∈ [0, 1]` and `∑_{j < ℓ} q j ≥ 7`, or if some
`j < ℓ` has `q j = 1`, then `∑_{m ≤ 2 ^ ℓ / 4} branchWeight q ℓ m ≥ 99 / 100`. -/
theorem branchWeight_small_mass_ge {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (ℓ : ℕ)
    (hcond : (∃ j < ℓ, q j = 1) ∨ (2 ≤ ℓ ∧ 7 ≤ ∑ j ∈ Finset.range ℓ, q j)) :
    (99 / 100 : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ ℓ / 4 + 1), branchWeight q ℓ m := by
  have h2pow_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hle_top : 2 ^ ℓ / 4 + 1 ≤ 2 ^ ℓ + 1 := by omega
  have hsplit : ∑ m ∈ Finset.range (2 ^ ℓ + 1), branchWeight q ℓ m =
      (∑ m ∈ Finset.range (2 ^ ℓ / 4 + 1), branchWeight q ℓ m) +
      (∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1) (2 ^ ℓ + 1), branchWeight q ℓ m) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle_top]
  have hsum1 := branchWeight_sum_eq_one q ℓ
  rcases hcond with ⟨j₀, hj₀, hq1⟩ | ⟨hℓ2, hsum7⟩
  · -- Case A: some `q j₀ = 1`, so `𝔼[K_ℓ] = 0`, forcing all mass onto `m = 0`.
    have hexp0 : ∑ m ∈ Finset.range (2 ^ ℓ + 1), (m : ℝ) * branchWeight q ℓ m = 0 := by
      rw [branchWeight_expect]
      have hprod0 : ∏ j ∈ Finset.range ℓ, (1 - q j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj₀) (by linarith)
      rw [hprod0, mul_zero]
    have htail0 : ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1) (2 ^ ℓ + 1), branchWeight q ℓ m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_mem : m ∈ Finset.range (2 ^ ℓ + 1) :=
        Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have hm1 : 2 ^ ℓ / 4 + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        exact_mod_cast (by omega : 0 < m)
      have hterm0 : (m : ℝ) * branchWeight q ℓ m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (Nat.cast_nonneg x) (branchWeight_nonneg hq ℓ x)).mp hexp0 m hm_mem
      exact (mul_eq_zero.mp hterm0).resolve_left hm_pos.ne'
    linarith
  · -- Case B: `2 ≤ ℓ` and `∑ q_j ≥ 7`, so `𝔼[K_ℓ] ≤ 2 ^ ℓ * exp(-7) < 2 ^ ℓ / 400`.
    have hprod_le_nat : ∀ n : ℕ,
        ∏ j ∈ Finset.range n, (1 - q j) ≤ Real.exp (-∑ j ∈ Finset.range n, q j) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
        exact mul_le_mul ihn (by linarith [Real.add_one_le_exp (-q n)])
          (by linarith [(hq n).2]) (Real.exp_pos _).le
    have hprod_le := hprod_le_nat ℓ
    have hexp7 : (400 : ℝ) < Real.exp 7 := by
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h7]
      have hpow : (27 / 10 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hnum : (400 : ℝ) < (27 / 10 : ℝ) ^ 7 := by norm_num
      linarith
    have hprod_small : ∏ j ∈ Finset.range ℓ, (1 - q j) ≤ 1 / 400 := by
      calc ∏ j ∈ Finset.range ℓ, (1 - q j)
          ≤ Real.exp (-∑ j ∈ Finset.range ℓ, q j) := hprod_le
        _ ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 7)⁻¹ := Real.exp_neg 7
        _ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp7.le
        _ = 1 / 400 := by ring
    have hdiv4 : ((2 ^ ℓ / 4 : ℕ) : ℝ) = (2 : ℝ) ^ ℓ / 4 := by
      have hdvd : 4 ∣ 2 ^ ℓ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ2
        rw [pow_add]; norm_num
      exact_mod_cast (Nat.cast_div hdvd (by norm_num : (4 : ℝ) ≠ 0))
    have hmarkov : ((2 : ℝ) ^ ℓ / 4) *
        ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1 : ℕ) (2 ^ ℓ + 1), branchWeight q ℓ m ≤
        ∑ m ∈ Finset.range (2 ^ ℓ + 1), (m : ℝ) * branchWeight q ℓ m := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1 : ℕ) (2 ^ ℓ + 1),
              ((2 : ℝ) ^ ℓ / 4) * branchWeight q ℓ m
          ≤ ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1 : ℕ) (2 ^ ℓ + 1),
              (m : ℝ) * branchWeight q ℓ m := by
            refine Finset.sum_le_sum fun m hm => ?_
            apply mul_le_mul_of_nonneg_right _ (branchWeight_nonneg hq ℓ m)
            have hm1 : 2 ^ ℓ / 4 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
            rw [← hdiv4]
            exact_mod_cast hm1
        _ ≤ ∑ m ∈ Finset.range (2 ^ ℓ + 1), (m : ℝ) * branchWeight q ℓ m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
              fun m _ _ => mul_nonneg (Nat.cast_nonneg m) (branchWeight_nonneg hq ℓ m)
    rw [branchWeight_expect] at hmarkov
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have htail_le : ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1) (2 ^ ℓ + 1), branchWeight q ℓ m ≤ 1 / 100 := by
      have h1 : ((2 : ℝ) ^ ℓ / 4) *
          ∑ m ∈ Finset.Ico (2 ^ ℓ / 4 + 1) (2 ^ ℓ + 1), branchWeight q ℓ m ≤
          (2 : ℝ) ^ ℓ * (1 / 400) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hprod_small h2pos.le)
      nlinarith
    linarith

/-- **Lemma 4.5 (`hpv24_lemma4_5`):**
For any `π`-reversible graph `G` on `Fin w` of degree `d ≥ 1` and any spectral constraint
`lam : Fin ℓ → ℝ` (`∀ i, 0 ≤ lam i`) with `∑ i, lam i ≥ 8`, there exists an undirected INW
tower `T : INWGraphTower d ℓ` satisfying `lam` and nonnegative weights `c : ℕ → ℝ` summing to `1`
on `{0, ..., 2 ^ ℓ}` with `∑_{m ≤ 2 ^ ℓ / 4} c m ≥ 99 / 100` such that
`T.genMat (constGraphProg G ℓ) = ∑ m ∈ Finset.range (2 ^ ℓ + 1), c m • (walkMat G ^ m)`. -/
theorem hpv24_lemma4_5 {w d ℓ : ℕ} (hd : 0 < d) {G : LabelledGraph (Fin w) (Fin d)}
    {π : Fin d → Fin d} (hG : IsReversible G π) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hsum : 8 ≤ ∑ i : Fin ℓ, lam i) :
    ∃ (T : INWGraphTower d ℓ) (c : ℕ → ℝ),
      SatisfiesConstraint T lam ∧
      (∀ m, 0 ≤ c m) ∧
      (∑ m ∈ Finset.range (2 ^ ℓ + 1), c m = 1) ∧
      ((99 / 100 : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ ℓ / 4 + 1), c m) ∧
      T.genMat (constGraphProg G ℓ) =
        ∑ m ∈ Finset.range (2 ^ ℓ + 1), c m • ((walkMat G) ^ m) := by
  classical
  -- Choose rational weights `a i / b i ∈ [0, min (lam i) 1]` hitting either Case A or Case B.
  have hrat_choice : ∃ (a b : Fin ℓ → ℕ),
      (∀ i, a i ≤ b i) ∧ (∀ i, 0 < b i) ∧
      (∀ i, ((a i : ℝ) / (b i : ℝ)) ≤ lam i) ∧
      ((∃ i : Fin ℓ, ((a i : ℝ) / (b i : ℝ)) = 1) ∨
        (2 ≤ ℓ ∧ 7 ≤ ∑ i : Fin ℓ, ((a i : ℝ) / (b i : ℝ)))) := by
    by_cases hge1 : ∃ i₀ : Fin ℓ, 1 ≤ lam i₀
    · obtain ⟨i₀, hi₀⟩ := hge1
      refine ⟨fun i => if i = i₀ then 1 else 0, fun _ => 1,
        fun i => by dsimp only; split_ifs <;> omega,
        fun _ => Nat.one_pos, fun i => ?_, Or.inl ⟨i₀, by simp⟩⟩
      dsimp only
      split_ifs with h
      · subst h; simpa using hi₀
      · simpa using hlam0 i
    · push Not at hge1
      have hℓ_ge9 : 9 ≤ ℓ := by
        by_contra hlt
        have hlt_sum : ∑ i : Fin ℓ, lam i < (ℓ : ℝ) := by
          have hℓ_pos : 0 < ℓ := by
            by_contra h0
            have h0' : ℓ = 0 := by omega
            subst h0'
            simp at hsum
            linarith
          haveI : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
          calc ∑ i : Fin ℓ, lam i < ∑ _i : Fin ℓ, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hge1 i
            _ = (ℓ : ℝ) := by simp
        have hℓr : (ℓ : ℝ) ≤ 8 := by exact_mod_cast (by omega : ℓ ≤ 8)
        linarith
      -- Approximate each `lam i` from below within `1 / ℓ` using denominator `B = ℓ`.
      let a : Fin ℓ → ℕ := fun i => Nat.floor ((ℓ : ℝ) * lam i)
      let b : Fin ℓ → ℕ := fun _ => ℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hab : ∀ i, a i ≤ b i := by
        intro i
        have hlt : (ℓ : ℝ) * lam i < (ℓ : ℝ) := by nlinarith [hge1 i]
        have hfl : (a i : ℝ) ≤ (ℓ : ℝ) * lam i := Nat.floor_le (mul_nonneg hℓ_pos.le (hlam0 i))
        have hlt' : (a i : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hfl hlt
        exact_mod_cast hlt'.le
      have hle : ∀ i, ((a i : ℝ) / (b i : ℝ)) ≤ lam i := by
        intro i
        rw [div_le_iff₀ hℓ_pos, mul_comm]
        exact Nat.floor_le (mul_nonneg hℓ_pos.le (hlam0 i))
      have hclose : ∀ i, lam i - 1 / (ℓ : ℝ) ≤ ((a i : ℝ) / (b i : ℝ)) := by
        intro i
        have hlt := Nat.lt_floor_add_one ((ℓ : ℝ) * lam i)
        rw [le_div_iff₀ hℓ_pos]
        have h1 : (lam i - 1 / (ℓ : ℝ)) * (ℓ : ℝ) = (ℓ : ℝ) * lam i - 1 := by
          field_simp [hℓ_pos.ne']
        linarith
      have hsum_ge : 7 ≤ ∑ i : Fin ℓ, ((a i : ℝ) / (b i : ℝ)) := by
        have h1 : ∑ i : Fin ℓ, (lam i - 1 / (ℓ : ℝ)) ≤ ∑ i : Fin ℓ, ((a i : ℝ) / (b i : ℝ)) :=
          Finset.sum_le_sum fun i _ => hclose i
        have h2 : ∑ i : Fin ℓ, (lam i - 1 / (ℓ : ℝ)) = (∑ i : Fin ℓ, lam i) - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hℓ_pos.ne']
        linarith
      exact ⟨a, b, hab, fun _ => by show 0 < ℓ; omega, hle, Or.inr ⟨by omega, hsum_ge⟩⟩
  obtain ⟨a, b, hab, hb, hle_lam, hcond_fin⟩ := hrat_choice
  obtain ⟨T, hTsat, hTrec⟩ := exists_backtrack_tower hd hG.1 a b hab hb
  let q : ℕ → ℝ := fun k => if h : k < ℓ then (a ⟨k, h⟩ : ℝ) / (b ⟨k, h⟩ : ℝ) else 0
  have hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := by
    intro k
    simp only [q]
    split_ifs with hk
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast hb ⟨k, hk⟩)]
      exact_mod_cast hab ⟨k, hk⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hcond_nat : (∃ j < ℓ, q j = 1) ∨ (2 ≤ ℓ ∧ 7 ≤ ∑ j ∈ Finset.range ℓ, q j) := by
    rcases hcond_fin with ⟨i, hi⟩ | ⟨hℓ2, hsum7⟩
    · exact Or.inl ⟨i.1, i.2, by simp [q, i.2, hi]⟩
    · refine Or.inr ⟨hℓ2, ?_⟩
      have hsum_eq : ∑ j ∈ Finset.range ℓ, q j = ∑ i : Fin ℓ, ((a i : ℝ) / (b i : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => q j)]
        refine Finset.sum_congr rfl fun i _ => by simp [q, i.2]
      rw [hsum_eq]
      exact hsum7
  let M : ℕ → Matrix (Fin w) (Fin w) ℝ := fun k =>
    if hk : k ≤ ℓ then T.genMatAt k hk (constGraphProg G k) else 0
  have hM0 : M 0 = walkMat G := by
    simp only [M, Nat.zero_le, ↓reduceDIte]
    ext s t
    simp only [INWGraphTower.genMatAt, avgMat, transMat, INWGraphTower.genAt, constGraphProg, run,
      walkMat]
    rfl
  have hMrec : ∀ k, k + 1 ≤ ℓ →
      M (k + 1) = q k • (1 : Matrix (Fin w) (Fin w) ℝ) + (1 - q k) • (M k ^ 2) := by
    intro k hk
    have hk' : k ≤ ℓ := by omega
    have hkl : k < ℓ := by omega
    simp only [M, hk, hk', ↓reduceDIte, q, hkl]
    exact hTrec G hG k hk
  refine ⟨T, branchWeight q ℓ, fun i => (hTsat i).mono (hle_lam i),
    branchWeight_nonneg hq01 ℓ, branchWeight_sum_eq_one q ℓ,
    branchWeight_small_mass_ge hq01 ℓ hcond_nat, ?_⟩
  have hMℓ := matrix_rec_eq_sum_branchWeight (walkMat G) q ℓ M hM0 hMrec ℓ le_rfl
  simpa [M, INWGraphTower.genMat] using hMℓ

end BacktrackingAndLemma45

/-! ## Section 3: Large-Alphabet Width-2 Lower Bound (Lem. 4.10, Repaired Claim 4.11, Thm. 4.9) -/

section LargeAlphabetLowerBound

/-- Elementary Bernoulli inequality on `[0, 1]`: `(1 - x) ^ k ≥ 1 - k * x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_mul_le_pow_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow_one_sub hx0 hx1 k
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    nlinarith

/-- Lazy `ℤ₂` graph of degree `d` and step parameter `n` (`Lemma 4.10`):
edges `b : Fin d` with `b.1 % n = n - 1` flip the bit via `flipFin2`, and all other edges are
self-loops. -/
def lazyZ2Graph (d n : ℕ) : LabelledGraph (Fin 2) (Fin d) where
  nbr v b := if b.1 % n = n - 1 then flipFin2 v else v

/-- `lazyZ2Graph d n` is reversible with `π = id`. -/
theorem lazyZ2Graph_isReversible (d n : ℕ) : IsReversible (lazyZ2Graph d n) id := by
  refine ⟨fun _ => rfl, fun v a => ?_⟩
  simp only [lazyZ2Graph, id_eq]
  split_ifs with h
  · exact flipFin2_involutive v
  · rfl

/-- Exact number of flip edges in `lazyZ2Graph d n`: `|{ b : Fin d | b.1 % n = n - 1 }| = d / n`
whenever `0 < n`. -/
theorem card_lazyZ2_flips {d n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun b : Fin d => b.1 % n = n - 1).card = d / n := by
  have heq : Fintype.card { b : Fin d // b.1 % n = n - 1 } = Fintype.card (Fin (d / n)) := by
    refine Fintype.card_congr
      { toFun := fun b => ⟨b.1.1 / n, by
          have hdiv : n * (b.1.1 / n) + b.1.1 % n = b.1.1 := Nat.div_add_mod b.1.1 n
          have hmul : (b.1.1 / n + 1) * n = n * (b.1.1 / n) + n := by ring
          have hb1 : b.1.1 < d := b.1.2
          have hb2 : b.1.1 % n = n - 1 := b.2
          have hle : (b.1.1 / n + 1) * n ≤ d := by omega
          have hle_div : b.1.1 / n + 1 ≤ d / n := (Nat.le_div_iff_mul_le hn).mpr hle
          omega⟩
        invFun := fun q => ⟨⟨q.1 * n + (n - 1), by
          have h1 : q.1 + 1 ≤ d / n := q.2
          have hq : (q.1 + 1) * n ≤ d :=
            (Nat.mul_le_mul_right n h1).trans (Nat.div_mul_le_self d n)
          have hqn : q.1 * n + n ≤ d := by nlinarith
          omega⟩, by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
        left_inv := fun b => by
          apply Subtype.ext; apply Fin.ext
          have hdiv : n * (b.1.1 / n) + b.1.1 % n = b.1.1 := Nat.div_add_mod b.1.1 n
          have hb := b.2
          dsimp only; nlinarith
        right_inv := fun q => by
          apply Fin.ext
          dsimp only
          rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero] }
  simpa [Fintype.card_subtype, Fintype.card_fin] using heq

/-- Exact closed-form entries of `(walkMat (lazyZ2Graph d n)) ^ m` from state `0`:
`((W ^ m) 0 0, (W ^ m) 0 1) = ((1 + (1 - 2 δ)^m) / 2, (1 - (1 - 2 δ)^m) / 2)` where
`δ = (d / n) / d`. -/
theorem walkMat_lazyZ2Graph_pow {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    let δ : ℝ := ((d / n : ℕ) : ℝ) / (d : ℝ)
    ∀ m : ℕ,
      ((walkMat (lazyZ2Graph d n)) ^ m) 0 0 = (1 + (1 - 2 * δ) ^ m) / 2 ∧
      ((walkMat (lazyZ2Graph d n)) ^ m) 0 1 = (1 - (1 - 2 * δ) ^ m) / 2 := by
  intro δ m
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hW01 : walkMat (lazyZ2Graph d n) 0 1 = δ := by
    rw [walkMat_eq_card_div]
    have hfilt : (Finset.univ.filter fun e : Fin d => (lazyZ2Graph d n).nbr 0 e = 1) =
        Finset.univ.filter fun e : Fin d => e.1 % n = n - 1 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lazyZ2Graph, flipFin2]
      by_cases h : e.1 % n = n - 1
      · simp [h]
      · simp [h]
    rw [hfilt, card_lazyZ2_flips hn, Fintype.card_fin]
  have hW00 : walkMat (lazyZ2Graph d n) 0 0 = 1 - δ := by
    have hrow := walkMat_row_sum (lazyZ2Graph d n) 0
    rw [Fin.sum_univ_two, hW01] at hrow
    linarith
  have hW10 : walkMat (lazyZ2Graph d n) 1 0 = δ := by
    rw [walkMat_eq_card_div]
    have hfilt : (Finset.univ.filter fun e : Fin d => (lazyZ2Graph d n).nbr 1 e = 0) =
        Finset.univ.filter fun e : Fin d => e.1 % n = n - 1 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lazyZ2Graph, flipFin2]
      by_cases h : e.1 % n = n - 1
      · simp [h]
      · simp [h]
    rw [hfilt, card_lazyZ2_flips hn, Fintype.card_fin]
  have hW11 : walkMat (lazyZ2Graph d n) 1 1 = 1 - δ := by
    have hrow := walkMat_row_sum (lazyZ2Graph d n) 1
    rw [Fin.sum_univ_two, hW10] at hrow
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    constructor
    · rw [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, hW00, hW10]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, hW01, hW11]; ring

/-- **Lemma 4.10 (`hpv24_lemma4_10`, with load-bearing `ℓ ≥ 4`):**
For every `ℓ ≥ 4`, `d ≥ 2 ^ ℓ`, and spectral constraint `lam : Fin ℓ → ℝ` (`∀ i, 0 ≤ lam i`) with
`∑ i, lam i ≥ 8`, there exist an undirected INW tower `T` satisfying `lam` and a width-2
permutation branching program `P` of length `2 ^ ℓ` over `Fin d` that `T` fails to `(1 / 20)`-fool. -/
theorem hpv24_lemma4_10 {d ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hd : 2 ^ ℓ ≤ d) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hsum : 8 ≤ ∑ i : Fin ℓ, lam i) :
    ∃ (T : INWGraphTower d ℓ) (P : Prog 2 (Fin d) ℓ) (acc : Finset (Fin 2)),
      IsPermProg P ∧ SatisfiesConstraint T lam ∧
        (1 / 20 : ℝ) < |T.genAccept P 0 acc - uniAccept P 0 acc| := by
  set n : ℕ := 2 ^ ℓ with hn_def
  have hn16 : 16 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
    simpa [hn_def] using this
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let G := lazyZ2Graph d n
  have hrev : IsReversible G id := lazyZ2Graph_isReversible d n
  obtain ⟨T, c, hTsat, hc0, hcsum, hcmass, hTmat⟩ := hpv24_lemma4_5 hd_pos hrev hlam0 hsum
  let P : Prog 2 (Fin d) ℓ := constGraphProg G ℓ
  refine ⟨T, P, {0}, constGraphProg_isPermProg hrev.consistentlyLabeled ℓ, hTsat, ?_⟩
  have hgen_acc : T.genAccept P 0 {0} = (T.genMat P) 0 0 := by
    rw [T.genAccept_eq_sum P 0 {0}, Finset.sum_singleton]
  have huni_acc : uniAccept P 0 {0} = (uniMat P) 0 0 := by
    rw [show uniAccept P 0 {0} = ∑ t ∈ ({0} : Finset (Fin 2)), uniMat P 0 t from
      avg_accept_eq_sum P id 0 {0}, Finset.sum_singleton]
  rw [hgen_acc, huni_acc, uniMat_constGraphProg G ℓ]
  set δ : ℝ := ((d / n : ℕ) : ℝ) / (d : ℝ) with hδ_def
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hδ_le : δ ≤ 1 / (n : ℝ) := by
    rw [hδ_def, div_le_div_iff₀ hd_rpos hn_rpos, one_mul]
    have hmul : (d / n) * n ≤ d := Nat.div_mul_le_self d n
    exact_mod_cast hmul
  have hδ_gt : 1 / (2 * (n : ℝ)) < δ := by
    rw [hδ_def, div_lt_div_iff₀ (by positivity) hd_rpos, one_mul]
    have hq1 : 1 ≤ d / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by omega)
    have hlt : d < (d / n + 1) * n := by
      have hdiv := Nat.div_add_mod d n
      have hmod := Nat.mod_lt d hn_pos
      nlinarith
    have hle2 : (d / n + 1) * n ≤ (d / n) * (2 * n) := by nlinarith
    exact_mod_cast (lt_of_lt_of_le hlt hle2)
  have h2_inv : 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) := by ring
  have h2_half : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp [hn_rpos.ne']
  have h1m2δ_nn : 0 ≤ 1 - 2 * δ := by
    have : 2 * δ ≤ 2 / (n : ℝ) := by linarith
    have : 2 / (n : ℝ) ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnr
    linarith
  -- Upper bound on uniform acceptance: `(1 + (1 - 2 δ)^n) / 2 < 137 / 200`.
  have huni_lt : ((walkMat G) ^ n) 0 0 < 137 / 200 := by
    rw [(walkMat_lazyZ2Graph_pow hd_pos hn_pos n).1]
    have hbase : 1 - 2 * δ < 1 - 1 / (n : ℝ) := by linarith
    have hexp_step : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    have hpow : (1 - 2 * δ) ^ n < (Real.exp (-(1 / (n : ℝ)))) ^ n :=
      pow_lt_pow_left₀ (lt_of_lt_of_le hbase hexp_step) h1m2δ_nn hn_pos.ne'
    have hexp_n : (Real.exp (-(1 / (n : ℝ)))) ^ n = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      field_simp [hn_rpos.ne']
    have hinv_e : (Real.exp 1)⁻¹ < 37 / 100 := by
      have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (Real.exp 1)⁻¹ < (271 / 100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
        _ < 37 / 100 := by norm_num
    rw [hexp_n] at hpow
    linarith
  -- Lower bound on INW acceptance via Lemma 4.5: `≥ 299 / 400`.
  have hgen_ge : (299 / 400 : ℝ) ≤ (T.genMat P) 0 0 := by
    rw [hTmat]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hle_top : n / 4 + 1 ≤ n + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle_top]
    have hsmall : ∀ m ∈ Finset.range (n / 4 + 1), (3 / 4 : ℝ) ≤ ((walkMat G) ^ m) 0 0 := by
      intro m hm
      rw [(walkMat_lazyZ2Graph_pow hd_pos hn_pos m).1]
      have hm_le : m ≤ n / 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h2δ_le : 2 * δ ≤ 2 / (n : ℝ) := by linarith
      have h2n_le1 : 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_rpos]; linarith
      have hpow_ge : (1 - 2 / (n : ℝ)) ^ m ≤ (1 - 2 * δ) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
      have hbern := one_sub_mul_le_pow_one_sub (x := 2 / (n : ℝ)) (by positivity) h2n_le1 m
      have hmn : (m : ℝ) * (2 / (n : ℝ)) ≤ 1 / 2 := by
        have h4m : 4 * m ≤ n := by omega
        have h4mr : (4 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4m
        rw [mul_div_assoc', div_le_iff₀ hn_rpos]
        linarith
      linarith
    have hall : ∀ m : ℕ, (1 / 2 : ℝ) ≤ ((walkMat G) ^ m) 0 0 := by
      intro m
      rw [(walkMat_lazyZ2Graph_pow hd_pos hn_pos m).1]
      have : 0 ≤ (1 - 2 * δ) ^ m := pow_nonneg h1m2δ_nn m
      linarith
    have hpart1 : (3 / 4 : ℝ) * (∑ m ∈ Finset.range (n / 4 + 1), c m) ≤
        ∑ m ∈ Finset.range (n / 4 + 1), c m * ((walkMat G) ^ m) 0 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [mul_comm (3 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hsmall m hm) (hc0 m)
    have hpart2 : (1 / 2 : ℝ) * (∑ m ∈ Finset.Ico (n / 4 + 1) (n + 1), c m) ≤
        ∑ m ∈ Finset.Ico (n / 4 + 1) (n + 1), c m * ((walkMat G) ^ m) 0 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hall m) (hc0 m)
    have hcsplit : (∑ m ∈ Finset.range (n / 4 + 1), c m) +
        (∑ m ∈ Finset.Ico (n / 4 + 1) (n + 1), c m) = 1 := by
      rw [Finset.sum_range_add_sum_Ico _ hle_top, hcsum]
    linarith
  rw [abs_of_pos (by linarith)]
  linarith

/-- **Explicit `[F-HPV24-5]` `ℓ = 2` boundary witness for Lemma 4.10:**
At `ℓ = 2` (`n = 4`), `(99 / 100) * (1 - 1 / 4) ^ 1 = 297 / 400 < 3 / 4`, refuting the printed
inequality `(99 / 100) * (1 - 1 / n) ^ (n / 4) ≥ 0.75` below `ℓ = 4`, whereas at `ℓ = 4` (`n = 16`)
the bound `(99 / 100) * (1 - 1 / 16) ^ 4 > 3 / 4` holds. -/
theorem hpv24_erratum_f5_ell2_boundary :
    (99 / 100 : ℝ) * (1 - 1 / (2 ^ 2 : ℝ)) ^ (2 ^ 2 / 4) = 297 / 400 ∧
      (297 / 400 : ℝ) < 3 / 4 ∧
      (3 / 4 : ℝ) < (99 / 100 : ℝ) * (1 - 1 / (2 ^ 4 : ℝ)) ^ (2 ^ 4 / 4) := by
  norm_num

/-! ### Unified Sub-Tower & Sub-Program Block Embedding (Repaired `Claim 4.11` & `Claim 4.16`) -/

/-- Remaining `2 ^ i - 1` symbols of a balanced-tree word `Word (Fin d) i` after splitting off its
leftmost symbol. -/
def RestWord (d : ℕ) : ℕ → Type
  | 0 => PUnit
  | k + 1 => RestWord d k × Word (Fin d) k

/-- `Fintype` instance for `RestWord d k`. -/
instance instFintypeRestWord (d : ℕ) : ∀ k : ℕ, Fintype (RestWord d k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => @instFintypeProd _ _ (instFintypeRestWord d k) inferInstance

/-- `DecidableEq` instance for `RestWord d k`. -/
instance instDecidableEqRestWord (d : ℕ) : ∀ k : ℕ, DecidableEq (RestWord d k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 => @instDecidableEqProd _ _ (instDecidableEqRestWord d k) inferInstance

/-- `Nonempty` witness for `RestWord d k` whenever `0 < d`. -/
theorem nonemptyRestWord {d : ℕ} (hd : 0 < d) : ∀ k : ℕ, Nonempty (RestWord d k)
  | 0 => ⟨PUnit.unit⟩
  | k + 1 =>
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    haveI : Nonempty (RestWord d k) := nonemptyRestWord hd k
    inferInstanceAs (Nonempty (RestWord d k × Word (Fin d) k))

/-- Auxiliary `2 ^ r`-fold product of `RestWord d i` carrying the `2 ^ r * (2 ^ i - 1)` dummy
symbols interleaved between strided positions in block `[i, i + t)`. -/
def AuxBlock (d i : ℕ) : ℕ → Type
  | 0 => RestWord d i
  | r + 1 => AuxBlock d i r × AuxBlock d i r

/-- `Fintype` instance for `AuxBlock d i r`. -/
instance instFintypeAuxBlock (d i : ℕ) : ∀ r : ℕ, Fintype (AuxBlock d i r)
  | 0 => instFintypeRestWord d i
  | r + 1 => @instFintypeProd _ _ (instFintypeAuxBlock d i r) (instFintypeAuxBlock d i r)

/-- `DecidableEq` instance for `AuxBlock d i r`. -/
instance instDecidableEqAuxBlock (d i : ℕ) : ∀ r : ℕ, DecidableEq (AuxBlock d i r)
  | 0 => instDecidableEqRestWord d i
  | r + 1 => @instDecidableEqProd _ _ (instDecidableEqAuxBlock d i r) (instDecidableEqAuxBlock d i r)

/-- `Nonempty` witness for `AuxBlock d i r` whenever `0 < d`. -/
theorem nonemptyAuxBlock {d : ℕ} (hd : 0 < d) (i : ℕ) : ∀ r : ℕ, Nonempty (AuxBlock d i r)
  | 0 => nonemptyRestWord hd i
  | r + 1 =>
    haveI : Nonempty (AuxBlock d i r) := nonemptyAuxBlock hd i r
    inferInstanceAs (Nonempty (AuxBlock d i r × AuxBlock d i r))

/-- Structural bijection splitting off the leftmost symbol of a word of length `2 ^ i`. -/
def wordSplitFirst {d : ℕ} : (i : ℕ) → Word (Fin d) i ≃ Fin d × RestWord d i
  | 0 =>
    { toFun := fun a => (a, PUnit.unit)
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, PUnit.unit⟩ => rfl }
  | k + 1 =>
    { toFun := fun p =>
        let q := wordSplitFirst k p.1
        (q.1, (q.2, p.2))
      invFun := fun q => ((wordSplitFirst k).symm (q.1, q.2.1), q.2.2)
      left_inv := fun p => by
        obtain ⟨p₁, p₂⟩ := (p : Word (Fin d) k × Word (Fin d) k)
        change ((wordSplitFirst k).symm (wordSplitFirst k p₁), p₂) = (p₁, p₂)
        rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨a, ⟨r, w₂⟩⟩ => by
        dsimp only
        rw [Equiv.apply_symm_apply] }

/-- Structural bijection interleaving a length-`2 ^ r` active word with its `AuxBlock d i r`
dummy symbols to produce a full length-`2 ^ (i + r)` word. -/
def embedWord {d : ℕ} (i : ℕ) : {r : ℕ} → Word (Fin d) r × AuxBlock d i r ≃ Word (Fin d) (i + r)
  | 0 => (wordSplitFirst i).symm
  | r + 1 =>
    (Equiv.prodProdProdComm (Word (Fin d) r) (Word (Fin d) r)
      (AuxBlock d i r) (AuxBlock d i r)).trans
      ((embedWord i (r := r)).prodCongr (embedWord i (r := r)))

/-- Identity branching program of width `w` and length `2 ^ k` over `Fin d`. -/
def idProg (w d : ℕ) : (k : ℕ) → Prog w (Fin d) k
  | 0 => fun s _ => s
  | k + 1 => ((idProg w d k, idProg w d k) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- `idProg w d k` leaves every state fixed. -/
theorem run_idProg {w d : ℕ} : ∀ (k : ℕ) (s : Fin w) (x : Word (Fin d) k),
    run (idProg w d k) s x = s
  | 0, _, _ => rfl
  | k + 1, s, x => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change run (idProg w d k) (run (idProg w d k) s x₁) x₂ = s
    rw [run_idProg k s x₁, run_idProg k s x₂]

/-- `idProg w d k` is a permutation branching program. -/
theorem idProg_isPermProg {w d : ℕ} : ∀ k : ℕ, IsPermProg (idProg w d k)
  | 0 => (isPermProg_zero_iff _).mpr fun _ => Function.bijective_id
  | k + 1 => (isPermProg_succ_iff _ _).mpr ⟨idProg_isPermProg k, idProg_isPermProg k⟩

/-- Strided lift of a single layer `L : Layer w (Fin d)` to a block of length `2 ^ i` that reads
only the first symbol of the block and acts as identity on the remaining `2 ^ i - 1` symbols. -/
def strideLayer {w d : ℕ} (L : Layer w (Fin d)) : (i : ℕ) → Prog w (Fin d) i
  | 0 => L
  | k + 1 => ((strideLayer L k, idProg w d k) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- `strideLayer L i` evaluates `L` on the leftmost symbol of `wordSplitFirst i`. -/
theorem run_strideLayer {w d : ℕ} (L : Layer w (Fin d)) :
    ∀ (i : ℕ) (s : Fin w) (a : Fin d) (b : RestWord d i),
      run (strideLayer L i) s ((wordSplitFirst i).symm (a, b)) = L s a
  | 0, _, _, PUnit.unit => rfl
  | k + 1, s, a, (b₁, w₂) => by
    change run (idProg w d k) (run (strideLayer L k) s ((wordSplitFirst k).symm (a, b₁))) w₂ = L s a
    rw [run_idProg, run_strideLayer L k s a b₁]

/-- `strideLayer L i` preserves the permutation-program property. -/
theorem strideLayer_isPermProg {w d : ℕ} {L : Layer w (Fin d)} (hL : IsPermLayer L) :
    ∀ i : ℕ, IsPermProg (strideLayer L i)
  | 0 => (isPermProg_zero_iff _).mpr hL
  | k + 1 => (isPermProg_succ_iff _ _).mpr ⟨strideLayer_isPermProg hL k, idProg_isPermProg k⟩

/-- Strided lift of `P_sub : Prog w (Fin d) t` to length `2 ^ (i + t)`, reading only the first
symbol of each `2 ^ i`-symbol block (`B'(σ) = B(σ_0, σ_{2^i}, ..., σ_{2^i (2^t - 1)})`). -/
def strideProg {w d : ℕ} (i : ℕ) : {t : ℕ} → Prog w (Fin d) t → Prog w (Fin d) (i + t)
  | 0, L => strideLayer L i
  | r + 1, P =>
    let p : Prog w (Fin d) r × Prog w (Fin d) r := P
    ((strideProg i p.1, strideProg i p.2) : Prog w (Fin d) (i + r) × Prog w (Fin d) (i + r))

/-- Running `strideProg i P_sub` on `embedWord i (x, b)` ignores `b` and equals `run P_sub s x`. -/
theorem run_strideProg {w d : ℕ} (i : ℕ) :
    ∀ {t : ℕ} (P : Prog w (Fin d) t) (s : Fin w) (x : Word (Fin d) t) (b : AuxBlock d i t),
      run (strideProg i P) s (embedWord i (x, b)) = run P s x
  | 0, L, s, a, b => run_strideLayer L i s a b
  | r + 1, P, s, x, b => by
    obtain ⟨P₁, P₂⟩ := (P : Prog w (Fin d) r × Prog w (Fin d) r)
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) r × Word (Fin d) r)
    obtain ⟨b₁, b₂⟩ := (b : AuxBlock d i r × AuxBlock d i r)
    change run (strideProg i P₂) (run (strideProg i P₁) s (embedWord i (x₁, b₁)))
      (embedWord i (x₂, b₂)) = run P₂ (run P₁ s x₁) x₂
    rw [run_strideProg i P₁ s x₁ b₁, run_strideProg i P₂ _ x₂ b₂]

/-- `strideProg i P_sub` preserves `IsPermProg`. -/
theorem strideProg_isPermProg {w d : ℕ} (i : ℕ) :
    ∀ {t : ℕ} {P : Prog w (Fin d) t}, IsPermProg P → IsPermProg (strideProg i P)
  | 0, L, hL => strideLayer_isPermProg ((isPermProg_zero_iff L).mp hL) i
  | r + 1, P, hP => by
    obtain ⟨P₁, P₂⟩ := (P : Prog w (Fin d) r × Prog w (Fin d) r)
    obtain ⟨h1, h2⟩ := (isPermProg_succ_iff P₁ P₂).mp hP
    exact (isPermProg_succ_iff _ _).mpr
      ⟨strideProg_isPermProg i h1, strideProg_isPermProg i h2⟩

/-- Right-padding of `P : Prog w (Fin d) k` by `m` extra doubling levels of `idProg`, yielding a
length-`2 ^ (k + m)` program ignoring the final `2 ^ (k + m) - 2 ^ k` symbols. -/
def padRightProg {w d k : ℕ} (P : Prog w (Fin d) k) : (m : ℕ) → Prog w (Fin d) (k + m)
  | 0 => P
  | m + 1 => ((padRightProg P m, idProg w d (k + m)) :
      Prog w (Fin d) (k + m) × Prog w (Fin d) (k + m))

/-- `padRightProg P m` preserves `IsPermProg`. -/
theorem padRightProg_isPermProg {w d k : ℕ} {P : Prog w (Fin d) k} (hP : IsPermProg P) :
    ∀ m : ℕ, IsPermProg (padRightProg P m)
  | 0 => hP
  | m + 1 => (isPermProg_succ_iff _ _).mpr ⟨padRightProg_isPermProg hP m, idProg_isPermProg _⟩

/-- `padRightProg` preserves `uniMat` identically. -/
theorem uniMat_padRightProg {w d k : ℕ} (hd : 0 < d) (P : Prog w (Fin d) k) :
    ∀ m : ℕ, uniMat (padRightProg P m) = uniMat P
  | 0 => rfl
  | m + 1 => by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hsucc : uniMat (padRightProg P (m + 1)) =
        uniMat (padRightProg P m) * uniMat (idProg w d (k + m)) :=
      uniMat_succ (padRightProg P m) (idProg w d (k + m))
    have hid : uniMat (idProg w d (k + m)) = (1 : Matrix (Fin w) (Fin w) ℝ) := by
      ext s t
      simp only [uniMat, avgMat, transMat, run_idProg, Matrix.one_apply]
      exact avg_const _
    rw [hsucc, hid, Matrix.mul_one, uniMat_padRightProg hd P m]

/-- `strideProg` preserves `uniMat` identically. -/
theorem uniMat_strideProg {w d : ℕ} (hd : 0 < d) (i : ℕ) {t : ℕ} (P : Prog w (Fin d) t) :
    uniMat (strideProg i P) = uniMat P := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nonempty (AuxBlock d i t) := nonemptyAuxBlock hd i t
  ext s t'
  unfold uniMat avgMat
  rw [← avg_equiv (embedWord i (r := t))]
  have hfn : (fun p : Word (Fin d) t × AuxBlock d i t =>
      transMat (strideProg i P) (embedWord i p) s t') =
      fun p => transMat P p.1 s t' := by
    funext ⟨x, b⟩
    simp only [transMat, run_strideProg]
  rw [hfn, avg_prod]
  simp_rw [avg_const]

/-- For ANY INW tower `T : INWGraphTower d ℓ`, padding a program on the right by `idProg` leaves
`T.genMatAt` invariant across the padded levels. -/
theorem genMatAt_padRightProg {w d ℓ k : ℕ} (hd : 0 < d) (T : INWGraphTower d ℓ)
    (P : Prog w (Fin d) k) :
    ∀ (m : ℕ) (hm : k + m ≤ ℓ),
      T.genMatAt (k + m) hm (padRightProg P m) = T.genMatAt k (by omega) P
  | 0, _ => rfl
  | m + 1, hm => by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    haveI : ∀ j, Nonempty (extLab ℓ T.deg j) := extLabNonempty T.deg_pos
    have hstep : T.genMatAt (k + (m + 1)) hm (padRightProg P (m + 1)) =
        T.genMatAt (k + m) (by omega) (padRightProg P m) := by
      ext s t'
      unfold INWGraphTower.genMatAt avgMat
      change avg (fun z : Seed (Fin d) (extLab ℓ T.deg) (k + m) × extLab ℓ T.deg (k + m) =>
        transMat (padRightProg P (m + 1)) (T.genAt (k + (m + 1)) hm z) s t') = _
      have hfn : (fun z : Seed (Fin d) (extLab ℓ T.deg) (k + m) × extLab ℓ T.deg (k + m) =>
          transMat (padRightProg P (m + 1)) (T.genAt (k + (m + 1)) hm z) s t') =
          fun z => transMat (padRightProg P m) (T.genAt (k + m) (by omega) z.1) s t' := by
        funext ⟨z₁, e⟩
        simp only [transMat]
        have hrun : run (padRightProg P (m + 1)) s (T.genAt (k + (m + 1)) hm (z₁, e)) =
            run (padRightProg P m) s (T.genAt (k + m) (by omega) z₁) := by
          change run (idProg w d (k + m))
            (run (padRightProg P m) s (T.genAt (k + m) (by omega) z₁)) _ = _
          exact run_idProg (k + m) _ _
        rw [hrun]
      rw [hfn, avg_prod]
      simp_rw [avg_const]
    rw [hstep, genMatAt_padRightProg hd T P m (by omega)]

/-- Seed cardinality recurrence for the repaired block-embedding tower (`[F-HPV24-4]`):
complete graphs for `j < i`, `T_sub.graph (j - i) ⊗ completeGraph (AuxBlock d i (j - i))` for
`i ≤ j < i + t`, and complete graphs for the repaired tail `i + t ≤ j < ℓ`. -/
def embedSeedCard (d i t : ℕ) (T_sub : INWGraphTower d t) : ℕ → ℕ
  | 0 => d
  | k + 1 =>
    if h1 : k < i then
      embedSeedCard d i t T_sub k * embedSeedCard d i t T_sub k
    else if h2 : k < i + t then
      embedSeedCard d i t T_sub k *
        (T_sub.deg ⟨k - i, by omega⟩ * Fintype.card (AuxBlock d i (k - i)))
    else
      embedSeedCard d i t T_sub k * embedSeedCard d i t T_sub k

/-- Level-`j` degree of the block-embedding tower. -/
def embedDeg (d i t ℓ : ℕ) (T_sub : INWGraphTower d t) (j : Fin ℓ) : ℕ :=
  if h1 : j.1 < i then embedSeedCard d i t T_sub j.1
  else if h2 : j.1 < i + t then
    T_sub.deg ⟨j.1 - i, by omega⟩ * Fintype.card (AuxBlock d i (j.1 - i))
  else embedSeedCard d i t T_sub j.1

/-- `embedSeedCard` is positive whenever `0 < d`. -/
theorem embedSeedCard_pos {d i t : ℕ} (hd : 0 < d) (T_sub : INWGraphTower d t) :
    ∀ k : ℕ, 0 < embedSeedCard d i t T_sub k
  | 0 => hd
  | k + 1 => by
    unfold embedSeedCard
    split_ifs with h1 h2
    · exact Nat.mul_pos (embedSeedCard_pos hd T_sub k) (embedSeedCard_pos hd T_sub k)
    · haveI : Nonempty (AuxBlock d i (k - i)) := nonemptyAuxBlock hd i (k - i)
      exact Nat.mul_pos (embedSeedCard_pos hd T_sub k)
        (Nat.mul_pos (T_sub.deg_pos ⟨k - i, by omega⟩) Fintype.card_pos)
    · exact Nat.mul_pos (embedSeedCard_pos hd T_sub k) (embedSeedCard_pos hd T_sub k)

/-- `embedDeg` is positive whenever `0 < d`. -/
theorem embedDeg_pos {d i t ℓ : ℕ} (hd : 0 < d) (T_sub : INWGraphTower d t) (j : Fin ℓ) :
    0 < embedDeg d i t ℓ T_sub j := by
  unfold embedDeg
  split_ifs with h1 h2
  · exact embedSeedCard_pos hd T_sub j.1
  · haveI : Nonempty (AuxBlock d i (j.1 - i)) := nonemptyAuxBlock hd i (j.1 - i)
    exact Nat.mul_pos (T_sub.deg_pos ⟨j.1 - i, by omega⟩) Fintype.card_pos
  · exact embedSeedCard_pos hd T_sub j.1

/-- Actual seed cardinality of `embedDeg` matches `embedSeedCard` for all `k ≤ ℓ`. -/
theorem card_seed_embedDeg {d i t ℓ : ℕ} (T_sub : INWGraphTower d t) :
    ∀ k : ℕ, k ≤ ℓ →
      Fintype.card (Seed (Fin d) (extLab ℓ (embedDeg d i t ℓ T_sub)) k) =
        embedSeedCard d i t T_sub k
  | 0, _ => by simp [Seed.card_zero, embedSeedCard]
  | k + 1, hk => by
    have hk' : k < ℓ := by omega
    rw [Seed.card_succ, card_seed_embedDeg T_sub k (by omega),
      card_extLab_of_lt (embedDeg d i t ℓ T_sub) ⟨k, hk'⟩]
    rw [show embedSeedCard d i t T_sub (k + 1) =
      if h1 : k < i then
        embedSeedCard d i t T_sub k * embedSeedCard d i t T_sub k
      else if h2 : k < i + t then
        embedSeedCard d i t T_sub k *
          (T_sub.deg ⟨k - i, by omega⟩ * Fintype.card (AuxBlock d i (k - i)))
      else
        embedSeedCard d i t T_sub k * embedSeedCard d i t T_sub k from rfl]
    unfold embedDeg
    dsimp only
    split_ifs <;> rfl

/-- **Unified Block-Embedding Theorem (repaired `Claim 4.11` & `Claim 4.16`, fixing `[F-HPV24-4]`):**
For any `i + t ≤ ℓ`, any sub-tower `T_sub : INWGraphTower d t` satisfying the sub-constraint
`r ↦ lam ⟨i + r, _⟩`, and any `lam : Fin ℓ → ℝ` with `∀ j, 0 ≤ lam j`, there exists an undirected
INW tower `T' : INWGraphTower d ℓ` satisfying `lam` (with repaired tail `H'_j = J_*` for
`j ≥ i + t`, NOT `j ≥ t`) such that for EVERY width `w` and program `P_sub : Prog w (Fin d) t`,
the embedded program `P' := padRightProg (strideProg i P_sub) (ℓ - (i + t))` satisfies BOTH
`T'.genMat P' = T_sub.genMat P_sub` AND `uniMat P' = uniMat P_sub`. -/
theorem exists_embed_sub_tower {d i t ℓ : ℕ} (hd : 0 < d) (hit : i + t ≤ ℓ)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (T_sub : INWGraphTower d t)
    (hT_sub : SatisfiesConstraint T_sub fun r : Fin t => lam ⟨i + r.1, by omega⟩) :
    ∃ T' : INWGraphTower d ℓ,
      SatisfiesConstraint T' lam ∧
      ∀ {w : ℕ} (P_sub : Prog w (Fin d) t),
        T'.genMat (cast (congrArg (Prog w (Fin d)) (by omega : i + t + (ℓ - (i + t)) = ℓ))
          (padRightProg (strideProg i P_sub) (ℓ - (i + t)))) = T_sub.genMat P_sub ∧
        uniMat (cast (congrArg (Prog w (Fin d)) (by omega : i + t + (ℓ - (i + t)) = ℓ))
          (padRightProg (strideProg i P_sub) (ℓ - (i + t)))) = uniMat P_sub := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let degE := embedDeg d i t ℓ T_sub
  have hdegE_pos : ∀ j : Fin ℓ, 0 < degE j := embedDeg_pos hd T_sub
  haveI : ∀ k, Nonempty (extLab ℓ degE k) := extLabNonempty hdegE_pos
  haveI : ∀ k, Nonempty (extLab t T_sub.deg k) := extLabNonempty T_sub.deg_pos
  -- Prefix equivalences `Seed_k ≃ Word_k` for `k ≤ i` aligned with `completeGraph`.
  let prefixEq : ∀ (k : ℕ) (hk : k ≤ i),
      Seed (Fin d) (extLab ℓ degE) k ≃ Word (Fin d) k := by
    intro k hk
    induction k with
    | zero => exact Equiv.refl (Fin d)
    | succ k ihk =>
      have hki : k < i := by omega
      have hkℓ : k < ℓ := by omega
      have hdeg_k : degE ⟨k, hkℓ⟩ = Fintype.card (Seed (Fin d) (extLab ℓ degE) k) := by
        rw [card_seed_embedDeg T_sub k (by omega)]
        simp only [degE, embedDeg, hki, ↓reduceDIte]
      let eEdge : extLab ℓ degE k ≃ Seed (Fin d) (extLab ℓ degE) k :=
        ((extLabEquiv degE ⟨k, hkℓ⟩).trans (finCongr hdeg_k)).trans (Fintype.equivFin _).symm
      exact Equiv.prodCongr (ihk (by omega)) (eEdge.trans (ihk (by omega)))
  -- Block equivalences `Seed_{i + r} ≃ T_sub.Seed_r × AuxBlock d i r` for `r ≤ t`.
  let blockEq : ∀ (r : ℕ) (hr : r ≤ t),
      Seed (Fin d) (extLab ℓ degE) (i + r) ≃
        Seed (Fin d) (extLab t T_sub.deg) r × AuxBlock d i r := by
    intro r hr
    induction r with
    | zero => exact (prefixEq i le_rfl).trans (wordSplitFirst i)
    | succ r ihr =>
      have hrt : r < t := by omega
      have hirℓ : i + r < ℓ := by omega
      have hnotlt : ¬ (i + r < i) := by omega
      have hltit : i + r < i + t := by omega
      have hsub_eq : i + r - i = r := by omega
      have hdeg_ir : degE ⟨i + r, hirℓ⟩ =
          T_sub.deg ⟨r, hrt⟩ * Fintype.card (AuxBlock d i r) := by
        simp only [degE, embedDeg, hnotlt, hltit, ↓reduceDIte, hsub_eq]
      let eEdge : extLab ℓ degE (i + r) ≃ extLab t T_sub.deg r × AuxBlock d i r :=
        (((extLabEquiv degE ⟨i + r, hirℓ⟩).trans (finCongr hdeg_ir)).trans
          finProdFinEquiv.symm).trans
          (Equiv.prodCongr (extLabEquiv T_sub.deg ⟨r, hrt⟩).symm (Fintype.equivFin _).symm)
      exact (Equiv.prodCongr (ihr (by omega)) eEdge).trans
        (Equiv.prodProdProdComm _ _ _ _)
  -- Define the level-`j` graphs of `T'`.
  let graphE : (j : Fin ℓ) →
      LabelledGraph (Seed (Fin d) (extLab ℓ degE) j.1) (Fin (degE j)) := fun j =>
    if hj1 : j.1 < i then
      have hdeg_j : degE j = Fintype.card (Seed (Fin d) (extLab ℓ degE) j.1) := by
        rw [card_seed_embedDeg T_sub j.1 j.2.le]
        simp only [degE, embedDeg, hj1, ↓reduceDIte]
      relabelEdges (completeGraph _) (finCongr hdeg_j)
    else if hj2 : j.1 < i + t then
      let r : ℕ := j.1 - i
      have hrt : r < t := by omega
      have hir : i + r = j.1 := by omega
      have hdeg_j : degE j = T_sub.deg ⟨r, hrt⟩ * Fintype.card (AuxBlock d i r) := by
        simp only [degE, embedDeg, hj1, hj2, ↓reduceDIte, r]
      let eVert : Seed (Fin d) (extLab ℓ degE) j.1 ≃
          Seed (Fin d) (extLab t T_sub.deg) r × AuxBlock d i r :=
        (Equiv.cast (congrArg (Seed (Fin d) (extLab ℓ degE)) hir.symm)).trans
          (blockEq r (by omega))
      let eLab : Fin (degE j) ≃ Fin (T_sub.deg ⟨r, hrt⟩) × Fin (Fintype.card (AuxBlock d i r)) :=
        (finCongr hdeg_j).trans finProdFinEquiv.symm
      relabelEdges
        ((tensorGraph (T_sub.graph ⟨r, hrt⟩) (completeGraph (AuxBlock d i r))).transport eVert.symm)
        eLab
    else
      have hdeg_j : degE j = Fintype.card (Seed (Fin d) (extLab ℓ degE) j.1) := by
        rw [card_seed_embedDeg T_sub j.1 j.2.le]
        simp only [degE, embedDeg, hj1, hj2, ↓reduceDIte]
      relabelEdges (completeGraph _) (finCongr hdeg_j)
  let T' : INWGraphTower d ℓ := ⟨degE, hdegE_pos, graphE⟩
  -- Spectral constraint check across all three regimes: `j < i`, `i ≤ j < i + t`, `i + t ≤ j`.
  have hsat : SatisfiesConstraint T' lam := by
    intro j
    haveI : Nonempty (Seed (Fin d) (extLab ℓ degE) j.1) := inferInstance
    dsimp only [T', graphE]
    by_cases hj1 : j.1 < i
    · simp only [hj1, ↓reduceDIte]
      exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)
    · by_cases hj2 : j.1 < i + t
      · simp only [hj1, hj2, ↓reduceDIte]
        haveI : Nonempty (AuxBlock d i (j.1 - i)) := nonemptyAuxBlock hd i (j.1 - i)
        haveI : Nonempty (Fin (T_sub.deg ⟨j.1 - i, by omega⟩)) := ⟨⟨0, T_sub.deg_pos _⟩⟩
        have hsub_s := hT_sub ⟨j.1 - i, by omega⟩
        dsimp only at hsub_s
        have hfeq : (⟨i + (j.1 - i), by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
        rw [hfeq] at hsub_s
        have htens := tensorGraph_isUndirectedSpectral hsub_s
          (completeGraph_isUndirectedSpectral (AuxBlock d i (j.1 - i)))
        rw [max_eq_left (hlam0 j)] at htens
        exact (htens.transport _).relabelEdges _
      · simp only [hj1, hj2, ↓reduceDIte]
        exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)
  -- Prefix agreement: `T'.genAt k z = prefixEq k z` for all `k ≤ i`.
  have hpref : ∀ (k : ℕ) (hk : k ≤ i) (z : Seed (Fin d) (extLab ℓ degE) k),
      T'.genAt k (by omega) z = prefixEq k hk z := by
    intro k hk
    induction k with
    | zero => intro z; rfl
    | succ k ihk =>
      intro z
      have hki : k < i := by omega
      have hkℓ : k < ℓ := by omega
      obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab ℓ degE) k × extLab ℓ degE k)
      change (T'.genAt k (by omega) z₁,
        T'.genAt k (by omega) ((graphE ⟨k, hkℓ⟩).nbr z₁ (extLabEquiv degE ⟨k, hkℓ⟩ e))) = _
      rw [ihk (by omega) z₁, ihk (by omega)]
      dsimp only [graphE]
      simp only [hki, ↓reduceDIte, relabelEdges, completeGraph]
      rfl
  -- Block agreement: `T'.genAt (i + r) z = embedWord i (T_sub.genAt r (blockEq r z).1, (blockEq r z).2)`.
  have hblock : ∀ (r : ℕ) (hr : r ≤ t) (z : Seed (Fin d) (extLab ℓ degE) (i + r)),
      T'.genAt (i + r) (by omega) z =
        embedWord i (T_sub.genAt r hr (blockEq r hr z).1, (blockEq r hr z).2) := by
    intro r hr
    induction r with
    | zero =>
      intro z
      change T'.genAt i (by omega) z = (wordSplitFirst i).symm (wordSplitFirst i (prefixEq i le_rfl z))
      rw [Equiv.symm_apply_apply, hpref i le_rfl z]
    | succ r ihr =>
      intro z
      have hrt : r < t := by omega
      have hirℓ : i + r < ℓ := by omega
      have hnotlt : ¬ (i + r < i) := by omega
      have hltit : i + r < i + t := by omega
      obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab ℓ degE) (i + r) × extLab ℓ degE (i + r))
      change (T'.genAt (i + r) (by omega) z₁,
        T'.genAt (i + r) (by omega)
          ((graphE ⟨i + r, hirℓ⟩).nbr z₁ (extLabEquiv degE ⟨i + r, hirℓ⟩ e))) = _
      rw [ihr (by omega) z₁, ihr (by omega)]
      -- Compute `blockEq r (graphE ⟨i + r, _⟩.nbr z₁ e)` directly.
      have hdeg_ir : degE ⟨i + r, hirℓ⟩ =
          T_sub.deg ⟨r, hrt⟩ * Fintype.card (AuxBlock d i r) := by
        simp only [degE, embedDeg, hnotlt, hltit, ↓reduceDIte, show i + r - i = r by omega]
      let pLab := finProdFinEquiv.symm (finCongr hdeg_ir (extLabEquiv degE ⟨i + r, hirℓ⟩ e))
      have hnbr : blockEq r (by omega)
            ((graphE ⟨i + r, hirℓ⟩).nbr z₁ (extLabEquiv degE ⟨i + r, hirℓ⟩ e)) =
          ((T_sub.graph ⟨r, hrt⟩).nbr (blockEq r (by omega) z₁).1 pLab.1,
            (Fintype.equivFin (AuxBlock d i r)).symm pLab.2) := by
        dsimp only [graphE]
        simp only [hnotlt, hltit, ↓reduceDIte]
        have haux : ∀ (r' : ℕ) (hrr : r' = r) (hrt' : r' < t) (hir' : i + r' = i + r)
            (hdeg' : degE ⟨i + r, hirℓ⟩ = T_sub.deg ⟨r', hrt'⟩ * Fintype.card (AuxBlock d i r')),
            blockEq r (by omega)
              ((relabelEdges
                ((tensorGraph (T_sub.graph ⟨r', hrt'⟩) (completeGraph (AuxBlock d i r'))).transport
                  ((Equiv.cast (congrArg (Seed (Fin d) (extLab ℓ degE)) hir'.symm)).trans
                    (blockEq r' (by omega))).symm)
                ((finCongr hdeg').trans finProdFinEquiv.symm)).nbr z₁
                  (extLabEquiv degE ⟨i + r, hirℓ⟩ e)) =
              ((T_sub.graph ⟨r, hrt⟩).nbr (blockEq r (by omega) z₁).1 pLab.1,
                (Fintype.equivFin (AuxBlock d i r)).symm pLab.2) := by
          rintro _ rfl hrt' hir' hdeg'
          simp only [relabelEdges, LabelledGraph.transport, tensorGraph, completeGraph,
            Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.cast_refl, Equiv.refl_symm,
            Equiv.refl_apply, Equiv.apply_symm_apply, pLab]
          rfl
        exact haux (i + r - i) (by omega) (by omega) (by omega) _
      rw [hnbr]
      -- Match with RHS `embedWord i (T_sub.genAt (r + 1) ..., ...)`.
      have hstep_sub : (blockEq (r + 1) hr (z₁, e)) =
          (((blockEq r (by omega) z₁).1, (extLabEquiv T_sub.deg ⟨r, hrt⟩).symm pLab.1),
           ((blockEq r (by omega) z₁).2, (Fintype.equivFin (AuxBlock d i r)).symm pLab.2)) := by
        rfl
      rw [hstep_sub]
      change (embedWord i (T_sub.genAt r (by omega) (blockEq r (by omega) z₁).1,
          (blockEq r (by omega) z₁).2),
        embedWord i (T_sub.genAt r (by omega)
          ((T_sub.graph ⟨r, hrt⟩).nbr (blockEq r (by omega) z₁).1 pLab.1),
          (Fintype.equivFin (AuxBlock d i r)).symm pLab.2)) =
        (embedWord i (T_sub.genAt r (by omega) (blockEq r (by omega) z₁).1,
          (blockEq r (by omega) z₁).2),
        embedWord i (T_sub.genAt r (by omega)
          ((T_sub.graph ⟨r, hrt⟩).nbr (blockEq r (by omega) z₁).1
            (extLabEquiv T_sub.deg ⟨r, hrt⟩ ((extLabEquiv T_sub.deg ⟨r, hrt⟩).symm pLab.1))),
          (Fintype.equivFin (AuxBlock d i r)).symm pLab.2))
      rw [Equiv.apply_symm_apply]
  refine ⟨T', hsat, fun {w} P_sub => ?_⟩
  have hcast_eq : i + t + (ℓ - (i + t)) = ℓ := by omega
  have hgen_cast : T'.genMat (cast (congrArg (Prog w (Fin d)) hcast_eq)
        (padRightProg (strideProg i P_sub) (ℓ - (i + t)))) =
      T'.genMatAt (i + t + (ℓ - (i + t))) (by omega)
        (padRightProg (strideProg i P_sub) (ℓ - (i + t))) := by
    have haux : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (hn1 : n₁ ≤ ℓ) (hn2 : n₂ ≤ ℓ)
        (Q : Prog w (Fin d) n₁),
        T'.genMatAt n₂ hn2 (cast (congrArg (Prog w (Fin d)) hn) Q) = T'.genMatAt n₁ hn1 Q := by
      rintro n₁ _ rfl _ _ Q; rfl
    exact haux _ ℓ hcast_eq (by omega) le_rfl _
  have huni_cast : uniMat (cast (congrArg (Prog w (Fin d)) hcast_eq)
        (padRightProg (strideProg i P_sub) (ℓ - (i + t)))) =
      uniMat (padRightProg (strideProg i P_sub) (ℓ - (i + t))) := by
    have haux : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (Q : Prog w (Fin d) n₁),
        uniMat (cast (congrArg (Prog w (Fin d)) hn) Q) = uniMat Q := by
      rintro n₁ _ rfl Q; rfl
    exact haux _ ℓ hcast_eq _
  constructor
  · rw [hgen_cast, genMatAt_padRightProg hd T' (strideProg i P_sub) (ℓ - (i + t)) (by omega)]
    haveI : Nonempty (AuxBlock d i t) := nonemptyAuxBlock hd i t
    ext s t'
    unfold INWGraphTower.genMat INWGraphTower.genMatAt avgMat
    rw [← avg_equiv (blockEq t le_rfl).symm]
    have hfn : (fun p : Seed (Fin d) (extLab t T_sub.deg) t × AuxBlock d i t =>
        transMat (strideProg i P_sub) (T'.genAt (i + t) hit ((blockEq t le_rfl).symm p)) s t') =
        fun p => transMat P_sub (T_sub.genAt t le_rfl p.1) s t' := by
      funext ⟨z_sub, b⟩
      rw [hblock t le_rfl ((blockEq t le_rfl).symm (z_sub, b)), Equiv.apply_symm_apply]
      simp only [transMat, run_strideProg]
    rw [hfn, avg_prod]
    simp_rw [avg_const]
  · rw [huni_cast, uniMat_padRightProg hd (strideProg i P_sub), uniMat_strideProg hd i P_sub]

/-- **Repaired Claim 4.11 (`hpv24_claim4_11`, fixing `[F-HPV24-4]`):**
If `INW(d, lam)` `(1 / 20)`-fools width-2 permutation branching programs of length `2 ^ ℓ` over
`Fin d`, then for any `4 ≤ t` with `2 ^ t ≤ d`, every contiguous length-`t` block `[i, i + t)`
(`i + t ≤ ℓ`) satisfies `∑_{r < t} lam (i + r) < 8`. -/
theorem hpv24_claim4_11 {d ℓ t : ℕ} (ht : 4 ≤ t) (hdt : 2 ^ t ≤ d)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j) (hfools : FoolsPermROBP d ℓ lam 2 (1 / 20))
    {i : ℕ} (hit : i + t ≤ ℓ) :
    ∑ r : Fin t, lam ⟨i + r.1, by omega⟩ < 8 := by
  by_contra hge
  push Not at hge
  have hd_pos : 0 < d := by have := Nat.two_pow_pos t; omega
  obtain ⟨T_sub, P_sub, acc, hP_sub, hT_sub, hfail⟩ :=
    hpv24_lemma4_10 ht hdt (fun r => hlam0 ⟨i + r.1, by omega⟩) hge
  obtain ⟨T', hT'_sat, hT'_eq⟩ := exists_embed_sub_tower hd_pos hit hlam0 T_sub hT_sub
  let P' : Prog 2 (Fin d) ℓ :=
    cast (congrArg (Prog 2 (Fin d)) (by omega : i + t + (ℓ - (i + t)) = ℓ))
      (padRightProg (strideProg i P_sub) (ℓ - (i + t)))
  have hP'_perm : IsPermProg P' := by
    have haux : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (Q : Prog 2 (Fin d) n₁),
        IsPermProg Q → IsPermProg (cast (congrArg (Prog 2 (Fin d)) hn) Q) := by
      rintro n₁ _ rfl _ h; exact h
    exact haux _ ℓ (by omega) _ (padRightProg_isPermProg (strideProg_isPermProg i hP_sub) _)
  obtain ⟨hgen_eq, huni_eq⟩ := hT'_eq P_sub
  have hacc_gen : T'.genAccept P' 0 acc = T_sub.genAccept P_sub 0 acc := by
    rw [T'.genAccept_eq_sum P' 0 acc, T_sub.genAccept_eq_sum P_sub 0 acc, hgen_eq]
  have hacc_uni : uniAccept P' 0 acc = uniAccept P_sub 0 acc := by
    rw [show uniAccept P' 0 acc = ∑ s ∈ acc, uniMat P' 0 s from avg_accept_eq_sum P' id 0 acc,
      show uniAccept P_sub 0 acc = ∑ s ∈ acc, uniMat P_sub 0 s from
        avg_accept_eq_sum P_sub id 0 acc, huni_eq]
  have hfool' := hfools T' hT'_sat P' hP'_perm 0 acc
  rw [hacc_gen, hacc_uni] at hfool'
  linarith

/-- **Explicit `[F-HPV24-4]` overwrite witness (`ℓ = 6, t = 3, i = 2`):**
Under the published tail condition `j ≥ t` (0-indexed `j ≥ 3` for `t = 3`), the embedded active
block `[i, i + t) = {2, 3, 4}` (1-indexed `{3, 4, 5}`) strictly overlaps the tail `{3, 4, 5}`,
overwriting levels `j = 3` and `j = 4` with `J_*` and leaving an ignored suffix `2 ^ 6 - 2 ^ 3`
that is misaligned with the actual active window of length `2 ^ (i + t) = 2 ^ 5`. With the
repaired threshold `j ≥ i + t = 5`, the embedded block `{2, 3, 4}` is disjoint from `{5}` and
the ignored suffix has exact length `2 ^ 6 - 2 ^ 5 = 32`. -/
theorem hpv24_erratum_f4_overwrite_witness :
    let ℓ := 6
    let t := 3
    let i := 2
    i + t ≤ ℓ ∧
      (∃ j : ℕ, i ≤ j ∧ j < i + t ∧ t ≤ j) ∧
      (∀ j : ℕ, i ≤ j → j < i + t → ¬ (i + t ≤ j)) ∧
      2 ^ ℓ - 2 ^ (i + t) = 32 ∧ 2 ^ ℓ - 2 ^ t = 56 := by
  refine ⟨by omega, ⟨3, by omega, by omega, by omega⟩, fun j _ h2 => by omega, by norm_num,
    by norm_num⟩

/-- **Block-sum to Markov-dense small-`λ` extraction (shared by Theorems 4.9 & 4.12):**
If `lam : Fin ℓ → ℝ` (`∀ j, 0 ≤ lam j`), `0 < t`, `t ≤ ℓ`, and every contiguous block of length
`t` has sum `< 8`, then the subset `I := { j : Fin ℓ | lam j ≤ 32 / t }` satisfies
`(ℓ : ℝ) / 2 ≤ (I.card : ℝ)`. -/
theorem exists_many_small_of_block_sum_lt {ℓ t : ℕ} (ht : 0 < t) (htℓ : t ≤ ℓ)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hblock : ∀ i : ℕ, (hit : i + t ≤ ℓ) → ∑ r : Fin t, lam ⟨i + r.1, by omega⟩ < 8) :
    ∃ I : Finset (Fin ℓ),
      (ℓ : ℝ) / 2 ≤ (I.card : ℝ) ∧ ∀ j ∈ I, lam j ≤ 32 / (t : ℝ) := by
  classical
  -- Step 1: cover `Fin ℓ` by `q = ℓ / t` disjoint full blocks plus at most one final block.
  set q : ℕ := ℓ / t with hq_def
  have hqt : q * t ≤ ℓ := Nat.div_mul_le_self ℓ t
  have hsum_full : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < q * t), lam j ≤
      (q : ℝ) * 8 := by
    have hrec : ∀ m : ℕ, m * t ≤ ℓ →
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < m * t), lam j ≤ (m : ℝ) * 8 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hmul_eq : (m + 1) * t = m * t + t := by ring
        have hpart : Finset.univ.filter (fun j : Fin ℓ => j.1 < (m + 1) * t) =
            Finset.univ.filter (fun j : Fin ℓ => j.1 < m * t) ∪
            Finset.univ.filter (fun j : Fin ℓ => m * t ≤ j.1 ∧ j.1 < (m + 1) * t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin ℓ => j.1 < m * t))
            (Finset.univ.filter (fun j : Fin ℓ => m * t ≤ j.1 ∧ j.1 < (m + 1) * t)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        rw [hpart, Finset.sum_union hdisj]
        have hblk : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => m * t ≤ j.1 ∧ j.1 < (m + 1) * t),
              lam j =
            ∑ r : Fin t, lam ⟨m * t + r.1, by have := r.2; omega⟩ := by
          symm
          refine Finset.sum_nbij (fun r : Fin t => (⟨m * t + r.1, by have := r.2; omega⟩ : Fin ℓ))
            (fun r _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := r.2; omega)
            (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            (fun j hj => by
              have hj' := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.1 - m * t, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
            (fun _ _ => rfl)
        rw [hblk, Nat.cast_succ]
        have hlt8 := hblock (m * t) (by omega)
        have hih := ihm (by omega)
        linarith
    exact hrec q hqt
  have hsum_tail : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => ¬ j.1 < q * t), lam j < 8 := by
    have hmul_q : (q + 1) * t = q * t + t := by ring
    have hsub : Finset.univ.filter (fun j : Fin ℓ => ¬ j.1 < q * t) ⊆
        Finset.univ.filter (fun j : Fin ℓ => ℓ - t ≤ j.1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj ⊢
      have hrem : ℓ < (q + 1) * t := by
        have hdiv := Nat.div_add_mod ℓ t
        have hmod := Nat.mod_lt ℓ ht
        nlinarith
      omega
    have hle_suf : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => ¬ j.1 < q * t), lam j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => ℓ - t ≤ j.1), lam j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hlam0 j
    have hsuf_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => ℓ - t ≤ j.1), lam j =
        ∑ r : Fin t, lam ⟨(ℓ - t) + r.1, by have := r.2; omega⟩ := by
      symm
      refine Finset.sum_nbij (fun r : Fin t => (⟨(ℓ - t) + r.1, by have := r.2; omega⟩ : Fin ℓ))
        (fun r _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - (ℓ - t), by have := j.2; omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only; omega)⟩)
        (fun _ _ => rfl)
    rw [hsuf_eq] at hle_suf
    exact lt_of_le_of_lt hle_suf (hblock (ℓ - t) (by omega))
  have hsum_all : ∑ j : Fin ℓ, lam j < 16 * (ℓ : ℝ) / (t : ℝ) := by
    have hsplit : ∑ j : Fin ℓ, lam j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < q * t), lam j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => ¬ j.1 < q * t), lam j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin ℓ => j.1 < q * t) lam).symm
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le ht).mpr (by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hq_le : (q : ℝ) ≤ (ℓ : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos]
      exact_mod_cast hqt
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h16 : 16 * ((ℓ : ℝ) / (t : ℝ)) = 16 * (ℓ : ℝ) / (t : ℝ) := by ring
    linarith
  -- Step 2: Markov bound on `I = { j | lam j ≤ 32 / t }`.
  let I : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => lam j ≤ 32 / (t : ℝ)
  refine ⟨I, ?_, fun j hj => (Finset.mem_filter.mp hj).2⟩
  let Ic : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => ¬ lam j ≤ 32 / (t : ℝ)
  have hcard_sum : I.card + Ic.card = ℓ := by
    simpa [I, Ic, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
        (p := fun j : Fin ℓ => lam j ≤ 32 / (t : ℝ))
  have hmarkov : (Ic.card : ℝ) * (32 / (t : ℝ)) ≤ ∑ j : Fin ℓ, lam j := by
    calc (Ic.card : ℝ) * (32 / (t : ℝ))
        = ∑ _j ∈ Ic, (32 / (t : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ic, lam j := Finset.sum_le_sum fun j hj => by
          have := (Finset.mem_filter.mp hj).2; linarith
      _ ≤ ∑ j : Fin ℓ, lam j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hlam0 j
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hIc_lt : (Ic.card : ℝ) < (ℓ : ℝ) / 2 := by
    have h1 : (Ic.card : ℝ) * (32 / (t : ℝ)) < 16 * (ℓ : ℝ) / (t : ℝ) :=
      lt_of_le_of_lt hmarkov hsum_all
    have h2 : ((Ic.card : ℝ) * 32) / (t : ℝ) < (16 * (ℓ : ℝ)) / (t : ℝ) := by
      simpa [mul_div_assoc] using h1
    have h3 : (Ic.card : ℝ) * 32 < 16 * (ℓ : ℝ) := (div_lt_div_iff_of_pos_right ht_pos).mp h2
    linarith
  have hcard_r : (I.card : ℝ) + (Ic.card : ℝ) = (ℓ : ℝ) := by exact_mod_cast hcard_sum
  linarith

/-- Elementary logarithmic domination for `ℓ ≥ 64`: `4 * log₂ ℓ ≤ (3 / 8) * ℓ`. -/
theorem four_logb_le_three_eighths {ℓ : ℕ} (hℓ : 64 ≤ ℓ) :
    4 * Real.logb 2 (ℓ : ℝ) ≤ (3 / 8 : ℝ) * (ℓ : ℝ) := by
  have hℓr : (64 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hln2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln_le : Real.log ((ℓ : ℝ) / 64) ≤ (ℓ : ℝ) / 64 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_nn : 0 ≤ Real.log ((ℓ : ℝ) / 64) :=
    Real.log_nonneg (by rw [one_le_div (by norm_num)]; linarith)
  have hlogb_split : Real.logb 2 (ℓ : ℝ) = 6 + Real.log ((ℓ : ℝ) / 64) / Real.log 2 := by
    have h64 : (ℓ : ℝ) = 2 ^ (6 : ℕ) * ((ℓ : ℝ) / 64) := by ring
    conv_lhs => rw [h64]
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp [Real.logb]
  have hdiv_le : Real.log ((ℓ : ℝ) / 64) / Real.log 2 ≤ ((ℓ : ℝ) / 64 - 1) / (69 / 100) := by
    calc Real.log ((ℓ : ℝ) / 64) / Real.log 2
        ≤ ((ℓ : ℝ) / 64 - 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hln_le (by linarith)
      _ ≤ ((ℓ : ℝ) / 64 - 1) / (69 / 100) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hln2.le
  rw [hlogb_split]
  linarith

/-- **Shared `sINW` lower bound from dense `≤ 32 / t` levels (`ℓ ≥ 64`, `64 ≤ t ≤ ℓ`):**
turns `hpv24_lemma2_7_sINW_uniform` and `exists_many_small_of_block_sum_lt` into the explicit
asymptotic-free bound `((ℓ : ℝ) / 8) * log₂(t / 32) ≤ sINW d ℓ lam`. -/
theorem sINW_ge_of_block_sum_lt {d ℓ t : ℕ} (hd : 2 ≤ d) (hℓ : 64 ≤ ℓ) (ht : 64 ≤ t) (htℓ : t ≤ ℓ)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hblock : ∀ i : ℕ, (hit : i + t ≤ ℓ) → ∑ r : Fin t, lam ⟨i + r.1, by omega⟩ < 8) :
    ((ℓ : ℝ) / 8) * Real.logb 2 ((t : ℝ) / 32) ≤ sINW d ℓ lam := by
  obtain ⟨I, hIcard, hIbound⟩ := exists_many_small_of_block_sum_lt (by omega) htℓ hlam0 hblock
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht64 : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hHi_pos : (0 : ℝ) < 32 / (t : ℝ) := by positivity
  have hHi_half : 32 / (t : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith
  have hinv : 1 / (32 / (t : ℝ)) = (t : ℝ) / 32 := by field_simp [ht_pos.ne']
  have hbase := hpv24_lemma2_7_sINW_uniform hd (by omega) hlam0 I hHi_pos hHi_half hIbound
  rw [hinv] at hbase
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((t : ℝ) / 32) := by
    have h2 : (2 : ℝ) ≤ (t : ℝ) / 32 := by linarith
    calc (1 : ℝ) = Real.logb 2 2 := by simp
      _ ≤ Real.logb 2 ((t : ℝ) / 32) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have hlog_le_ℓ : Real.logb 2 ((t : ℝ) / 32) ≤ (ℓ : ℝ) := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hln_le : Real.log ((t : ℝ) / 32) ≤ (t : ℝ) / 32 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_nn : 0 ≤ Real.log ((t : ℝ) / 32) :=
      Real.log_nonneg (by linarith)
    have htℓr : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast htℓ
    calc Real.logb 2 ((t : ℝ) / 32)
        = Real.log ((t : ℝ) / 32) / Real.log 2 := rfl
      _ ≤ ((t : ℝ) / 32 - 1) / (1 / 2) := by
          calc Real.log ((t : ℝ) / 32) / Real.log 2
              ≤ ((t : ℝ) / 32 - 1) / Real.log 2 := div_le_div_of_nonneg_right hln_le (by linarith)
            _ ≤ ((t : ℝ) / 32 - 1) / (1 / 2) :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) hln2
      _ ≤ (ℓ : ℝ) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have h2log_le : 2 * Real.logb 2 ((ℓ : ℝ) * Real.logb 2 ((t : ℝ) / 32)) ≤
      (3 / 8 : ℝ) * (ℓ : ℝ) := by
    have hprod_le : (ℓ : ℝ) * Real.logb 2 ((t : ℝ) / 32) ≤ (ℓ : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hlog_le_ℓ hℓpos.le
    have hlog_prod : Real.logb 2 ((ℓ : ℝ) * Real.logb 2 ((t : ℝ) / 32)) ≤
        2 * Real.logb 2 (ℓ : ℝ) := by
      calc Real.logb 2 ((ℓ : ℝ) * Real.logb 2 ((t : ℝ) / 32))
          ≤ Real.logb 2 ((ℓ : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hprod_le
        _ = 2 * Real.logb 2 (ℓ : ℝ) := by rw [Real.logb_pow]; simp
    linarith [four_logb_le_three_eighths hℓ]
  have hcoef : (ℓ : ℝ) / 8 ≤ (I.card : ℝ) - 2 * Real.logb 2 ((ℓ : ℝ) * Real.logb 2 ((t : ℝ) / 32)) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef (by linarith)).trans hbase

/-- **Theorem 4.9 (`hpv24_theorem4_9`, Formal Statement of Theorem 1.10):**
For every `n = 2 ^ ℓ` (`ℓ ≥ 64`), alphabet size `d ≥ 2 ^ 64`, and constraint `lam : Fin ℓ → ℝ`
(`∀ i, 0 ≤ lam i`), if `INW(d, lam)` `(1 / 20)`-fools width-2 ordered permutation branching
programs of length `2 ^ ℓ` over `Fin d`, then letting `t = min ℓ (Nat.log 2 d)` (`≥ 64`),
`((ℓ : ℝ) / 8) * log₂(t / 32) ≤ sINW d ℓ lam` (i.e., `Ω(log n · log log(min(n, d)))`). -/
theorem hpv24_theorem4_9 {d ℓ : ℕ} (hℓ : 64 ≤ ℓ) (hd : 2 ^ 64 ≤ d)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hfools : FoolsPermROBP d ℓ lam 2 (1 / 20)) :
    ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (Nat.log 2 d) : ℝ) / 32) ≤ sINW d ℓ lam := by
  set t : ℕ := min ℓ (Nat.log 2 d) with ht_def
  have hlogd : 64 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by omega) hd
  have ht64 : 64 ≤ t := le_min hℓ hlogd
  have htℓ : t ≤ ℓ := min_le_left _ _
  have hdt : 2 ^ t ≤ d := by
    have htl : t ≤ Nat.log 2 d := min_le_right _ _
    have hd_pos : d ≠ 0 := by have := Nat.two_pow_pos 64; omega
    exact (Nat.pow_le_pow_right (by omega) htl).trans (Nat.pow_log_le_self 2 hd_pos)
  have hd2 : 2 ≤ d := by have : 2 ^ 1 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hbound := sINW_ge_of_block_sum_lt hd2 hℓ ht64 htℓ hlam0
    fun i hit => hpv24_claim4_11 (by omega) hdt hlam0 hfools hit
  simpa only [ht_def, Nat.cast_min] using hbound

end LargeAlphabetLowerBound

/-! ## Section 4: Spectral-Norm Lower Bound on Undirected Cycles (Lem. 4.15, Claim 4.16, Thm. 4.12) -/

section SpectralNormLowerBound

/-- Every `π`-reversible labelled graph has a symmetric walk matrix (`IsSymmetricWalk`). -/
theorem IsReversible.isSymmetricWalk {w d : ℕ} {G : LabelledGraph (Fin w) (Fin d)}
    {π : Fin d → Fin d} (hG : IsReversible G π) : IsSymmetricWalk G := by
  intro u v
  rw [walkMat_eq_card_div, walkMat_eq_card_div]
  congr 1
  have heq := Fintype.card_congr
    ({ toFun := fun a => ⟨π a.1, by have := hG.2 u a.1; rwa [a.2] at this⟩
       invFun := fun b => ⟨π b.1, by have := hG.2 v b.1; rwa [b.2] at this⟩
       left_inv := fun a => Subtype.ext (hG.1 a.1)
       right_inv := fun b => Subtype.ext (hG.1 b.1) } :
      { a : Fin d // G.nbr u a = v } ≃ { b : Fin d // G.nbr v b = u })
  simp only [Fintype.card_subtype] at heq
  exact_mod_cast heq

/-- **Rayleigh quotient bound for spectral norm (`Definition 4.14`):**
if `SpecNormLe A ε` (`0 ≤ ε`), then `|v A vᵀ| ≤ ε * ‖v‖₂²` for every vector `v : Fin w → ℝ`. -/
theorem specNormLe_rayleigh_bound {w : ℕ} {A : Matrix (Fin w) (Fin w) ℝ} {ε : ℝ}
    (hA : SpecNormLe A ε) (hε : 0 ≤ ε) (v : Fin w → ℝ) :
    |∑ i : Fin w, ∑ j : Fin w, v i * A i j * v j| ≤ ε * (∑ i : Fin w, v i ^ 2) := by
  let y : Fin w → ℝ := fun j => ∑ i : Fin w, v i * A i j
  have hform : ∑ i : Fin w, ∑ j : Fin w, v i * A i j * v j = ∑ j : Fin w, y j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [hform]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w)) y v
  have hy := hA.2 v
  have hv_nn : 0 ≤ ∑ i : Fin w, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ j : Fin w, y j * v j) ^ 2 ≤ (ε * ∑ i : Fin w, v i ^ 2) ^ 2 := by
    calc (∑ j : Fin w, y j * v j) ^ 2
        ≤ (∑ j : Fin w, y j ^ 2) * (∑ j : Fin w, v j ^ 2) := hcs
      _ ≤ (ε ^ 2 * ∑ i : Fin w, v i ^ 2) * (∑ j : Fin w, v j ^ 2) :=
          mul_le_mul_of_nonneg_right hy hv_nn
      _ = (ε * ∑ i : Fin w, v i ^ 2) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hε hv_nn)

/-- The 2-regular undirected cycle graph `C_m` on `Fin m` (`m > 0`), with edge label `0` stepping
`+1 (mod m)` and edge label `1` stepping `-1 (mod m)`. -/
def cycleGraph (m : ℕ) (hm : 0 < m) : LabelledGraph (Fin m) (Fin 2) where
  nbr v b :=
    if b = 0 then ⟨(v.1 + 1) % m, Nat.mod_lt _ hm⟩
    else ⟨(v.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩

/-- `cycleGraph m hm` is reversible with `π = flipFin2`. -/
theorem cycleGraph_isReversible {m : ℕ} (hm : 0 < m) :
    IsReversible (cycleGraph m hm) flipFin2 := by
  refine ⟨flipFin2_involutive, fun v a => ?_⟩
  apply Fin.ext
  fin_cases a
  · simp [cycleGraph, flipFin2]
    rw [show v.1 + 1 + (m - 1) = v.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  · simp [cycleGraph, flipFin2]
    rw [show v.1 + (m - 1) + 1 = v.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v.2]

/-- The cosine second eigenvector `v₂(i) = cos(2 π i / m)` of the undirected cycle `C_m`. -/
noncomputable def cycleEigVec (m : ℕ) (i : Fin m) : ℝ :=
  Real.cos (2 * Real.pi * (i.1 : ℝ) / (m : ℝ))

/-- `cycleEigVec m` has strictly positive squared `ℓ₂` norm (`v₂(0) = 1`) for every `m > 0`. -/
theorem cycleEigVec_sq_sum_pos {m : ℕ} (hm : 0 < m) :
    0 < ∑ i : Fin m, cycleEigVec m i ^ 2 := by
  have h0 : cycleEigVec m ⟨0, hm⟩ ^ 2 = 1 := by simp [cycleEigVec]
  have hle : cycleEigVec m ⟨0, hm⟩ ^ 2 ≤ ∑ i : Fin m, cycleEigVec m i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (cycleEigVec m i))
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  linarith

/-- Exact eigenvector equation on `C_m`:
`walk (cycleGraph m hm) (cycleEigVec m) j = cos(2 π / m) * cycleEigVec m j`. -/
theorem cycleEigVec_walk {m : ℕ} (hm : 0 < m) (j : Fin m) :
    walk (cycleGraph m hm) (cycleEigVec m) j =
      Real.cos (2 * Real.pi / (m : ℝ)) * cycleEigVec m j := by
  have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hwalk : walk (cycleGraph m hm) (cycleEigVec m) j =
      (cycleEigVec m ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ +
       cycleEigVec m ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩) / 2 := by
    unfold walk avg
    rw [Fin.sum_univ_two, Fintype.card_fin]
    have h01 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [cycleGraph, ↓reduceIte, h01, Nat.cast_ofNat]
  rw [hwalk]
  have hplus : cycleEigVec m ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ =
      Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
    simp only [cycleEigVec]
    by_cases hlt : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      congr 1; push_cast; ring
    · have heq : j.1 + 1 = m := by have := j.2; omega
      rw [heq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div]
      have harg : 2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ) = 2 * Real.pi := by
        have hjr : (j.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq
        field_simp [hm_r]; nlinarith
      rw [harg, Real.cos_two_pi, Real.cos_zero]
  have hminus : cycleEigVec m ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩ =
      Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) := by
    simp only [cycleEigVec]
    by_cases hj0 : j.1 = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.cast_zero, mul_zero, zero_div,
        zero_sub]
      have harg : 2 * Real.pi * ((m - 1 : ℕ) : ℝ) / (m : ℝ) =
          -(2 * Real.pi / (m : ℝ)) + 2 * Real.pi := by
        rw [Nat.cast_sub hm, Nat.cast_one]
        field_simp [hm_r]; ring
      rw [harg, Real.cos_add_two_pi]
    · have hmod : (j.1 + (m - 1)) % m = j.1 - 1 := by
        rw [show j.1 + (m - 1) = (j.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := j.2; omega)]
      rw [hmod, Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
      congr 1; ring
  rw [hplus, hminus, Real.cos_add, Real.cos_sub]
  unfold cycleEigVec
  ring

/-- Iterated row-eigenvector identity on `C_m`:
`∑ i, v₂(i) * (W_{C_m}^k)_{i, j} = cos(2 π / m)^k * v₂(j)`. -/
theorem cycleEigVec_pow_eigen {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (j : Fin m),
      ∑ i : Fin m, cycleEigVec m i * ((walkMat (cycleGraph m hm)) ^ k) i j =
        (Real.cos (2 * Real.pi / (m : ℝ))) ^ k * cycleEigVec m j
  | 0, j => by
    simp only [pow_zero, one_mul, Matrix.one_apply]
    simp [Finset.sum_ite_eq']
  | k + 1, j => by
    rw [pow_succ]
    have hmul : ∑ i : Fin m, cycleEigVec m i *
        (((walkMat (cycleGraph m hm)) ^ k) * walkMat (cycleGraph m hm)) i j =
        ∑ u : Fin m, (∑ i : Fin m, cycleEigVec m i * ((walkMat (cycleGraph m hm)) ^ k) i u) *
          walkMat (cycleGraph m hm) u j := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]
    simp_rw [cycleEigVec_pow_eigen hm k]
    have hsym := (cycleGraph_isReversible hm).isSymmetricWalk
    have hstep : ∑ u : Fin m, (Real.cos (2 * Real.pi / (m : ℝ))) ^ k * cycleEigVec m u *
        walkMat (cycleGraph m hm) u j =
        (Real.cos (2 * Real.pi / (m : ℝ))) ^ k * walk (cycleGraph m hm) (cycleEigVec m) j := by
      rw [walk_eq_mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsym u j]; ring
    rw [hstep, cycleEigVec_walk hm j, pow_succ]
    ring

/-- **Analytic bounds on `cos(2 π / m)` for `m ≥ 4` (`[F-HPV24-5]` `m ≥ 4` nonnegativity guard):**
`0 ≤ cos(2 π / m)`, `1 - 20 / m² ≤ cos(2 π / m) ≤ 1 - 8 / m²`. -/
theorem cos_two_pi_div_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 ≤ Real.cos (2 * Real.pi / (m : ℝ)) ∧
    1 - 20 / (m : ℝ) ^ 2 ≤ Real.cos (2 * Real.pi / (m : ℝ)) ∧
    Real.cos (2 * Real.pi / (m : ℝ)) ≤ 1 - 8 / (m : ℝ) ^ 2 := by
  have hmr : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have h2pi_le : 2 * Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; nlinarith
  have hpi_div_le : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; nlinarith
  have hcos_eq : Real.cos (2 * Real.pi / (m : ℝ)) = 1 - 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
    rw [show 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) by ring, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))]
  refine ⟨Real.cos_nonneg_of_mem_Icc
    ⟨by
      have hpos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
      linarith, h2pi_le⟩, ?_, ?_⟩
  · rw [hcos_eq]
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hsin_le : Real.sin (Real.pi / (m : ℝ)) ≤ Real.pi / (m : ℝ) :=
      Real.sin_le (by positivity)
    have hsq_le : Real.sin (Real.pi / (m : ℝ)) ^ 2 ≤ (Real.pi / (m : ℝ)) ^ 2 := by
      nlinarith
    have hpi_sq : 2 * (Real.pi / (m : ℝ)) ^ 2 ≤ 20 / (m : ℝ) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hm_pos) (sq_pos_of_pos hm_pos)]
      have h2pi2 : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith
      exact mul_le_mul_of_nonneg_right h2pi2 (sq_nonneg (m : ℝ))
    linarith
  · rw [hcos_eq]
    have hsin_ge : 2 / Real.pi * (Real.pi / (m : ℝ)) ≤ Real.sin (Real.pi / (m : ℝ)) :=
      Real.mul_le_sin (by positivity) hpi_div_le
    have hsimp : 2 / Real.pi * (Real.pi / (m : ℝ)) = 2 / (m : ℝ) := by
      field_simp [hpi_pos.ne', hm_pos.ne']
    rw [hsimp] at hsin_ge
    have hsq_ge : (2 / (m : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm_pos.le]
    have h8 : 2 * (2 / (m : ℝ)) ^ 2 = 8 / (m : ℝ) ^ 2 := by ring
    linarith

/-- **Explicit `[F-HPV24-5]` `m = 3` counterexample for Lemma 4.15:**
On the 3-cycle `C₃`, `cos(2 π / 3) = -1 / 2 < 0`, violating monotonicity `λ₂(W^a) ≤ λ₂(W^b)` for
`a ≥ b` (`(-1/2)^1 = -1/2 < 1/4 = (-1/2)^2`); restricting to `m ≥ 4` restores `cos(2 π / m) ≥ 0`. -/
theorem hpv24_erratum_f5_cycle3_neg_eigenvalue :
    Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) ∧
      Real.cos (2 * Real.pi / 3) ^ 1 < Real.cos (2 * Real.pi / 3) ^ 2 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  refine ⟨hcos, ?_⟩
  rw [hcos]; norm_num

/-- **Existence of mixing-threshold cycle width `m = Θ(√n)` (`Lemma 4.15`):**
for every `n ≥ 512`, there exists `m ∈ [4, 7 (⌊√n⌋ + 1)]` such that
`1 / 9 ≤ cos(2 π / m) ^ n < 1 / 3`. -/
theorem exists_good_cycle_width {n : ℕ} (hn : 512 ≤ n) :
    ∃ m : ℕ, 4 ≤ m ∧ m ≤ 7 * (Nat.sqrt n + 1) ∧
      (1 / 9 : ℝ) ≤ (Real.cos (2 * Real.pi / (m : ℝ))) ^ n ∧
      (Real.cos (2 * Real.pi / (m : ℝ))) ^ n < 1 / 3 := by
  classical
  let μ : ℕ → ℝ := fun m => Real.cos (2 * Real.pi / (m : ℝ))
  let B : ℕ := 7 * (Nat.sqrt n + 1)
  let S : Finset ℕ := (Finset.range B).filter fun m => 4 ≤ m ∧ μ m ^ n < 1 / 3
  have hB_gt4 : 4 < B := by
    have hsq : 22 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    omega
  have h4_mem : 4 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, hB_gt4, true_and, le_refl, μ]
    have hcos4 : Real.cos (2 * Real.pi / (4 : ℕ)) = 0 := by
      rw [show (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
    rw [hcos4, zero_pow (by omega : n ≠ 0)]
    norm_num
  have hS_ne : S.Nonempty := ⟨4, h4_mem⟩
  obtain ⟨m, hm_mem, hm_max⟩ : ∃ m ∈ S, ∀ k ∈ S, k ≤ m :=
    ⟨S.max' hS_ne, Finset.max'_mem S hS_ne, fun k hk => Finset.le_max' S k hk⟩
  have hm_ltB : m < B := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_ge4 : 4 ≤ m := (Finset.mem_filter.mp hm_mem).2.1
  have hm_lt : μ m ^ n < 1 / 3 := (Finset.mem_filter.mp hm_mem).2.2
  -- Show `1 / 3 ≤ μ (m + 1) ^ n` (either `m + 1 < B` and `m + 1 ∉ S`, or `m + 1 = B`).
  have hsucc_ge : (1 / 3 : ℝ) ≤ μ (m + 1) ^ n := by
    by_cases hltB : m + 1 < B
    · by_contra hlt
      push Not at hlt
      have hmem : m + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hltB, by omega, hlt⟩
      have hle := hm_max (m + 1) hmem
      omega
    · have hmeq : m + 1 = B := by omega
      rw [hmeq]
      have hB_ge4 : 4 ≤ B := by omega
      have hlb := (cos_two_pi_div_bounds hB_ge4).2.1
      have hsq_gt : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hBsq_gt : 49 * n < B ^ 2 := by
        have hBdef : B ^ 2 = 49 * (Nat.sqrt n + 1) ^ 2 := by dsimp only [B]; ring
        omega
      have hBsq_r : (49 : ℝ) * (n : ℝ) < (B : ℝ) ^ 2 := by exact_mod_cast hBsq_gt
      have hBpos : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
      have h20_le1 : 20 / (B : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hBpos]
        have : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hbern := one_sub_mul_le_pow_one_sub (x := 20 / (B : ℝ) ^ 2) (by positivity) h20_le1 n
      have hpow_ge : (1 - 20 / (B : ℝ) ^ 2) ^ n ≤ μ B ^ n :=
        pow_le_pow_left₀ (by linarith) hlb n
      have hfrac : (n : ℝ) * (20 / (B : ℝ) ^ 2) < 20 / 49 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hBpos (by norm_num)]
        linarith
      linarith
  -- Step 1: Lower-bound `(m + 1)² > (16 / 3) * n`, hence `m ≥ 52`.
  have hsucc_sq : (16 / 3 : ℝ) * (n : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hub := (cos_two_pi_div_bounds (by omega : 4 ≤ m + 1)).2.2
    have hnn := (cos_two_pi_div_bounds (by omega : 4 ≤ m + 1)).1
    have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hexp_base : μ (m + 1) ≤ Real.exp (-(8 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
      hub.trans (by linarith [Real.add_one_le_exp (-(8 / ((m + 1 : ℕ) : ℝ) ^ 2))])
    have hpow_le : (1 / 3 : ℝ) ≤ Real.exp (-((8 * (n : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      calc (1 / 3 : ℝ) ≤ μ (m + 1) ^ n := hsucc_ge
        _ ≤ (Real.exp (-(8 / ((m + 1 : ℕ) : ℝ) ^ 2))) ^ n := pow_le_pow_left₀ hnn hexp_base n
        _ = Real.exp (-((8 * (n : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_le3 : Real.exp ((8 * (n : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 3 := by
      rw [Real.exp_neg] at hpow_le
      have hpos := Real.exp_pos ((8 * (n : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hpow_le
      simpa using hinv
    have h3_lt_exp : (3 : ℝ) < Real.exp (3 / 2) := by
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (3 : ℝ) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num,
          Real.exp_nat_mul]
        have hpow := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 3 ≠ 0)
        have hnum : (9 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
        linarith
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have harg_lt : (8 * (n : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2 < 3 / 2 :=
      Real.exp_lt_exp.mp (lt_of_le_of_lt hexp_le3 h3_lt_exp)
    rw [div_lt_iff₀ hmp] at harg_lt
    linarith
  have hm_ge52 : 52 ≤ m := by
    have hnr : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_gt : (52 : ℝ) ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hlt : (52 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hnat : 52 < m + 1 := by exact_mod_cast hlt
    omega
  -- Step 2: Upper-bound `μ (m + 1) / μ m ≤ exp(61 / (m * (m + 1)²))`, hence `μ (m + 1)^n / μ m^n < 3`.
  have hratio_lt3 : μ (m + 1) ^ n < 3 * μ m ^ n := by
    have hmr : (52 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge52
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hμm_ge : (99 / 100 : ℝ) ≤ μ m := by
      have hlb := (cos_two_pi_div_bounds hm_ge4).2.1
      have h20 : 20 / (m : ℝ) ^ 2 ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hmp) (by norm_num)]
        nlinarith
      linarith
    have hμm_pos : 0 < μ m := by linarith
    have hdiff_le : μ (m + 1) - μ m ≤ 60 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      let a : ℝ := 2 * Real.pi / ((m + 1 : ℕ) : ℝ)
      let b : ℝ := 2 * Real.pi / (m : ℝ)
      have htrig : Real.cos a - Real.cos b =
          2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
        calc Real.cos a - Real.cos b
            = Real.cos ((a + b) / 2 - (b - a) / 2) - Real.cos ((a + b) / 2 + (b - a) / 2) := by
              congr 1 <;> congr 1 <;> ring
          _ = 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
              rw [Real.cos_sub, Real.cos_add]; ring
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      have hba : (b - a) / 2 = Real.pi / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [a, b]; rw [hm1_cast]; field_simp [hmp.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
      have hab : (a + b) / 2 =
          Real.pi * (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [a, b]; rw [hm1_cast]; field_simp [hmp.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
      have hs1_nn : 0 ≤ Real.sin ((a + b) / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hab]; positivity)
        rw [hab, div_le_iff₀ (mul_pos hmp hm1p)]
        have hle_m : 2 * (m : ℝ) + 1 ≤ (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [hm1_cast]; nlinarith
        exact mul_le_mul_of_nonneg_left hle_m hpi_pos.le
      have hs2_nn : 0 ≤ Real.sin ((b - a) / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hba]; positivity)
        rw [hba, div_le_iff₀ (mul_pos hmp hm1p)]
        have h1_le : (1 : ℝ) ≤ (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [hm1_cast]; nlinarith
        nlinarith
      have hs1_le : Real.sin ((a + b) / 2) ≤ (a + b) / 2 := Real.sin_le (by rw [hab]; positivity)
      have hs2_le : Real.sin ((b - a) / 2) ≤ (b - a) / 2 := Real.sin_le (by rw [hba]; positivity)
      have hprod_le : 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) ≤
          2 * ((a + b) / 2) * ((b - a) / 2) := by
        have h1 : 2 * Real.sin ((a + b) / 2) ≤ 2 * ((a + b) / 2) := by linarith
        exact mul_le_mul h1 hs2_le hs2_nn (by rw [hab]; positivity)
      have hnum : 2 * ((a + b) / 2) * ((b - a) / 2) ≤
          60 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hab, hba]
        have hden2 : (0 : ℝ) < (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := mul_pos hmp (sq_pos_of_pos hm1p)
        have hlhs : 2 * (Real.pi * (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) *
            (Real.pi / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) =
            (2 * Real.pi ^ 2 * (2 * (m : ℝ) + 1)) / ((m : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          ring
        rw [hlhs, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hmp) (sq_pos_of_pos hm1p)) hden2]
        have hpi2 : 2 * Real.pi ^ 2 < 20 := by nlinarith
        have h2m1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
        have hfac : 2 * Real.pi ^ 2 * (2 * (m : ℝ) + 1) ≤ 60 * (m : ℝ) := by nlinarith
        have hmul_pos : 0 ≤ (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := hden2.le
        have hstep := mul_le_mul_of_nonneg_right hfac hmul_pos
        linarith
      exact (htrig.le.trans hprod_le).trans hnum
    have hstep_ratio : μ (m + 1) / μ m ≤ Real.exp (61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 : μ (m + 1) / μ m = 1 + (μ (m + 1) - μ m) / μ m := by
        field_simp [hμm_pos.ne']; ring
      rw [h1]
      have hden_pos : (0 : ℝ) < (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
        mul_pos hmp (sq_pos_of_pos hm1p)
      have hfrac : (μ (m + 1) - μ m) / μ m ≤ 61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        calc (μ (m + 1) - μ m) / μ m
            ≤ (60 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) / μ m :=
              div_le_div_of_nonneg_right hdiff_le hμm_pos.le
          _ ≤ (60 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) / (99 / 100) :=
              div_le_div_of_nonneg_left (div_nonneg (by norm_num) hden_pos.le) (by norm_num) hμm_ge
          _ ≤ 61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
              rw [div_div, div_le_div_iff₀ (mul_pos hden_pos (by norm_num)) hden_pos]
              nlinarith
      exact (by linarith : 1 + (μ (m + 1) - μ m) / μ m ≤
        1 + 61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)).trans
        (by linarith [Real.add_one_le_exp (61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2))])
    have hpow_ratio : (μ (m + 1) / μ m) ^ n ≤
        Real.exp ((61 * (n : ℝ)) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have hnn : 0 ≤ μ (m + 1) / μ m :=
        div_nonneg (cos_two_pi_div_bounds (by omega : 4 ≤ m + 1)).1 hμm_pos.le
      calc (μ (m + 1) / μ m) ^ n
          ≤ (Real.exp (61 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2))) ^ n :=
            pow_le_pow_left₀ hnn hstep_ratio n
        _ = Real.exp ((61 * (n : ℝ)) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_lt1 : (61 * (n : ℝ)) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (mul_pos hmp (sq_pos_of_pos hm1p))]
      nlinarith
    have hexp_lt3 : Real.exp ((61 * (n : ℝ)) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)) < 3 :=
      (Real.exp_lt_exp.mpr hexp_lt1).trans (by linarith [Real.exp_one_lt_d9])
    have hlt : (μ (m + 1) / μ m) ^ n < 3 := lt_of_le_of_lt hpow_ratio hexp_lt3
    rw [div_pow, div_lt_iff₀ (pow_pos hμm_pos n)] at hlt
    exact hlt
  exact ⟨m, hm_ge4, hm_ltB.le, by linarith, hm_lt⟩

/-- Elementary concavity lower bound for `Lemma 4.15`:
for every `0 ≤ u` with `1 / 9 ≤ u ^ 4 ≤ 1 / 3`, we have `42 / 100 ≤ u - u ^ 4`. -/
theorem u_sub_u_pow_four_ge {u : ℝ} (hu0 : 0 ≤ u) (hlo : (1 / 9 : ℝ) ≤ u ^ 4)
    (hhi : u ^ 4 ≤ 1 / 3) : (42 / 100 : ℝ) ≤ u - u ^ 4 := by
  have hua : (57 / 100 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have hpow : u ^ 4 < (57 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have hnum : (57 / 100 : ℝ) ^ 4 < 1 / 9 := by norm_num
    linarith
  have hub : u ≤ 76 / 100 := by
    by_contra hgt; push Not at hgt
    have hpow : (76 / 100 : ℝ) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (1 / 3 : ℝ) < (76 / 100 : ℝ) ^ 4 := by norm_num
    linarith
  set a : ℝ := 57 / 100 with ha_def
  set b : ℝ := 76 / 100 with hb_def
  have hid : (b - a) * (u - u ^ 4) -
      ((b - u) * (a - a ^ 4) + (u - a) * (b - b ^ 4)) =
      (b - a) * (u - a) * (b - u) * (u ^ 2 + (a + b) * u + a ^ 2 + a * b + b ^ 2) := by
    ring
  have hnonneg : 0 ≤ (b - a) * (u - a) * (b - u) * (u ^ 2 + (a + b) * u + a ^ 2 + a * b + b ^ 2) := by
    have h1 : 0 ≤ b - a := by rw [ha_def, hb_def]; norm_num
    have h2 : 0 ≤ u - a := by linarith
    have h3 : 0 ≤ b - u := by linarith
    have h4 : 0 ≤ u ^ 2 + (a + b) * u + a ^ 2 + a * b + b ^ 2 := by
      rw [ha_def, hb_def]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
  have hend_a : (42 / 100 : ℝ) ≤ a - a ^ 4 := by rw [ha_def]; norm_num
  have hend_b : (42 / 100 : ℝ) ≤ b - b ^ 4 := by rw [hb_def]; norm_num
  have hcomb : (b - a) * (42 / 100 : ℝ) ≤ (b - u) * (a - a ^ 4) + (u - a) * (b - b ^ 4) := by
    have h1 : (b - u) * (42 / 100 : ℝ) ≤ (b - u) * (a - a ^ 4) :=
      mul_le_mul_of_nonneg_left hend_a (by linarith)
    have h2 : (u - a) * (42 / 100 : ℝ) ≤ (u - a) * (b - b ^ 4) :=
      mul_le_mul_of_nonneg_left hend_b (by linarith)
    linarith
  have hba_pos : 0 < b - a := by rw [ha_def, hb_def]; norm_num
  have hge1 : (b - u) * (a - a ^ 4) + (u - a) * (b - b ^ 4) ≤ (b - a) * (u - u ^ 4) := by
    linarith [hid, hnonneg]
  exact le_of_mul_le_mul_left (hcomb.trans hge1) hba_pos

/-- **Lemma 4.15 (`hpv24_lemma4_15`, binary-alphabet spectral-norm separation):**
For every `ℓ ≥ 9` (`n = 2 ^ ℓ ≥ 512`) and spectral constraint `lam : Fin ℓ → ℝ` (`∀ i, 0 ≤ lam i`,
`8 ≤ ∑ i, lam i`), there exist a cycle width `m ∈ [4, 7 (⌊√n⌋ + 1)]`, an undirected binary INW
tower `T : INWGraphTower 2 ℓ` satisfying `lam`, and a width-`m` binary permutation branching
program `P` of length `2 ^ ℓ` such that `T` fails to `(1 / 3)`-fool `P` in spectral norm. -/
theorem hpv24_lemma4_15 {ℓ : ℕ} (hℓ : 9 ≤ ℓ) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hsum : 8 ≤ ∑ i : Fin ℓ, lam i) :
    ∃ (m : ℕ) (T : INWGraphTower 2 ℓ) (P : Prog m (Fin 2) ℓ),
      4 ≤ m ∧ m ≤ 7 * (Nat.sqrt (2 ^ ℓ) + 1) ∧
      IsPermProg P ∧ SatisfiesConstraint T lam ∧
      ¬ SpecNormLe (T.genMat P - uniMat P) (1 / 3) := by
  set n : ℕ := 2 ^ ℓ with hn_def
  have hn512 : 512 ≤ n := by
    have : 2 ^ 9 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
    simpa [hn_def] using this
  obtain ⟨m, hm4, hm_ub, hμ_lo, hμ_hi⟩ := exists_good_cycle_width hn512
  have hm_pos : 0 < m := by omega
  let G := cycleGraph m hm_pos
  have hrev := cycleGraph_isReversible hm_pos
  obtain ⟨T, c, hTsat, hc0, hcsum, hcmass, hTmat⟩ := hpv24_lemma4_5 (by omega) hrev hlam0 hsum
  let P : Prog m (Fin 2) ℓ := constGraphProg G ℓ
  refine ⟨m, T, P, hm4, hm_ub, constGraphProg_isPermProg hrev.consistentlyLabeled ℓ, hTsat, ?_⟩
  intro hspec
  let v := cycleEigVec m
  set μ : ℝ := Real.cos (2 * Real.pi / (m : ℝ)) with hμ_def
  have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
    have hb := cos_two_pi_div_bounds hm4
    have h8 : 0 ≤ 8 / (m : ℝ) ^ 2 := by positivity
    exact ⟨hb.1, by linarith [hb.2.2]⟩
  have hv_pos : 0 < ∑ i : Fin m, v i ^ 2 := cycleEigVec_sq_sum_pos hm_pos
  -- Exact Rayleigh quotient `v (T.genMat P - uniMat P) vᵀ = ((∑ c_k μ^k) - μ^n) * ‖v‖₂²`.
  have hray_pow : ∀ k : ℕ,
      ∑ i : Fin m, ∑ j : Fin m, v i * ((walkMat G) ^ k) i j * v j =
        μ ^ k * ∑ j : Fin m, v j ^ 2 := by
    intro k
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∑ i : Fin m, v i * ((walkMat G) ^ k) i j * v j =
        (∑ i : Fin m, v i * ((walkMat G) ^ k) i j) * v j := (Finset.sum_mul _ _ _).symm
    rw [h1, cycleEigVec_pow_eigen hm_pos k j]
    ring
  have hray_diff : ∑ i : Fin m, ∑ j : Fin m, v i * (T.genMat P - uniMat P) i j * v j =
      ((∑ k ∈ Finset.range (n + 1), c k * μ ^ k) - μ ^ n) * (∑ j : Fin m, v j ^ 2) := by
    rw [hTmat, uniMat_constGraphProg G ℓ]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        v i * (∑ k ∈ Finset.range (n + 1), c k • ((walkMat G) ^ k) - (walkMat G) ^ n) i j * v j =
        (∑ k ∈ Finset.range (n + 1), c k *
          (∑ i : Fin m, ∑ j : Fin m, v i * ((walkMat G) ^ k) i j * v j)) -
        (∑ i : Fin m, ∑ j : Fin m, v i * ((walkMat G) ^ n) i j * v j) := by
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ i j : Fin m,
          v i * ((∑ k ∈ Finset.range (n + 1), c k * ((walkMat G) ^ k) i j) -
            ((walkMat G) ^ n) i j) * v j =
          (∑ k ∈ Finset.range (n + 1), c k * (v i * ((walkMat G) ^ k) i j * v j)) -
            (v i * ((walkMat G) ^ n) i j * v j) := by
        intro i j
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      trans ∑ k ∈ Finset.range (n + 1), ∑ i : Fin m, ∑ j : Fin m,
          c k * (v i * ((walkMat G) ^ k) i j * v j)
      · calc ∑ i : Fin m, ∑ j : Fin m, ∑ k ∈ Finset.range (n + 1),
              c k * (v i * ((walkMat G) ^ k) i j * v j)
            = ∑ i : Fin m, ∑ k ∈ Finset.range (n + 1), ∑ j : Fin m,
                c k * (v i * ((walkMat G) ^ k) i j * v j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k ∈ Finset.range (n + 1), ∑ i : Fin m, ∑ j : Fin m,
                c k * (v i * ((walkMat G) ^ k) i j * v j) := Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [hsplit]
    simp_rw [hray_pow, ← mul_assoc]
    rw [← Finset.sum_mul, ← sub_mul]
  -- Lower bound `(∑ c_k μ^k) - μ^n ≥ (99 / 100) * (μ^(n/4) - μ^n) > 41 / 100 > 1 / 3`.
  have hle_top : n / 4 + 1 ≤ n + 1 := by omega
  have hsum_ge : (99 / 100 : ℝ) * (μ ^ (n / 4) - μ ^ n) ≤
      (∑ k ∈ Finset.range (n + 1), c k * μ ^ k) - μ ^ n := by
    rw [← Finset.sum_range_add_sum_Ico _ hle_top]
    have h1 : μ ^ (n / 4) * (∑ k ∈ Finset.range (n / 4 + 1), c k) ≤
        ∑ k ∈ Finset.range (n / 4 + 1), c k * μ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkle : k ≤ n / 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_comm (μ ^ (n / 4))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ01.1 hμ01.2 hkle) (hc0 k)
    have h2 : μ ^ n * (∑ k ∈ Finset.Ico (n / 4 + 1) (n + 1), c k) ≤
        ∑ k ∈ Finset.Ico (n / 4 + 1) (n + 1), c k * μ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      rw [mul_comm (μ ^ n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ01.1 hμ01.2 hkle) (hc0 k)
    have hcsplit : (∑ k ∈ Finset.range (n / 4 + 1), c k) +
        (∑ k ∈ Finset.Ico (n / 4 + 1) (n + 1), c k) = 1 := by
      rw [Finset.sum_range_add_sum_Ico _ hle_top, hcsum]
    have hmono : μ ^ n ≤ μ ^ (n / 4) := pow_le_pow_of_le_one hμ01.1 hμ01.2 (by omega)
    nlinarith
  have hdvd4 : 4 * (n / 4) = n := by
    have : 4 ∣ n := by
      rw [hn_def, show ℓ = 2 + (ℓ - 2) by omega, pow_add]; norm_num
    omega
  have hu4 : (μ ^ (n / 4)) ^ 4 = μ ^ n := by
    rw [← pow_mul, mul_comm (n / 4) 4, hdvd4]
  have hgap := u_sub_u_pow_four_ge (pow_nonneg hμ01.1 (n / 4)) (by rwa [hu4]) (by rw [hu4]; exact hμ_hi.le)
  rw [hu4] at hgap
  have hray_ub := specNormLe_rayleigh_bound hspec (by norm_num) v
  rw [hray_diff, abs_of_nonneg (mul_nonneg (by linarith) hv_pos.le)] at hray_ub
  nlinarith

/-- Width-padding of a branching program `P : Prog m (Fin d) k` to width `w ≥ m`, acting as `P`
on states `< m` and as identity on states `≥ m`. -/
def padWidthLayer {m w d : ℕ} (hmw : m ≤ w) (L : Layer m (Fin d)) : Layer w (Fin d) :=
  fun s a =>
    if h : s.1 < m then ⟨(L ⟨s.1, h⟩ a).1, lt_of_lt_of_le (L ⟨s.1, h⟩ a).2 hmw⟩
    else s

/-- `padWidthLayer` preserves `IsPermLayer`. -/
theorem padWidthLayer_isPermLayer {m w d : ℕ} (hmw : m ≤ w) {L : Layer m (Fin d)}
    (hL : IsPermLayer L) : IsPermLayer (padWidthLayer hmw L) := by
  intro a
  refine ⟨fun s₁ s₂ h => ?_, fun t => ?_⟩
  · dsimp only [padWidthLayer] at h
    by_cases h1 : s₁.1 < m <;> by_cases h2 : s₂.1 < m
    · simp only [h1, h2, ↓reduceDIte] at h
      have hval : (L ⟨s₁.1, h1⟩ a).1 = (L ⟨s₂.1, h2⟩ a).1 :=
        congrArg (Fin.val : Fin w → ℕ) h
      have hfin : (⟨s₁.1, h1⟩ : Fin m) = ⟨s₂.1, h2⟩ := (hL a).1 (Fin.ext hval)
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
    · simp only [h1, h2, ↓reduceDIte] at h
      have hlt := (L ⟨s₁.1, h1⟩ a).2
      have hval : (L ⟨s₁.1, h1⟩ a).1 = s₂.1 := congrArg (Fin.val : Fin w → ℕ) h
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hlt := (L ⟨s₂.1, h2⟩ a).2
      have hval : s₁.1 = (L ⟨s₂.1, h2⟩ a).1 := congrArg (Fin.val : Fin w → ℕ) h
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      exact h
  · by_cases ht : t.1 < m
    · obtain ⟨s, hs⟩ := (hL a).2 ⟨t.1, ht⟩
      refine ⟨⟨s.1, lt_of_lt_of_le s.2 hmw⟩, ?_⟩
      dsimp only [padWidthLayer]
      simp only [s.2, ↓reduceDIte]
      exact Fin.ext (by simpa using congrArg Fin.val hs)
    · refine ⟨t, ?_⟩
      dsimp only [padWidthLayer]
      simp only [ht, ↓reduceDIte]

/-- Width-padding of `P : Prog m (Fin d) k` to `Prog w (Fin d) k` (`m ≤ w`). -/
def padWidthProg {m w d : ℕ} (hmw : m ≤ w) : {k : ℕ} → Prog m (Fin d) k → Prog w (Fin d) k
  | 0, L => padWidthLayer hmw L
  | k + 1, P =>
    let p : Prog m (Fin d) k × Prog m (Fin d) k := P
    ((padWidthProg hmw p.1, padWidthProg hmw p.2) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- `padWidthProg` preserves `IsPermProg`. -/
theorem padWidthProg_isPermProg {m w d : ℕ} (hmw : m ≤ w) :
    ∀ {k : ℕ} {P : Prog m (Fin d) k}, IsPermProg P → IsPermProg (padWidthProg hmw P)
  | 0, L, hL => (isPermProg_zero_iff _).mpr (padWidthLayer_isPermLayer hmw ((isPermProg_zero_iff L).mp hL))
  | k + 1, P, hP => by
    obtain ⟨P₁, P₂⟩ := (P : Prog m (Fin d) k × Prog m (Fin d) k)
    obtain ⟨h1, h2⟩ := (isPermProg_succ_iff P₁ P₂).mp hP
    exact (isPermProg_succ_iff _ _).mpr
      ⟨padWidthProg_isPermProg hmw h1, padWidthProg_isPermProg hmw h2⟩

/-- On states `< m`, `padWidthProg hmw P` stays inside `< m` and agrees identically with `P`. -/
theorem run_padWidthProg_lt {m w d : ℕ} (hmw : m ≤ w) :
    ∀ {k : ℕ} (P : Prog m (Fin d) k) (s : Fin m) (x : Word (Fin d) k),
      run (padWidthProg hmw P) ⟨s.1, lt_of_lt_of_le s.2 hmw⟩ x =
        ⟨(run P s x).1, lt_of_lt_of_le (run P s x).2 hmw⟩
  | 0, L, s, a => by
    change padWidthLayer hmw L ⟨s.1, lt_of_lt_of_le s.2 hmw⟩ a = _
    simp only [padWidthLayer, s.2, ↓reduceDIte]
    rfl
  | k + 1, P, s, x => by
    obtain ⟨P₁, P₂⟩ := (P : Prog m (Fin d) k × Prog m (Fin d) k)
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change run (padWidthProg hmw P₂)
      (run (padWidthProg hmw P₁) ⟨s.1, lt_of_lt_of_le s.2 hmw⟩ x₁) x₂ = _
    rw [run_padWidthProg_lt hmw P₁ s x₁, run_padWidthProg_lt hmw P₂ (run P₁ s x₁) x₂]
    rfl

/-- Spectral-norm fooling of `padWidthProg hmw P` implies spectral-norm fooling of `P`
(restricting test vectors to the embedded `Fin m` coordinates). -/
theorem specNormLe_of_padWidthProg {m w d ℓ : ℕ} (hmw : m ≤ w) (T : INWGraphTower d ℓ)
    (P : Prog m (Fin d) ℓ) {ε : ℝ}
    (hspec : SpecNormLe (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) ε) :
    SpecNormLe (T.genMat P - uniMat P) ε := by
  refine ⟨hspec.1, fun x => ?_⟩
  let x' : Fin w → ℝ := fun i => if h : i.1 < m then x ⟨i.1, h⟩ else 0
  have hnorm_x : ∑ i : Fin w, x' i ^ 2 = ∑ i : Fin m, x i ^ 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin w => i.1 < m) (fun i => x' i ^ 2)).symm
    rw [hsplit]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin w => ¬ i.1 < m), x' i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2
        simp [x', hnot]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij (fun i : Fin m => (⟨i.1, lt_of_lt_of_le i.2 hmw⟩ : Fin w))
      (fun i _ => by simp [i.2])
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin w → ℕ) h))
      (fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp [x', i.2])
  have hentry : ∀ (i j : Fin m),
      (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P))
          ⟨i.1, lt_of_lt_of_le i.2 hmw⟩ ⟨j.1, lt_of_lt_of_le j.2 hmw⟩ =
        (T.genMat P - uniMat P) i j := by
    intro i j
    simp only [Matrix.sub_apply, INWGraphTower.genMat, INWGraphTower.genMatAt, uniMat, avgMat]
    congr 1
    · congr 1; funext z
      simp only [transMat, run_padWidthProg_lt, Fin.ext_iff]
    · congr 1; funext w'
      simp only [transMat, run_padWidthProg_lt, Fin.ext_iff]
  have hrow : ∀ j : Fin m,
      ∑ i : Fin w, x' i *
        (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i
          ⟨j.1, lt_of_lt_of_le j.2 hmw⟩ =
      ∑ i : Fin m, x i * (T.genMat P - uniMat P) i j := by
    intro j
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin w => i.1 < m) (fun i => x' i *
        (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i
          ⟨j.1, lt_of_lt_of_le j.2 hmw⟩)).symm
    rw [hsplit]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin w => ¬ i.1 < m), x' i *
        (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i
          ⟨j.1, lt_of_lt_of_le j.2 hmw⟩ = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2
        simp [x', hnot]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij (fun i : Fin m => (⟨i.1, lt_of_lt_of_le i.2 hmw⟩ : Fin w))
      (fun i _ => by simp [i.2])
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin w → ℕ) h))
      (fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp only [x', i.2, ↓reduceDIte, hentry i j])
  have hsub_le : ∑ j : Fin m, (∑ i : Fin m, x i * (T.genMat P - uniMat P) i j) ^ 2 ≤
      ∑ j : Fin w, (∑ i : Fin w, x' i *
        (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i j) ^ 2 := by
    calc ∑ j : Fin m, (∑ i : Fin m, x i * (T.genMat P - uniMat P) i j) ^ 2
        = ∑ j ∈ Finset.univ.filter (fun j : Fin w => j.1 < m),
            (∑ i : Fin w, x' i *
              (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i j) ^ 2 := by
          refine Finset.sum_nbij (fun j : Fin m => (⟨j.1, lt_of_lt_of_le j.2 hmw⟩ : Fin w))
            (fun j _ => by simp [j.2])
            (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin w → ℕ) h))
            (fun j hj => by
              have hlt := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ => by rw [hrow j])
      _ ≤ ∑ j : Fin w, (∑ i : Fin w, x' i *
            (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc ∑ j : Fin m, (∑ i : Fin m, x i * (T.genMat P - uniMat P) i j) ^ 2
      ≤ ∑ j : Fin w, (∑ i : Fin w, x' i *
          (T.genMat (padWidthProg hmw P) - uniMat (padWidthProg hmw P)) i j) ^ 2 := hsub_le
    _ ≤ ε ^ 2 * ∑ i : Fin w, x' i ^ 2 := hspec.2 x'
    _ = ε ^ 2 * ∑ i : Fin m, x i ^ 2 := by rw [hnorm_x]

/-- **Claim 4.16 (`hpv24_claim4_16`, via repaired block embedding `[F-HPV24-4]`):**
If `INW(2, lam)` `(1 / 3)`-fools width-`w` binary permutation branching programs of length `2 ^ ℓ`
in spectral norm, then for any `t ≥ 9` with `7 * (Nat.sqrt (2 ^ t) + 1) ≤ w`, every contiguous
length-`t` block `[i, i + t)` (`i + t ≤ ℓ`) satisfies `∑_{r < t} lam (i + r) < 8`. -/
theorem hpv24_claim4_16 {ℓ w t : ℕ} (ht : 9 ≤ t) (hw : 7 * (Nat.sqrt (2 ^ t) + 1) ≤ w)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hfools : FoolsPermROBPSpectral 2 ℓ lam w (1 / 3))
    {i : ℕ} (hit : i + t ≤ ℓ) :
    ∑ r : Fin t, lam ⟨i + r.1, by omega⟩ < 8 := by
  by_contra hge
  push Not at hge
  obtain ⟨m, T_sub, P_sub, _, hm_ub, hP_sub, hT_sub, hfail⟩ :=
    hpv24_lemma4_15 ht (fun r => hlam0 ⟨i + r.1, by omega⟩) hge
  have hmw : m ≤ w := hm_ub.trans hw
  obtain ⟨T', hT'_sat, hT'_eq⟩ := exists_embed_sub_tower (by omega : 0 < 2) hit hlam0 T_sub hT_sub
  let P_pad : Prog w (Fin 2) t := padWidthProg hmw P_sub
  let P' : Prog w (Fin 2) ℓ :=
    cast (congrArg (Prog w (Fin 2)) (by omega : i + t + (ℓ - (i + t)) = ℓ))
      (padRightProg (strideProg i P_pad) (ℓ - (i + t)))
  have hP'_perm : IsPermProg P' := by
    have haux : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (Q : Prog w (Fin 2) n₁),
        IsPermProg Q → IsPermProg (cast (congrArg (Prog w (Fin 2)) hn) Q) := by
      rintro n₁ _ rfl _ h; exact h
    exact haux _ ℓ (by omega) _
      (padRightProg_isPermProg (strideProg_isPermProg i (padWidthProg_isPermProg hmw hP_sub)) _)
  obtain ⟨hgen_eq, huni_eq⟩ := hT'_eq P_pad
  have hspec' := hfools T' hT'_sat P' hP'_perm
  rw [hgen_eq, huni_eq] at hspec'
  exact hfail (specNormLe_of_padWidthProg hmw T_sub P_sub hspec')

/-- **Theorem 4.12 (`hpv24_theorem4_12`, Formal Statement of Theorem 1.11):**
For every `n = 2 ^ ℓ` (`ℓ ≥ 64`), width `w ≥ 2 ^ 36`, and constraint `lam : Fin ℓ → ℝ`
(`∀ j, 0 ≤ lam j`), if `INW(2, lam)` `(1 / 3)`-fools width-`w` binary ordered permutation branching
programs of length `2 ^ ℓ` in spectral norm, then letting `t = min ℓ (2 * (Nat.log 2 w - 4))`,
`((ℓ : ℝ) / 8) * log₂(t / 32) ≤ sINW 2 ℓ lam` (i.e., `Ω(log n · log log(min(n, w)))`). -/
theorem hpv24_theorem4_12 {ℓ w : ℕ} (hℓ : 64 ≤ ℓ) (hw : 2 ^ 36 ≤ w)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hfools : FoolsPermROBPSpectral 2 ℓ lam w (1 / 3)) :
    ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (2 * (Nat.log 2 w - 4)) : ℝ) / 32) ≤ sINW 2 ℓ lam := by
  set t : ℕ := min ℓ (2 * (Nat.log 2 w - 4)) with ht_def
  have hlogw : 36 ≤ Nat.log 2 w := Nat.le_log_of_pow_le (by omega) hw
  have ht64 : 64 ≤ t := le_min hℓ (by omega)
  have htℓ : t ≤ ℓ := min_le_left _ _
  have hw_t : 7 * (Nat.sqrt (2 ^ t) + 1) ≤ w := by
    have htle : t ≤ 2 * (Nat.log 2 w - 4) := min_le_right _ _
    have hhalf : (t + 1) / 2 ≤ Nat.log 2 w - 4 := by omega
    have hsq_le : Nat.sqrt (2 ^ t) ≤ 2 ^ ((t + 1) / 2) := by
      have hpow : 2 ^ t ≤ (2 ^ ((t + 1) / 2)) * (2 ^ ((t + 1) / 2)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc Nat.sqrt (2 ^ t) ≤ Nat.sqrt (2 ^ ((t + 1) / 2) * 2 ^ ((t + 1) / 2)) :=
            Nat.sqrt_le_sqrt hpow
        _ = 2 ^ ((t + 1) / 2) := Nat.sqrt_eq _
    have h1_le : 1 ≤ 2 ^ ((t + 1) / 2) := Nat.one_le_pow _ _ (by omega)
    have hw_pos : w ≠ 0 := by have := Nat.two_pow_pos 36; omega
    calc 7 * (Nat.sqrt (2 ^ t) + 1)
        ≤ 7 * (2 ^ ((t + 1) / 2) + 2 ^ ((t + 1) / 2)) := by omega
      _ ≤ 2 ^ 4 * 2 ^ ((t + 1) / 2) := by omega
      _ = 2 ^ (4 + (t + 1) / 2) := (pow_add 2 4 _).symm
      _ ≤ 2 ^ (Nat.log 2 w) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ w := Nat.pow_log_le_self 2 hw_pos
  have hbound := sINW_ge_of_block_sum_lt (by omega : 2 ≤ 2) hℓ ht64 htℓ hlam0
    fun i hit => hpv24_claim4_16 (by omega) hw_t hlam0 hfools hit
  simpa only [ht_def, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 4 ≤ Nat.log 2 w)] using hbound

end SpectralNormLowerBound

end PNP.HPV24ReversibleBacktrackingAndSpectralNorm

