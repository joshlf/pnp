/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFS24TreeAndConjunctionDichotomyCore
import PNP.XORCommFourierSparsityCore
import PNP.ResXorStiflingBoundedDepthLB
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.Basic

/-!
# Parity Decision Trees, Minimum-Weight Affine Certificates, `AND/OR` Lifting, & `k`-Stifling

This module formalizes the linear-algebraic and decision-tree lifting core of Section 5 and
Appendix A of Yaroslav Alekseev, Yuval Filmus, and Alexander Smal, *"Lifting Dichotomies"*,
*CCC 2024* (`https://doi.org/10.4230/LIPIcs.CCC.2024.9`), *ECCC TR24-037*, and *computational
complexity* (2025, `https://doi.org/10.1007/s00037-025-00276-5`):

1. **Parity Systems, Parity Certificates (`C_⊕`), `PDT` Complexity, & `𝔽₂` Affine Duality:**
   - Defines `ParityEq`, `ParitySystem`, `IsParityCert`, `HasParityCertAt`, `HasParityCertBound`,
     `HasPolarParityCertBound`, `parityCertAt`, `parityCert`, `HasPDTSize`, `pdtDepth`, `pdtSize`,
     `rowSpan`, `hammingWeight`, and `HasMinWeightGE` (Definition 5.2).
   - Proves `f2_affine_unsat_iff` and `f2_system_sat_iff` over `ZMod 2` via dual annihilators,
     yielding `f2_extend_partial_sat_of_minWeight_gt` and `ParitySystem.exists_equiv_basis`.
2. **Inline Supporting Theorems (`[Che09]` Proposition 5.12 & `[ZS10]`):**
   - `afs24_prop5_12_chen09_affine_subspace`: Chen's (2009) characterization of affine-subspace
     indicators by triple-XOR closure `f(x) = f(y) = f(z) = 1 → f(x ⊕ y ⊕ z) = 1`.
   - `afs24_zs10_pdtDepth_le_cert0_mul_cert1` and `afs24_zs10_pdtDepth_le_parityCert_sq`:
     Zhang–Shi's (2010) quadratic bound `DT_⊕(f) ≤ C_⊕⁰(f) · C_⊕¹(f) ≤ C_⊕(f)²`.
3. **Blockwise Restrictions & Minimum-Weight Lemma (Repaired Lemma 5.3):**
   - Defines embedding-based blockwise restrictions `restrictFn`, `blockExtend`, `restrictVec`, and
     `restrictSystem`, proving `afs24_lemma5_3_min_weight` (fixing at most `(k - k') * (K - 1)`
     blocks whenever a low-weight vector `< K` exists, strictly dropping the system's `𝔽₂`-rank).
4. **Triangular Elimination, `AND/OR` Lifting (Theorem 5.11), & Appendix A (`[CMSS22]`):**
   - Defines `AffineMap`, `AffineProjTo`, `IsAndOrGadget`, verifies the Section 5.4 examples
     `x ∨ (y ∧ z)` and `[x + y + z = 1]`, and proves `pdt_pullback_blockAffine` and
     `parityCert_pullback_blockAffine`.
   - Implements a shared constructive triangular elimination engine (`TriEq`, `TriValid`,
     `triSolve`, `triReduce`) powering both **Theorem 5.11** (`afs24_thm5_11_andOr_pdtSize_lb`:
     `2 ^ cert f ≤ T.leaves`) and **Appendix A** (`afs24_appA_cmss22_kStifling_pdtSize_lb`:
     `2 ^ (k * dtDepth Q) ≤ T.leaves` for every `k`-stifling gadget `g`, bridged directly to
     `PNP.ResXorStiflingBoundedDepthLB.majOdd_k_stifle` and `maj5_two_stifle`).
-/

set_option autoImplicit false

namespace PNP.AFS24ParityDecisionTreeCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves HasDTDepth dtSolvesRel)
open PNP.BBCMWQuantumVsDetQueryTheorem (detDepth detDepth_le hasDTDepth_detDepth
  IsCertificate cert cert_le)
open PNP.AFS24TreeAndConjunctionDichotomyCore
  (blockIdx blockOf offsetOf blockEquiv blockIdx_injective extractBlock assembleBlocks
    extractBlock_assembleBlocks assembleBlocks_extractBlock applyGadgetVec blockCompose
    blockComposeRel or2Gadget and2Gadget xor2Gadget xOrYAndZ
    HasDTSize dtSize dtSize_le hasDTSize_dtSize certAt exists_cert_card_eq_certAt
    certAt_le_of_isCertificate certAt_le_cert exists_certAt_eq_cert)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left
    f2Dot_xor_right f2Dot_unit_left f2Dot_unit_right ParityDT ParityDT.eval ParityDT.depth
    ParityDT.leaves ParityDT.leaves_pos ParityDT.leaves_le_two_pow_depth ParityDT.ComputesFn
    HasPDTDepth queryDTToParityDT queryDTToParityDT_eval queryDTToParityDT_depth
    hasDTDepth_implies_hasPDTDepth hasPDTDepth_n)
open PNP.ResXorStiflingBoundedDepthLB (majOdd maj5 majOdd_k_stifle maj5_two_stifle)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Helper: finite-sum left-linearity of `dotProduct` over `ZMod 2`. -/
theorem finset_sum_dotProduct {ι : Type*} {N : Nat} (s : Finset ι)
    (v : ι → Fin N → ZMod 2) (w : Fin N → ZMod 2) :
    (∑ i ∈ s, v i) ⬝ᵥ w = ∑ i ∈ s, v i ⬝ᵥ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_dotProduct]
  | insert a t ha ih => rw [Finset.sum_insert ha, add_dotProduct, ih, Finset.sum_insert ha]

/-! ## Section 1: Parity Systems, Parity Certificates (`C_⊕`), `PDT` Complexity, & `𝔽₂` Duality -/

/-- A single linear parity constraint `⟨a, x⟩ = b` over `Assignment n`. -/
abbrev ParityEq (n : Nat) := Assignment n × Bool

/-- A finite list of linear parity equations defining an affine subspace of `𝔽₂^n`. -/
abbrev ParitySystem (n : Nat) := List (ParityEq n)

/-- Satisfaction of a `ParitySystem n` by an assignment `x : Assignment n`. -/
def ParitySystem.sat {n : Nat} (S : ParitySystem n) (x : Assignment n) : Prop :=
  ∀ e ∈ S, f2Dot e.1 x = e.2

/-- `S` is a parity certificate of `f` at `x`: `x` satisfies `S` and `f` is constant on `S`. -/
def IsParityCert {n : Nat} (f : Assignment n → Bool) (x : Assignment n)
    (S : ParitySystem n) : Prop :=
  S.sat x ∧ ∀ y : Assignment n, S.sat y → f y = f x

/-- `f` admits a parity certificate of size at most `c` at input `x`. -/
def HasParityCertAt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) (c : Nat) : Prop :=
  ∃ S : ParitySystem n, S.length ≤ c ∧ IsParityCert f x S

/-- `f` has parity certificate complexity at most `c` on all inputs. -/
def HasParityCertBound {n : Nat} (f : Assignment n → Bool) (c : Nat) : Prop :=
  ∀ x : Assignment n, HasParityCertAt f x c

/-- `f` has `b`-sided parity certificate complexity at most `c` (`C_⊕^b(f) ≤ c`). -/
def HasPolarParityCertBound {n : Nat} (f : Assignment n → Bool) (b : Bool) (c : Nat) : Prop :=
  ∀ x : Assignment n, f x = b → HasParityCertAt f x c

/-- Trivial coordinate-fixing parity system of length `n` uniquely determining `x`. -/
def pointParitySystem {n : Nat} (x : Assignment n) : ParitySystem n :=
  (List.finRange n).map fun i => (vecUnit n i, x i)

/-- Every input `x` has a parity certificate of length `n` (`pointParitySystem x`). -/
theorem hasParityCertAt_n {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    HasParityCertAt f x n := by
  refine ⟨pointParitySystem x, by simp [pointParitySystem], ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact f2Dot_unit_left i x
  · intro y hy
    have hxy : y = x := funext fun i => by
      have hi := hy (vecUnit n i, x i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simpa [f2Dot_unit_left] using hi
    rw [hxy]

/-- Minimum parity certificate complexity `C_⊕(f, x)` of `f` at input `x`. -/
noncomputable def parityCertAt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : Nat := by
  classical
  exact Nat.find (⟨n, hasParityCertAt_n f x⟩ : ∃ c, HasParityCertAt f x c)

/-- Every input `x` admits a parity certificate of length at most `parityCertAt f x`. -/
theorem exists_parityCert_at {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    HasParityCertAt f x (parityCertAt f x) := by
  classical
  exact Nat.find_spec (⟨n, hasParityCertAt_n f x⟩ : ∃ c, HasParityCertAt f x c)

/-- Upper bound criterion for `parityCertAt f x`. -/
theorem parityCertAt_le {n : Nat} {f : Assignment n → Bool} {x : Assignment n} {c : Nat}
    (h : HasParityCertAt f x c) : parityCertAt f x ≤ c := by
  classical
  exact Nat.find_min' (⟨n, hasParityCertAt_n f x⟩ : ∃ k, HasParityCertAt f x k) h

/-- Global parity certificate complexity `C_⊕(f) = max_x C_⊕(f, x)`. -/
noncomputable def parityCert {n : Nat} (f : Assignment n → Bool) : Nat :=
  Finset.univ.sup (parityCertAt f)

/-- `parityCertAt f x ≤ parityCert f` for every input `x`. -/
theorem parityCertAt_le_parityCert {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    parityCertAt f x ≤ parityCert f :=
  Finset.le_sup (f := parityCertAt f) (Finset.mem_univ x)

/-- `parityCert f ≤ c` iff `HasParityCertBound f c`. -/
theorem parityCert_le_iff {n : Nat} (f : Assignment n → Bool) (c : Nat) :
    parityCert f ≤ c ↔ HasParityCertBound f c := by
  constructor
  · intro h x
    obtain ⟨S, hlen, hcert⟩ := exists_parityCert_at f x
    exact ⟨S, hlen.trans ((parityCertAt_le_parityCert f x).trans h), hcert⟩
  · intro h
    exact Finset.sup_le fun x _ => parityCertAt_le (h x)

/-- Witness input attaining `parityCert f`. -/
theorem exists_parityCertAt_eq_parityCert {n : Nat} (f : Assignment n → Bool) :
    ∃ x : Assignment n, parityCertAt f x = parityCert f := by
  have hne : (Finset.univ : Finset (Assignment n)).Nonempty := ⟨vecZero n, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (parityCertAt f)
  exact ⟨x, hx.symm⟩

/-- Standard certificates embed into parity certificates: `C_⊕(f, x) ≤ C(f, x)`. -/
theorem parityCertAt_le_certAt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    parityCertAt f x ≤ certAt f x := by
  obtain ⟨I, hIcert, hIcard⟩ := exists_cert_card_eq_certAt f x
  apply parityCertAt_le
  refine ⟨I.toList.map fun i => (vecUnit n i, x i), by simp; exact hIcard, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact f2Dot_unit_left i x
  · intro y hy
    apply hIcert y
    intro i hi
    have hmem : (vecUnit n i, x i) ∈ I.toList.map fun j => (vecUnit n j, x j) :=
      List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
    simpa [f2Dot_unit_left] using hy _ hmem

/-- Global parity certificate complexity is bounded by standard certificate complexity:
`C_⊕(f) ≤ C(f)`. -/
theorem parityCert_le_cert {n : Nat} (f : Assignment n → Bool) : parityCert f ≤ cert f :=
  Finset.sup_le fun x _ => (parityCertAt_le_certAt f x).trans (certAt_le_cert f x)

/-- Leaf-count bound `DTSize_⊕(f) ≤ s` for parity decision trees. -/
def HasPDTSize {n : Nat} {α : Type} (f : Assignment n → α) (s : Nat) : Prop :=
  ∃ T : ParityDT n α, T.leaves ≤ s ∧ T.ComputesFn f

/-- `pdtSolvesRel T R`: `T` outputs a valid witness `R x (T.eval x)` on every input `x`. -/
def pdtSolvesRel {n : Nat} {α : Type} (T : ParityDT n α)
    (R : Assignment n → α → Prop) : Prop :=
  ∀ x : Assignment n, R x (T.eval x)

/-- Minimum parity decision tree depth `DT_⊕(f)`. -/
noncomputable def pdtDepth {n : Nat} {α : Type} (f : Assignment n → α) : Nat := by
  classical
  exact Nat.find (⟨n, hasPDTDepth_n f⟩ : ∃ d, HasPDTDepth f d)

/-- `f` admits a parity decision tree of depth `pdtDepth f`. -/
theorem hasPDTDepth_pdtDepth {n : Nat} {α : Type} (f : Assignment n → α) :
    HasPDTDepth f (pdtDepth f) := by
  classical
  exact Nat.find_spec (⟨n, hasPDTDepth_n f⟩ : ∃ d, HasPDTDepth f d)

/-- Upper bound criterion for `pdtDepth f`. -/
theorem pdtDepth_le {n : Nat} {α : Type} {f : Assignment n → α} {d : Nat}
    (h : HasPDTDepth f d) : pdtDepth f ≤ d := by
  classical
  exact Nat.find_min' (⟨n, hasPDTDepth_n f⟩ : ∃ k, HasPDTDepth f k) h

/-- Minimum parity decision tree leaf count `DTSize_⊕(f)`. -/
noncomputable def pdtSize {n : Nat} {α : Type} (f : Assignment n → α) : Nat := by
  classical
  have hex : ∃ s, HasPDTSize f s := by
    obtain ⟨T, hd, hc⟩ := hasPDTDepth_n f
    exact ⟨2 ^ n, T, T.leaves_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hd), hc⟩
  exact Nat.find hex

/-- `f` admits a parity decision tree with at most `pdtSize f` leaves. -/
theorem hasPDTSize_pdtSize {n : Nat} {α : Type} (f : Assignment n → α) :
    HasPDTSize f (pdtSize f) := by
  classical
  have hex : ∃ s, HasPDTSize f s := by
    obtain ⟨T, hd, hc⟩ := hasPDTDepth_n f
    exact ⟨2 ^ n, T, T.leaves_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hd), hc⟩
  exact Nat.find_spec hex

/-- Upper bound criterion for `pdtSize f`. -/
theorem pdtSize_le {n : Nat} {α : Type} {f : Assignment n → α} {s : Nat}
    (h : HasPDTSize f s) : pdtSize f ≤ s := by
  classical
  have hex : ∃ k, HasPDTSize f k := ⟨s, h⟩
  exact Nat.find_min' hex h

/-- Every parity decision tree has at least `1` leaf, so `1 ≤ pdtSize f`. -/
theorem pdtSize_pos {n : Nat} {α : Type} (f : Assignment n → α) : 1 ≤ pdtSize f := by
  obtain ⟨T, hl, _⟩ := hasPDTSize_pdtSize f
  exact T.leaves_pos.trans hl

/-- `pdtSize f ≤ 2 ^ pdtDepth f`. -/
theorem pdtSize_le_two_pow_pdtDepth {n : Nat} {α : Type} (f : Assignment n → α) :
    pdtSize f ≤ 2 ^ pdtDepth f := by
  obtain ⟨T, hd, hc⟩ := hasPDTDepth_pdtDepth f
  exact pdtSize_le ⟨T, T.leaves_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hd), hc⟩

/-- `queryDTToParityDT` preserves exact leaf count. -/
theorem queryDTToParityDT_leaves {n : Nat} {α : Type} (t : QueryDT n α) :
    (queryDTToParityDT t).leaves = dtLeaves t := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => simp [queryDTToParityDT, ParityDT.leaves, dtLeaves, ih false, ih true]

/-- `pdtDepth f ≤ detDepth f`. -/
theorem pdtDepth_le_detDepth {n : Nat} {α : Type} (f : Assignment n → α) :
    pdtDepth f ≤ detDepth f :=
  pdtDepth_le (hasDTDepth_implies_hasPDTDepth (hasDTDepth_detDepth f))

/-- `pdtSize f ≤ dtSize f`. -/
theorem pdtSize_le_dtSize {n : Nat} {α : Type} (f : Assignment n → α) :
    pdtSize f ≤ dtSize f := by
  obtain ⟨t, hl, hc⟩ := hasDTSize_dtSize f
  refine pdtSize_le ⟨queryDTToParityDT t, ?_, fun x => ?_⟩
  · rw [queryDTToParityDT_leaves]; exact hl
  · rw [queryDTToParityDT_eval, hc]

/-- Path parity constraints collected when executing `T : ParityDT n α` on `x`. -/
def pdtPath {n : Nat} {α : Type} : ParityDT n α → Assignment n → ParitySystem n
  | .leaf _, _ => []
  | .branch a k, x => (a, f2Dot a x) :: pdtPath (k (f2Dot a x)) x

/-- `pdtPath T x` has length at most `T.depth`, is satisfied by `x`, and forces `T.eval y = T.eval x`. -/
theorem pdtPath_spec {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (x : Assignment n),
      (pdtPath T x).length ≤ T.depth ∧ (pdtPath T x).sat x ∧
      ∀ y : Assignment n, (pdtPath T x).sat y → T.eval y = T.eval x
  | .leaf _, _ => ⟨Nat.le_refl 0, (fun _ h => by cases h), fun _ _ => rfl⟩
  | .branch a k, x => by
      have ih := pdtPath_spec (k (f2Dot a x)) x
      refine ⟨?_, ?_, ?_⟩
      · simp only [pdtPath, List.length_cons, ParityDT.depth]
        have hle : (k (f2Dot a x)).depth ≤ max (k false).depth (k true).depth := by
          cases f2Dot a x
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_right _ _
        omega
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · rfl
        · exact ih.2.1 e hmem
      · intro y hy
        have ha : f2Dot a y = f2Dot a x := hy (a, f2Dot a x) List.mem_cons_self
        dsimp only [ParityDT.eval]; rw [ha]
        exact ih.2.2 y fun e he => hy e (List.mem_cons_of_mem _ he)

/-- Parity certificate complexity is at most parity decision tree depth: `C_⊕(f) ≤ DT_⊕(f)`. -/
theorem parityCert_le_pdtDepth {n : Nat} (f : Assignment n → Bool) :
    parityCert f ≤ pdtDepth f := by
  obtain ⟨T, hd, hc⟩ := hasPDTDepth_pdtDepth f
  refine (parityCert_le_iff f (pdtDepth f)).mpr fun x => ?_
  have hp := pdtPath_spec T x
  refine ⟨pdtPath T x, hp.1.trans hd, hp.2.1, fun y hy => ?_⟩
  rw [← hc y, ← hc x]; exact hp.2.2 y hy

/-- Embed `Bool` into `ZMod 2`. -/
def f2Bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `f2Bit` is injective. -/
theorem f2Bit_injective : Function.Injective f2Bit := by
  intro a b h; cases a <;> cases b <;> simp [f2Bit] at h ⊢

/-- `f2Bit (xor a b) = f2Bit a + f2Bit b` in `ZMod 2`. -/
theorem f2Bit_xor (a b : Bool) : f2Bit (xor a b) = f2Bit a + f2Bit b := by
  cases a <;> cases b <;> decide

/-- `f2Dot a x = b ↔ vecZMod a ⬝ᵥ vecZMod x = f2Bit b`. -/
theorem f2Dot_eq_iff {n : Nat} (a x : Assignment n) (b : Bool) :
    f2Dot a x = b ↔ vecZMod a ⬝ᵥ vecZMod x = f2Bit b := by
  dsimp only [f2Dot, f2Bit]
  generalize vecZMod a ⬝ᵥ vecZMod x = z
  have hz : z = 0 ∨ z = 1 := by
    fin_cases z
    · left; rfl
    · right; rfl
  rcases hz with rfl | rfl <;> cases b <;> decide

/-- `vecZMod (zmodToVec v) = v`. -/
@[simp] theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).apply_symm_apply v

/-- `zmodToVec (vecZMod u) = u`. -/
@[simp] theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).symm_apply_apply u

/-- `zmodToVec (u + v) = vecXor (zmodToVec u) (zmodToVec v)`. -/
theorem zmodToVec_add {n : Nat} (u v : Fin n → ZMod 2) :
    zmodToVec (u + v) = vecXor (zmodToVec u) (zmodToVec v) := by
  apply vecZMod_injective n
  simp [vecZMod_xor]

/-- `zmodToVec 0 = vecZero n`. -/
@[simp] theorem zmodToVec_zero (n : Nat) : zmodToVec (0 : Fin n → ZMod 2) = vecZero n := by
  apply vecZMod_injective n; simp

/-- `vecZMod (vecUnit n i) = Pi.single i 1`. -/
theorem vecZMod_unit (n : Nat) (i : Fin n) :
    vecZMod (vecUnit n i) = Pi.single i (1 : ZMod 2) := by
  funext j; by_cases h : j = i <;> simp [vecZMod, vecUnit, h]

/-- Linear row span of a `ParitySystem N` inside `Fin N → ZMod 2`. -/
def rowSpan {N : Nat} (S : ParitySystem N) : Submodule (ZMod 2) (Fin N → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin S.length => vecZMod (S[i.val]).1)

/-- Rank (`𝔽₂`-codimension) of a `ParitySystem N`. -/
noncomputable def ParitySystem.rank {N : Nat} (S : ParitySystem N) : Nat :=
  Module.finrank (ZMod 2) (rowSpan S)

/-- Hamming weight of a `ZMod 2` vector `v : Fin N → ZMod 2`. -/
def hammingWeight {N : Nat} (v : Fin N → ZMod 2) : Nat :=
  (Finset.univ.filter fun i : Fin N => v i ≠ 0).card

/-- `hammingWeight v = 0 ↔ v = 0`. -/
theorem hammingWeight_eq_zero_iff {N : Nat} (v : Fin N → ZMod 2) :
    hammingWeight v = 0 ↔ v = 0 := by
  dsimp only [hammingWeight]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
  · intro h i _; simp [h]

/-- **Definition 5.2 (`HasMinWeightGE`):** A parity system `S` has minimum weight at least `K` if
every nonzero vector in its `𝔽₂` row span has Hamming weight at least `K`. -/
def HasMinWeightGE {N : Nat} (S : ParitySystem N) (K : Nat) : Prop :=
  ∀ v ∈ rowSpan S, v ≠ 0 → K ≤ hammingWeight v

/-- Every parity system has minimum weight at least `1`. -/
theorem hasMinWeightGE_one {N : Nat} (S : ParitySystem N) : HasMinWeightGE S 1 := by
  intro v _ hne
  have hpos : hammingWeight v ≠ 0 := fun h => hne ((hammingWeight_eq_zero_iff v).mp h)
  omega

/-- Every entry's linear form in `S` belongs to `rowSpan S`. -/
theorem mem_rowSpan_of_mem {N : Nat} {S : ParitySystem N} {e : ParityEq N} (he : e ∈ S) :
    vecZMod e.1 ∈ rowSpan S := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- `S.rank ≤ S.length`. -/
theorem ParitySystem.rank_le_length {N : Nat} (S : ParitySystem N) : S.rank ≤ S.length := by
  classical
  dsimp only [ParitySystem.rank, rowSpan]
  calc Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin S.length => vecZMod (S[i.val]).1))
      ≤ (Set.range fun i : Fin S.length => vecZMod (S[i.val]).1).toFinset.card :=
          finrank_span_le_card _
    _ ≤ Fintype.card (Fin S.length) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    _ = S.length := Fintype.card_fin _

/-- Standard dot-product linear isomorphism `(Fin k → F) ≃ₗ[F] Dual F (Fin k → F)`. -/
noncomputable def dotDualEquiv (F : Type*) [Field F] (k : Nat) :
    (Fin k → F) ≃ₗ[F] Module.Dual F (Fin k → F) where
  toFun u :=
    { toFun := fun w => u ⬝ᵥ w
      map_add' := fun w₁ w₂ => dotProduct_add u w₁ w₂
      map_smul' := fun a w => dotProduct_smul a u w }
  map_add' u₁ u₂ := by apply LinearMap.ext; intro w; simp [add_dotProduct]
  map_smul' a u := by apply LinearMap.ext; intro w; simp [smul_dotProduct]
  invFun φ i := by classical exact φ (Pi.single i 1)
  left_inv u := by classical ext i; simp [dotProduct, Pi.single_apply]
  right_inv φ := by
    classical
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : Fin k, w i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Farkas-style `𝔽₂` Affine Unsatisfiability Criterion (`f2_affine_unsat_iff`):**
`M *ᵥ x = rhs` has no solution over `ZMod 2` iff there exists `w` with `w ᵥ* M = 0` and
`w ⬝ᵥ rhs = 1`. -/
theorem f2_affine_unsat_iff {r N : Nat} (M : Matrix (Fin r) (Fin N) (ZMod 2))
    (rhs : Fin r → ZMod 2) :
    (¬ ∃ x : Fin N → ZMod 2, M *ᵥ x = rhs) ↔
      ∃ w : Fin r → ZMod 2, w ᵥ* M = 0 ∧ w ⬝ᵥ rhs = 1 := by
  classical
  constructor
  · intro hunsat
    let W : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.range M.mulVecLin
    have hnot : rhs ∉ W.dualAnnihilator.dualCoannihilator := by
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
      rintro ⟨x, hx⟩; exact hunsat ⟨x, hx⟩
    have hex : ∃ φ ∈ W.dualAnnihilator, φ rhs ≠ 0 := by
      by_contra hno; push Not at hno
      exact hnot ((Submodule.mem_dualCoannihilator rhs).mpr fun φ hφ => hno φ hφ)
    obtain ⟨φ, hφW, hφr⟩ := hex
    let w : Fin r → ZMod 2 := (dotDualEquiv (ZMod 2) r).symm φ
    have hw_apply : ∀ y, w ⬝ᵥ y = φ y := fun y => by
      have h1 := (dotDualEquiv (ZMod 2) r).apply_symm_apply φ
      exact congrArg (fun f => f y) h1
    refine ⟨w, ?_, ?_⟩
    · ext j
      have hmem : M *ᵥ Pi.single j (1 : ZMod 2) ∈ W := ⟨Pi.single j 1, rfl⟩
      have h0 := (Submodule.mem_dualAnnihilator φ).mp hφW _ hmem
      have hdot : (w ᵥ* M) j = w ⬝ᵥ (M *ᵥ Pi.single j 1) := by
        rw [Matrix.dotProduct_mulVec]
        simp [dotProduct, Pi.single_apply]
      rw [hdot, hw_apply, h0]; rfl
    · have hne : w ⬝ᵥ rhs ≠ 0 := by rwa [hw_apply]
      generalize w ⬝ᵥ rhs = z at hne ⊢
      fin_cases z
      · exact absurd rfl hne
      · rfl
  · rintro ⟨w, hwM, hwr⟩ ⟨x, hx⟩
    have h0 : w ⬝ᵥ (M *ᵥ x) = 0 := by rw [Matrix.dotProduct_mulVec, hwM, zero_dotProduct]
    rw [hx, hwr] at h0; exact absurd h0 (by decide)

/-- Satisfaction criterion for a `ParitySystem N` via `ZMod 2` linear dependencies. -/
theorem f2_system_sat_iff {N : Nat} (S : ParitySystem N) :
    (∃ x : Assignment N, S.sat x) ↔
      ∀ c : Fin S.length → ZMod 2,
        (∑ i : Fin S.length, c i • vecZMod (S[i.val]).1) = 0 →
        (∑ i : Fin S.length, c i * f2Bit (S[i.val]).2) = 0 := by
  let M : Matrix (Fin S.length) (Fin N) (ZMod 2) := fun i j => vecZMod (S[i.val]).1 j
  let rhs : Fin S.length → ZMod 2 := fun i => f2Bit (S[i.val]).2
  have hsat_iff : (∃ x : Assignment N, S.sat x) ↔ ∃ v : Fin N → ZMod 2, M *ᵥ v = rhs := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨vecZMod x, funext fun i => ?_⟩
      exact (f2Dot_eq_iff _ _ _).mp (hx _ (List.getElem_mem i.isLt))
    · rintro ⟨v, hv⟩
      refine ⟨zmodToVec v, fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' := congrFun hv ⟨i, hi⟩
      simp only [M, rhs, Matrix.mulVec] at hi'
      exact (f2Dot_eq_iff _ _ _).mpr (by simpa [vecZMod_zmodToVec] using hi')
  rw [hsat_iff]
  constructor
  · rintro ⟨v, hv⟩ c hc
    have h1 : (∑ i : Fin S.length, c i * f2Bit (S[i.val]).2) = c ⬝ᵥ (M *ᵥ v) := by
      rw [hv]; rfl
    rw [h1, Matrix.dotProduct_mulVec]
    have hvm : c ᵥ* M = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    rw [hvm, zero_dotProduct]
  · intro hall
    by_contra hunsat
    obtain ⟨c, hcM, hcr⟩ := (f2_affine_unsat_iff M rhs).mp hunsat
    have hc0 : (∑ i : Fin S.length, c i • vecZMod (S[i.val]).1) = 0 := by
      ext j
      have hj := congrFun hcM j
      simpa [Matrix.vecMul, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have h0 := hall c hc0
    have h1 : (∑ i : Fin S.length, c i * f2Bit (S[i.val]).2) = 1 := hcr
    rw [h0] at h1; exact absurd h1 (by decide)

/-- Every vector in `rowSpan S` is a `ZMod 2` linear combination of the rows of `S`. -/
theorem mem_rowSpan_iff_exists_comb {N : Nat} (S : ParitySystem N) (v : Fin N → ZMod 2) :
    v ∈ rowSpan S ↔ ∃ c : Fin S.length → ZMod 2, ∑ i : Fin S.length, c i • vecZMod (S[i.val]).1 = v := by
  classical
  dsimp only [rowSpan]
  rw [Submodule.mem_span_range_iff_exists_fun]

/-- Orthogonal difference lemma: if `S.sat x₀` and `S.sat x`, then every `v ∈ rowSpan S` satisfies
`v ⬝ᵥ vecZMod x = v ⬝ᵥ vecZMod x₀`. -/
theorem dot_eq_of_mem_rowSpan {N : Nat} {S : ParitySystem N} {x₀ x : Assignment N}
    (h0 : S.sat x₀) (hx : S.sat x) {v : Fin N → ZMod 2} (hv : v ∈ rowSpan S) :
    v ⬝ᵥ vecZMod x = v ⬝ᵥ vecZMod x₀ := by
  obtain ⟨c, rfl⟩ := (mem_rowSpan_iff_exists_comb S v).mp hv
  rw [finset_sum_dotProduct, finset_sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_dotProduct]
  have h1 := (f2Dot_eq_iff _ _ _).mp (hx _ (List.getElem_mem i.isLt))
  have h2 := (f2Dot_eq_iff _ _ _).mp (h0 _ (List.getElem_mem i.isLt))
  rw [h1, h2]

/-- **Basis Extraction (`ParitySystem.exists_equiv_basis`):** Every satisfiable `ParitySystem N`
admits an equivalent parity system `B` of exact length `S.rank` with identical `rowSpan` and
identical solution set. -/
theorem ParitySystem.exists_equiv_basis {N : Nat} {S : ParitySystem N} {x₀ : Assignment N}
    (hx₀ : S.sat x₀) :
    ∃ B : ParitySystem N,
      B.length = S.rank ∧ rowSpan B = rowSpan S ∧ (∀ x : Assignment N, B.sat x ↔ S.sat x) := by
  classical
  let b := Module.finBasis (ZMod 2) (rowSpan S)
  let r := Module.finrank (ZMod 2) (rowSpan S)
  let B : ParitySystem N := (List.finRange r).map fun t =>
    let a := zmodToVec (b t).1
    (a, f2Dot a x₀)
  have hBlen : B.length = r := by simp [B]
  have hBspan : rowSpan B = rowSpan S := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro v ⟨i, rfl⟩
      have hi : i.val < r := by rw [← hBlen]; exact i.isLt
      have hget : (B[i.val]).1 = zmodToVec (b ⟨i.val, hi⟩).1 := by
        dsimp only [B]; rw [List.getElem_map, List.getElem_finRange]; rfl
      dsimp only
      rw [hget, vecZMod_zmodToVec]
      exact (b ⟨i.val, hi⟩).2
    · intro v hv
      have hmem : (⟨v, hv⟩ : rowSpan S) ∈ Submodule.span (ZMod 2) (Set.range b) := by
        rw [b.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hveq : v = ∑ t : Fin r, c t • (b t).1 := by
        have := congrArg Subtype.val hc
        simpa [r, AddSubmonoidClass.coe_finsetSum] using this.symm
      rw [hveq]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      have hmemB : (zmodToVec (b t).1, f2Dot (zmodToVec (b t).1) x₀) ∈ B :=
        List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
      have hsp := mem_rowSpan_of_mem hmemB
      rwa [vecZMod_zmodToVec] at hsp
  have hBx₀ : B.sat x₀ := fun e he => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; rfl
  refine ⟨B, hBlen, hBspan, fun x => ⟨fun hBx e he => ?_, fun hSx e he => ?_⟩⟩
  · have hv : vecZMod e.1 ∈ rowSpan B := hBspan.symm ▸ mem_rowSpan_of_mem he
    have hdot := dot_eq_of_mem_rowSpan hBx₀ hBx hv
    exact (f2Dot_eq_iff _ _ _).mpr (hdot.trans ((f2Dot_eq_iff _ _ _).mp (hx₀ e he)))
  · have hv : vecZMod e.1 ∈ rowSpan S := hBspan ▸ mem_rowSpan_of_mem he
    have hdot := dot_eq_of_mem_rowSpan hx₀ hSx hv
    exact (f2Dot_eq_iff _ _ _).mpr (hdot.trans ((f2Dot_eq_iff _ _ _).mp (hBx₀ e he)))

/-- **High Minimum-Weight Extension (`f2_extend_partial_sat_of_minWeight_gt`):** If a satisfiable
parity system `S` has minimum weight at least `K` and `I` is a coordinate set of size `< K`, then
every assignment `y` on `I` extends to a full solution `z` of `S`. -/
theorem f2_extend_partial_sat_of_minWeight_gt {N K : Nat} {S : ParitySystem N}
    {x₀ : Assignment N} (hx₀ : S.sat x₀) (hmin : HasMinWeightGE S K)
    (I : Finset (Fin N)) (hI : I.card < K) (y : Assignment N) :
    ∃ z : Assignment N, S.sat z ∧ ∀ i ∈ I, z i = y i := by
  classical
  let S_I : ParitySystem N := I.toList.map fun i => (vecUnit N i, y i)
  let S' : ParitySystem N := S ++ S_I
  have hsat : ∃ z : Assignment N, S'.sat z := by
    rw [f2_system_sat_iff]
    intro c hc
    let cS : Fin S.length → ZMod 2 := fun i => c ⟨i.val, by simp [S']; omega⟩
    let cI : Fin S_I.length → ZMod 2 := fun j => c ⟨S.length + j.val, by simp [S']⟩
    have hsplit_vec :
        (∑ i : Fin S.length, cS i • vecZMod (S[i.val]).1) +
        (∑ j : Fin S_I.length, cI j • vecZMod (S_I[j.val]).1) = 0 := by
      have hlen : S'.length = S.length + S_I.length := List.length_append
      let e : Fin S.length ⊕ Fin S_I.length ≃ Fin S'.length :=
        finSumFinEquiv.trans (finCongr hlen.symm)
      have hsum := (Equiv.sum_comp e fun t => c t • vecZMod (S'[t.val]).1).trans hc
      rw [Fintype.sum_sum_type] at hsum
      rw [← hsum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hget : S'[i.val]'(by simp [S']; omega) = S[i.val] := List.getElem_append_left i.isLt
        have hei : e (Sum.inl i) = ⟨i.val, by simp [S']; omega⟩ :=
          Fin.ext (by simp [e, finSumFinEquiv])
        simp only [cS, hei, hget]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hget : S'[S.length + j.val]'(by simp [S']) = S_I[j.val] := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
        have hej : e (Sum.inr j) = ⟨S.length + j.val, by simp [S']⟩ :=
          Fin.ext (by simp [e, finSumFinEquiv])
        simp only [cI, hej, hget]
    let vS : Fin N → ZMod 2 := ∑ i : Fin S.length, cS i • vecZMod (S[i.val]).1
    let vI : Fin N → ZMod 2 := ∑ j : Fin S_I.length, cI j • vecZMod (S_I[j.val]).1
    have hvS_eq_vI : vS = vI := by
      funext u
      have hadd : vS u + vI u = 0 := congrFun hsplit_vec u
      generalize vS u = a at hadd ⊢; generalize vI u = b at hadd ⊢
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hadd (by decide)
    have hvS_supp : (Finset.univ.filter fun u : Fin N => vS u ≠ 0) ⊆ I := by
      intro u hu
      have hne : vI u ≠ 0 := by rw [← hvS_eq_vI]; exact (Finset.mem_filter.mp hu).2
      by_contra huI
      apply hne
      dsimp only [vI]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj_lt : j.val < I.toList.length := by simpa [S_I] using j.isLt
      have hj_mem : I.toList[j.val]'hj_lt ∈ I := Finset.mem_toList.mp (List.getElem_mem hj_lt)
      have hne_u : u ≠ I.toList[j.val]'hj_lt := fun h => huI (h ▸ hj_mem)
      have hget : (S_I[j.val]).1 = vecUnit N (I.toList[j.val]'hj_lt) := by simp [S_I]
      rw [Pi.smul_apply, hget, vecZMod_unit, Pi.single_eq_of_ne hne_u, smul_zero]
    have hvS_wt : hammingWeight vS < K := (Finset.card_le_card hvS_supp).trans_lt hI
    have hvS_mem : vS ∈ rowSpan S := (mem_rowSpan_iff_exists_comb S vS).mpr ⟨cS, rfl⟩
    have hvS_zero : vS = 0 := by
      by_contra hnz; have := hmin vS hvS_mem hnz; omega
    have hvI_zero : vI = 0 := hvS_eq_vI.symm.trans hvS_zero
    have hcI_zero : ∀ j : Fin S_I.length, cI j = 0 := by
      intro j
      have hj_lt : j.val < I.toList.length := by simpa [S_I] using j.isLt
      let u := I.toList[j.val]'hj_lt
      have hu0 : vI u = 0 := congrFun hvI_zero u
      dsimp only [vI] at hu0
      rw [Finset.sum_apply, Finset.sum_eq_single j] at hu0
      · have hget : (S_I[j.val]).1 = vecUnit N u := by simp [S_I, u]
        rw [Pi.smul_apply, hget, vecZMod_unit, Pi.single_eq_same, smul_eq_mul, mul_one] at hu0
        exact hu0
      · intro j' _ hne'
        have hj'_lt : j'.val < I.toList.length := by simpa [S_I] using j'.isLt
        have hnd : I.toList.Nodup := Finset.nodup_toList I
        have hne_u : u ≠ I.toList[j'.val]'hj'_lt := fun heq => hne' (Fin.ext (by
          exact (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨j.val, hj_lt⟩) (a₂ := ⟨j'.val, hj'_lt⟩) heq)).symm))
        have hget : (S_I[j'.val]).1 = vecUnit N (I.toList[j'.val]'hj'_lt) := by simp [S_I]
        rw [Pi.smul_apply, hget, vecZMod_unit, Pi.single_eq_of_ne hne_u, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hrhsS : (∑ i : Fin S.length, cS i * f2Bit (S[i.val]).2) = 0 := by
      have hdot : (∑ i : Fin S.length, cS i * f2Bit (S[i.val]).2) = vS ⬝ᵥ vecZMod x₀ := by
        dsimp only [vS]; rw [finset_sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, smul_eq_mul, (f2Dot_eq_iff _ _ _).mp (hx₀ _ (List.getElem_mem i.isLt))]
      rw [hdot, hvS_zero, zero_dotProduct]
    have hlen : S'.length = S.length + S_I.length := List.length_append
    let e : Fin S.length ⊕ Fin S_I.length ≃ Fin S'.length :=
      finSumFinEquiv.trans (finCongr hlen.symm)
    rw [← Equiv.sum_comp e fun t => c t * f2Bit (S'[t.val]).2, Fintype.sum_sum_type]
    have hL : (∑ i : Fin S.length, c (e (Sum.inl i)) * f2Bit (S'[(e (Sum.inl i)).val]).2) = 0 := by
      convert hrhsS using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hget : S'[i.val]'(by simp [S']; omega) = S[i.val] := List.getElem_append_left i.isLt
      have hei : e (Sum.inl i) = ⟨i.val, by simp [S']; omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
      simp [hei, cS, hget]
    have hR : (∑ j : Fin S_I.length, c (e (Sum.inr j)) * f2Bit (S'[(e (Sum.inr j)).val]).2) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcj : c (e (Sum.inr j)) = cI j := by
        dsimp only [cI]; congr 1
      rw [hcj, hcI_zero j, zero_mul]
    rw [hL, hR, add_zero]
  obtain ⟨z, hz⟩ := hsat
  refine ⟨z, fun e he => hz e (List.mem_append_left _ he), fun i hi => ?_⟩
  have hmem : (vecUnit N i, y i) ∈ S' :=
    List.mem_append_right _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  simpa [f2Dot_unit_left] using hz _ hmem

/-! ## Section 2: Inline `[Che09]` (Proposition 5.12) & `[ZS10]` (`DT_⊕ ≤ C_⊕⁰ · C_⊕¹`) -/

/-- Helper: every subspace of `Fin n → ZMod 2` has a finite spanning list of vectors inside it. -/
private theorem submodule_exists_list_basis {n : Nat}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ L : List (Fin n → ZMod 2), (∀ u ∈ L, u ∈ W) ∧
      ∀ u ∈ W, ∃ c : Fin L.length → ZMod 2, u = ∑ i : Fin L.length, c i • L[i.val] := by
  classical
  let b := Module.finBasis (ZMod 2) W
  let r := Module.finrank (ZMod 2) W
  let L : List (Fin n → ZMod 2) := (List.finRange r).map fun t => (b t).1
  refine ⟨L, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu; exact (b t).2
  · have hmem : (⟨u, hu⟩ : W) ∈ Submodule.span (ZMod 2) (Set.range b) := by
      rw [b.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hLlen : L.length = Module.finrank (ZMod 2) W := by simp [L, r]
    refine ⟨fun i => c ⟨i.val, by rw [← hLlen]; exact i.isLt⟩, ?_⟩
    have hval := congrArg Subtype.val hc
    have h1 : u = ∑ t : Fin r, c t • (b t).1 := by
      simpa [r, AddSubmonoidClass.coe_finsetSum] using hval.symm
    rw [h1]
    let e : Fin L.length ≃ Fin r := finCongr hLlen
    rw [← Equiv.sum_comp e fun t => c t • (b t).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < Module.finrank (ZMod 2) W := by rw [← hLlen]; exact i.isLt
    have hget : L[i.val] = (b ⟨i.val, hi⟩).1 := by
      dsimp only [L]; rw [List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; rfl

/-- **Proposition 5.12 (`[Che09, Theorem 4.3]`):** If `f : Assignment n → Bool` is closed under
triple XOR (`f x = f y = f z = true → f (x ⊕ y ⊕ z) = true`), then either `f` is identically
`false`, or `f` is the indicator of an affine subspace `{x | S.sat x}`. -/
theorem afs24_prop5_12_chen09_affine_subspace {n : Nat} (f : Assignment n → Bool)
    (hclosed : ∀ x y z : Assignment n,
      f x = true → f y = true → f z = true → f (vecXor (vecXor x y) z) = true) :
    (∀ x : Assignment n, f x = false) ∨
      ∃ S : ParitySystem n, ∀ x : Assignment n, f x = true ↔ S.sat x := by
  classical
  by_cases hall : ∀ x : Assignment n, f x = false
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨x₀, hx₀'⟩ := hall
    have hx₀ : f x₀ = true := by cases h : f x₀ <;> simp_all
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | f (vecXor x₀ (zmodToVec v)) = true}
        zero_mem' := by simpa using hx₀
        add_mem' := fun {u v} hu hv => by
          have h3 := hclosed (vecXor x₀ (zmodToVec u)) (vecXor x₀ (zmodToVec v)) x₀ hu hv hx₀
          have heq : vecXor (vecXor (vecXor x₀ (zmodToVec u)) (vecXor x₀ (zmodToVec v))) x₀ =
              vecXor x₀ (zmodToVec (u + v)) := by
            apply vecZMod_injective n
            simp only [vecZMod_xor, vecZMod_zmodToVec]
            ext i
            have h2 : vecZMod x₀ i + vecZMod x₀ i = 0 := by
              generalize vecZMod x₀ i = z; fin_cases z <;> decide
            calc vecZMod x₀ i + u i + (vecZMod x₀ i + v i) + vecZMod x₀ i
                = (vecZMod x₀ i + vecZMod x₀ i) + (vecZMod x₀ i + (u i + v i)) := by ring
              _ = vecZMod x₀ i + (u i + v i) := by rw [h2, zero_add]
          rwa [heq] at h3
        smul_mem' := fun c {u} hu => by
          fin_cases c
          · change f (vecXor x₀ (zmodToVec (0 • u))) = true; simpa using hx₀
          · change f (vecXor x₀ (zmodToVec (1 • u))) = true; simpa using hu }
    let Vperp : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      V.dualAnnihilator.map (dotDualEquiv (ZMod 2) n).symm.toLinearMap
    obtain ⟨L, hLmem, hLspan⟩ := submodule_exists_list_basis Vperp
    let S : ParitySystem n := L.map fun u => (zmodToVec u, f2Dot (zmodToVec u) x₀)
    refine ⟨S, fun x => ?_⟩
    have hmemV : f x = true ↔ vecZMod x - vecZMod x₀ ∈ V := by
      have hx_eq : vecXor x₀ (zmodToVec (vecZMod x - vecZMod x₀)) = x := by
        apply vecZMod_injective n
        simp only [vecZMod_xor, vecZMod_zmodToVec]
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      change f x = true ↔ f (vecXor x₀ (zmodToVec (vecZMod x - vecZMod x₀))) = true
      rw [hx_eq]
    rw [hmemV, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V),
      Submodule.mem_dualCoannihilator]
    have hdot_u : ∀ u : Fin n → ZMod 2,
        u ⬝ᵥ (vecZMod x - vecZMod x₀) = 0 ↔
        f2Dot (zmodToVec u) x = f2Dot (zmodToVec u) x₀ := by
      intro u
      rw [dotProduct_sub, sub_eq_zero]
      have h1 := (f2Dot_eq_iff (zmodToVec u) x (f2Dot (zmodToVec u) x)).mp rfl
      have h2 := (f2Dot_eq_iff (zmodToVec u) x₀ (f2Dot (zmodToVec u) x₀)).mp rfl
      rw [vecZMod_zmodToVec] at h1 h2
      constructor
      · intro heq; apply f2Bit_injective; rw [← h1, ← h2, heq]
      · intro heq; rw [h1, h2, heq]
    constructor
    · intro hco e he
      obtain ⟨u, huL, rfl⟩ := List.mem_map.mp he
      obtain ⟨φ, hφV, hφu⟩ := hLmem u huL
      have hu : ∀ y, u ⬝ᵥ y = φ y := fun y => by
        have h1 : dotDualEquiv (ZMod 2) n u = φ := by
          rw [← hφu]; exact (dotDualEquiv (ZMod 2) n).apply_symm_apply φ
        exact congrArg (fun g => g y) h1
      exact (hdot_u u).mp ((hu _).trans (hco φ hφV))
    · intro hsat φ hφ
      let u : Fin n → ZMod 2 := (dotDualEquiv (ZMod 2) n).symm φ
      obtain ⟨c, hc⟩ := hLspan u ⟨φ, hφ, rfl⟩
      have hφ_eq : φ (vecZMod x - vecZMod x₀) = u ⬝ᵥ (vecZMod x - vecZMod x₀) :=
        (congrArg (fun g => g (vecZMod x - vecZMod x₀))
          ((dotDualEquiv (ZMod 2) n).apply_symm_apply φ)).symm
      rw [hφ_eq, hc, finset_sum_dotProduct]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hmemS : (zmodToVec L[t.val], f2Dot (zmodToVec L[t.val]) x₀) ∈ S :=
        List.mem_map.mpr ⟨L[t.val], List.getElem_mem t.isLt, rfl⟩
      rw [smul_dotProduct, (hdot_u L[t.val]).mpr (hsat _ hmemS), smul_zero]

/-- Helper for `[ZS10]`: build a complete query tree branching on every equation's linear form
in `L`, attaching `cont branch` at each leaf. -/
private def queryAllParities {n : Nat} {α : Type} :
    ParitySystem n → (ParitySystem n → ParityDT n α) → ParityDT n α
  | [], cont => cont []
  | e :: rest, cont =>
      .branch e.1 fun b => queryAllParities rest fun br => cont ((e.1, b) :: br)

private theorem queryAllParities_depth_le {n : Nat} {α : Type} :
    ∀ (L : ParitySystem n) (cont : ParitySystem n → ParityDT n α) (d : Nat),
      (∀ br (hlen : br.length = L.length),
        (∀ i (hi : i < L.length), (br[i]'(hlen ▸ hi)).1 = L[i].1) → (cont br).depth ≤ d) →
      (queryAllParities L cont).depth ≤ L.length + d
  | [], cont, d, h => by
      simpa [queryAllParities] using h [] rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | e :: rest, cont, d, h => by
      dsimp only [queryAllParities, ParityDT.depth, List.length_cons]
      have hbranch : ∀ b : Bool,
          (queryAllParities rest fun br => cont ((e.1, b) :: br)).depth ≤ rest.length + d :=
        fun b => queryAllParities_depth_le rest (fun br => cont ((e.1, b) :: br)) d
          fun br hlen hfst => h ((e.1, b) :: br) (by simp [hlen]) fun i hi => by
            cases i with
            | zero => rfl
            | succ j => exact hfst j (by simp at hi; omega)
      have hF := hbranch false; have hT := hbranch true; omega

private theorem queryAllParities_eval {n : Nat} {α : Type} :
    ∀ (L : ParitySystem n) (cont : ParitySystem n → ParityDT n α) (x : Assignment n),
      (queryAllParities L cont).eval x =
        (cont (L.map fun (e : ParityEq n) => (e.1, f2Dot e.1 x))).eval x
  | [], _, _ => rfl
  | e :: rest, cont, x => by
      dsimp only [queryAllParities, ParityDT.eval, List.map_cons]
      exact queryAllParities_eval rest (fun br => cont ((e.1, f2Dot e.1 x) :: br)) x

/-- Helper splitting a sum over `Fin ((A ++ B) ++ C).length` into three sums. -/
private theorem sum_append_three {α M : Type*} [AddCommMonoid M]
    (A B C : List α) (g : Fin ((A ++ B) ++ C).length → M) :
    (∑ t : Fin ((A ++ B) ++ C).length, g t) =
      (∑ i : Fin A.length, g ⟨i.val, by simp; omega⟩) +
      (∑ i : Fin B.length, g ⟨A.length + i.val, by simp; omega⟩) +
      (∑ i : Fin C.length, g ⟨A.length + B.length + i.val, by simp; omega⟩) := by
  let e1 : Fin A.length ⊕ Fin B.length ≃ Fin (A ++ B).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  let e2 : (Fin A.length ⊕ Fin B.length) ⊕ Fin C.length ≃ Fin ((A ++ B) ++ C).length :=
    (Equiv.sumCongr e1 (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr List.length_append.symm))
  rw [← Equiv.sum_comp e2 g, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ =>
      congrArg g (Fin.ext (by simp [e2, e1, Equiv.trans_apply, finSumFinEquiv, finCongr]))
  · refine Finset.sum_congr rfl fun i _ =>
      congrArg g (Fin.ext (by simp [e2, e1, Equiv.trans_apply, finSumFinEquiv, finCongr]))
  · refine Finset.sum_congr rfl fun i _ =>
      congrArg g (Fin.ext (by simp [e2, e1, Equiv.trans_apply, finSumFinEquiv, finCongr,
        List.length_append]))

/-- Inductive core of Zhang–Shi (2010) on any affine subspace `S : ParitySystem n`. -/
private theorem zs10_on_subspace {n : Nat} (f : Assignment n → Bool) (c1 : Nat) :
    ∀ (c0 : Nat) (S : ParitySystem n),
      (∀ x, S.sat x → f x = false → ∃ C : ParitySystem n, C.length ≤ c0 ∧ C.sat x ∧
        ∀ y, S.sat y → C.sat y → f y = false) →
      (∀ x, S.sat x → f x = true → ∃ C : ParitySystem n, C.length ≤ c1 ∧ C.sat x ∧
        ∀ y, S.sat y → C.sat y → f y = true) →
      ∃ T : ParityDT n Bool, T.depth ≤ c0 * c1 ∧ ∀ x, S.sat x → T.eval x = f x := by
  classical
  intro c0
  induction c0 with
  | zero =>
      intro S h0 _
      by_cases hex0 : ∃ x, S.sat x ∧ f x = false
      · obtain ⟨x, hxS, hxf⟩ := hex0
        obtain ⟨C, hClen, _, hCval⟩ := h0 x hxS hxf
        have hCnil : C = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hClen)
        refine ⟨.leaf false, Nat.zero_le _, fun y hy => ?_⟩
        exact (hCval y hy (by rw [hCnil]; intro e he; cases he)).symm
      · push Not at hex0
        refine ⟨.leaf true, Nat.zero_le _, fun y hy => ?_⟩
        cases hfy : f y
        · exact absurd hfy (hex0 y hy)
        · rfl
  | succ c0 ih =>
      intro S h0 h1
      by_cases hex1 : ∃ x, S.sat x ∧ f x = true
      · obtain ⟨x₁, hx₁S, hx₁t⟩ := hex1
        obtain ⟨C₁, hC₁len, hC₁sat, hC₁val⟩ := h1 x₁ hx₁S hx₁t
        have hrec : ∀ (br : ParitySystem n) (hlen : br.length = C₁.length)
            (_hfst : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).1 = C₁[i].1),
            ∃ T : ParityDT n Bool, T.depth ≤ c0 * c1 ∧ ∀ x, (S ++ br).sat x → T.eval x = f x := by
          intro br hlen hfst
          exact ih (S ++ br) (fun x hxS' hxf => by
            have hxS : S.sat x := fun e he => hxS' e (List.mem_append_left _ he)
            obtain ⟨C₀, hC₀len, hC₀sat, hC₀val⟩ := h0 x hxS hxf
            have hunsat : ¬ ∃ y : Assignment n, ((S ++ C₀) ++ C₁).sat y := by
              rintro ⟨y, hy⟩
              have hyS : S.sat y := fun e he => hy e (List.mem_append_left _ (List.mem_append_left _ he))
              have hy0 : C₀.sat y := fun e he => hy e (List.mem_append_left _ (List.mem_append_right _ he))
              have hy1 : C₁.sat y := fun e he => hy e (List.mem_append_right _ he)
              have hf0 := hC₀val y hyS hy0
              have hf1 := hC₁val y hyS hy1
              rw [hf0] at hf1; cases hf1
            rw [f2_system_sat_iff] at hunsat; push Not at hunsat
            obtain ⟨c, hc_vec, hc_rhs⟩ := hunsat
            let cS : Fin S.length → ZMod 2 := fun i => c ⟨i.val, by simp; omega⟩
            let c0v : Fin C₀.length → ZMod 2 := fun i => c ⟨S.length + i.val, by simp; omega⟩
            let c1v : Fin C₁.length → ZMod 2 := fun i =>
              c ⟨S.length + C₀.length + i.val, by simp; omega⟩
            let S01 : ParitySystem n := (S ++ C₀) ++ C₁
            have hgetS : ∀ i : Fin S.length,
                S01[i.val]'(by simp [S01]; omega) = S[i.val] := fun i => by
              dsimp only [S01]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left i.isLt]
            have hget0 : ∀ i : Fin C₀.length,
                S01[S.length + i.val]'(by simp [S01]; omega) = C₀[i.val] := fun i => by
              dsimp only [S01]
              rw [List.getElem_append_left (by simp),
                List.getElem_append_right (Nat.le_add_right _ _)]
              simp
            have hget1 : ∀ i : Fin C₁.length,
                S01[S.length + C₀.length + i.val]'(by simp [S01]; omega) = C₁[i.val] := fun i => by
              dsimp only [S01]
              rw [List.getElem_append_right (by simp)]
              simp
            have hvec_sum :
                (∑ i : Fin S.length, cS i • vecZMod S[i.val].1) +
                (∑ i : Fin C₀.length, c0v i • vecZMod C₀[i.val].1) +
                (∑ i : Fin C₁.length, c1v i • vecZMod C₁[i.val].1) = 0 := by
              rw [sum_append_three S C₀ C₁] at hc_vec
              dsimp only [S01] at hgetS hget0 hget1
              convert hc_vec using 1
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
              · refine Finset.sum_congr rfl fun i _ => by rw [hgetS i]
              · refine Finset.sum_congr rfl fun i _ => by rw [hget0 i]
              · refine Finset.sum_congr rfl fun i _ => by rw [hget1 i]
            have hrhs_sum :
                (∑ i : Fin S.length, cS i * f2Bit S[i.val].2) +
                (∑ i : Fin C₀.length, c0v i * f2Bit C₀[i.val].2) +
                (∑ i : Fin C₁.length, c1v i * f2Bit C₁[i.val].2) ≠ 0 := by
              rw [sum_append_three S C₀ C₁] at hc_rhs
              dsimp only [S01] at hgetS hget0 hget1
              convert hc_rhs using 1
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
              · refine Finset.sum_congr rfl fun i _ => by rw [hgetS i]
              · refine Finset.sum_congr rfl fun i _ => by rw [hget0 i]
              · refine Finset.sum_congr rfl fun i _ => by rw [hget1 i]
            have hex_i0 : ∃ i₀ : Fin C₀.length, c0v i₀ ≠ 0 := by
              by_contra hno; push Not at hno
              have h0vec : (∑ i : Fin C₀.length, c0v i • vecZMod C₀[i.val].1) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hno i, zero_smul]
              have h0rhs : (∑ i : Fin C₀.length, c0v i * f2Bit C₀[i.val].2) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hno i, zero_mul]
              rw [h0vec, add_zero] at hvec_sum
              rw [h0rhs, add_zero] at hrhs_sum
              apply hrhs_sum
              have hdot :
                  ((∑ i : Fin S.length, cS i • vecZMod S[i.val].1) +
                   (∑ i : Fin C₁.length, c1v i • vecZMod C₁[i.val].1)) ⬝ᵥ vecZMod x₁ =
                  (∑ i : Fin S.length, cS i * f2Bit S[i.val].2) +
                  (∑ i : Fin C₁.length, c1v i * f2Bit C₁[i.val].2) := by
                rw [add_dotProduct, finset_sum_dotProduct, finset_sum_dotProduct]
                congr 1
                · refine Finset.sum_congr rfl fun i _ => by
                    rw [smul_dotProduct, smul_eq_mul,
                      (f2Dot_eq_iff _ _ _).mp (hx₁S _ (List.getElem_mem i.isLt))]
                · refine Finset.sum_congr rfl fun i _ => by
                    rw [smul_dotProduct, smul_eq_mul,
                      (f2Dot_eq_iff _ _ _).mp (hC₁sat _ (List.getElem_mem i.isLt))]
              rw [hvec_sum, zero_dotProduct] at hdot; exact hdot.symm
            obtain ⟨i₀, hi₀⟩ := hex_i0
            have hi₀1 : c0v i₀ = 1 := by
              generalize c0v i₀ = z at hi₀ ⊢; fin_cases z
              · exact absurd rfl hi₀
              · rfl
            let C₀' : ParitySystem n := C₀.eraseIdx i₀.val
            refine ⟨C₀', ?_, ?_, ?_⟩
            · rw [List.length_eraseIdx_of_lt i₀.isLt]; omega
            · intro e he; exact hC₀sat e (List.mem_of_mem_eraseIdx he)
            · intro y hyS' hyC₀'
              apply hC₀val y (fun e he => hyS' e (List.mem_append_left _ he))
              intro e he
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
              by_cases hji : j = i₀.val
              · have hS_eq : ∀ i : Fin S.length,
                    vecZMod S[i.val].1 ⬝ᵥ vecZMod y = vecZMod S[i.val].1 ⬝ᵥ vecZMod x :=
                  fun i => by
                    rw [(f2Dot_eq_iff _ _ _).mp (hyS' _ (List.mem_append_left _ (List.getElem_mem i.isLt))),
                      (f2Dot_eq_iff _ _ _).mp (hxS' _ (List.mem_append_left _ (List.getElem_mem i.isLt)))]
                have hC1_eq : ∀ i : Fin C₁.length,
                    vecZMod C₁[i.val].1 ⬝ᵥ vecZMod y = vecZMod C₁[i.val].1 ⬝ᵥ vecZMod x :=
                  fun i => by
                    have h1' := hfst i i.isLt
                    have hi_br : i.val < br.length := by omega
                    have hmem : br[i.val]'hi_br ∈ S ++ br :=
                      List.mem_append_right _ (List.getElem_mem hi_br)
                    have hyb := (f2Dot_eq_iff _ _ _).mp (hyS' _ hmem)
                    have hxb := (f2Dot_eq_iff _ _ _).mp (hxS' _ hmem)
                    rw [h1'] at hyb hxb; rw [hyb, hxb]
                have hC0_other : ∀ k : Fin C₀.length, k ≠ i₀ →
                    vecZMod C₀[k.val].1 ⬝ᵥ vecZMod y = vecZMod C₀[k.val].1 ⬝ᵥ vecZMod x := by
                  intro k hkne
                  have hmem' : C₀[k.val] ∈ C₀' := by
                    dsimp only [C₀']
                    by_cases hlt : k.val < i₀.val
                    · have hk' : k.val < (C₀.eraseIdx i₀.val).length := by
                        rw [List.length_eraseIdx_of_lt i₀.isLt]; omega
                      rw [← List.getElem_eraseIdx_of_lt hk' hlt]; exact List.getElem_mem hk'
                    · have hk' : k.val - 1 < (C₀.eraseIdx i₀.val).length := by
                        rw [List.length_eraseIdx_of_lt i₀.isLt]
                        have : k.val ≠ i₀.val := fun h => hkne (Fin.ext h); omega
                      have hget := List.getElem_eraseIdx_of_ge hk' (by omega)
                      have heq' : k.val - 1 + 1 = k.val := by
                        have : k.val ≠ i₀.val := fun h => hkne (Fin.ext h); omega
                      simp only [heq'] at hget
                      rw [← hget]; exact List.getElem_mem hk'
                  rw [(f2Dot_eq_iff _ _ _).mp (hyC₀' _ hmem'),
                    (f2Dot_eq_iff _ _ _).mp (hC₀sat _ (List.getElem_mem k.isLt))]
                have hdot0 :
                    ((∑ i : Fin S.length, cS i • vecZMod S[i.val].1) +
                     (∑ i : Fin C₀.length, c0v i • vecZMod C₀[i.val].1) +
                     (∑ i : Fin C₁.length, c1v i • vecZMod C₁[i.val].1)) ⬝ᵥ
                      (vecZMod y - vecZMod x) = 0 := by rw [hvec_sum, zero_dotProduct]
                rw [add_dotProduct, add_dotProduct, finset_sum_dotProduct,
                  finset_sum_dotProduct, finset_sum_dotProduct] at hdot0
                have hS0 : (∑ i : Fin S.length,
                    (cS i • vecZMod S[i.val].1) ⬝ᵥ (vecZMod y - vecZMod x)) = 0 :=
                  Finset.sum_eq_zero fun i _ => by
                    rw [smul_dotProduct, dotProduct_sub, hS_eq i, sub_self, smul_zero]
                have hC10 : (∑ i : Fin C₁.length,
                    (c1v i • vecZMod C₁[i.val].1) ⬝ᵥ (vecZMod y - vecZMod x)) = 0 :=
                  Finset.sum_eq_zero fun i _ => by
                    rw [smul_dotProduct, dotProduct_sub, hC1_eq i, sub_self, smul_zero]
                rw [hS0, hC10, zero_add, add_zero, Finset.sum_eq_single i₀] at hdot0
                · rw [hi₀1, one_smul, dotProduct_sub, sub_eq_zero] at hdot0
                  subst hji
                  exact (f2Dot_eq_iff _ _ _).mpr (hdot0.trans
                    ((f2Dot_eq_iff _ _ _).mp (hC₀sat _ (List.getElem_mem hj))))
                · intro k _ hkne
                  rw [smul_dotProduct, dotProduct_sub, hC0_other k hkne, sub_self, smul_zero]
                · intro h; exact absurd (Finset.mem_univ i₀) h
              · have hmem' : C₀[j] ∈ C₀' := by
                  dsimp only [C₀']
                  by_cases hlt : j < i₀.val
                  · have hk' : j < (C₀.eraseIdx i₀.val).length := by
                      rw [List.length_eraseIdx_of_lt i₀.isLt]; omega
                    rw [← List.getElem_eraseIdx_of_lt hk' hlt]; exact List.getElem_mem hk'
                  · have hk' : j - 1 < (C₀.eraseIdx i₀.val).length := by
                      rw [List.length_eraseIdx_of_lt i₀.isLt]; omega
                    have hget := List.getElem_eraseIdx_of_ge hk' (by omega)
                    have heq' : j - 1 + 1 = j := by omega
                    simp only [heq'] at hget
                    rw [← hget]; exact List.getElem_mem hk'
                exact hyC₀' _ hmem')
            (fun x hxS' hxt => by
              obtain ⟨C, hClen, hCsat, hCval⟩ :=
                h1 x (fun e he => hxS' e (List.mem_append_left _ he)) hxt
              exact ⟨C, hClen, hCsat, fun y hyS' hyC =>
                hCval y (fun e he => hyS' e (List.mem_append_left _ he)) hyC⟩)
        let branchSub : ParitySystem n → ParityDT n Bool := fun br =>
          if hlen : br.length = C₁.length then
            if hfst : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).1 = C₁[i].1 then
              if hmatch : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).2 = C₁[i].2 then
                .leaf true
              else
                Classical.choose (hrec br hlen hfst)
            else .leaf false
          else .leaf false
        have hbranch_pos : ∀ br (hlen : br.length = C₁.length)
            (hfst : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).1 = C₁[i].1),
            (∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).2 = C₁[i].2) →
            branchSub br = .leaf true := fun br hlen hfst hmatch => by
          dsimp only [branchSub]; split_ifs; rfl
        have hbranch_neg : ∀ br (hlen : br.length = C₁.length)
            (hfst : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).1 = C₁[i].1),
            (¬ ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).2 = C₁[i].2) →
            branchSub br = Classical.choose (hrec br hlen hfst) := fun br hlen hfst hnm => by
          dsimp only [branchSub]; split_ifs; rfl
        refine ⟨queryAllParities C₁ branchSub, ?_, ?_⟩
        · have hd := queryAllParities_depth_le C₁ branchSub (c0 * c1) fun br hlen hfst => by
            by_cases hmatch : ∀ i (hi : i < C₁.length), (br[i]'(hlen ▸ hi)).2 = C₁[i].2
            · rw [hbranch_pos br hlen hfst hmatch]; exact Nat.zero_le _
            · rw [hbranch_neg br hlen hfst hmatch]
              exact (Classical.choose_spec (hrec br hlen hfst)).1
          calc (queryAllParities C₁ branchSub).depth ≤ C₁.length + c0 * c1 := hd
            _ ≤ c1 + c0 * c1 := Nat.add_le_add_right hC₁len _
            _ = (c0 + 1) * c1 := by ring
        · intro x hxS
          rw [queryAllParities_eval]
          let br := C₁.map fun (e : ParityEq n) => (e.1, f2Dot e.1 x)
          have hbr_len : br.length = C₁.length := by simp [br]
          have hbr_fst : ∀ i (hi : i < C₁.length), (br[i]'(hbr_len ▸ hi)).1 = C₁[i].1 := by
            intro i hi; simp [br]
          have hx_br : (S ++ br).sat x := fun e he => by
            rcases List.mem_append.mp he with hS' | hbr'
            · exact hxS e hS'
            · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp hbr'; rfl
          change (branchSub br).eval x = f x
          by_cases hmatch : ∀ i (hi : i < C₁.length), (br[i]'(hbr_len ▸ hi)).2 = C₁[i].2
          · rw [hbranch_pos br hbr_len hbr_fst hmatch]
            have hxC₁ : C₁.sat x := fun e he => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
              have hm := hmatch i hi
              simpa [br] using hm
            exact (hC₁val x hxS hxC₁).symm
          · rw [hbranch_neg br hbr_len hbr_fst hmatch]
            exact (Classical.choose_spec (hrec br hbr_len hbr_fst)).2 x hx_br
      · push Not at hex1
        refine ⟨.leaf false, Nat.zero_le _, fun y hy => ?_⟩
        cases hfy : f y
        · rfl
        · exact absurd hfy (hex1 y hy)

/-- **Zhang–Shi (2010) Polar Parity-Certificate Bound (`afs24_zs10_pdtDepth_le_cert0_mul_cert1`):**
If `C_⊕⁰(f) ≤ c0` and `C_⊕¹(f) ≤ c1`, then `DT_⊕(f) ≤ c0 * c1`. -/
theorem afs24_zs10_pdtDepth_le_cert0_mul_cert1 {n c0 c1 : Nat} {f : Assignment n → Bool}
    (h0 : HasPolarParityCertBound f false c0) (h1 : HasPolarParityCertBound f true c1) :
    HasPDTDepth f (c0 * c1) := by
  obtain ⟨T, hd, heval⟩ := zs10_on_subspace f c1 c0 []
    (fun x _ hxf => by
      obtain ⟨C, hlen, hsat, hval⟩ := h0 x hxf
      exact ⟨C, hlen, hsat, fun y _ hy => (hval y hy).trans hxf⟩)
    (fun x _ hxt => by
      obtain ⟨C, hlen, hsat, hval⟩ := h1 x hxt
      exact ⟨C, hlen, hsat, fun y _ hy => (hval y hy).trans hxt⟩)
  exact ⟨T, hd, fun x => heval x (fun _ h => by cases h)⟩

/-- **Zhang–Shi (2010) Quadratic Bound (`afs24_zs10_pdtDepth_le_parityCert_sq`):**
`DT_⊕(f) ≤ C_⊕(f)²`. -/
theorem afs24_zs10_pdtDepth_le_parityCert_sq {n : Nat} (f : Assignment n → Bool) :
    pdtDepth f ≤ parityCert f ^ 2 := by
  have hb := (parityCert_le_iff f (parityCert f)).mp (Nat.le_refl _)
  rw [sq]
  exact pdtDepth_le (afs24_zs10_pdtDepth_le_cert0_mul_cert1
    (fun x _ => hb x) (fun x _ => hb x))

/-! ## Section 3: Blockwise Restrictions & Repaired Lemma 5.3 (Minimum Weight) -/

/-- Restrict `f : Assignment n → Bool` along block embedding `emb : Fin n' ↪ Fin n`, filling
unselected blocks with `g (fill i)`. -/
noncomputable def restrictFn {n n' m : Nat} (f : Assignment n → Bool) (g : Assignment m → Bool)
    (emb : Fin n' ↪ Fin n) (fill : Fin n → Assignment m) : Assignment n' → Bool := fun x' =>
  letI := Classical.dec
  f fun i => if h : ∃ i' : Fin n', emb i' = i then x' (Classical.choose h) else g (fill i)

/-- Extend a restricted blockwise assignment `z' : Assignment (n' * m)` to `Assignment (n * m)`
by placing `extractBlock z' i'` at block `emb i'` and `fill i` elsewhere. -/
noncomputable def blockExtend {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (z' : Assignment (n' * m)) : Assignment (n * m) :=
  letI := Classical.dec
  assembleBlocks fun i =>
    if h : ∃ i' : Fin n', emb i' = i then extractBlock z' (Classical.choose h) else fill i

/-- Project a blockwise assignment `z : Assignment (n * m)` onto the embedded blocks `emb`. -/
def restrictVec {n n' m : Nat} (emb : Fin n' ↪ Fin n) (z : Assignment (n * m)) :
    Assignment (n' * m) :=
  assembleBlocks fun i' => extractBlock z (emb i')

/-- `extractBlock` of `blockExtend` at `emb i'` recovers `extractBlock z' i'`. -/
theorem extractBlock_blockExtend_emb {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (z' : Assignment (n' * m)) (i' : Fin n') :
    extractBlock (blockExtend emb fill z') (emb i') = extractBlock z' i' := by
  classical
  dsimp only [blockExtend]
  rw [extractBlock_assembleBlocks]
  have hex : ∃ k : Fin n', emb k = emb i' := ⟨i', rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = i' := emb.injective (Classical.choose_spec hex)
  rw [hch]

/-- `extractBlock` of `blockExtend` outside `Set.range emb` recovers `fill i`. -/
theorem extractBlock_blockExtend_not_mem {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (z' : Assignment (n' * m)) {i : Fin n}
    (hi : ¬ ∃ i' : Fin n', emb i' = i) :
    extractBlock (blockExtend emb fill z') i = fill i := by
  classical
  dsimp only [blockExtend]
  rw [extractBlock_assembleBlocks]
  simp [hi]

/-- Exact blockwise composition commutation: `(f|_σ) ⋄ g = (f ⋄ g)|_σ`. -/
theorem blockCompose_restrictFn {n n' m : Nat} (f : Assignment n → Bool) (g : Assignment m → Bool)
    (emb : Fin n' ↪ Fin n) (fill : Fin n → Assignment m) (z' : Assignment (n' * m)) :
    blockCompose (restrictFn f g emb fill) g z' = blockCompose f g (blockExtend emb fill z') := by
  classical
  dsimp only [blockCompose, restrictFn]
  congr 1; funext i
  dsimp only [applyGadgetVec]
  by_cases h : ∃ i' : Fin n', emb i' = i
  · simp only [h, ↓reduceDIte]
    set i' := Classical.choose h
    have hi' : emb i' = i := Classical.choose_spec h
    have hblk : extractBlock (blockExtend emb fill z') i = extractBlock z' i' := by
      rw [← hi', extractBlock_blockExtend_emb]
    rw [hblk]
  · simp only [h, ↓reduceDIte]
    rw [extractBlock_blockExtend_not_mem emb fill z' h]

/-- Extending `restrictVec emb z` with `fill := extractBlock z` recovers `z` identically. -/
theorem blockExtend_restrictVec {n n' m : Nat} (emb : Fin n' ↪ Fin n) (z : Assignment (n * m)) :
    blockExtend emb (extractBlock z) (restrictVec emb z) = z := by
  classical
  dsimp only [blockExtend, restrictVec]
  conv_rhs => rw [← assembleBlocks_extractBlock z]
  congr 1; funext i
  by_cases h : ∃ i' : Fin n', emb i' = i
  · simp only [h, ↓reduceDIte]
    rw [extractBlock_assembleBlocks, Classical.choose_spec h]
  · simp only [h, ↓reduceDIte]

/-- Composition of `restrictVec` along composed embeddings. -/
theorem restrictVec_trans {n n₁ n₂ m : Nat} (e₂ : Fin n₂ ↪ Fin n₁) (e₁ : Fin n₁ ↪ Fin n)
    (z : Assignment (n * m)) :
    restrictVec e₂ (restrictVec e₁ z) = restrictVec (e₂.trans e₁) z := by
  dsimp only [restrictVec]
  congr 1; funext i
  rw [extractBlock_assembleBlocks]; rfl

/-- Composition of `restrictFn` along composed embeddings when filling with `extractBlock z`. -/
theorem restrictFn_trans {n n₁ n₂ m : Nat} (f : Assignment n → Bool) (g : Assignment m → Bool)
    (e₂ : Fin n₂ ↪ Fin n₁) (e₁ : Fin n₁ ↪ Fin n) (z : Assignment (n * m)) :
    restrictFn (restrictFn f g e₁ (extractBlock z)) g e₂ (extractBlock (restrictVec e₁ z)) =
      restrictFn f g (e₂.trans e₁) (extractBlock z) := by
  classical
  funext x
  dsimp only [restrictFn]
  congr 1; funext i
  by_cases h1 : ∃ i₁ : Fin n₁, e₁ i₁ = i
  · simp only [h1, ↓reduceDIte]
    set i₁ := Classical.choose h1
    have hi₁ : e₁ i₁ = i := Classical.choose_spec h1
    by_cases h2 : ∃ i₂ : Fin n₂, e₂ i₂ = i₁
    · have h12 : ∃ i₂ : Fin n₂, (e₂.trans e₁) i₂ = i :=
        ⟨Classical.choose h2, by dsimp [Function.Embedding.trans]; rw [Classical.choose_spec h2, hi₁]⟩
      simp only [h2, h12, ↓reduceDIte]
      have hch : Classical.choose h2 = Classical.choose h12 := by
        apply e₂.injective; apply e₁.injective
        rw [Classical.choose_spec h2, hi₁]
        exact (Classical.choose_spec h12).symm
      rw [hch]
    · have h12 : ¬ ∃ i₂ : Fin n₂, (e₂.trans e₁) i₂ = i := by
        rintro ⟨i₂, hi₂⟩
        apply h2; refine ⟨i₂, e₁.injective ?_⟩
        exact hi₂.trans hi₁.symm
      simp only [h2, h12, ↓reduceDIte]
      dsimp only [restrictVec]
      rw [extractBlock_assembleBlocks, hi₁]
  · have h12 : ¬ ∃ i₂ : Fin n₂, (e₂.trans e₁) i₂ = i := fun ⟨i₂, hi₂⟩ => h1 ⟨e₂ i₂, hi₂⟩
    simp only [h1, h12, ↓reduceDIte]

/-- Restrict a single parity equation along block embedding `emb` and outside fill `fill`. -/
noncomputable def restrictEq {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (e : ParityEq (n * m)) : ParityEq (n' * m) :=
  (restrictVec emb e.1, xor e.2 (f2Dot e.1 (blockExtend emb fill (vecZero (n' * m)))))

/-- Restrict a `ParitySystem (n * m)` to `ParitySystem (n' * m)`. -/
noncomputable def restrictSystem {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (S : ParitySystem (n * m)) : ParitySystem (n' * m) :=
  S.map (restrictEq emb fill)

/-- Inner-product splitting for `blockExtend emb fill z'`. -/
theorem f2Dot_blockExtend {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (a : Assignment (n * m)) (z' : Assignment (n' * m)) :
    f2Dot a (blockExtend emb fill z') =
      xor (f2Dot (restrictVec emb a) z') (f2Dot a (blockExtend emb fill (vecZero (n' * m)))) := by
  classical
  have hxor : blockExtend emb fill z' =
      vecXor (blockExtend emb (fun _ => vecZero m) z') (blockExtend emb fill (vecZero (n' * m))) := by
    funext v
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n m).surjective v
    change extractBlock (blockExtend emb fill z') i j =
      xor (extractBlock (blockExtend emb (fun _ => vecZero m) z') i j)
          (extractBlock (blockExtend emb fill (vecZero (n' * m))) i j)
    by_cases h : ∃ i' : Fin n', emb i' = i
    · obtain ⟨i', rfl⟩ := h
      rw [extractBlock_blockExtend_emb, extractBlock_blockExtend_emb, extractBlock_blockExtend_emb]
      simp [extractBlock, vecZero]
    · rw [extractBlock_blockExtend_not_mem _ _ _ h, extractBlock_blockExtend_not_mem _ _ _ h,
        extractBlock_blockExtend_not_mem _ _ _ h]
      simp [vecZero]
  rw [hxor, f2Dot_xor_right]
  congr 1
  apply f2Bit_injective
  rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl]
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp (blockEquiv n m), ← Equiv.sum_comp (blockEquiv n' m)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [blockEquiv, Equiv.coe_fn_mk]
  have hzero_out : ∀ i : Fin n, (¬ ∃ i' : Fin n', emb i' = i) →
      (∑ j : Fin m, vecZMod a (blockIdx m i j) *
        vecZMod (blockExtend emb (fun _ => vecZero m) z') (blockIdx m i j)) = 0 := fun i hi =>
    Finset.sum_eq_zero fun j _ => by
      have h0 : blockExtend emb (fun _ => vecZero m) z' (blockIdx m i j) = false := by
        change extractBlock (blockExtend emb (fun _ => vecZero m) z') i j = false
        rw [extractBlock_blockExtend_not_mem _ _ _ hi]; rfl
      simp [vecZMod, h0]
  have hsum_img :
      (∑ i : Fin n, ∑ j : Fin m, vecZMod a (blockIdx m i j) *
        vecZMod (blockExtend emb (fun _ => vecZero m) z') (blockIdx m i j)) =
      ∑ i ∈ Finset.univ.image emb, ∑ j : Fin m, vecZMod a (blockIdx m i j) *
        vecZMod (blockExtend emb (fun _ => vecZero m) z') (blockIdx m i j) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hnot
    exact hzero_out i fun ⟨i', hi'⟩ => hnot (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi'⟩)
  rw [hsum_img, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : restrictVec emb a (blockIdx m i' j) = a (blockIdx m (emb i') j) := by
    change extractBlock (restrictVec emb a) i' j = a (blockIdx m (emb i') j)
    dsimp only [restrictVec]; rw [extractBlock_assembleBlocks]; rfl
  have h2 : blockExtend emb (fun _ => vecZero m) z' (blockIdx m (emb i') j) = z' (blockIdx m i' j) := by
    change extractBlock (blockExtend emb (fun _ => vecZero m) z') (emb i') j = _
    rw [extractBlock_blockExtend_emb]; rfl
  dsimp only [vecZMod]; rw [h1, h2]

/-- Exact satisfaction correspondence for `restrictSystem`. -/
theorem restrictSystem_sat_iff {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (fill : Fin n → Assignment m) (S : ParitySystem (n * m)) (z' : Assignment (n' * m)) :
    (restrictSystem emb fill S).sat z' ↔ S.sat (blockExtend emb fill z') := by
  constructor
  · intro h e he
    have h1 := h (restrictEq emb fill e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    dsimp only [restrictEq] at h1
    rw [f2Dot_blockExtend, h1]
    cases e.2 <;> cases f2Dot e.1 (blockExtend emb fill (vecZero (n' * m))) <;> rfl
  · intro h e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    have h1 := h e he
    dsimp only [restrictEq]
    rw [f2Dot_blockExtend] at h1
    rw [← h1]
    cases f2Dot (restrictVec emb e.1) z' <;>
      cases f2Dot e.1 (blockExtend emb fill (vecZero (n' * m))) <;> rfl

/-- Certificate complexity drops by at most `n - n'` under blockwise restriction `restrictFn`. -/
theorem certAt_le_certAt_restrictFn_add {n n' m : Nat} (f : Assignment n → Bool)
    (g : Assignment m → Bool) (emb : Fin n' ↪ Fin n) (z : Assignment (n * m)) :
    certAt f (applyGadgetVec g z) ≤
      certAt (restrictFn f g emb (extractBlock z)) (applyGadgetVec g (restrictVec emb z)) +
        (n - n') := by
  classical
  let f' := restrictFn f g emb (extractBlock z)
  let x := applyGadgetVec g z
  let x' := applyGadgetVec g (restrictVec emb z)
  have hx'_eq : ∀ i' : Fin n', x' i' = x (emb i') := fun i' => by
    dsimp only [x', x, applyGadgetVec, restrictVec]; rw [extractBlock_assembleBlocks]
  obtain ⟨I', hI'cert, hI'card⟩ := exists_cert_card_eq_certAt f' x'
  let fixed : Finset (Fin n) := Finset.univ \ Finset.univ.image emb
  let I : Finset (Fin n) := I'.image emb ∪ fixed
  have hIcert : IsCertificate f x I := by
    intro y hy
    let y' : Assignment n' := fun i' => y (emb i')
    have hy' : ∀ i' ∈ I', y' i' = x' i' := fun i' hi' => by
      rw [hx'_eq i']
      exact hy (emb i') (Finset.mem_union_left _ (Finset.mem_image_of_mem emb hi'))
    have hfy' : f' y' = f' x' := hI'cert y' hy'
    have hfy_eq : f' y' = f y := by
      dsimp only [f', restrictFn]; congr 1; funext i
      split_ifs with h
      · dsimp only [y']; rw [Classical.choose_spec h]
      · have hmem : i ∈ fixed := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi => by
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hi; exact h ⟨i', hi'⟩⟩
        exact (hy i (Finset.mem_union_right _ hmem)).symm
    have hfx_eq : f' x' = f x := by
      dsimp only [f', restrictFn]; congr 1; funext i
      split_ifs with h
      · rw [hx'_eq, Classical.choose_spec h]
      · rfl
    rw [← hfy_eq, ← hfx_eq]; exact hfy'
  have hfixed_card : fixed.card = n - n' := by
    dsimp only [fixed]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have hcard : I.card ≤ I'.card + (n - n') := by
    calc I.card ≤ (I'.image emb).card + fixed.card := Finset.card_union_le _ _
      _ = I'.card + (n - n') := by rw [Finset.card_image_of_injective _ emb.injective, hfixed_card]
  exact (certAt_le_of_isCertificate hIcert).trans (hcard.trans (Nat.add_le_add_right hI'card _))

/-- Linear coordinate-projection map corresponding to `restrictVec emb` over `ZMod 2`. -/
private def restrictLin {n n' m : Nat} (emb : Fin n' ↪ Fin n) :
    (Fin (n * m) → ZMod 2) →ₗ[ZMod 2] (Fin (n' * m) → ZMod 2) where
  toFun v u := v (blockIdx m (emb ((blockEquiv n' m).symm u).1) ((blockEquiv n' m).symm u).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictLin_vecZMod {n n' m : Nat} (emb : Fin n' ↪ Fin n)
    (a : Assignment (n * m)) :
    restrictLin emb (vecZMod a) = vecZMod (restrictVec emb a) := by
  funext u
  dsimp only [restrictLin, restrictVec, assembleBlocks, extractBlock, vecZMod]
  rfl

/-- **Repaired Lemma 5.3 (`afs24_lemma5_3_min_weight`):** Given a parity certificate `S` of
`blockCompose f g` at `z` of length `≤ k` and parameter `K`, there exists a blockwise restriction
`emb : Fin n' ↪ Fin n` fixing at most `(k - k') * (K - 1)` blocks (`k' ≤ k`) such that the
restricted function `(f|_σ) ⋄ g` has a parity certificate `S'` of length `k'` at `z|_σ` with
minimum weight at least `K`. -/
theorem afs24_lemma5_3_min_weight {n m k K : Nat} {f : Assignment n → Bool}
    {g : Assignment m → Bool} {z : Assignment (n * m)} {S : ParitySystem (n * m)}
    (hSlen : S.length ≤ k) (hScert : IsParityCert (blockCompose f g) z S) :
    ∃ (n' k' : Nat) (emb : Fin n' ↪ Fin n) (S' : ParitySystem (n' * m)),
      n' ≤ n ∧ k' ≤ k ∧ n - n' ≤ (k - k') * (K - 1) ∧ S'.length = k' ∧
      IsParityCert (blockCompose (restrictFn f g emb (extractBlock z)) g)
        (restrictVec emb z) S' ∧
      HasMinWeightGE S' K := by
  classical
  -- Induct on an upper bound `r` on `S.rank`.
  suffices hmain : ∀ (r n : Nat) (f : Assignment n → Bool) (z : Assignment (n * m))
      (S : ParitySystem (n * m)), S.rank ≤ r → IsParityCert (blockCompose f g) z S →
      ∃ (n' k' : Nat) (emb : Fin n' ↪ Fin n) (S' : ParitySystem (n' * m)),
        n' ≤ n ∧ k' ≤ r ∧ n - n' ≤ (r - k') * (K - 1) ∧ S'.length = k' ∧
        IsParityCert (blockCompose (restrictFn f g emb (extractBlock z)) g)
          (restrictVec emb z) S' ∧
        HasMinWeightGE S' K by
    exact hmain k n f z S (S.rank_le_length.trans hSlen) hScert
  intro r
  induction r with
  | zero =>
      intro n f z S hrank hcert
      obtain ⟨B, hBlen, hBspan, hBsat⟩ := S.exists_equiv_basis hcert.1
      have hB0 : B.length = 0 := by omega
      have hBnil : B = [] := List.eq_nil_of_length_eq_zero hB0
      refine ⟨n, 0, Function.Embedding.refl _, [], Nat.le_refl _, Nat.le_refl _, by simp, rfl, ?_, ?_⟩
      · have hrf : restrictFn f g (Function.Embedding.refl _) (extractBlock z) = f := by
          funext x; dsimp only [restrictFn]
          congr 1; funext i
          have hex : ∃ i' : Fin n, i' = i := ⟨i, rfl⟩
          simp only [Function.Embedding.refl_apply, hex, ↓reduceDIte, Classical.choose_spec hex]
        rw [hrf]
        refine ⟨(fun _ h => by cases h), fun y _ => ?_⟩
        have hyS : S.sat y := (hBsat y).mp (by rw [hBnil]; intro _ h; cases h)
        have hz_eq : restrictVec (Function.Embedding.refl _) z = z := by
          dsimp only [restrictVec]; exact assembleBlocks_extractBlock z
        rw [hz_eq]; exact hcert.2 y hyS
      · intro v hv hne
        have hbot : rowSpan ([] : ParitySystem (n * m)) = ⊥ := by
          dsimp only [rowSpan]; simp
        rw [hbot, Submodule.mem_bot] at hv; exact absurd hv hne
  | succ r ih =>
      intro n f z S hrank hcert
      obtain ⟨B, hBlen, hBspan, hBsat⟩ := S.exists_equiv_basis hcert.1
      by_cases hmin : HasMinWeightGE B K
      · refine ⟨n, B.length, Function.Embedding.refl _, B, Nat.le_refl _, by omega, by simp, rfl,
          ?_, hmin⟩
        have hrf : restrictFn f g (Function.Embedding.refl _) (extractBlock z) = f := by
          funext x; dsimp only [restrictFn]; congr 1; funext i
          have hex : ∃ i' : Fin n, i' = i := ⟨i, rfl⟩
          simp only [Function.Embedding.refl_apply, hex, ↓reduceDIte, Classical.choose_spec hex]
        have hrv : restrictVec (Function.Embedding.refl _) z = z := by
          dsimp only [restrictVec]; exact assembleBlocks_extractBlock z
        rw [hrf, hrv]
        exact ⟨(hBsat z).mpr hcert.1, fun y hy => hcert.2 y ((hBsat y).mp hy)⟩
      · unfold HasMinWeightGE at hmin; push Not at hmin
        obtain ⟨v, hv_mem, hv_ne, hv_wt⟩ := hmin
        -- `T` is the set of blocks touched by `v`, with `T.card ≤ hammingWeight v ≤ K - 1`.
        let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
          ∃ j : Fin m, v (blockIdx m i j) ≠ 0
        have hT_le : T.card ≤ K - 1 := by
          have hT_wt : T.card ≤ hammingWeight v := by
            let pick : Fin n → Fin (n * m) := fun i =>
              if h : ∃ j : Fin m, v (blockIdx m i j) ≠ 0 then
                blockIdx m i (Classical.choose h)
              else ⟨0, by
                have hpos : 0 < hammingWeight v := by
                  have hnz : hammingWeight v ≠ 0 := fun h0 => hv_ne ((hammingWeight_eq_zero_iff v).mp h0)
                  omega
                have hne' : (Finset.univ.filter fun u : Fin (n * m) => v u ≠ 0).Nonempty :=
                  Finset.card_pos.mp hpos
                obtain ⟨u, _⟩ := hne'; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
            have hinj : Set.InjOn pick T := fun i₁ hi₁ i₂ hi₂ heq => by
              have h1 : ∃ j : Fin m, v (blockIdx m i₁ j) ≠ 0 := (Finset.mem_filter.mp hi₁).2
              have h2 : ∃ j : Fin m, v (blockIdx m i₂ j) ≠ 0 := (Finset.mem_filter.mp hi₂).2
              dsimp only [pick] at heq; simp only [h1, h2, ↓reduceDIte] at heq
              exact (blockIdx_injective heq).1
            calc T.card = (T.image pick).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ hammingWeight v := Finset.card_le_card fun u hu => by
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
                  have h1 : ∃ j : Fin m, v (blockIdx m i j) ≠ 0 := (Finset.mem_filter.mp hi).2
                  dsimp only [pick]; simp only [h1, ↓reduceDIte]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec h1⟩
          omega
        let U : Finset (Fin n) := Finset.univ \ T
        let n₁ := U.card
        let eU_eq : Fin n₁ ≃ U := (Fintype.equivFinOfCardEq (by simp [n₁])).symm
        let eU : Fin n₁ ↪ Fin n := ⟨fun i => (eU_eq i).1, fun a b h => eU_eq.injective (Subtype.ext h)⟩
        have hn₁_le : n₁ ≤ n := by
          have := Finset.card_le_univ U; simpa [n₁] using this
        have hdiff_n₁ : n - n₁ = T.card := by
          have h1 : U.card = n - T.card := by
            dsimp only [U]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Fintype.card_fin]
          have hT_n : T.card ≤ n := by simpa using Finset.card_le_univ T
          dsimp only [n₁]; omega
        let B₁ := restrictSystem eU (extractBlock z) B
        let f₁ := restrictFn f g eU (extractBlock z)
        let z₁ := restrictVec eU z
        have hB₁_cert : IsParityCert (blockCompose f₁ g) z₁ B₁ := by
          refine ⟨(restrictSystem_sat_iff eU (extractBlock z) B z₁).mpr
              (by rw [blockExtend_restrictVec]; exact (hBsat z).mpr hcert.1), fun y₁ hy₁ => ?_⟩
          rw [blockCompose_restrictFn, blockCompose_restrictFn, blockExtend_restrictVec]
          exact hcert.2 _ ((hBsat _).mp ((restrictSystem_sat_iff eU (extractBlock z) B y₁).mp hy₁))
        -- Show `B₁.rank ≤ r` via rank-nullity on `restrictLin eU` restricted to `rowSpan B`.
        have hB₁_span : rowSpan B₁ = (rowSpan B).map (restrictLin eU) := by
          apply le_antisymm
          · refine Submodule.span_le.mpr ?_
            rintro w ⟨i, rfl⟩
            have hi : i.val < B.length := by simpa [B₁, restrictSystem] using i.isLt
            have hget : (B₁[i.val]).1 = restrictVec eU (B[i.val]'hi).1 := by
              simp [B₁, restrictSystem, restrictEq]
            dsimp only
            rw [hget, ← restrictLin_vecZMod]
            exact ⟨vecZMod (B[i.val]'hi).1, mem_rowSpan_of_mem (List.getElem_mem hi), rfl⟩
          · rintro _ ⟨w, hw, rfl⟩
            obtain ⟨c, rfl⟩ := (mem_rowSpan_iff_exists_comb B w).mp hw
            rw [map_sum]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [map_smul, restrictLin_vecZMod]
            refine Submodule.smul_mem _ _ ?_
            have hmem : restrictEq eU (extractBlock z) B[i.val] ∈ B₁ :=
              List.mem_map.mpr ⟨B[i.val], List.getElem_mem i.isLt, rfl⟩
            exact mem_rowSpan_of_mem hmem
        have hv_ker : restrictLin eU v = 0 := by
          funext u
          dsimp only [restrictLin]
          -- `eU i₁ ∈ U = univ \ T`, so `v` vanishes on block `eU i₁`.
          have hmemU : eU ((blockEquiv n₁ m).symm u).1 ∈ U := (eU_eq _).2
          have hnotT : eU ((blockEquiv n₁ m).symm u).1 ∉ T := (Finset.mem_sdiff.mp hmemU).2
          by_contra hne
          exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hne⟩)
        let φ : rowSpan B →ₗ[ZMod 2] (Fin (n₁ * m) → ZMod 2) :=
          (restrictLin eU).domRestrict (rowSpan B)
        have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
          have hne_bot : LinearMap.ker φ ≠ ⊥ := by
            intro hbot
            have hmem : (⟨v, hv_mem⟩ : rowSpan B) ∈ LinearMap.ker φ := hv_ker
            rw [hbot, Submodule.mem_bot] at hmem
            exact hv_ne (congrArg Subtype.val hmem)
          exact Nat.pos_of_ne_zero fun h0 =>
            hne_bot ((Submodule.finrank_eq_zero).mp h0)
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrange_eq : LinearMap.range φ = rowSpan B₁ := by
          rw [hB₁_span]; ext w; simp [φ]
        have hB₁_rank : B₁.rank ≤ r := by
          dsimp only [ParitySystem.rank]
          rw [← hrange_eq]
          have hBr : Module.finrank (ZMod 2) (rowSpan B) = S.rank := by rw [hBspan]; rfl
          omega
        obtain ⟨n', k', emb₂, S', hn'le, hk'le, hdrop, hS'len, hS'cert, hS'min⟩ :=
          ih n₁ f₁ z₁ B₁ hB₁_rank hB₁_cert
        refine ⟨n', k', emb₂.trans eU, S', hn'le.trans hn₁_le, by omega, ?_, hS'len, ?_, hS'min⟩
        · have hstep : (r - k') * (K - 1) + (K - 1) = (r + 1 - k') * (K - 1) := by
            have : r + 1 - k' = (r - k') + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        · rw [← restrictFn_trans f g emb₂ eU z, ← restrictVec_trans emb₂ eU z]
          exact hS'cert

/-- Corollary of Lemma 5.3: if `k * K < certAt f (applyGadgetVec g z)`, the restricted
certificate complexity remains strictly greater than `k' * K`. -/
theorem afs24_lemma5_3_certAt_gt {n m k K : Nat} {f : Assignment n → Bool}
    {g : Assignment m → Bool} {z : Assignment (n * m)} {S : ParitySystem (n * m)}
    (hSlen : S.length ≤ k) (hScert : IsParityCert (blockCompose f g) z S)
    (hgt : k * K < certAt f (applyGadgetVec g z)) :
    ∃ (n' k' : Nat) (emb : Fin n' ↪ Fin n) (S' : ParitySystem (n' * m)),
      n' ≤ n ∧ k' ≤ k ∧ S'.length = k' ∧
      IsParityCert (blockCompose (restrictFn f g emb (extractBlock z)) g)
        (restrictVec emb z) S' ∧
      HasMinWeightGE S' K ∧
      k' * K < certAt (restrictFn f g emb (extractBlock z))
        (applyGadgetVec g (restrictVec emb z)) := by
  obtain ⟨n', k', emb, S', hn'le, hk'le, hdrop, hS'len, hS'cert, hS'min⟩ :=
    afs24_lemma5_3_min_weight hSlen hScert
  refine ⟨n', k', emb, S', hn'le, hk'le, hS'len, hS'cert, hS'min, ?_⟩
  have hcert_drop := certAt_le_certAt_restrictFn_add f g emb z
  have hle : (k - k') * (K - 1) ≤ (k - k') * K := Nat.mul_le_mul_left _ (Nat.sub_le K 1)
  have hmul : k' * K + (k - k') * K = k * K := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hk'le]
  omega

/-! ## Section 4: `AND/OR` Gadgets, Triangular Elimination, Theorem 5.11, & Appendix A (`[CMSS22]`) -/

/-- An affine map `A : 𝔽₂^p → 𝔽₂^m` sending `z` to `(⟨lin j, z⟩ ⊕ bias j)_{j < m}`. -/
structure AffineMap (p m : Nat) where
  -- Linear part for each output coordinate `j : Fin m`.
  lin : Fin m → Assignment p
  -- Constant bias bit for each output coordinate `j : Fin m`.
  bias : Fin m → Bool

/-- Evaluate an `AffineMap p m` on `z : Assignment p`. -/
def AffineMap.eval {p m : Nat} (A : AffineMap p m) (z : Assignment p) : Assignment m :=
  fun j => xor (f2Dot (A.lin j) z) (A.bias j)

/-- `g` affine projects to `h` (`h ≤_aff g`) if `h(z) = g(A(z))` for some `A : AffineMap p m`. -/
def AffineProjTo {m p : Nat} (g : Assignment m → Bool) (h : Assignment p → Bool) : Prop :=
  ∃ A : AffineMap p m, ∀ z : Assignment p, g (A.eval z) = h z

/-- Section 5.4: A gadget `g` is `AND/OR` if it affine projects to both binary `AND` and `OR`. -/
def IsAndOrGadget {m : Nat} (g : Assignment m → Bool) : Prop :=
  AffineProjTo g and2Gadget ∧ AffineProjTo g or2Gadget

/-- Section 5.4 Example 1: `g(x, y, z) = x ∨ (y ∧ z)` is an `AND/OR` gadget. -/
theorem afs24_sec5_4_example_xOrYAndZ_isAndOr : IsAndOrGadget xOrYAndZ := by
  constructor
  · refine ⟨⟨fun j => if j.val = 0 then vecZero 2 else if j.val = 1 then vecUnit 2 ⟨0, by decide⟩
      else vecUnit 2 ⟨1, by decide⟩, fun _ => false⟩, fun z => ?_⟩
    dsimp only [xOrYAndZ, and2Gadget, AffineMap.eval]
    simp only [↓reduceIte, Nat.reduceEqDiff, f2Dot_zero_left, f2Dot_unit_left]
    cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> decide
  · refine ⟨⟨fun j => if j.val = 0 then vecUnit 2 ⟨0, by decide⟩
      else if j.val = 1 then vecUnit 2 ⟨1, by decide⟩ else vecZero 2,
      fun j => decide (j.val = 2)⟩, fun z => ?_⟩
    dsimp only [xOrYAndZ, or2Gadget, AffineMap.eval]
    simp only [↓reduceIte, Nat.reduceEqDiff, f2Dot_zero_left, f2Dot_unit_left]
    cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> decide

/-- Section 5.4 Example 2 gadget `[x + y + z = 1]` on `Assignment 3`. -/
def exactOneOfThree : Assignment 3 → Bool := fun w =>
  decide ((if w ⟨0, by decide⟩ then 1 else 0) + (if w ⟨1, by decide⟩ then 1 else 0) +
    (if w ⟨2, by decide⟩ then 1 else 0) = 1)

/-- Section 5.4 Example 2: `[x + y + z = 1]` is an `AND/OR` gadget via
`g(1, ¬a, ¬b) = a ∧ b` and `g(¬a, ¬b, ¬(a ⊕ b)) = a ∨ b`. -/
theorem afs24_sec5_4_example_exactOne_isAndOr : IsAndOrGadget exactOneOfThree := by
  constructor
  · refine ⟨⟨fun j => if j.val = 0 then vecZero 2 else if j.val = 1 then vecUnit 2 ⟨0, by decide⟩
      else vecUnit 2 ⟨1, by decide⟩, fun _ => true⟩, fun z => ?_⟩
    dsimp only [exactOneOfThree, and2Gadget, AffineMap.eval]
    simp only [↓reduceIte, Nat.reduceEqDiff, f2Dot_zero_left, f2Dot_unit_left]
    cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> decide
  · refine ⟨⟨fun j => if j.val = 0 then vecUnit 2 ⟨0, by decide⟩
      else if j.val = 1 then vecUnit 2 ⟨1, by decide⟩ else fun _ => true,
      fun _ => true⟩, fun z => ?_⟩
    have hxor : f2Dot (fun _ : Fin 2 => true) z = xor (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) := by
      have h1 : (fun _ : Fin 2 => true) = vecXor (vecUnit 2 ⟨0, by decide⟩) (vecUnit 2 ⟨1, by decide⟩) := by
        funext i; fin_cases i <;> decide
      rw [h1, f2Dot_xor_left, f2Dot_unit_left, f2Dot_unit_left]
    dsimp only [exactOneOfThree, or2Gadget, AffineMap.eval]
    simp only [↓reduceIte, Nat.reduceEqDiff, hxor, f2Dot_unit_left]
    cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> decide

/-- Pull back a parity query vector `a : Assignment (n * m)` through blockwise affine maps
`A : Fin n → AffineMap p m`, producing `(a', bias')` such that
`f2Dot a (assembleBlocks fun i => (A i).eval (extractBlock z i)) = xor (f2Dot a' z) bias'`. -/
def pullBackParity {n p m : Nat} (A : Fin n → AffineMap p m) (a : Assignment (n * m)) :
    Assignment (n * p) × Bool :=
  (assembleBlocks fun i => zmodToVec (∑ j : Fin m, vecZMod a (blockIdx m i j) • vecZMod ((A i).lin j)),
   f2Dot a (assembleBlocks fun i => (A i).bias))

/-- Exact evaluation identity for `pullBackParity`. -/
theorem pullBackParity_eval {n p m : Nat} (A : Fin n → AffineMap p m)
    (a : Assignment (n * m)) (z : Assignment (n * p)) :
    f2Dot a (assembleBlocks fun i => (A i).eval (extractBlock z i)) =
      xor (f2Dot (pullBackParity A a).1 z) (pullBackParity A a).2 := by
  have hsplit : (assembleBlocks fun i => (A i).eval (extractBlock z i)) =
      vecXor (assembleBlocks fun i => fun j => f2Dot ((A i).lin j) (extractBlock z i))
             (assembleBlocks fun i => (A i).bias) := by
    funext v
    obtain ⟨q, rfl⟩ := (blockEquiv n m).surjective v
    change extractBlock (assembleBlocks fun i => (A i).eval (extractBlock z i)) q.1 q.2 =
      xor (extractBlock (assembleBlocks fun i => fun j => f2Dot ((A i).lin j) (extractBlock z i)) q.1 q.2)
          (extractBlock (assembleBlocks fun i => (A i).bias) q.1 q.2)
    rw [extractBlock_assembleBlocks, extractBlock_assembleBlocks, extractBlock_assembleBlocks]; rfl
  rw [hsplit, f2Dot_xor_right]
  congr 1
  apply f2Bit_injective
  rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl]
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp (blockEquiv n m), ← Equiv.sum_comp (blockEquiv n p)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : (∑ j : Fin m, vecZMod a (blockIdx m i j) *
      vecZMod (assembleBlocks fun i' => fun j' => f2Dot ((A i').lin j') (extractBlock z i'))
        (blockIdx m i j)) =
      ∑ j : Fin m, vecZMod a (blockIdx m i j) *
        (vecZMod ((A i).lin j) ⬝ᵥ vecZMod (extractBlock z i)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : (assembleBlocks fun i' => fun j' => f2Dot ((A i').lin j') (extractBlock z i'))
        (blockIdx m i j) = f2Dot ((A i).lin j) (extractBlock z i) :=
      congrFun (extractBlock_assembleBlocks (fun i' j' => f2Dot ((A i').lin j') (extractBlock z i')) i) j
    have hbit : vecZMod (assembleBlocks fun i' => fun j' => f2Dot ((A i').lin j') (extractBlock z i'))
        (blockIdx m i j) = f2Bit (f2Dot ((A i).lin j) (extractBlock z i)) := by
      dsimp only [vecZMod, f2Bit]; rw [hev]
    rw [hbit, ← (f2Dot_eq_iff _ _ _).mp rfl]
  have hR : (∑ k : Fin p, vecZMod (pullBackParity A a).1 (blockIdx p i k) *
      vecZMod z (blockIdx p i k)) =
      (∑ j : Fin m, vecZMod a (blockIdx m i j) • vecZMod ((A i).lin j)) ⬝ᵥ
        vecZMod (extractBlock z i) := by
    dsimp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (pullBackParity A a).1 (blockIdx p i k) =
        zmodToVec (∑ j : Fin m, vecZMod a (blockIdx m i j) • vecZMod ((A i).lin j)) k := by
      change extractBlock (pullBackParity A a).1 i k = _
      dsimp only [pullBackParity]; rw [extractBlock_assembleBlocks]
    have h2 : vecZMod (pullBackParity A a).1 (blockIdx p i k) =
        (∑ j : Fin m, vecZMod a (blockIdx m i j) • vecZMod ((A i).lin j)) k := by
      have hz := congrFun (vecZMod_zmodToVec
        (∑ j : Fin m, vecZMod a (blockIdx m i j) • vecZMod ((A i).lin j))) k
      dsimp only [vecZMod] at hz ⊢; rw [h1]; exact hz
    rw [h2]; rfl
  simp only [blockEquiv, Equiv.coe_fn_mk]
  rw [hL, hR, finset_sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul]

/-- Pull back a `ParityDT (n * m) α` along blockwise affine maps `A : Fin n → AffineMap p m`,
preserving both `.leaves` and `.depth` identically. -/
def pdtPullbackBlockAffine {n p m : Nat} {α : Type} (A : Fin n → AffineMap p m) :
    ParityDT (n * m) α → ParityDT (n * p) α
  | .leaf out => .leaf out
  | .branch a k =>
      let pr := pullBackParity A a
      .branch pr.1 fun b => pdtPullbackBlockAffine A (k (xor b pr.2))

/-- Exact leaf, depth, and evaluation preservation of `pdtPullbackBlockAffine`. -/
theorem pdtPullbackBlockAffine_spec {n p m : Nat} {α : Type} (A : Fin n → AffineMap p m) :
    ∀ (T : ParityDT (n * m) α),
      (pdtPullbackBlockAffine A T).leaves = T.leaves ∧
      (pdtPullbackBlockAffine A T).depth = T.depth ∧
      ∀ z : Assignment (n * p),
        (pdtPullbackBlockAffine A T).eval z =
          T.eval (assembleBlocks fun i => (A i).eval (extractBlock z i))
  | .leaf _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .branch a k => by
      have ihF := pdtPullbackBlockAffine_spec A (k false)
      have ihT := pdtPullbackBlockAffine_spec A (k true)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [pdtPullbackBlockAffine, ParityDT.leaves]
        cases (pullBackParity A a).2 <;> simp [ihF.1, ihT.1, Nat.add_comm]
      · dsimp only [pdtPullbackBlockAffine, ParityDT.depth]
        cases (pullBackParity A a).2 <;> simp [ihF.2.1, ihT.2.1, Nat.max_comm]
      · intro z
        dsimp only [pdtPullbackBlockAffine, ParityDT.eval]
        rw [pullBackParity_eval A a z]
        exact (pdtPullbackBlockAffine_spec A (k (xor (f2Dot (pullBackParity A a).1 z)
          (pullBackParity A a).2))).2.2 z

/-- Pull back a parity certificate under blockwise affine projections `h ≤_aff g`. -/
theorem parityCert_pullback_affineProj {n m p : Nat} {f : Assignment n → Bool}
    {g : Assignment m → Bool} {h : Assignment p → Bool} (hproj : AffineProjTo g h) :
    parityCert (blockCompose f h) ≤ parityCert (blockCompose f g) := by
  obtain ⟨A, hA⟩ := hproj
  rw [parityCert_le_iff]
  intro z
  let zG : Assignment (n * m) := assembleBlocks fun i => A.eval (extractBlock z i)
  have hcomp : ∀ u : Assignment (n * p),
      blockCompose f h u = blockCompose f g (assembleBlocks fun i => A.eval (extractBlock u i)) := by
    intro u; dsimp only [blockCompose]; congr 1; funext i; dsimp only [applyGadgetVec]
    rw [extractBlock_assembleBlocks, hA]
  obtain ⟨S, hSlen, hSsat, hSval⟩ := exists_parityCert_at (blockCompose f g) zG
  let S' : ParitySystem (n * p) :=
    S.map fun e => ((pullBackParity (fun _ => A) e.1).1, xor e.2 (pullBackParity (fun _ => A) e.1).2)
  refine ⟨S', by simp [S']; exact hSlen.trans (parityCertAt_le_parityCert _ _), ?_, ?_⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    have h1 := hSsat e he
    dsimp only [zG] at h1
    rw [pullBackParity_eval] at h1
    rw [← h1]
    cases f2Dot (pullBackParity (fun _ => A) e.1).1 z <;>
      cases (pullBackParity (fun _ => A) e.1).2 <;> rfl
  · intro y hy
    rw [hcomp y, hcomp z]
    apply hSval
    intro e he
    have h1 := hy _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [pullBackParity_eval, h1]
    cases e.2 <;> cases (pullBackParity (fun _ => A) e.1).2 <;> rfl

/-- A single triangular `𝔽₂` equation `x_{piv} = ⟨rhs, x⟩ ⊕ bias`. -/
structure TriEq (N : Nat) where
  -- Pivot variable solved on the left-hand side.
  piv : Fin N
  -- Linear combination of non-pivot variables on the right-hand side.
  rhs : Assignment N
  -- Constant affine bias bit.
  bias : Bool

/-- Satisfaction of a single triangular equation by `w : Assignment N`. -/
def TriEq.sat {N : Nat} (e : TriEq N) (w : Assignment N) : Prop :=
  w e.piv = xor (f2Dot e.rhs w) e.bias

/-- Newest-first triangular validity: each new equation's `rhs` vanishes on its own `piv` and on
all earlier (older) pivots, and pivots are pairwise distinct. -/
def TriValid {N : Nat} : List (TriEq N) → Prop
  | [] => True
  | e :: rest => TriValid rest ∧ e.rhs e.piv = false ∧
      ∀ e' ∈ rest, e.piv ≠ e'.piv ∧ e.rhs e'.piv = false

/-- Back-substitution solver for a newest-first triangular system `E`, given arbitrary `free`
values on all non-pivot variables. -/
def triSolve {N : Nat} : List (TriEq N) → Assignment N → Assignment N
  | [], free => free
  | e :: rest, free =>
      triSolve rest fun v => if v = e.piv then xor (f2Dot e.rhs free) e.bias else free v

/-- `triSolve` never modifies coordinates outside `pivots E`. -/
theorem triSolve_nonpiv {N : Nat} :
    ∀ (E : List (TriEq N)) (free : Assignment N) (v : Fin N),
      (∀ e ∈ E, v ≠ e.piv) → triSolve E free v = free v
  | [], _, _, _ => rfl
  | e :: rest, free, v, hne => by
      dsimp only [triSolve]
      rw [triSolve_nonpiv rest _ v (fun e' he' => hne e' (List.mem_cons_of_mem _ he'))]
      simp [hne e List.mem_cons_self]

/-- Every valid triangular system is satisfied by `triSolve E free`. -/
theorem triSolve_sat {N : Nat} :
    ∀ (E : List (TriEq N)) (free : Assignment N),
      TriValid E → ∀ e ∈ E, e.sat (triSolve E free)
  | [], _, _, _, h => by cases h
  | e :: rest, free, ⟨hV, hself, hold⟩, e₀, he₀ => by
      dsimp only [triSolve]
      let free' : Assignment N := fun v => if v = e.piv then xor (f2Dot e.rhs free) e.bias else free v
      rcases List.mem_cons.mp he₀ with heq | hmem
      · rw [heq]; dsimp only [TriEq.sat]
        rw [triSolve_nonpiv rest free' e.piv (fun e' he' => (hold e' he').1)]
        have hpiv : free' e.piv = xor (f2Dot e.rhs free) e.bias := by simp [free']
        rw [hpiv]
        congr 1
        apply f2Bit_injective
        rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hru : e.rhs u = true
        · have hne_e : u ≠ e.piv := fun h => by subst h; rw [hself] at hru; cases hru
          have hne_rest : ∀ e' ∈ rest, u ≠ e'.piv := fun e' he' h => by
            subst h; rw [(hold e' he').2] at hru; cases hru
          have hsol := triSolve_nonpiv rest free' u hne_rest
          change vecZMod e.rhs u * vecZMod free u = vecZMod e.rhs u * vecZMod (triSolve rest free') u
          dsimp only [vecZMod]; rw [hsol]
          simp [free', hne_e]
        · have hrf : e.rhs u = false := Bool.eq_false_iff.mpr hru
          simp [vecZMod, hrf]
      · exact triSolve_sat rest free' hV e₀ hmem

/-- Substitute a single triangular equation `e` into a linear form `(a, b)`. -/
def triSubstOne {N : Nat} (e : TriEq N) (a : Assignment N) (b : Bool) : Assignment N × Bool :=
  if a e.piv then (vecXor (vecXor a (vecUnit N e.piv)) e.rhs, xor b e.bias) else (a, b)

/-- Iteratively eliminate all pivots of a newest-first triangular system `E` from `(a, b)`. -/
def triReduce {N : Nat} : List (TriEq N) → Assignment N → Bool → Assignment N × Bool
  | [], a, b => (a, b)
  | e :: rest, a, b =>
      let pr := triReduce rest a b
      triSubstOne e pr.1 pr.2

/-- Soundness of `triSubstOne` on any solution `w` of `e`. -/
theorem triSubstOne_sound {N : Nat} (e : TriEq N) (a : Assignment N) (b : Bool)
    {w : Assignment N} (hw : e.sat w) :
    xor (f2Dot (triSubstOne e a b).1 w) (triSubstOne e a b).2 = xor (f2Dot a w) b := by
  dsimp only [triSubstOne]
  split_ifs with h
  · rw [f2Dot_xor_left, f2Dot_xor_left, f2Dot_unit_left, hw]
    cases f2Dot a w <;> cases f2Dot e.rhs w <;> cases e.bias <;> cases b <;> rfl
  · rfl

/-- `triReduce` eliminates all pivots of `E` and preserves evaluation on every solution of `E`. -/
theorem triReduce_spec {N : Nat} :
    ∀ (E : List (TriEq N)), TriValid E → ∀ (a : Assignment N) (b : Bool),
      (∀ e ∈ E, (triReduce E a b).1 e.piv = false) ∧
      ∀ w : Assignment N, (∀ e ∈ E, e.sat w) →
        xor (f2Dot (triReduce E a b).1 w) (triReduce E a b).2 = xor (f2Dot a w) b
  | [], _, _, _ => ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
  | e :: rest, ⟨hV, hself, hold⟩, a, b => by
      have ih := triReduce_spec rest hV a b
      dsimp only [triReduce]
      refine ⟨fun e₀ he₀ => ?_, fun w hw => ?_⟩
      · dsimp only [triSubstOne]
        rcases List.mem_cons.mp he₀ with rfl | hmem
        · split_ifs with h
          · simp [vecXor, vecUnit, h, hself]
          · exact Bool.eq_false_iff.mpr h
        · have h0 := ih.1 e₀ hmem
          have hne : e₀.piv ≠ e.piv := (hold e₀ hmem).1.symm
          have hr0 := (hold e₀ hmem).2
          split_ifs
          · simp [vecXor, vecUnit, h0, hne, hr0]
          · exact h0
      · rw [triSubstOne_sound e _ _ (hw e List.mem_cons_self)]
        exact ih.2 w fun e' he' => hw e' (List.mem_cons_of_mem _ he')

/-- **Theorem 5.11 (`afs24_thm5_11_andOr_pdtSize_lb`):** If `g` is an `AND/OR` gadget and
`T : ParityDT (n * m) Bool` computes `f ⋄ g`, then `2 ^ cert f ≤ T.leaves`
(`log₂ DTSize_⊕(f ⋄ g) ≥ C(f)`). -/
theorem afs24_thm5_11_andOr_pdtSize_lb {n m : Nat} {f : Assignment n → Bool}
    {g : Assignment m → Bool} (hg : IsAndOrGadget g)
    (T₀ : ParityDT (n * m) Bool) (hT₀ : T₀.ComputesFn (blockCompose f g)) :
    2 ^ cert f ≤ T₀.leaves := by
  classical
  obtain ⟨z, hz⟩ := exists_certAt_eq_cert f
  obtain ⟨Aand, hAand⟩ := hg.1
  obtain ⟨Aor, hAor⟩ := hg.2
  let hBlk : Bool → Assignment 2 → Bool := fun b => if b then or2Gadget else and2Gadget
  let A : Fin n → AffineMap 2 m := fun i => if z i then Aor else Aand
  let T : ParityDT (n * 2) Bool := pdtPullbackBlockAffine A T₀
  have hTspec := pdtPullbackBlockAffine_spec A T₀
  have hTeval : ∀ w : Assignment (n * 2), T.eval w = f (fun i => hBlk (z i) (extractBlock w i)) := by
    intro w
    rw [hTspec.2.2 w, hT₀]
    dsimp only [blockCompose]
    congr 1; funext i; dsimp only [applyGadgetVec]
    rw [extractBlock_assembleBlocks]
    cases hzi : z i <;> simp [A, hBlk, hzi, hAand, hAor]
  -- Walk down `T`, collecting eliminated blocks `S` and triangular equations `E`.
  suffices hwalk : ∀ (Tcur : ParityDT (n * 2) Bool) (E : List (TriEq (n * 2)))
      (S : Finset (Fin n)),
      TriValid E →
      (∀ e ∈ E, blockOf (by decide : 0 < 2) e.piv ∈ S) →
      (∀ i ∈ S, ∀ j : Fin 2, ∃ e ∈ E, e.piv = blockIdx 2 i j) →
      (∀ i ∈ S, ∀ w : Assignment (n * 2), (∀ e ∈ E, e.sat w) →
        hBlk (z i) (extractBlock w i) = z i) →
      (∀ w : Assignment (n * 2), (∀ e ∈ E, e.sat w) → Tcur.eval w = T.eval w) →
      ∃ (S' : Finset (Fin n)) (out : Bool),
        S ⊆ S' ∧ 2 ^ (S'.card - S.card) ≤ Tcur.leaves ∧
        ∀ z' : Assignment n, (∀ i ∈ S', z' i = z i) → f z' = out by
    obtain ⟨S', out, _, hpow, hcert⟩ := hwalk T [] ∅ trivial (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ => rfl)
    have hout : out = f z := (hcert z fun _ _ => rfl).symm
    have hIc : IsCertificate f z S' := fun z' hz' => (hcert z' hz').trans hout
    have hle : cert f ≤ S'.card := by rw [← hz]; exact certAt_le_of_isCertificate hIc
    calc 2 ^ cert f ≤ 2 ^ S'.card := Nat.pow_le_pow_right (by decide) hle
      _ ≤ T.leaves := by simpa using hpow
      _ = T₀.leaves := hTspec.1
  intro Tcur
  induction Tcur with
  | leaf out =>
      intro E S hV hEpiv _ hSforce hTeq
      refine ⟨S, out, Finset.Subset.refl _, by simp [ParityDT.leaves], fun z' hz' => ?_⟩
      let free : Assignment (n * 2) := assembleBlocks fun i => fun _ => z' i
      let w := triSolve E free
      have hwsat : ∀ e ∈ E, e.sat w := triSolve_sat E free hV
      have hblks : (fun i => hBlk (z i) (extractBlock w i)) = z' := funext fun i => by
        by_cases hi : i ∈ S
        · rw [hSforce i hi w hwsat, hz' i hi]
        · have hw_eq : extractBlock w i = fun _ => z' i := funext fun j => by
            dsimp only [extractBlock, w]
            rw [triSolve_nonpiv E free (blockIdx 2 i j) fun e he heq => by
              have hmem := hEpiv e he; rw [← heq] at hmem
              have hblk : blockOf (by decide : 0 < 2) (blockIdx 2 i j) = i := by
                apply Fin.ext; dsimp only [blockOf, blockIdx]
                rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2),
                  Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              rw [hblk] at hmem; exact hi hmem]
            change extractBlock free i j = z' i
            dsimp only [free]; rw [extractBlock_assembleBlocks]
          rw [hw_eq]
          cases z i <;> cases z' i <;> decide
      have h1 := hTeq w hwsat
      rw [hTeval w, hblks] at h1
      exact h1.symm
  | branch a k ih =>
      intro E S hV hEpiv hScov hSforce hTeq
      let pr := triReduce E a false
      have hred := triReduce_spec E hV a false
      by_cases ha0 : pr.1 = vecZero (n * 2)
      · obtain ⟨S', out, hsub, hpow, hcert⟩ := ih pr.2 E S hV hEpiv hScov hSforce fun w hw => by
          have hev := hred.2 w hw
          dsimp only [pr] at ha0; rw [ha0, f2Dot_zero_left] at hev
          have hfa : f2Dot a w = pr.2 := by simpa [pr] using hev.symm
          have h1 := hTeq w hw
          dsimp only [ParityDT.eval] at h1; rwa [hfa] at h1
        refine ⟨S', out, hsub, hpow.trans ?_, hcert⟩
        dsimp only [ParityDT.leaves]; cases pr.2 <;> omega
      · have hex : ∃ v : Fin (n * 2), pr.1 v = true := by
          by_contra hno; push Not at hno; apply ha0; funext v
          exact Bool.eq_false_iff.mpr (hno v)
        obtain ⟨v₀, hv₀⟩ := hex
        let i₀ : Fin n := blockOf (by decide : 0 < 2) v₀
        let j₀ : Fin 2 := offsetOf (by decide : 0 < 2) v₀
        have hv₀_eq : blockIdx 2 i₀ j₀ = v₀ := by
          apply Fin.ext; dsimp only [blockIdx, i₀, j₀, blockOf, offsetOf]
          rw [Nat.mul_comm]; exact Nat.div_add_mod v₀.val 2
        have hi₀_not : i₀ ∉ S := fun hmem => by
          obtain ⟨e, he, hpiv⟩ := hScov i₀ hmem j₀
          have h0 := hred.1 e he
          rw [hpiv, hv₀_eq] at h0
          dsimp only [pr] at hv₀; rw [h0] at hv₀; cases hv₀
        let j₁ : Fin 2 := ⟨1 - j₀.val, by omega⟩
        let v₁ : Fin (n * 2) := blockIdx 2 i₀ j₁
        have hv₁_ne_v₀ : v₁ ≠ v₀ := by
          intro h; rw [← hv₀_eq] at h
          have hj := congrArg Fin.val (blockIdx_injective h).2
          dsimp only [j₁] at hj; omega
        have hblk_v₁ : blockOf (by decide : 0 < 2) v₁ = i₀ := by
          apply Fin.ext; dsimp only [blockOf, v₁, blockIdx]
          rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt j₁.isLt,
            Nat.add_zero]
        have hv₁_not_piv : ∀ e ∈ E, v₁ ≠ e.piv := fun e he heq =>
          hi₀_not (by rw [← hblk_v₁, heq]; exact hEpiv e he)
        have hv₀_not_piv : ∀ e ∈ E, v₀ ≠ e.piv := fun e he heq =>
          hi₀_not (by dsimp only [i₀]; rw [heq]; exact hEpiv e he)
        let eTwin : TriEq (n * 2) := ⟨v₁, vecZero (n * 2), z i₀⟩
        let E₁ : List (TriEq (n * 2)) := eTwin :: E
        have hV₁ : TriValid E₁ := ⟨hV, rfl, fun e' he' => ⟨hv₁_not_piv e' he', rfl⟩⟩
        let pr₁ := triSubstOne eTwin pr.1 pr.2
        have hpr₁_v₀ : pr₁.1 v₀ = true := by
          dsimp only [pr₁, triSubstOne, eTwin]
          split_ifs
          · simp [vecXor, vecUnit, hv₀, hv₁_ne_v₀.symm, vecZero]
          · exact hv₀
        have hpr₁_v₁ : pr₁.1 v₁ = false := by
          dsimp only [pr₁, triSubstOne, eTwin]
          split_ifs with h1
          · simp [vecXor, vecUnit, h1, vecZero]
          · exact Bool.eq_false_iff.mpr h1
        have hpr₁_old : ∀ e' ∈ E, pr₁.1 e'.piv = false := fun e' he' => by
          have h0 : pr.1 e'.piv = false := hred.1 e' he'
          dsimp only [pr₁, triSubstOne, eTwin]
          split_ifs
          · simp [vecXor, vecUnit, h0, (hv₁_not_piv e' he').symm, vecZero]
          · exact h0
        let c : Bool := decide ((k true).leaves ≤ (k false).leaves)
        have hmin : 2 * (k c).leaves ≤ (k false).leaves + (k true).leaves := by
          by_cases h : (k true).leaves ≤ (k false).leaves <;> simp [c, h] <;> omega
        let ePiv : TriEq (n * 2) := ⟨v₀, vecXor pr₁.1 (vecUnit (n * 2) v₀), xor c pr₁.2⟩
        let E₂ : List (TriEq (n * 2)) := ePiv :: E₁
        have hV₂ : TriValid E₂ := by
          refine ⟨hV₁, by simp [ePiv, vecXor, vecUnit, hpr₁_v₀], fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact ⟨hv₁_ne_v₀.symm, by simp [ePiv, eTwin, vecXor, vecUnit, hpr₁_v₁, hv₁_ne_v₀]⟩
          · exact ⟨hv₀_not_piv e' hmem,
              by simp [ePiv, vecXor, vecUnit, hpr₁_old e' hmem, (hv₀_not_piv e' hmem).symm]⟩
        let S₂ : Finset (Fin n) := insert i₀ S
        have hEpiv₂ : ∀ e ∈ E₂, blockOf (by decide : 0 < 2) e.piv ∈ S₂ := fun e he => by
          rcases List.mem_cons.mp he with rfl | he₁
          · exact Finset.mem_insert_self i₀ S
          · rcases List.mem_cons.mp he₁ with rfl | he₀
            · rw [hblk_v₁]; exact Finset.mem_insert_self i₀ S
            · exact Finset.mem_insert_of_mem (hEpiv e he₀)
        have hScov₂ : ∀ i ∈ S₂, ∀ j : Fin 2, ∃ e ∈ E₂, e.piv = blockIdx 2 i j := by
          intro i hi j
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · by_cases hj : j = j₀
            · subst hj; exact ⟨ePiv, List.mem_cons_self, hv₀_eq.symm⟩
            · have hjeq : j = j₁ := Fin.ext (by
                have hne : j.val ≠ j₀.val := fun h => hj (Fin.ext h)
                dsimp only [j₁]; omega)
              subst hjeq; exact ⟨eTwin, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          · obtain ⟨e, he, hp⟩ := hScov i hiS j
            exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), hp⟩
        have hSforce₂ : ∀ i ∈ S₂, ∀ w : Assignment (n * 2), (∀ e ∈ E₂, e.sat w) →
            hBlk (z i) (extractBlock w i) = z i := by
          intro i hi w hw
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · have htw := hw eTwin (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [TriEq.sat, eTwin] at htw
            rw [f2Dot_zero_left, Bool.false_xor] at htw
            have hbit : extractBlock w i₀ j₁ = z i₀ := htw
            have h01 : j₁ = 0 ∨ j₁ = 1 := by
              by_cases hj0 : j₁.val = 0
              · left; exact Fin.ext hj0
              · right; exact Fin.ext (by have hjlt : j₁.val < 2 := j₁.isLt; omega)
            rcases h01 with h0 | h1
            · rw [h0] at hbit
              cases hzi : z i₀
              · rw [hzi] at hbit
                have hb' : extractBlock w i₀ ⟨0, by decide⟩ = false := hbit
                change and2Gadget (extractBlock w i₀) = false
                dsimp only [and2Gadget]; rw [hb']; rfl
              · rw [hzi] at hbit
                have hb' : extractBlock w i₀ ⟨0, by decide⟩ = true := hbit
                change or2Gadget (extractBlock w i₀) = true
                dsimp only [or2Gadget]; rw [hb']; rfl
            · rw [h1] at hbit
              cases hzi : z i₀
              · rw [hzi] at hbit
                have hb' : extractBlock w i₀ ⟨1, by decide⟩ = false := hbit
                change and2Gadget (extractBlock w i₀) = false
                dsimp only [and2Gadget]; rw [hb']; exact Bool.and_false _
              · rw [hzi] at hbit
                have hb' : extractBlock w i₀ ⟨1, by decide⟩ = true := hbit
                change or2Gadget (extractBlock w i₀) = true
                dsimp only [or2Gadget]; rw [hb']; exact Bool.or_true _
          · exact hSforce i hiS w fun e he => hw e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        have hTeq₂ : ∀ w : Assignment (n * 2), (∀ e ∈ E₂, e.sat w) → (k c).eval w = T.eval w := by
          intro w hw
          have hE : ∀ e ∈ E, e.sat w := fun e he =>
            hw e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
          have htw := hw eTwin (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpv := hw ePiv List.mem_cons_self
          have h1 := hred.2 w hE
          have h2 := triSubstOne_sound eTwin pr.1 pr.2 htw
          have hpr₁_eq : xor (f2Dot pr₁.1 w) pr₁.2 = f2Dot a w := by
            have := h2.trans h1; simpa [pr, pr₁] using this
          have hfa : f2Dot a w = c := by
            dsimp only [TriEq.sat, ePiv] at hpv
            rw [f2Dot_xor_left, f2Dot_unit_left] at hpv
            rw [← hpr₁_eq]
            cases hwf : w v₀ <;> cases hdp : f2Dot pr₁.1 w <;> cases hcp : c <;>
              cases hpb : pr₁.2 <;> simp [hwf, hdp, hcp, hpb] at hpv ⊢
          have hTcur := hTeq w hE
          dsimp only [ParityDT.eval] at hTcur; rwa [hfa] at hTcur
        obtain ⟨S', out, hsub₂, hpow₂, hcert⟩ := ih c E₂ S₂ hV₂ hEpiv₂ hScov₂ hSforce₂ hTeq₂
        have hsub : S ⊆ S' := (Finset.subset_insert i₀ S).trans hsub₂
        have hcard₂ : S₂.card = S.card + 1 := Finset.card_insert_of_notMem hi₀_not
        have hle_card : S.card + 1 ≤ S'.card := hcard₂ ▸ Finset.card_le_card hsub₂
        have hdiff : S'.card - S.card = (S'.card - S₂.card) + 1 := by omega
        refine ⟨S', out, hsub, ?_, hcert⟩
        rw [hdiff, Nat.pow_succ, Nat.mul_comm]
        exact (Nat.mul_le_mul_left 2 hpow₂).trans hmin

/-- **Corollary of Theorem 5.11:** For any `AND/OR` gadget `g`, `2 ^ cert f ≤ pdtSize (f ⋄ g)`. -/
theorem afs24_thm5_11_andOr_pdtSize_fn {n m : Nat} {f : Assignment n → Bool}
    {g : Assignment m → Bool} (hg : IsAndOrGadget g) :
    2 ^ cert f ≤ pdtSize (blockCompose f g) := by
  obtain ⟨T, hTlen, hTcomp⟩ := hasPDTSize_pdtSize (blockCompose f g)
  exact (afs24_thm5_11_andOr_pdtSize_lb hg T hTcomp).trans hTlen

/-- **Appendix A (`[CMSS22]` `k`-Stifling):** A gadget `g : Assignment m → Bool` is `k`-stifling
if for every subset `P ⊆ Fin m` of size at most `k` and every target bit `b : Bool`, fixing the
coordinates outside `P` to a suitable assignment forces `g w = b` regardless of the bits in `P`. -/
def IsKStifling {m : Nat} (k : Nat) (g : Assignment m → Bool) : Prop :=
  ∀ (P : Finset (Fin m)), P.card ≤ k → ∀ b : Bool,
    ∃ fix : Assignment m, ∀ w : Assignment m, (∀ j : Fin m, j ∉ P → w j = fix j) → g w = b

/-- Direct bridge to `PNP.ResXorStiflingBoundedDepthLB.majOdd_k_stifle`: `Maj_{2k+1}` is
`k`-stifling for every `k`. -/
theorem majOdd_isKStifling (k : Nat) : IsKStifling k (majOdd k) := fun P hP b =>
  ⟨fun _ => b, fun w hw => majOdd_k_stifle k w b P.toList (by simpa using hP) fun j hj =>
    hw j fun hmem => hj (Finset.mem_toList.mpr hmem)⟩

/-- Direct bridge to `PNP.ResXorStiflingBoundedDepthLB.maj5_two_stifle`: `Maj₅` is `2`-stifling. -/
theorem maj5_isTwoStifling : IsKStifling 2 maj5 := majOdd_isKStifling 2

/-- Helper: count of pivots in `H` lying in block `i`. -/
private def blockHits {n m : Nat} (_hm : 0 < m) (H : Finset (Fin (n * m))) (i : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => blockIdx m i j ∈ H

/-- Append constant equations fixing every non-pivot coordinate of block `i₀` to `fix j`. -/
private def addBlockFixes {n m : Nat} (i₀ : Fin n) (fix : Assignment m)
    (P : Finset (Fin m)) (E : List (TriEq (n * m))) : List (TriEq (n * m)) :=
  (List.finRange m).foldl
    (fun acc j => if j ∈ P then acc else ⟨blockIdx m i₀ j, vecZero (n * m), fix j⟩ :: acc) E

private theorem addBlockFixes_spec {n m : Nat} (hm : 0 < m) (i₀ : Fin n) (fix : Assignment m)
    (P : Finset (Fin m)) (E : List (TriEq (n * m)))
    (hV : TriValid E)
    (hEpiv : ∀ e ∈ E, blockOf hm e.piv = i₀ → offsetOf hm e.piv ∈ P) :
    TriValid (addBlockFixes i₀ fix P E) ∧
    (∀ e ∈ E, e ∈ addBlockFixes i₀ fix P E) ∧
    (∀ e ∈ addBlockFixes i₀ fix P E, e ∈ E ∨ ∃ j : Fin m, j ∉ P ∧
      e = ⟨blockIdx m i₀ j, vecZero (n * m), fix j⟩) ∧
    (∀ j : Fin m, j ∉ P → ⟨blockIdx m i₀ j, vecZero (n * m), fix j⟩ ∈ addBlockFixes i₀ fix P E) := by
  have haux : ∀ (L : List (Fin m)), L.Nodup →
      ∀ (acc : List (TriEq (n * m))),
      TriValid acc →
      (∀ e ∈ acc, ∀ j ∈ L, j ∉ P → e.piv ≠ blockIdx m i₀ j) →
      let res := L.foldl (fun a j => if j ∈ P then a else ⟨blockIdx m i₀ j, vecZero _, fix j⟩ :: a) acc
      TriValid res ∧
      (∀ e ∈ acc, e ∈ res) ∧
      (∀ e ∈ res, e ∈ acc ∨ ∃ j ∈ L, j ∉ P ∧ e = ⟨blockIdx m i₀ j, vecZero _, fix j⟩) ∧
      (∀ j ∈ L, j ∉ P → ⟨blockIdx m i₀ j, vecZero _, fix j⟩ ∈ res) := by
    intro L
    induction L with
    | nil =>
        intro _ acc hVacc _
        exact ⟨hVacc, fun _ h => h, fun _ h => Or.inl h, fun _ h => by cases h⟩
    | cons j₀ rest ih =>
        intro hnd acc hVacc hdisj
        obtain ⟨hj₀_not, hnd_rest⟩ := List.nodup_cons.mp hnd
        dsimp only [List.foldl_cons]
        by_cases hj₀P : j₀ ∈ P
        · simp only [hj₀P, ↓reduceIte]
          have hrec := ih hnd_rest acc hVacc fun e he j hj =>
            hdisj e he j (List.mem_cons_of_mem _ hj)
          refine ⟨hrec.1, hrec.2.1, fun e he => ?_, fun j hj hjP => ?_⟩
          · rcases hrec.2.2.1 e he with h | ⟨j, hj, hjP, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hjP, rfl⟩
          · rcases List.mem_cons.mp hj with rfl | hmem
            · exact absurd hj₀P hjP
            · exact hrec.2.2.2 j hmem hjP
        · simp only [hj₀P, ↓reduceIte]
          let eq0 : TriEq (n * m) := ⟨blockIdx m i₀ j₀, vecZero _, fix j₀⟩
          let acc' := eq0 :: acc
          have hVacc' : TriValid acc' := ⟨hVacc, rfl, fun e he =>
            ⟨(hdisj e he j₀ List.mem_cons_self hj₀P).symm, rfl⟩⟩
          have hdisj' : ∀ e ∈ acc', ∀ j ∈ rest, j ∉ P → e.piv ≠ blockIdx m i₀ j := by
            intro e he j hj hjP
            rcases List.mem_cons.mp he with rfl | heold
            · intro h; exact hj₀_not ((blockIdx_injective h).2 ▸ hj)
            · exact hdisj e heold j (List.mem_cons_of_mem _ hj) hjP
          have hrec := ih hnd_rest acc' hVacc' hdisj'
          refine ⟨hrec.1, fun e he => hrec.2.1 e (List.mem_cons_of_mem _ he), fun e he => ?_,
            fun j hj hjP => ?_⟩
          · rcases hrec.2.2.1 e he with h | ⟨j, hj, hjP, rfl⟩
            · rcases List.mem_cons.mp h with rfl | hold
              · exact Or.inr ⟨j₀, List.mem_cons_self, hj₀P, rfl⟩
              · exact Or.inl hold
            · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hjP, rfl⟩
          · rcases List.mem_cons.mp hj with rfl | hmem
            · exact hrec.2.2.1 eq0 (hrec.2.1 eq0 List.mem_cons_self) |> fun _ =>
                hrec.2.1 eq0 List.mem_cons_self
            · exact hrec.2.2.2 j hmem hjP
  have hmain := haux (List.finRange m) (List.nodup_finRange m) E hV fun e he j _ hjP heq => by
    have hblk : blockOf hm e.piv = i₀ := by
      rw [heq]; apply Fin.ext; dsimp only [blockOf, blockIdx]
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hoff : offsetOf hm e.piv = j := by
      rw [heq]; apply Fin.ext; dsimp only [offsetOf, blockIdx]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hmem := hEpiv e he hblk
    rw [hoff] at hmem; exact hjP hmem
  exact ⟨hmain.1, hmain.2.1, fun e he => by
    rcases hmain.2.2.1 e he with h | ⟨j, _, hjP, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, hjP, rfl⟩,
    fun j hjP => hmain.2.2.2 j (List.mem_finRange j) hjP⟩

/-- **Appendix A (`[CMSS22, Theorem 4]`, `afs24_appA_cmss22_kStifling_pdtSize_lb`):**
If `g : Assignment m → Bool` is `k`-stifling with `1 ≤ k` and `T : ParityDT (n * m) α` solves
`blockComposeRel R g` (in particular, computes `blockCompose f g`), then there exists a
deterministic query decision tree `Q : QueryDT n α` solving `R` with
`2 ^ (k * dtDepth Q) ≤ T.leaves` (`DT(R) ≤ (log₂ DTSize_⊕(R ⋄ g)) / k`). -/
theorem afs24_appA_cmss22_kStifling_pdtSize_lb {n m k : Nat} {α : Type}
    {R : Assignment n → α → Prop} {g : Assignment m → Bool}
    (hk : 1 ≤ k) (hm : 0 < m) (hg : IsKStifling k g)
    (T : ParityDT (n * m) α) (hT : pdtSolvesRel T (blockComposeRel R g)) :
    ∃ Q : QueryDT n α, dtSolvesRel Q R ∧ 2 ^ (k * dtDepth Q) ≤ T.leaves := by
  classical
  have hblk_idx : ∀ (i : Fin n) (j : Fin m), blockOf hm (blockIdx m i j) = i := fun i j => by
    apply Fin.ext; dsimp only [blockOf, blockIdx]
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hoff_idx : ∀ (i : Fin n) (j : Fin m), offsetOf hm (blockIdx m i j) = j := fun i j => by
    apply Fin.ext; dsimp only [offsetOf, blockIdx]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hrecon : ∀ v : Fin (n * m), blockIdx m (blockOf hm v) (offsetOf hm v) = v := fun v => by
    apply Fin.ext; dsimp only [blockIdx, blockOf, offsetOf]
    rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
  -- Structural simulation over `Tcur` maintaining triangular equations `E`, non-trivial highlight
  -- set `H`, queried block set `Qset`, and known block values `xknown`.
  suffices hsim : ∀ (Tcur : ParityDT (n * m) α) (E : List (TriEq (n * m)))
      (H : Finset (Fin (n * m))) (Qset : Finset (Fin n)) (xknown : Assignment n),
      TriValid E →
      (∀ v ∈ H, ∃ e ∈ E, e.piv = v) →
      (∀ i ∈ Qset, ∀ j : Fin m, ∃ e ∈ E, e.piv = blockIdx m i j) →
      (∀ e ∈ E, blockOf hm e.piv ∈ Qset ∨ e.piv ∈ H) →
      (∀ i ∈ Qset, (blockHits hm H i).card = k) →
      (∀ i ∉ Qset, (blockHits hm H i).card < k) →
      (∀ i ∈ Qset, ∀ w : Assignment (n * m), (∀ e ∈ E, e.sat w) →
        g (extractBlock w i) = xknown i) →
      (∀ w : Assignment (n * m), (∀ e ∈ E, e.sat w) → Tcur.eval w = T.eval w) →
      ∃ Q : QueryDT n α,
        (∀ x : Assignment n, (∀ i ∈ Qset, x i = xknown i) → R x (Q.eval x)) ∧
        2 ^ (k * dtDepth Q) ≤ Tcur.leaves * 2 ^ (H.card - k * Qset.card) by
    obtain ⟨Q, hQsol, hQpow⟩ := hsim T [] ∅ ∅ (vecZero n) trivial
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun i _ => by simp [blockHits]; omega)
      (fun _ h => by cases h) (fun _ _ => rfl)
    refine ⟨Q, fun x => hQsol x (fun _ h => by cases h), by simpa using hQpow⟩
  have hbank_ge : ∀ (H : Finset (Fin (n * m))) (Qset : Finset (Fin n)),
      (∀ i ∈ Qset, (blockHits hm H i).card = k) →
      k * Qset.card ≤ H.card := by
    intro H Qset hQk
    let sub : Finset (Fin (n * m)) := Qset.biUnion fun i =>
      (blockHits hm H i).image (blockIdx m i)
    have hsub : sub ⊆ H := by
      intro v hv
      obtain ⟨i, _, hv'⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
      exact (Finset.mem_filter.mp hj).2
    have hdisj : Set.PairwiseDisjoint (Qset : Set (Fin n))
        (fun i => (blockHits hm H i).image (blockIdx m i)) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (blockIdx_injective heq).1.symm
    calc k * Qset.card = ∑ _i ∈ Qset, k := by simp [Nat.mul_comm]
      _ = ∑ i ∈ Qset, ((blockHits hm H i).image (blockIdx m i)).card :=
          Finset.sum_congr rfl fun i hi => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (blockIdx_injective h).2), hQk i hi]
      _ = sub.card := (Finset.card_biUnion hdisj).symm
      _ ≤ H.card := Finset.card_le_card hsub
  intro Tcur
  induction Tcur with
  | leaf out =>
      intro E H Qset xknown hV _ _ hEpiv _ hU_lt hQforce hTeq
      refine ⟨.leaf out, fun x hx => ?_, ?_⟩
      · have hblk_free : ∀ i : Fin n, ∃ wi : Assignment m,
            i ∉ Qset → ∀ w : Assignment m, (∀ j : Fin m, j ∉ blockHits hm H i → w j = wi j) →
              g w = x i := fun i => by
          by_cases hi : i ∈ Qset
          · exact ⟨vecZero m, fun h => absurd hi h⟩
          · obtain ⟨fix, hfix⟩ := hg (blockHits hm H i) (Nat.le_of_lt (hU_lt i hi)) (x i)
            exact ⟨fix, fun _ => hfix⟩
        choose freeBlk hfreeBlk using hblk_free
        let free : Assignment (n * m) := assembleBlocks freeBlk
        let w := triSolve E free
        have hwsat : ∀ e ∈ E, e.sat w := triSolve_sat E free hV
        have hgx : applyGadgetVec g w = x := funext fun i => by
          dsimp only [applyGadgetVec]
          by_cases hi : i ∈ Qset
          · rw [hQforce i hi w hwsat, hx i hi]
          · refine hfreeBlk i hi (extractBlock w i) fun j hj => ?_
            dsimp only [extractBlock, w]
            rw [triSolve_nonpiv E free (blockIdx m i j) fun e he heq => by
              rcases hEpiv e he with hQ | hH
              · rw [← heq, hblk_idx] at hQ; exact hi hQ
              · rw [← heq] at hH; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)]
            change extractBlock free i j = freeBlk i j
            dsimp only [free]; rw [extractBlock_assembleBlocks]
        have h1 := hTeq w hwsat
        dsimp only [ParityDT.eval] at h1
        have hR := hT w
        dsimp only [blockComposeRel] at hR
        rw [hgx, ← h1] at hR
        exact hR
      · dsimp only [dtDepth, ParityDT.leaves]
        have h1 : 1 ≤ 2 ^ (H.card - k * Qset.card) := Nat.one_le_two_pow
        simpa using h1
  | branch a fn ih =>
      intro E H Qset xknown hV hHsub hQcov hEpiv hQk hU_lt hQforce hTeq
      let pr := triReduce E a false
      have hred := triReduce_spec E hV a false
      by_cases ha0 : pr.1 = vecZero (n * m)
      · obtain ⟨Q, hQsol, hQpow⟩ := ih pr.2 E H Qset xknown hV hHsub hQcov hEpiv hQk hU_lt
          hQforce fun w hw => by
            have hev := hred.2 w hw
            dsimp only [pr] at ha0; rw [ha0, f2Dot_zero_left] at hev
            have hfa : f2Dot a w = pr.2 := by simpa [pr] using hev.symm
            have h1 := hTeq w hw
            dsimp only [ParityDT.eval] at h1; rwa [hfa] at h1
        refine ⟨Q, hQsol, hQpow.trans (Nat.mul_le_mul_right _ ?_)⟩
        dsimp only [ParityDT.leaves]; cases pr.2 <;> omega
      · have hex : ∃ v : Fin (n * m), pr.1 v = true := by
          by_contra hno; push Not at hno; apply ha0; funext v
          exact Bool.eq_false_iff.mpr (hno v)
        obtain ⟨v₀, hv₀⟩ := hex
        let i₀ : Fin n := blockOf hm v₀
        let j₀ : Fin m := offsetOf hm v₀
        have hv₀_not_piv : ∀ e ∈ E, v₀ ≠ e.piv := fun e he heq => by
          have h0 := hred.1 e he; rw [← heq] at h0
          dsimp only [pr] at hv₀; rw [h0] at hv₀; cases hv₀
        have hv₀_not_H : v₀ ∉ H := fun hmem => by
          obtain ⟨e, he, hpiv⟩ := hHsub v₀ hmem; exact hv₀_not_piv e he hpiv.symm
        have hi₀_not_Q : i₀ ∉ Qset := fun hmem => by
          obtain ⟨e, he, hpiv⟩ := hQcov i₀ hmem j₀
          rw [hrecon v₀] at hpiv; exact hv₀_not_piv e he hpiv.symm
        let c : Bool := decide ((fn true).leaves ≤ (fn false).leaves)
        have hmin : 2 * (fn c).leaves ≤ (fn false).leaves + (fn true).leaves := by
          by_cases h : (fn true).leaves ≤ (fn false).leaves <;> simp [c, h] <;> omega
        let ePiv : TriEq (n * m) := ⟨v₀, vecXor pr.1 (vecUnit (n * m) v₀), xor c pr.2⟩
        let E₁ : List (TriEq (n * m)) := ePiv :: E
        let H₁ : Finset (Fin (n * m)) := insert v₀ H
        have hV₁ : TriValid E₁ := ⟨hV, by simp [ePiv, vecXor, vecUnit, hv₀],
          fun e' he' => ⟨hv₀_not_piv e' he', by
            have h0 : pr.1 e'.piv = false := hred.1 e' he'
            simp [ePiv, vecXor, vecUnit, h0, (hv₀_not_piv e' he').symm]⟩⟩
        have hH₁sub : ∀ v ∈ H₁, ∃ e ∈ E₁, e.piv = v := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hvH
          · exact ⟨ePiv, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he, hp⟩ := hHsub v hvH; exact ⟨e, List.mem_cons_of_mem _ he, hp⟩
        have hEpiv₁ : ∀ e ∈ E₁, blockOf hm e.piv ∈ Qset ∨ e.piv ∈ H₁ := fun e he => by
          rcases List.mem_cons.mp he with rfl | heE
          · exact Or.inr (Finset.mem_insert_self v₀ H)
          · rcases hEpiv e heE with hQ | hH
            · exact Or.inl hQ
            · exact Or.inr (Finset.mem_insert_of_mem hH)
        have hTeq₁ : ∀ w : Assignment (n * m), (∀ e ∈ E₁, e.sat w) → (fn c).eval w = T.eval w := by
          intro w hw
          have hE : ∀ e ∈ E, e.sat w := fun e he => hw e (List.mem_cons_of_mem _ he)
          have hpv := hw ePiv List.mem_cons_self
          have h1 := hred.2 w hE
          have hfa : f2Dot a w = c := by
            dsimp only [TriEq.sat, ePiv] at hpv
            rw [f2Dot_xor_left, f2Dot_unit_left] at hpv
            have h1' : xor (f2Dot pr.1 w) pr.2 = f2Dot a w := by simpa [pr] using h1
            rw [← h1']
            cases hwf : w v₀ <;> cases hdp : f2Dot pr.1 w <;> cases hcp : c <;>
              cases hpb : pr.2 <;> simp [hwf, hdp, hcp, hpb] at hpv ⊢
          have hTcur := hTeq w hE
          dsimp only [ParityDT.eval] at hTcur; rwa [hfa] at hTcur
        have hhits_other : ∀ i : Fin n, i ≠ i₀ → blockHits hm H₁ i = blockHits hm H i := by
          intro i hne; ext j
          simp only [blockHits, Finset.mem_filter, Finset.mem_univ, true_and, H₁, Finset.mem_insert]
          have hne_v : blockIdx m i j ≠ v₀ := fun heq => hne (by rw [← hblk_idx i j, heq])
          simp [hne_v]
        have hhits_i₀ : blockHits hm H₁ i₀ = insert j₀ (blockHits hm H i₀) := by
          ext j
          simp only [blockHits, Finset.mem_filter, Finset.mem_univ, true_and, H₁, Finset.mem_insert]
          constructor
          · rintro (heq | hH)
            · left; rw [← hoff_idx i₀ j, heq]
            · exact Or.inr hH
          · rintro (rfl | hH)
            · left; exact hrecon v₀
            · exact Or.inr hH
        have hj₀_not : j₀ ∉ blockHits hm H i₀ := fun hmem => by
          have hmem' : blockIdx m i₀ j₀ ∈ H := (Finset.mem_filter.mp hmem).2
          rw [hrecon v₀] at hmem'
          exact hv₀_not_H hmem'
        have hcard_i₀ : (blockHits hm H₁ i₀).card = (blockHits hm H i₀).card + 1 := by
          rw [hhits_i₀, Finset.card_insert_of_notMem hj₀_not]
        have hH₁_card : H₁.card = H.card + 1 := Finset.card_insert_of_notMem hv₀_not_H
        have hbank0 : k * Qset.card ≤ H.card := hbank_ge H Qset hQk
        by_cases hlt : (blockHits hm H₁ i₀).card < k
        · obtain ⟨Q, hQsol, hQpow⟩ := ih c E₁ H₁ Qset xknown hV₁ hH₁sub
            (fun i hi j => by
              obtain ⟨e, he, hp⟩ := hQcov i hi j; exact ⟨e, List.mem_cons_of_mem _ he, hp⟩)
            hEpiv₁
            (fun i hi => by rw [hhits_other i (fun h => hi₀_not_Q (h ▸ hi))]; exact hQk i hi)
            (fun i hi => by
              by_cases heq : i = i₀
              · subst heq; exact hlt
              · rw [hhits_other i heq]; exact hU_lt i hi)
            (fun i hi w hw => hQforce i hi w fun e he => hw e (List.mem_cons_of_mem _ he))
            hTeq₁
          refine ⟨Q, hQsol, hQpow.trans ?_⟩
          have hsub_eq : H₁.card - k * Qset.card = (H.card - k * Qset.card) + 1 := by omega
          rw [hsub_eq, Nat.pow_succ]
          calc (fn c).leaves * (2 ^ (H.card - k * Qset.card) * 2)
              = (2 * (fn c).leaves) * 2 ^ (H.card - k * Qset.card) := by ring
            _ ≤ ((fn false).leaves + (fn true).leaves) * 2 ^ (H.card - k * Qset.card) :=
                Nat.mul_le_mul_right _ hmin
        · have heq_k : (blockHits hm H₁ i₀).card = k := by
            have := hU_lt i₀ hi₀_not_Q; omega
          let Qset' : Finset (Fin n) := insert i₀ Qset
          have hQset'_card : Qset'.card = Qset.card + 1 := Finset.card_insert_of_notMem hi₀_not_Q
          have hQk' : ∀ i ∈ Qset', (blockHits hm H₁ i).card = k := fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hiQ
            · exact heq_k
            · rw [hhits_other i (fun h => hi₀_not_Q (h ▸ hiQ))]; exact hQk i hiQ
          have hbank1 : k * Qset'.card ≤ H₁.card := hbank_ge H₁ Qset' hQk'
          have hbranch : ∀ b : Bool, ∃ Q_b : QueryDT n α,
              (∀ x : Assignment n, (∀ i ∈ Qset', x i = if i = i₀ then b else xknown i) →
                R x (Q_b.eval x)) ∧
              2 ^ (k * dtDepth Q_b) ≤ (fn c).leaves * 2 ^ (H₁.card - k * Qset'.card) := by
            intro b
            obtain ⟨fix_b, hfix_b⟩ := hg (blockHits hm H₁ i₀) (le_of_eq heq_k) b
            let E_b := addBlockFixes i₀ fix_b (blockHits hm H₁ i₀) E₁
            have hE_b := addBlockFixes_spec hm i₀ fix_b (blockHits hm H₁ i₀) E₁ hV₁ fun e he hblk => by
              rcases hEpiv₁ e he with hQ | hH
              · rw [hblk] at hQ; exact absurd hQ hi₀_not_Q
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hblk, hrecon]; exact hH⟩
            let xk_b : Assignment n := fun i => if i = i₀ then b else xknown i
            exact ih c E_b H₁ Qset' xk_b hE_b.1
              (fun v hv => by
                obtain ⟨e, he, hp⟩ := hH₁sub v hv; exact ⟨e, hE_b.2.1 e he, hp⟩)
              (fun i hi j => by
                rcases Finset.mem_insert.mp hi with rfl | hiQ
                · by_cases hj : j ∈ blockHits hm H₁ i₀
                  · obtain ⟨e, he, hp⟩ := hH₁sub _ (Finset.mem_filter.mp hj).2
                    exact ⟨e, hE_b.2.1 e he, hp⟩
                  · exact ⟨⟨blockIdx m i₀ j, vecZero _, fix_b j⟩, hE_b.2.2.2 j hj, rfl⟩
                · obtain ⟨e, he, hp⟩ := hQcov i hiQ j
                  exact ⟨e, hE_b.2.1 e (List.mem_cons_of_mem _ he), hp⟩)
              (fun e he => by
                rcases hE_b.2.2.1 e he with he₁ | ⟨j, _, rfl⟩
                · rcases hEpiv₁ e he₁ with hQ | hH
                  · exact Or.inl (Finset.mem_insert_of_mem hQ)
                  · exact Or.inr hH
                · exact Or.inl (by dsimp only; rw [hblk_idx]; exact Finset.mem_insert_self i₀ Qset))
              hQk'
              (fun i hi => by
                have hne : i ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self i₀ Qset)
                have hnotQ : i ∉ Qset := fun h => hi (Finset.mem_insert_of_mem h)
                rw [hhits_other i hne]; exact hU_lt i hnotQ)
              (fun i hi w hw => by
                rcases Finset.mem_insert.mp hi with rfl | hiQ
                · dsimp only [xk_b]; simp only [↓reduceIte]
                  refine hfix_b (extractBlock w i₀) fun j hj => ?_
                  have hsat := hw _ (hE_b.2.2.2 j hj)
                  dsimp only [TriEq.sat] at hsat
                  rw [f2Dot_zero_left, Bool.false_xor] at hsat
                  exact hsat
                · have hne : i ≠ i₀ := fun h => hi₀_not_Q (h ▸ hiQ)
                  dsimp only [xk_b]; simp only [hne, ↓reduceIte]
                  exact hQforce i hiQ w fun e he =>
                    hw e (hE_b.2.1 e (List.mem_cons_of_mem _ he)))
              (fun w hw => hTeq₁ w fun e he => hw e (hE_b.2.1 e he))
          choose Qbr hQbr_sol hQbr_pow using hbranch
          refine ⟨.branch i₀ Qbr, fun x hx => ?_, ?_⟩
          · dsimp only [PNP.QueryTFNP.QueryDT.eval]
            refine hQbr_sol (x i₀) x fun i hi => ?_
            rcases Finset.mem_insert.mp hi with rfl | hiQ
            · simp
            · have hne : i ≠ i₀ := fun h => hi₀_not_Q (h ▸ hiQ)
              simp only [hne, ↓reduceIte]; exact hx i hiQ
          · have hdep_le : ∀ b : Bool,
                2 ^ (k * (dtDepth (Qbr b) + 1)) ≤
                  ((fn false).leaves + (fn true).leaves) * 2 ^ (H.card - k * Qset.card) := by
              intro b
              have hexp : (H₁.card - k * Qset'.card) + k = (H.card - k * Qset.card) + 1 := by
                rw [hQset'_card, Nat.mul_add, Nat.mul_one] at hbank1 ⊢; omega
              calc 2 ^ (k * (dtDepth (Qbr b) + 1))
                  = 2 ^ (k * dtDepth (Qbr b)) * 2 ^ k := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
                _ ≤ ((fn c).leaves * 2 ^ (H₁.card - k * Qset'.card)) * 2 ^ k :=
                    Nat.mul_le_mul_right _ (hQbr_pow b)
                _ = (fn c).leaves * 2 ^ ((H₁.card - k * Qset'.card) + k) := by
                    rw [Nat.mul_assoc, ← Nat.pow_add]
                _ = (fn c).leaves * 2 ^ ((H.card - k * Qset.card) + 1) := by rw [hexp]
                _ = (2 * (fn c).leaves) * 2 ^ (H.card - k * Qset.card) := by rw [Nat.pow_succ]; ring
                _ ≤ ((fn false).leaves + (fn true).leaves) * 2 ^ (H.card - k * Qset.card) :=
                    Nat.mul_le_mul_right _ hmin
            dsimp only [dtDepth, ParityDT.leaves]
            cases le_total (dtDepth (Qbr false)) (dtDepth (Qbr true)) with
            | inl hle => rw [Nat.max_eq_right hle]; exact hdep_le true
            | inr hle => rw [Nat.max_eq_left hle]; exact hdep_le false

/-- **Function Corollary of Appendix A (`[CMSS22]`):** If `g` is `k`-stifling (`1 ≤ k`, `0 < m`),
then `2 ^ (k * detDepth f) ≤ pdtSize (f ⋄ g)`. -/
theorem afs24_appA_cmss22_kStifling_fn {n m k : Nat} {α : Type}
    {f : Assignment n → α} {g : Assignment m → Bool}
    (hk : 1 ≤ k) (hm : 0 < m) (hg : IsKStifling k g) :
    2 ^ (k * detDepth f) ≤ pdtSize (blockCompose f g) := by
  obtain ⟨T, hTlen, hTcomp⟩ := hasPDTSize_pdtSize (blockCompose f g)
  obtain ⟨Q, hQsol, hQpow⟩ := afs24_appA_cmss22_kStifling_pdtSize_lb (R := fun x v => f x = v)
    hk hm hg T fun z => (hTcomp z).symm
  have hdt : detDepth f ≤ dtDepth Q := detDepth_le ⟨Q, Nat.le_refl _, fun x => (hQsol x).symm⟩
  calc 2 ^ (k * detDepth f) ≤ 2 ^ (k * dtDepth Q) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hdt)
    _ ≤ T.leaves := hQpow
    _ ≤ pdtSize (blockCompose f g) := hTlen

end PNP.AFS24ParityDecisionTreeCore

