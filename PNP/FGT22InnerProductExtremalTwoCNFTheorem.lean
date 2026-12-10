/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGT22UniversalityZykovCore
import PNP.FGT22TwoCNFProjectionCore
import PNP.FGT22Depth3AffineDisperserLBTheorem
import PNP.CGJWXDepth4IPLowerBoundTheorem

/-!
# Inner Product `Σ₃²`/`Σ₃³` Lower Bounds, `3^k` Extremal `2`-CNF Ceiling, & Uniqueness Stability (`FGT22` §4)

This module formalizes Section 4 of Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard,
*A Variant of the VC-Dimension with Applications to Depth-3 Circuits*, *13th Innovations in
Theoretical Computer Science Conference (ITCS 2022)*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
(`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; preprint `https://arxiv.org/abs/2111.09671`),
bridging directly to `PNP.CGJWXDepth4IPLowerBoundTheorem.innerProdCube` with zero external
black-boxes:

1. **Inner Product `IP_k`, Symplectic `(k + 1)`-Affine Disperser, `Lemma 27`, & `Theorem 28`
   (`Section 1`):**
   - Defines `ipZero k z := !innerProdCube k z` (`IP(x, y) = 1 ⊕ ⨁_{i=1}^k x_i y_i`, the convention
     of Section 4) alongside `innerProdCube k` (`¬IP`).
   - Proves via the symplectic swap involution `sympSwap k` and orthogonal-complement rank-nullity
     (`HHLAffineSubspaceFourierCore.subspaceDim_add_orthComp`) that both `innerProdCube k` and
     `ipZero k` are `(k + 1)`-affine dispersers on `2 * k` variables.
   - Proves **`Lemma 27`** (repaired PPZ parity reduction): every `Σ₃^t` circuit computing
     `ipZero k` or `innerProdCube k` satisfies `2^k ≤ (2 · C.size)^t`, giving tight `Σ₃²` and `Σ₃³`
     lower bounds.
   - Proves **`Theorem 28`** on *both* polarities (`fgt22_theorem28_ipZero_card_le` and
     `fgt22_theorem28_ipOne_card_le`): every `2`-CNF consistent with `ipZero k` or with
     `innerProdCube k` has at most `3^k` satisfying assignments, and exhibits the tight extremal
     witness `extremalIPTwoCNF k = ⋀_{i=0}^{k-1} (¬x_i ∨ ¬y_i)` with exactly `3^k` solutions.
2. **Semantic `2`-CNF Closure (`Fact 29`), Pair-Orientation Symmetry (`[FGT22-E6]`), & Repaired
   `Lemma 30` (`Section 2`):**
   - Defines the semantic `2`-CNF transitive closure `tc φ` and proves **`Fact 29`** (no forced
     single variables iff every clause in `tc φ` has width 2).
   - Defines the pair-swap involution `orientAssign swap` / `orientCNF swap` swapping `(x_i, y_i)`
     on coordinates with `swap i = true`, preserving `IsKCNF 2`, `ipZero`, `innerProdCube`, and
     `|satSet φ|`, resolving `[FGT22-E6]`.
   - Proves **`Lemma 30`** (`fgt22_lemma30_aligned_disagree_dichotomy`) and its swap-oriented
     generalization (`fgt22_lemma30_general_pairType_collision`): any two distinct satisfying
     assignments with identical `(1,1)`- and `(0,0)`-pair sets force either `φ ⊨ (x_i y_i = 0)`
     for some `i` or `orientCNF swap φ ⊨ (x_i = x_j)` for some distinct `i ≠ j`.
3. **Uniqueness Stability (`Claim 32` & `Theorem 31`, `Section 3`):**
   - Builds the single-pair restriction `restrictPair1` shifting `innerProdZ2` by `x_i y_i`, used
     once for **`Claim 32`** (3-fiber tightness forcing every fiber to `3^{k-1}`) and twice for the
     `x_i = x_j` case (8 fibers bounded by `3^{k-2}` via **`Theorem 28`** on both `ipZero` and
     `innerProdCube`, correcting the paper's "By Theorem 31" self-reference typo to `8 · 3^{k-2}
     < 3^k`).
   - Proves the exact even-weight counting identity `2 · ∑_{2 ∣ |I|} 2^{k - |I|} = 3^k + 1 < 2 · 3^k`
     and concludes **`Theorem 31`** (`fgt22_theorem31_extremal_twocnf_unique`): every `2`-CNF
     `φ ≤ ipZero k` with `(satSet φ).card = 3^k` satisfies `φ ⊨ (x_i y_i = 0)` for all `i : Fin k`
     and is semantically equivalent to `extremalIPTwoCNF k`, alongside a concrete `k = 2` witness.

## References

- Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard (2022), *A Variant of the VC-Dimension
  with Applications to Depth-3 Circuits*, *ITCS 2022*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
  (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; `https://arxiv.org/abs/2111.09671`).
- Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba, Karl Wimmer, and Ning Xie (2016),
  *AC⁰ ∘ MOD₂ Lower Bounds for the Boolean Inner Product*, *ICALP 2016*, LIPIcs Vol. 55,
  pp. 35:1–35:14 (`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`).
- Ramamohan Paturi, Pavel Pudlák, and Francis Zane (1997), *Satisfiability coding lemma*,
  *FOCS 1997*, pp. 566–574 (`https://doi.org/10.1109/SFCS.1997.646146`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGT22InnerProductExtremalTwoCNFTheorem

open scoped BigOperators
open Finset
open PNP.IPZSparsificationCore (Lit Clause CNF Assignment clauseHolds cnfHolds IsKCNF)
open PNP.FGT22UniversalityZykovCore (turanCliqueCount)
open PNP.FGT22TwoCNFProjectionCore
  (satSet mem_satSet prDim afDim prDim_le_afDim litNeg litHolds litHolds_litNeg
    fgt22_lemma20_twocnf_size_bound fgt22_lemma20_twocnf_pr_zero)
open PNP.FGT22Depth3AffineDisperserLBTheorem
  (Sigma3kCircuit fOnes mergeAssign mergeAssign_mem mergeAssign_notMem mergeAssign_apply_equiv
    restrictClause restrictCNF cnfHolds_restrictCNF isKCNF_restrictCNF
    afDim_le_of_isAffineDisperser affineParity ppz_sigma3t_affineParity_lb)
open PNP.XORCommFourierSparsityCore (vecXor vecZMod vecZMod_xor vecZMod_injective)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim orthComp mem_orthComp
  subspaceDim_add_orthComp)
open PNP.GPT22DirectionalAffineExtractorCore (IsAffineDisperser)
open PNP.CGJWXDepth4IPLowerBoundTheorem
  (splitLeft splitRight joinCube innerProdZ2 innerProdBool innerProdCube
    innerProdBool_eq_card_mod_two)

/-! ## Section 1: `IP_k`, Symplectic `(k + 1)`-Affine Disperser, `Lemma 27`, & `Theorem 28` -/

/-- Left coordinate index `x_i` (`0 ≤ i < k`) inside `Fin (2 * k)`. -/
def xIdx (k : ℕ) (i : Fin k) : Fin (2 * k) :=
  ⟨i.val, by omega⟩

/-- Right coordinate index `y_i` (`k ≤ k + i < 2 * k`) inside `Fin (2 * k)`. -/
def yIdx (k : ℕ) (i : Fin k) : Fin (2 * k) :=
  ⟨k + i.val, by omega⟩

/-- Distinctness of left and right indices: `xIdx k i ≠ yIdx k j`. -/
theorem xIdx_ne_yIdx (k : ℕ) (i j : Fin k) : xIdx k i ≠ yIdx k j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [xIdx, yIdx] at hv
  omega

/-- Injectivity of `xIdx k`. -/
theorem xIdx_injective (k : ℕ) : Function.Injective (xIdx k) := by
  intro i j h
  exact Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) h)

/-- Injectivity of `yIdx k`. -/
theorem yIdx_injective (k : ℕ) : Function.Injective (yIdx k) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp only [yIdx] at hv
  exact Fin.ext (by omega)

/-- Section 4 inner product convention `IP_k(x, y) = 1 ⊕ ⨁_{i=0}^{k-1} x_i y_i`, returning `true`
iff the `𝔽₂` inner product is `0`. -/
def ipZero (k : ℕ) (z : Assignment (2 * k)) : Bool :=
  !innerProdCube k z

/-- Helper: every element of `ZMod 2` is `0` or `1`. -/
private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper: `a + a = 0` in `ZMod 2`. -/
private theorem zmod2_self_add (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- `ipZero k z = true` iff `innerProdZ2 k (splitLeft z) (splitRight z) = 0`. -/
theorem ipZero_eq_decide (k : ℕ) (z : Assignment (2 * k)) :
    ipZero k z = decide (innerProdZ2 k (splitLeft z) (splitRight z) = 0) := by
  dsimp only [ipZero, innerProdCube, innerProdBool]
  rcases zmod2_cases (innerProdZ2 k (splitLeft z) (splitRight z)) with h | h <;> simp [h]

/-- Quadratic `𝔽₂` inner product form directly on `v : Fin (2 * k) → ZMod 2`. -/
def ipQuadZ2 (k : ℕ) (v : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, v (xIdx k i) * v (yIdx k i)

/-- `innerProdZ2` on `(splitLeft z, splitRight z)` equals `ipQuadZ2 k (vecZMod z)`. -/
theorem innerProdZ2_eq_ipQuadZ2 (k : ℕ) (z : Assignment (2 * k)) :
    innerProdZ2 k (splitLeft z) (splitRight z) = ipQuadZ2 k (vecZMod z) := by
  rfl

/-- Symplectic swap involution on `𝔽₂^{2k}` exchanging the left and right `k`-bit halves. -/
def sympSwap (k : ℕ) : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) where
  toFun v idx :=
    if h : idx.val < k then v ⟨k + idx.val, by omega⟩ else v ⟨idx.val - k, by omega⟩
  invFun v idx :=
    if h : idx.val < k then v ⟨k + idx.val, by omega⟩ else v ⟨idx.val - k, by omega⟩
  map_add' u v := by
    funext idx; by_cases h : idx.val < k <;> simp [h]
  map_smul' c v := by
    funext idx; by_cases h : idx.val < k <;> simp [h]
  left_inv v := by
    funext idx
    by_cases h : idx.val < k
    · have hnot : ¬ (k + idx.val < k) := by omega
      simp only [h, hnot, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · have hlt : idx.val - k < k := by omega
      simp only [h, hlt, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv v := by
    funext idx
    by_cases h : idx.val < k
    · have hnot : ¬ (k + idx.val < k) := by omega
      simp only [h, hnot, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · have hlt : idx.val - k < k := by omega
      simp only [h, hlt, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))

/-- Polarization identity for `ipQuadZ2`: the second directional derivative equals the
non-degenerate symplectic bilinear form `dotProduct (sympSwap k u) v`. -/
theorem ipQuadZ2_polarize (k : ℕ) (a u v : Fin (2 * k) → ZMod 2) :
    ipQuadZ2 k (a + u + v) + ipQuadZ2 k (a + u) + ipQuadZ2 k (a + v) + ipQuadZ2 k a =
      dotProduct (sympSwap k u) v := by
  have hpt : ∀ (ax ay ux uy vx vy : ZMod 2),
      (ax + ux + vx) * (ay + uy + vy) + (ax + ux) * (ay + uy) +
        (ax + vx) * (ay + vy) + ax * ay = ux * vy + vx * uy := by
    decide
  have hlhs : ipQuadZ2 k (a + u + v) + ipQuadZ2 k (a + u) + ipQuadZ2 k (a + v) + ipQuadZ2 k a =
      ∑ i : Fin k, (u (xIdx k i) * v (yIdx k i) + v (xIdx k i) * u (yIdx k i)) := by
    dsimp only [ipQuadZ2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    exact hpt _ _ _ _ _ _
  rw [hlhs]
  -- Split `dotProduct (sympSwap k u) v` over `Fin k ⊕ Fin k ≃ Fin (2 * k)`.
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    { toFun := Sum.elim (xIdx k) (yIdx k)
      invFun := fun idx =>
        if h : idx.val < k then Sum.inl ⟨idx.val, h⟩ else Sum.inr ⟨idx.val - k, by omega⟩
      left_inv := fun s => by
        rcases s with i | j
        · simp [xIdx, i.isLt]
        · have hnot : ¬ (k + j.val < k) := by omega
          simp only [Sum.elim_inr, yIdx, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun idx => by
        by_cases h : idx.val < k
        · simp [h, xIdx]
        · simp only [h, ↓reduceDIte, Sum.elim_inr, yIdx]
          exact Fin.ext (by dsimp; omega) }
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnot : ¬ (k + i.val < k) := by omega
  have hL : sympSwap k u (e (Sum.inl i)) = u (yIdx k i) := by
    simp [sympSwap, e, xIdx, yIdx, i.isLt]
  have hR : sympSwap k u (e (Sum.inr i)) = u (xIdx k i) := by
    simp only [sympSwap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e, Equiv.coe_fn_mk,
      Sum.elim_inr, yIdx, hnot, ↓reduceDIte]
    exact congrArg u (Fin.ext (by dsimp [xIdx]; omega))
  rw [hL, hR]
  change u (xIdx k i) * v (yIdx k i) + v (xIdx k i) * u (yIdx k i) =
    u (yIdx k i) * v (xIdx k i) + u (xIdx k i) * v (yIdx k i)
  ring

/-- **Symplectic Subspace Bound:** if `innerProdCube k` is constant on an affine coset `a + V`,
then `subspaceDim V ≤ k` (isotropic subspace of the symplectic form `sympSwap k`). -/
theorem subspaceDim_le_of_innerProdCube_const (k : ℕ) (V : LinearSubspace (2 * k))
    (a : Assignment (2 * k)) (b : Bool)
    (hconst : ∀ v : Assignment (2 * k), vecZMod v ∈ V → innerProdCube k (vecXor a v) = b) :
    subspaceDim V ≤ k := by
  -- Every `u ∈ V` has `sympSwap k u ∈ orthComp V` via the polarization identity.
  have hmap_le : Submodule.map (sympSwap k).toLinearMap V ≤ orthComp V := by
    rintro w ⟨u, huV, rfl⟩
    rw [mem_orthComp]
    intro v hvV
    let ua : Assignment (2 * k) := fun idx => decide (u idx = 1)
    let va : Assignment (2 * k) := fun idx => decide (v idx = 1)
    have hua : vecZMod ua = u := by
      funext idx; rcases zmod2_cases (u idx) with h | h <;> simp [vecZMod, ua, h]
    have hva : vecZMod va = v := by
      funext idx; rcases zmod2_cases (v idx) with h | h <;> simp [vecZMod, va, h]
    have h0V : vecZMod (fun _ : Fin (2 * k) => false) ∈ V := by
      have hzero : vecZMod (fun _ : Fin (2 * k) => false) = 0 := by
        funext idx; simp [vecZMod]
      rw [hzero]; exact V.zero_mem
    have huvV : vecZMod (vecXor ua va) ∈ V := by
      rw [vecZMod_xor, hua, hva]; exact V.add_mem huV hvV
    have hq_eq : ∀ w0 : Assignment (2 * k), vecZMod w0 ∈ V →
        ipQuadZ2 k (vecZMod a + vecZMod w0) = if b then 1 else 0 := by
      intro w0 hw0
      have hc := hconst w0 hw0
      rw [← vecZMod_xor, ← innerProdZ2_eq_ipQuadZ2]
      dsimp only [innerProdCube, innerProdBool] at hc
      rcases zmod2_cases (innerProdZ2 k (splitLeft (vecXor a w0)) (splitRight (vecXor a w0)))
        with h | h <;> cases b <;> simp [h] at hc ⊢
    have h0_eq : ipQuadZ2 k (vecZMod a) = if b then 1 else 0 := by
      have h := hq_eq (fun _ => false) h0V
      have hzero : vecZMod (fun _ : Fin (2 * k) => false) = 0 := by funext idx; simp [vecZMod]
      simpa [hzero] using h
    have hu_eq : ipQuadZ2 k (vecZMod a + u) = if b then 1 else 0 := by
      simpa [hua] using hq_eq ua (hua.symm ▸ huV)
    have hv_eq : ipQuadZ2 k (vecZMod a + v) = if b then 1 else 0 := by
      simpa [hva] using hq_eq va (hva.symm ▸ hvV)
    have huv_eq : ipQuadZ2 k (vecZMod a + u + v) = if b then 1 else 0 := by
      have h := hq_eq (vecXor ua va) huvV
      rw [vecZMod_xor, hua, hva, ← add_assoc] at h
      exact h
    have hpol := ipQuadZ2_polarize k (vecZMod a) u v
    rw [huv_eq, hu_eq, hv_eq, h0_eq] at hpol
    change dotProduct (sympSwap k u) v = 0
    rw [← hpol]
    set c : ZMod 2 := if b then 1 else 0
    calc c + c + c + c = (c + c) + (c + c) := by ring
      _ = 0 + 0 := by rw [zmod2_self_add c]
      _ = 0 := add_zero 0
  have hdim_map : subspaceDim (Submodule.map (sympSwap k).toLinearMap V) = subspaceDim V :=
    LinearEquiv.finrank_map_eq (sympSwap k) V
  have hle_orth : subspaceDim V ≤ subspaceDim (orthComp V) := by
    rw [← hdim_map]
    exact Submodule.finrank_mono hmap_le
  have hsum := subspaceDim_add_orthComp V
  omega

/-- `innerProdCube k` is a `(k + 1)`-affine disperser on `2 * k` variables. -/
theorem innerProdCube_isAffineDisperser (k : ℕ) :
    IsAffineDisperser (2 * k) (k + 1) (innerProdCube k) := by
  intro V a hdim
  by_contra hno
  push Not at hno
  have hconst : ∀ v : Assignment (2 * k), vecZMod v ∈ V →
      innerProdCube k (vecXor a v) = innerProdCube k a := by
    intro v hv
    have h0 : vecZMod (vecXor a a) ∈ V := by
      have haa : vecXor a a = fun _ => false := by funext idx; simp [vecXor]
      have hz : vecZMod (fun _ : Fin (2 * k) => false) = 0 := by funext idx; simp [vecZMod]
      rw [haa, hz]; exact V.zero_mem
    have hx : vecZMod (vecXor (vecXor a v) a) ∈ V := by
      have hxv : vecXor (vecXor a v) a = v := by
        funext idx; dsimp only [vecXor]; cases a idx <;> cases v idx <;> rfl
      rwa [hxv]
    exact hno (vecXor a v) a hx h0
  have hle := subspaceDim_le_of_innerProdCube_const k V a (innerProdCube k a) hconst
  omega

/-- `ipZero k` (`IP_k`) is a `(k + 1)`-affine disperser on `2 * k` variables. -/
theorem ipZero_isAffineDisperser (k : ℕ) :
    IsAffineDisperser (2 * k) (k + 1) (ipZero k) := by
  intro V a hdim
  obtain ⟨x, y, hx, hy, hne⟩ := innerProdCube_isAffineDisperser k V a hdim
  refine ⟨x, y, hx, hy, fun heq => hne ?_⟩
  dsimp only [ipZero] at heq
  exact Bool.not_inj heq

/-- **Repaired Lemma 27 (`fgt22_lemma27_ip_parity_sigma3t_lb`):**
For every `k ≥ 1` and `t ≥ 1`, any `Σ₃^t` circuit `C` computing `ipZero k` (or `innerProdCube k`)
satisfies `2 ^ k ≤ (2 * C.size) ^ t` and `(2 : ℝ) ^ ((k : ℝ) / (t : ℝ)) ≤ 2 * (C.size : ℝ)`,
obtained by restricting `y = 1^k` and applying the repaired PPZ parity lower bound. -/
theorem fgt22_lemma27_ip_parity_sigma3t_lb {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (b : Bool) (C : Sigma3kCircuit (2 * k) t)
    (hComp : C.Computes (fun z => xor b (innerProdCube k z))) :
    2 ^ k ≤ (2 * C.size) ^ t ∧ (2 : ℝ) ^ ((k : ℝ) / (t : ℝ)) ≤ 2 * (C.size : ℝ) := by
  let I : Finset (Fin (2 * k)) := Finset.univ.image (xIdx k)
  let e : Fin k ≃ {v : Fin (2 * k) // v ∈ I} :=
    { toFun := fun i => ⟨xIdx k i, mem_image.2 ⟨i, mem_univ i, rfl⟩⟩
      invFun := fun v =>
        ⟨v.1.val, by
          rcases mem_image.1 v.2 with ⟨i, _, hi⟩
          rw [← hi]; exact i.isLt⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun v => Subtype.ext (Fin.ext rfl) }
  let ρ : Assignment (2 * k) := fun _ => true
  let C' : Sigma3kCircuit k t := C.restrict I e ρ
  have hC'_comp : C'.Computes (affineParity k b) := by
    intro τ
    rw [Sigma3kCircuit.eval_restrict, hComp]
    have hsplitL : splitLeft (mergeAssign I e ρ τ) = τ := by
      funext i
      have hmem : xIdx k i ∈ I := mem_image.2 ⟨i, mem_univ i, rfl⟩
      dsimp only [splitLeft]
      change mergeAssign I e ρ τ (xIdx k i) = τ i
      rw [mergeAssign_mem e ρ τ hmem]
      rfl
    have hsplitR : splitRight (mergeAssign I e ρ τ) = fun _ => true := by
      funext i
      have hnot : yIdx k i ∉ I := by
        intro hmem
        rcases mem_image.1 hmem with ⟨j, _, hj⟩
        exact xIdx_ne_yIdx k j i hj
      dsimp only [splitRight]
      change mergeAssign I e ρ τ (yIdx k i) = true
      rw [mergeAssign_notMem e ρ τ hnot]
    dsimp only [innerProdCube, affineParity]
    rw [hsplitL, hsplitR, innerProdBool_eq_card_mod_two]
    simp
  have hppz := ppz_sigma3t_affineParity_lb hk ht b C' hC'_comp
  simpa [C', Sigma3kCircuit.size_restrict] using hppz

/-- **Lemma 27 Corollaries (`Σ₃²` and `Σ₃³` for `ipZero k`):**
every `Σ₃²` circuit for `ipZero k` satisfies `2 ^ k ≤ (2 * C.size) ^ 2` (`2 * size ≥ 2^{k/2}`),
and every `Σ₃³` circuit for `ipZero k` satisfies `2 ^ k ≤ (2 * C.size) ^ 3` (`2 * size ≥ 2^{k/3}`). -/
theorem fgt22_lemma27_ipZero_sigma32_and_sigma33_lb {k : ℕ} (hk : 1 ≤ k) :
    (∀ C : Sigma3kCircuit (2 * k) 2, C.Computes (ipZero k) →
      2 ^ k ≤ (2 * C.size) ^ 2 ∧ (2 : ℝ) ^ ((k : ℝ) / 2) ≤ 2 * (C.size : ℝ)) ∧
    (∀ C : Sigma3kCircuit (2 * k) 3, C.Computes (ipZero k) →
      2 ^ k ≤ (2 * C.size) ^ 3 ∧ (2 : ℝ) ^ ((k : ℝ) / 3) ≤ 2 * (C.size : ℝ)) := by
  have heq : (fun z => xor true (innerProdCube k z)) = ipZero k := by
    funext z; simp [ipZero]
  constructor
  · intro C hComp
    have h := fgt22_lemma27_ip_parity_sigma3t_lb hk (by omega : 1 ≤ 2) true C (heq.symm ▸ hComp)
    simpa using h
  · intro C hComp
    have h := fgt22_lemma27_ip_parity_sigma3t_lb hk (by omega : 1 ≤ 3) true C (heq.symm ▸ hComp)
    simpa using h

/-- Exact Turán clique count `turanCliqueCount (2 * k) k = 3 ^ k` for `k ≥ 1`. -/
theorem turanCliqueCount_two_mul_self {k : ℕ} (hk : 1 ≤ k) :
    turanCliqueCount (2 * k) k = 3 ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : 2 * k / k = 2 := Nat.mul_div_cancel 2 (by omega : 0 < k)
  have hmod : 2 * k % k = 0 := by rw [mul_comm]; exact Nat.mul_mod_right k 2
  simp [turanCliqueCount, hk0, hdiv, hmod]

/-- **Theorem 28 (`ipZero` polarity):**
Every `2`-CNF `φ` on `2 * k` variables consistent with `ipZero k` (`φ ≤ IP_k`) has at most `3 ^ k`
satisfying assignments. -/
theorem fgt22_theorem28_ipZero_card_le {k : ℕ} {φ : CNF (2 * k)} (h2 : IsKCNF 2 φ)
    (hCons : ∀ σ, cnfHolds σ φ → ipZero k σ = true) :
    (satSet φ).card ≤ 3 ^ k := by
  cases k with
  | zero =>
    calc (satSet φ).card ≤ (Finset.univ : Finset (Assignment 0)).card := card_le_univ _
      _ = 1 := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
      _ = 3 ^ 0 := rfl
  | succ m =>
    have hDisp := ipZero_isAffineDisperser (m + 1)
    have haf : afDim (satSet φ) ≤ m + 1 := afDim_le_of_isAffineDisperser hDisp hCons
    by_cases hpr0 : prDim (satSet φ) = 0
    · exact (fgt22_lemma20_twocnf_pr_zero h2 hpr0).trans (Nat.one_le_pow _ _ (by omega))
    · have hpr1 : 1 ≤ prDim (satSet φ) := by omega
      have hpr_le : prDim (satSet φ) ≤ m + 1 := (prDim_le_afDim (satSet φ)).trans haf
      have h20 := (fgt22_lemma20_twocnf_size_bound (by omega : 1 ≤ m + 1) h2 hpr_le).1
      rwa [turanCliqueCount_two_mul_self (by omega : 1 ≤ m + 1)] at h20

/-- **Theorem 28 (`innerProdCube` / `¬IP_k` polarity, `[FGT22-E6]`):**
Every `2`-CNF `φ` on `2 * k` variables consistent with `innerProdCube k` (`φ ≤ ¬IP_k`) ALSO has
at most `3 ^ k` satisfying assignments. (Needed for the `8 · 3^{k-2}` bound in Theorem 31!) -/
theorem fgt22_theorem28_ipOne_card_le {k : ℕ} {φ : CNF (2 * k)} (h2 : IsKCNF 2 φ)
    (hCons : ∀ σ, cnfHolds σ φ → innerProdCube k σ = true) :
    (satSet φ).card ≤ 3 ^ k := by
  cases k with
  | zero =>
    calc (satSet φ).card ≤ (Finset.univ : Finset (Assignment 0)).card := card_le_univ _
      _ = 1 := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
      _ = 3 ^ 0 := rfl
  | succ m =>
    have hDisp := innerProdCube_isAffineDisperser (m + 1)
    have haf : afDim (satSet φ) ≤ m + 1 := afDim_le_of_isAffineDisperser hDisp hCons
    by_cases hpr0 : prDim (satSet φ) = 0
    · exact (fgt22_lemma20_twocnf_pr_zero h2 hpr0).trans (Nat.one_le_pow _ _ (by omega))
    · have hpr_le : prDim (satSet φ) ≤ m + 1 := (prDim_le_afDim (satSet φ)).trans haf
      have h20 := (fgt22_lemma20_twocnf_size_bound (by omega : 1 ≤ m + 1) h2 hpr_le).1
      rwa [turanCliqueCount_two_mul_self (by omega : 1 ≤ m + 1)] at h20

/-- The canonical extremal `2`-CNF `⋀_{i=0}^{k-1} (¬x_i ∨ ¬y_i)` consistent with `ipZero k`. -/
def extremalIPTwoCNF (k : ℕ) : CNF (2 * k) :=
  Finset.univ.image fun i : Fin k => ({⟨xIdx k i, false⟩, ⟨yIdx k i, false⟩} : Clause (2 * k))

/-- `extremalIPTwoCNF k` is a `2`-CNF. -/
theorem isKCNF_extremalIPTwoCNF (k : ℕ) : IsKCNF 2 (extremalIPTwoCNF k) := by
  intro C hC
  rcases mem_image.1 hC with ⟨i, _, rfl⟩
  exact card_le_two

/-- Semantic characterization of `extremalIPTwoCNF k`: `σ` satisfies it iff `x_i ∧ y_i = false`
for every pair `i : Fin k`. -/
theorem cnfHolds_extremalIPTwoCNF_iff (k : ℕ) (σ : Assignment (2 * k)) :
    cnfHolds σ (extremalIPTwoCNF k) ↔
      ∀ i : Fin k, ¬ (σ (xIdx k i) = true ∧ σ (yIdx k i) = true) := by
  constructor
  · intro h i ⟨hx, hy⟩
    have hmem : ({⟨xIdx k i, false⟩, ⟨yIdx k i, false⟩} : Clause (2 * k)) ∈ extremalIPTwoCNF k :=
      mem_image.2 ⟨i, mem_univ i, rfl⟩
    rcases h _ hmem with ⟨l, hl, hσl⟩
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · rw [hx] at hσl; exact Bool.noConfusion hσl
    · rw [hy] at hσl; exact Bool.noConfusion hσl
  · intro h C hC
    rcases mem_image.1 hC with ⟨i, _, rfl⟩
    have hi := h i
    cases hx : σ (xIdx k i)
    · exact ⟨⟨xIdx k i, false⟩, mem_insert_self _ _, hx⟩
    · cases hy : σ (yIdx k i)
      · exact ⟨⟨yIdx k i, false⟩, mem_insert_of_mem (mem_singleton_self _), hy⟩
      · exact absurd ⟨hx, hy⟩ hi

/-- `extremalIPTwoCNF k` is consistent with `ipZero k`. -/
theorem extremalIPTwoCNF_consistent (k : ℕ) :
    ∀ σ, cnfHolds σ (extremalIPTwoCNF k) → ipZero k σ = true := by
  intro σ hσ
  have hall := (cnfHolds_extremalIPTwoCNF_iff k σ).1 hσ
  rw [ipZero_eq_decide, decide_eq_true_eq, innerProdZ2_eq_ipQuadZ2]
  dsimp only [ipQuadZ2]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := hall i
  cases hx : σ (xIdx k i) <;> cases hy : σ (yIdx k i) <;> simp [vecZMod, hx, hy] at hi ⊢

/-- Exact tightness of **Theorem 28**: `(satSet (extremalIPTwoCNF k)).card = 3 ^ k`. -/
theorem card_satSet_extremalIPTwoCNF (k : ℕ) :
    (satSet (extremalIPTwoCNF k)).card = 3 ^ k := by
  have hcard : (satSet (extremalIPTwoCNF k)).card = (Finset.univ : Finset (Fin k → Fin 3)).card := by
    apply Finset.card_bij (fun σ _ i =>
      if σ (xIdx k i) then ⟨2, by omega⟩
      else if σ (yIdx k i) then ⟨1, by omega⟩
      else ⟨0, by omega⟩)
    · intro _ _; exact mem_univ _
    · intro σ₁ h₁ σ₂ h₂ hEq
      have h1 := (cnfHolds_extremalIPTwoCNF_iff k σ₁).1 (mem_satSet.1 h₁)
      have h2 := (cnfHolds_extremalIPTwoCNF_iff k σ₂).1 (mem_satSet.1 h₂)
      funext idx
      by_cases hlt : idx.val < k
      · let i : Fin k := ⟨idx.val, hlt⟩
        have hidx : idx = xIdx k i := Fin.ext rfl
        rw [hidx]
        have hi := congrFun hEq i
        cases hx1 : σ₁ (xIdx k i) <;> cases hy1 : σ₁ (yIdx k i) <;>
          cases hx2 : σ₂ (xIdx k i) <;> cases hy2 : σ₂ (yIdx k i) <;>
          simp [hx1, hy1, hx2, hy2] at hi ⊢
      · let i : Fin k := ⟨idx.val - k, by omega⟩
        have hidx : idx = yIdx k i := Fin.ext (by dsimp [yIdx, i]; omega)
        rw [hidx]
        have hi := congrFun hEq i
        have h1i := h1 i; have h2i := h2 i
        cases hx1 : σ₁ (xIdx k i) <;> cases hy1 : σ₁ (yIdx k i) <;>
          cases hx2 : σ₂ (xIdx k i) <;> cases hy2 : σ₂ (yIdx k i) <;>
          simp [hx1, hy1, hx2, hy2] at hi h1i h2i ⊢
    · intro f _
      let σ : Assignment (2 * k) := fun idx =>
        if h : idx.val < k then decide ((f ⟨idx.val, h⟩).val = 2)
        else decide ((f ⟨idx.val - k, by omega⟩).val = 1)
      have hσx : ∀ i : Fin k, σ (xIdx k i) = decide ((f i).val = 2) := fun i => by
        simp [σ, xIdx, i.isLt]
      have hσy : ∀ i : Fin k, σ (yIdx k i) = decide ((f i).val = 1) := fun i => by
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [σ, yIdx, hnot, ↓reduceDIte]
        have heq : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        rw [heq]
      refine ⟨σ, mem_satSet.2 ((cnfHolds_extremalIPTwoCNF_iff k σ).2 fun i ⟨hx, hy⟩ => ?_), ?_⟩
      · rw [hσx i, decide_eq_true_eq] at hx
        rw [hσy i, decide_eq_true_eq] at hy
        omega
      · funext i
        rw [hσx i, hσy i]
        rcases f i with ⟨v, hv⟩
        interval_cases v <;> rfl
  rw [hcard, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ## Section 2: Semantic Closure (`Fact 29`), Pair Orientation (`[FGT22-E6]`), & Repaired `Lemma 30` -/

/-- Semantic `2`-CNF transitive closure `tc φ`: all clauses of width `≤ 2` semantically implied by
`φ`. Automatically closed under `2`-CNF resolution and equivalent to `φ`. -/
def tc {n : ℕ} (φ : CNF n) : CNF n :=
  Finset.univ.filter fun C : Clause n => C.card ≤ 2 ∧ ∀ σ : Assignment n, cnfHolds σ φ → clauseHolds σ C

/-- `tc φ` is a `2`-CNF. -/
theorem isKCNF_tc {n : ℕ} (φ : CNF n) : IsKCNF 2 (tc φ) :=
  fun _ hC => (mem_filter.1 hC).2.1

/-- For any `2`-CNF `φ`, `tc φ` is semantically equivalent to `φ`. -/
theorem cnfHolds_tc_iff {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) (σ : Assignment n) :
    cnfHolds σ (tc φ) ↔ cnfHolds σ φ := by
  constructor
  · intro h C hC
    exact h C (mem_filter.2 ⟨mem_univ C, h2 C hC, fun τ hτ => hτ C hC⟩)
  · intro h C hC
    exact (mem_filter.1 hC).2.2 σ h

/-- Resolution closure of `tc φ`: `{a, b} ∈ tc φ` and `{litNeg b, c} ∈ tc φ` imply `{a, c} ∈ tc φ`. -/
theorem tc_resolve {n : ℕ} {φ : CNF n} {a b c : Lit n}
    (h1 : ({a, b} : Clause n) ∈ tc φ) (h2 : ({litNeg b, c} : Clause n) ∈ tc φ) :
    ({a, c} : Clause n) ∈ tc φ := by
  refine mem_filter.2 ⟨mem_univ _, card_le_two, fun σ hσ => ?_⟩
  have hs1 := (mem_filter.1 h1).2.2 σ hσ
  have hs2 := (mem_filter.1 h2).2.2 σ hσ
  rcases hs1 with ⟨l1, hl1, hσ1⟩
  simp only [mem_insert, mem_singleton] at hl1
  rcases hl1 with hl1 | hl1
  · rw [hl1] at hσ1
    exact ⟨a, mem_insert_self _ _, hσ1⟩
  · rw [hl1] at hσ1
    rcases hs2 with ⟨l2, hl2, hσ2⟩
    simp only [mem_insert, mem_singleton] at hl2
    rcases hl2 with hl2 | hl2
    · exfalso
      rw [hl2] at hσ2
      have hn : ¬ litHolds σ b := (litHolds_litNeg σ b).1 hσ2
      exact hn hσ1
    · rw [hl2] at hσ2
      exact ⟨c, mem_insert_of_mem (mem_singleton_self _), hσ2⟩

/-- **Fact 29 (`fgt22_fact29_tc_width_two`):**
For a satisfiable `2`-CNF `φ`, `φ` implies no forced variable (`∀ z α, ∃ σ ∈ satSet φ, σ z ≠ α`)
if and only if every clause in `tc φ` has width exactly `2`. -/
theorem fgt22_fact29_tc_width_two {n : ℕ} {φ : CNF n} (hsat : (satSet φ).Nonempty) :
    (∀ (z : Fin n) (α : Bool), ∃ σ ∈ satSet φ, σ z ≠ α) ↔
      ∀ C ∈ tc φ, C.card = 2 := by
  constructor
  · intro hno C hC
    have hle : C.card ≤ 2 := (mem_filter.1 hC).2.1
    have himp := (mem_filter.1 hC).2.2
    have hne0 : C.card ≠ 0 := by
      intro h0
      rcases hsat with ⟨σ, hσ⟩
      rcases himp σ (mem_satSet.1 hσ) with ⟨l, hl, _⟩
      rw [card_eq_zero.1 h0] at hl
      exact notMem_empty l hl
    have hne1 : C.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.1 h1 with ⟨l, rfl⟩
      rcases hno l.var l.val with ⟨σ, hσ, hne⟩
      rcases himp σ (mem_satSet.1 hσ) with ⟨l', hl', hσl'⟩
      rw [mem_singleton.1 hl'] at hσl'
      exact hne hσl'
    omega
  · intro hall z α
    by_contra hforced
    push Not at hforced
    have hunit : ({⟨z, α⟩} : Clause n) ∈ tc φ := by
      refine mem_filter.2 ⟨mem_univ _, by simp, fun σ hσ => ?_⟩
      exact ⟨⟨z, α⟩, mem_singleton_self _, hforced σ (mem_satSet.2 hσ)⟩
    have h2 := hall {⟨z, α⟩} hunit
    simp at h2

/-- Helper function for `orientPerm`: swaps `x_i ↔ y_i` when `swap i = true`. -/
private def orientFun {k : ℕ} (swap : Fin k → Bool) (idx : Fin (2 * k)) : Fin (2 * k) :=
  if h : idx.val < k then
    if swap ⟨idx.val, h⟩ then yIdx k ⟨idx.val, h⟩ else idx
  else
    if swap ⟨idx.val - k, by omega⟩ then xIdx k ⟨idx.val - k, by omega⟩ else idx

/-- Helper: `orientFun swap` is an involution. -/
private theorem orientFun_involutive {k : ℕ} (swap : Fin k → Bool) (idx : Fin (2 * k)) :
    orientFun swap (orientFun swap idx) = idx := by
  by_cases h : idx.val < k
  · by_cases hs : swap ⟨idx.val, h⟩ = true
    · have h1 : orientFun swap idx = yIdx k ⟨idx.val, h⟩ := by
        simp [orientFun, h, hs]
      rw [h1]
      have hnot : ¬ ((yIdx k ⟨idx.val, h⟩).val < k) := by dsimp [yIdx]; omega
      have heq : (⟨(yIdx k ⟨idx.val, h⟩).val - k, by dsimp [yIdx]; omega⟩ : Fin k) =
          ⟨idx.val, h⟩ := Fin.ext (by dsimp [yIdx]; omega)
      dsimp only [orientFun]
      simp only [hnot, ↓reduceDIte, heq, hs, ↓reduceIte]
      exact Fin.ext rfl
    · have h1 : orientFun swap idx = idx := by simp [orientFun, h, hs]
      rw [h1, h1]
  · by_cases hs : swap ⟨idx.val - k, by omega⟩ = true
    · have h1 : orientFun swap idx = xIdx k ⟨idx.val - k, by omega⟩ := by
        simp [orientFun, h, hs]
      rw [h1]
      have hlt : (xIdx k ⟨idx.val - k, by omega⟩).val < k := by dsimp [xIdx]; omega
      have heq : (⟨(xIdx k ⟨idx.val - k, by omega⟩).val, hlt⟩ : Fin k) =
          ⟨idx.val - k, by omega⟩ := Fin.ext rfl
      dsimp only [orientFun]
      simp only [hlt, ↓reduceDIte, heq, hs, ↓reduceIte]
      exact Fin.ext (by dsimp [yIdx]; omega)
    · have h1 : orientFun swap idx = idx := by simp [orientFun, h, hs]
      rw [h1, h1]

/-- **`[FGT22-E6]` Coordinate Pair-Swap Permutation on `Fin (2 * k)`:**
swaps `xIdx k i ↔ yIdx k i` whenever `swap i = true`, and leaves all other coordinates fixed. -/
def orientPerm {k : ℕ} (swap : Fin k → Bool) : Equiv.Perm (Fin (2 * k)) where
  toFun := orientFun swap
  invFun := orientFun swap
  left_inv := orientFun_involutive swap
  right_inv := orientFun_involutive swap

/-- `orientPerm` on `xIdx k i`. -/
@[simp] theorem orientPerm_xIdx {k : ℕ} (swap : Fin k → Bool) (i : Fin k) :
    orientPerm swap (xIdx k i) = if swap i then yIdx k i else xIdx k i := by
  dsimp only [orientPerm, Equiv.coe_fn_mk, orientFun, xIdx]
  simp [i.isLt]

/-- `orientPerm` on `yIdx k i`. -/
@[simp] theorem orientPerm_yIdx {k : ℕ} (swap : Fin k → Bool) (i : Fin k) :
    orientPerm swap (yIdx k i) = if swap i then xIdx k i else yIdx k i := by
  have hnot : ¬ (k + i.val < k) := by omega
  have heq : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
  dsimp only [orientPerm, Equiv.coe_fn_mk, orientFun, yIdx]
  simp only [hnot, ↓reduceDIte, heq]

/-- `orientPerm swap` is an involution (`orientPerm swap (orientPerm swap idx) = idx`). -/
@[simp] theorem orientPerm_involutive {k : ℕ} (swap : Fin k → Bool) (idx : Fin (2 * k)) :
    orientPerm swap (orientPerm swap idx) = idx :=
  (orientPerm swap).left_inv idx

/-- Apply `orientPerm swap` to an assignment `σ : Assignment (2 * k)`. -/
def orientAssign {k : ℕ} (swap : Fin k → Bool) (σ : Assignment (2 * k)) : Assignment (2 * k) :=
  fun idx => σ (orientPerm swap idx)

/-- `orientAssign swap` is an involution. -/
@[simp] theorem orientAssign_involutive {k : ℕ} (swap : Fin k → Bool) (σ : Assignment (2 * k)) :
    orientAssign swap (orientAssign swap σ) = σ := by
  funext idx; simp [orientAssign]

/-- `orientAssign swap` preserves `innerProdZ2`, `innerProdCube`, and `ipZero`. -/
theorem ipZero_orientAssign {k : ℕ} (swap : Fin k → Bool) (σ : Assignment (2 * k)) :
    ipZero k (orientAssign swap σ) = ipZero k σ := by
  rw [ipZero_eq_decide, ipZero_eq_decide, innerProdZ2_eq_ipQuadZ2, innerProdZ2_eq_ipQuadZ2]
  congr 1; congr 1
  dsimp only [ipQuadZ2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecZMod, orientAssign, orientPerm_xIdx, orientPerm_yIdx]
  cases swap i <;> simp [mul_comm]

/-- Apply `orientPerm swap` to every literal in a clause. -/
def orientClause {k : ℕ} (swap : Fin k → Bool) (C : Clause (2 * k)) : Clause (2 * k) :=
  C.image fun l => ⟨orientPerm swap l.var, l.val⟩

/-- Apply `orientPerm swap` to every clause in a CNF formula. -/
def orientCNF {k : ℕ} (swap : Fin k → Bool) (φ : CNF (2 * k)) : CNF (2 * k) :=
  φ.image (orientClause swap)

/-- `orientCNF` preserves `IsKCNF w`. -/
theorem isKCNF_orientCNF {k w : ℕ} (swap : Fin k → Bool) {φ : CNF (2 * k)} (hw : IsKCNF w φ) :
    IsKCNF w (orientCNF swap φ) := by
  intro D hD
  rcases mem_image.1 hD with ⟨C, hC, rfl⟩
  exact card_image_le.trans (hw C hC)

/-- Semantic equivalence of `orientCNF`: `σ` satisfies `orientCNF swap φ` iff `orientAssign swap σ`
satisfies `φ`. -/
theorem cnfHolds_orientCNF_iff {k : ℕ} (swap : Fin k → Bool) (φ : CNF (2 * k))
    (σ : Assignment (2 * k)) :
    cnfHolds σ (orientCNF swap φ) ↔ cnfHolds (orientAssign swap σ) φ := by
  constructor
  · intro h C hC
    rcases h (orientClause swap C) (mem_image.2 ⟨C, hC, rfl⟩) with ⟨l', hl', hσl'⟩
    rcases mem_image.1 hl' with ⟨l, hlC, rfl⟩
    exact ⟨l, hlC, hσl'⟩
  · intro h D hD
    rcases mem_image.1 hD with ⟨C, hC, rfl⟩
    rcases h C hC with ⟨l, hlC, hσl⟩
    exact ⟨⟨orientPerm swap l.var, l.val⟩, mem_image.2 ⟨l, hlC, rfl⟩, hσl⟩

/-- `orientCNF` preserves consistency with `ipZero k`. -/
theorem orientCNF_consistent {k : ℕ} (swap : Fin k → Bool) {φ : CNF (2 * k)}
    (hCons : ∀ σ, cnfHolds σ φ → ipZero k σ = true) :
    ∀ σ, cnfHolds σ (orientCNF swap φ) → ipZero k σ = true := by
  intro σ hσ
  have h1 := hCons (orientAssign swap σ) ((cnfHolds_orientCNF_iff swap φ σ).1 hσ)
  rwa [ipZero_orientAssign] at h1

/-- `orientCNF` preserves the number of satisfying assignments. -/
theorem card_satSet_orientCNF {k : ℕ} (swap : Fin k → Bool) (φ : CNF (2 * k)) :
    (satSet (orientCNF swap φ)).card = (satSet φ).card := by
  apply Finset.card_bij (fun σ _ => orientAssign swap σ)
  · intro σ hσ; exact mem_satSet.2 ((cnfHolds_orientCNF_iff swap φ σ).1 (mem_satSet.1 hσ))
  · intro σ₁ _ σ₂ _ hEq
    have h := congrArg (orientAssign swap) hEq
    simpa using h
  · intro τ hτ
    refine ⟨orientAssign swap τ, mem_satSet.2 ((cnfHolds_orientCNF_iff swap φ _).2 ?_),
      orientAssign_involutive swap τ⟩
    simpa using mem_satSet.1 hτ

/-- Pair-product invariance under `orientCNF`: `orientCNF swap φ ⊨ (x_i y_i = 0)` iff
`φ ⊨ (x_i y_i = 0)`. -/
theorem orientCNF_pair_zero_iff {k : ℕ} (swap : Fin k → Bool) (φ : CNF (2 * k)) (i : Fin k) :
    (∀ σ, cnfHolds σ (orientCNF swap φ) → ¬ (σ (xIdx k i) = true ∧ σ (yIdx k i) = true)) ↔
      (∀ σ, cnfHolds σ φ → ¬ (σ (xIdx k i) = true ∧ σ (yIdx k i) = true)) := by
  have hpt : ∀ σ : Assignment (2 * k),
      (orientAssign swap σ (xIdx k i) = true ∧ orientAssign swap σ (yIdx k i) = true) ↔
        (σ (xIdx k i) = true ∧ σ (yIdx k i) = true) := by
    intro σ
    dsimp only [orientAssign]
    rw [orientPerm_xIdx, orientPerm_yIdx]
    cases swap i <;> simp [and_comm]
  constructor
  · intro h σ hσ hxy
    have hσ' : cnfHolds (orientAssign swap σ) (orientCNF swap φ) :=
      (cnfHolds_orientCNF_iff swap φ _).2 (by simpa using hσ)
    exact h (orientAssign swap σ) hσ' ((hpt σ).2 hxy)
  · intro h σ hσ hxy
    have hσ' := (cnfHolds_orientCNF_iff swap φ σ).1 hσ
    exact h (orientAssign swap σ) hσ' ((hpt σ).2 hxy)

/-- Helper: variables belonging to pairs in `J ⊆ Fin k`. -/
private def pairVars {k : ℕ} (J : Finset (Fin k)) : Finset (Fin (2 * k)) :=
  J.image (xIdx k) ∪ J.image (yIdx k)

/-- Membership characterization of `pairVars J`. -/
private theorem mem_pairVars_iff {k : ℕ} (J : Finset (Fin k)) (v : Fin (2 * k)) :
    v ∈ pairVars J ↔ (∃ i ∈ J, v = xIdx k i) ∨ (∃ i ∈ J, v = yIdx k i) := by
  simp only [pairVars, mem_union, mem_image, eq_comm]

/-- Helper: finite directed functional graph without self-loops has a directed cycle of length
at least `2`, yielding two distinct vertices that mutually reach each other. -/
private theorem exists_distinct_mutual_reach {α : Type*} [DecidableEq α]
    {J : Finset α} (hJne : J.Nonempty) {R : α → α → Prop}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hStep : ∀ x ∈ J, ∃ y ∈ J, y ≠ x ∧ R x y) :
    ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ R x y ∧ R y x := by
  classical
  -- Choose a successor function `next : J → J` with `next v ≠ v` and `R v (next v)`.
  let next : {x // x ∈ J} → {x // x ∈ J} := fun v =>
    let h := Classical.choose_spec (hStep v.1 v.2)
    ⟨Classical.choose (hStep v.1 v.2), h.1⟩
  have hnext_ne : ∀ v : {x // x ∈ J}, next v ≠ v := fun v hEq =>
    (Classical.choose_spec (hStep v.1 v.2)).2.1 (congrArg Subtype.val hEq)
  have hnext_R : ∀ v : {x // x ∈ J}, R v.1 (next v).1 := fun v =>
    (Classical.choose_spec (hStep v.1 v.2)).2.2
  -- Define the orbit `orb t := next^[t] v0`.
  obtain ⟨v0, hv0⟩ := hJne
  let orb : ℕ → {x // x ∈ J} := fun t => next^[t] ⟨v0, hv0⟩
  have horb_reach : ∀ a b : ℕ, a ≤ b → R (orb a).1 (orb b).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact hRefl _
    | succ d ih =>
      have hstep : orb (a + (d + 1)) = next (orb (a + d)) := by
        dsimp only [orb]; rw [← add_assoc, Function.iterate_succ_apply']
      rw [hstep]
      exact hTrans _ _ _ (ih (by omega)) (hnext_R _)
  -- Pigeonhole on `Fin (J.card + 1) → {x // x ∈ J}` finds `a < b` with `orb a = orb b`.
  have hlt : Fintype.card {x // x ∈ J} < Fintype.card (Fin (J.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  obtain ⟨i1, i2, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (J.card + 1) => orb t.val) hlt
  have hpair : ∃ a b : ℕ, a < b ∧ orb a = orb b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨i1.val, i2.val, h, hEq⟩
    · exact ⟨i2.val, i1.val, h, hEq.symm⟩
  rcases hpair with ⟨a, b, hab, hEq_ab⟩
  have hnext_eq : orb (a + 1) = next (orb a) := by
    dsimp only [orb]; exact Function.iterate_succ_apply' next a ⟨v0, hv0⟩
  refine ⟨(orb a).1, (orb a).2, (orb (a + 1)).1, (orb (a + 1)).2, ?_, ?_, ?_⟩
  · intro hsame
    have hsub : orb (a + 1) = orb a := Subtype.ext hsame.symm
    rw [hnext_eq] at hsub
    exact hnext_ne (orb a) hsub
  · exact horb_reach a (a + 1) (by omega)
  · rw [hEq_ab]
    exact horb_reach (a + 1) b (by omega)

/-- **Lemma 30 (`fgt22_lemma30_aligned_disagree_dichotomy`):**
Let `φ` be a `2`-CNF consistent with `ipZero k`, let `J ⊆ Fin k` be nonempty, and let
`σ, τ ∈ satSet φ` agree outside `J` while satisfying `σ(x_i) = false, σ(y_i) = true` and
`τ(x_i) = true, τ(y_i) = false` on every `i ∈ J`. Then either:
1. `∃ i ∈ J, ∀ z, cnfHolds z φ → ¬ (z (xIdx k i) = true ∧ z (yIdx k i) = true)`, or
2. `∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∀ z, cnfHolds z φ → z (xIdx k i) = z (xIdx k j)`. -/
theorem fgt22_lemma30_aligned_disagree_dichotomy {k : ℕ} {φ : CNF (2 * k)} (h2 : IsKCNF 2 φ)
    (hCons : ∀ z, cnfHolds z φ → ipZero k z = true)
    {J : Finset (Fin k)} (hJne : J.Nonempty)
    {σ τ : Assignment (2 * k)} (hσ : cnfHolds σ φ) (hτ : cnfHolds τ φ)
    (hσJ : ∀ i ∈ J, σ (xIdx k i) = false ∧ σ (yIdx k i) = true)
    (hτJ : ∀ i ∈ J, τ (xIdx k i) = true ∧ τ (yIdx k i) = false)
    (hOut : ∀ i : Fin k, i ∉ J →
      σ (xIdx k i) = τ (xIdx k i) ∧ σ (yIdx k i) = τ (yIdx k i)) :
    (∃ i ∈ J, ∀ z, cnfHolds z φ → ¬ (z (xIdx k i) = true ∧ z (yIdx k i) = true)) ∨
    (∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∀ z, cnfHolds z φ → z (xIdx k i) = z (xIdx k j)) := by
  -- Step 1: Isolate `ΦJ := {C ∈ φ | ∀ l ∈ C, l.var ∈ pairVars J}`.
  -- Because `σ` and `τ` disagree on EVERY variable in `pairVars J` and agree outside, any clause
  -- `C ∈ φ \ ΦJ` MUST already be satisfied outside `pairVars J` by `σ` (and `τ`)!
  let ΦJ : CNF (2 * k) := φ.filter fun C => ∀ l ∈ C, l.var ∈ pairVars J
  have hOut_var : ∀ v : Fin (2 * k), v ∉ pairVars J → σ v = τ v := by
    intro v hv
    by_cases hlt : v.val < k
    · let i : Fin k := ⟨v.val, hlt⟩
      have hveq : v = xIdx k i := Fin.ext rfl
      have hiNot : i ∉ J := fun hi => hv ((mem_pairVars_iff J v).2 (Or.inl ⟨i, hi, hveq⟩))
      rw [hveq]; exact (hOut i hiNot).1
    · let i : Fin k := ⟨v.val - k, by omega⟩
      have hveq : v = yIdx k i := Fin.ext (by dsimp [yIdx, i]; omega)
      have hiNot : i ∉ J := fun hi => hv ((mem_pairVars_iff J v).2 (Or.inr ⟨i, hi, hveq⟩))
      rw [hveq]; exact (hOut i hiNot).2
  have hIn_opp : ∀ v ∈ pairVars J, σ v = !τ v := by
    intro v hv
    rcases (mem_pairVars_iff J v).1 hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [(hσJ i hi).1, (hτJ i hi).1]; rfl
    · rw [(hσJ i hi).2, (hτJ i hi).2]; rfl
  have hEquiv_out : ∀ z : Assignment (2 * k),
      (∀ v, v ∉ pairVars J → z v = σ v) → (cnfHolds z φ ↔ cnfHolds z ΦJ) := by
    intro z hzOut
    constructor
    · intro hz C hC; exact hz C (mem_filter.1 hC).1
    · intro hz C hC
      by_cases hall : ∀ l ∈ C, l.var ∈ pairVars J
      · exact hz C (mem_filter.2 ⟨hC, hall⟩)
      · push Not at hall
        rcases hall with ⟨l0, hl0C, hl0Not⟩
        -- Since `C.card ≤ 2` and `l0.var ∉ pairVars J`, some literal outside `pairVars J` is true in `σ`!
        by_cases hsatOut : ∃ l ∈ C, l.var ∉ pairVars J ∧ σ l.var = l.val
        · rcases hsatOut with ⟨l, hlC, hlNot, hlVal⟩
          exact ⟨l, hlC, by rw [hzOut l.var hlNot, hlVal]⟩
        · exfalso
          push Not at hsatOut
          rcases hσ C hC with ⟨l1, hl1C, hσl1⟩
          have hl1In : l1.var ∈ pairVars J := by
            by_contra hnot; exact hsatOut l1 hl1C hnot hσl1
          rcases hτ C hC with ⟨l2, hl2C, hτl2⟩
          have hl2In : l2.var ∈ pairVars J := by
            by_contra hnot
            rw [← hOut_var l2.var hnot] at hτl2
            exact hsatOut l2 hl2C hnot hτl2
          have hl1_ne_l0 : l1 ≠ l0 := fun h => hl0Not (h ▸ hl1In)
          have hl2_ne_l0 : l2 ≠ l0 := fun h => hl0Not (h ▸ hl2In)
          -- Since `C.card ≤ 2` and `l0, l1, l2 ∈ C` with `l1 ≠ l0` and `l2 ≠ l0`, we must have `l1 = l2`!
          have hl12 : l1 = l2 := by
            by_contra hne
            have h3 : ({l0, l1, l2} : Clause (2 * k)) ⊆ C := by
              intro l hl
              simp only [mem_insert, mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> assumption
            have hcard3 : ({l0, l1, l2} : Clause (2 * k)).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [hne]
              · simp [hl1_ne_l0.symm, hl2_ne_l0.symm]
            have hle2 := h2 C hC
            have := card_le_card h3
            omega
          subst hl12
          rw [hIn_opp l1.var hl1In, hτl2] at hσl1
          cases hv : l1.val <;> rw [hv] at hσl1 <;> exact Bool.noConfusion hσl1
  -- Step 2: Semantic `2`-CNF closure `Ψ` of `ΦJ` restricted to variables in `pairVars J`.
  -- Every `C ∈ Ψ` is globally implied by `ΦJ ⊆ φ`, hence globally implied by `φ`!
  let Ψ : CNF (2 * k) :=
    (tc ΦJ).filter fun C => ∀ l ∈ C, l.var ∈ pairVars J
  have hΨ_imp_φ : ∀ C ∈ Ψ, ∀ z : Assignment (2 * k), cnfHolds z φ → clauseHolds z C := by
    intro C hC z hz
    have hΦJ : cnfHolds z ΦJ := fun D hD => hz D (mem_filter.1 hD).1
    exact (mem_filter.1 (mem_filter.1 hC).1).2.2 z hΦJ
  have hσΦJ : cnfHolds σ ΦJ := fun C hC => hσ C (mem_filter.1 hC).1
  have hτΦJ : cnfHolds τ ΦJ := fun C hC => hτ C (mem_filter.1 hC).1
  have hΨ_card2 : ∀ C ∈ Ψ, C.card = 2 := by
    intro C hC
    have htc := (mem_filter.1 hC).1
    have hle : C.card ≤ 2 := (mem_filter.1 htc).2.1
    have himp := (mem_filter.1 htc).2.2
    have hvars := (mem_filter.1 hC).2
    have hne0 : C.card ≠ 0 := by
      intro h0
      rcases himp σ hσΦJ with ⟨l, hl, _⟩
      rw [card_eq_zero.1 h0] at hl; exact notMem_empty l hl
    have hne1 : C.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.1 h1 with ⟨l, rfl⟩
      rcases himp σ hσΦJ with ⟨l1, hl1, hσ1⟩
      rcases himp τ hτΦJ with ⟨l2, hl2, hτ2⟩
      rw [mem_singleton.1 hl1] at hσ1
      rw [mem_singleton.1 hl2] at hτ2
      rw [hIn_opp l.var (hvars l (mem_singleton_self l)), hτ2] at hσ1
      cases hv : l.val <;> rw [hv] at hσ1 <;> exact Bool.noConfusion hσ1
    omega
  -- Check Case 1: if any `i ∈ J` has `{¬x_i, ¬y_i} ∈ Ψ`, we are immediately done!
  by_cases hCase1 : ∃ i ∈ J, ({⟨xIdx k i, false⟩, ⟨yIdx k i, false⟩} : Clause (2 * k)) ∈ Ψ
  · rcases hCase1 with ⟨i, hiJ, hcl⟩
    refine Or.inl ⟨i, hiJ, fun z hz ⟨hx, hy⟩ => ?_⟩
    rcases hΨ_imp_φ _ hcl z hz with ⟨l, hl, hzl⟩
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · rw [hx] at hzl; exact Bool.noConfusion hzl
    · rw [hy] at hzl; exact Bool.noConfusion hzl
  · -- Otherwise, prove that for EVERY `i ∈ J`, there exists `j ∈ J`, `j ≠ i` with `{¬x_i, x_j} ∈ Ψ`!
    push Not at hCase1
    have hNext : ∀ i ∈ J, ∃ j ∈ J, j ≠ i ∧
        ({⟨xIdx k i, false⟩, ⟨xIdx k j, true⟩} : Clause (2 * k)) ∈ Ψ := by
      intro i hiJ
      by_contra hNoEdge
      push Not at hNoEdge
      let σ' : Assignment (2 * k) := Function.update σ (xIdx k i) true
      let A : Finset (Fin k) := J.filter fun j =>
        j ≠ i ∧ ({⟨xIdx k i, false⟩, ⟨yIdx k j, false⟩} : Clause (2 * k)) ∈ Ψ
      let σ'' : Assignment (2 * k) := fun v =>
        if ∃ j ∈ A, v = yIdx k j then false else σ' v
      have hσ''_out : ∀ v, v ∉ pairVars J → σ'' v = σ v := by
        intro v hv
        have hnoA : ¬ ∃ j ∈ A, v = yIdx k j := by
          rintro ⟨j, hjA, rfl⟩
          exact hv ((mem_pairVars_iff J _).2 (Or.inr ⟨j, (mem_filter.1 hjA).1, rfl⟩))
        have hne_xi : v ≠ xIdx k i := fun h =>
          hv ((mem_pairVars_iff J v).2 (Or.inl ⟨i, hiJ, h⟩))
        simp [σ'', hnoA, σ', Function.update_of_ne hne_xi]
      -- Compute `ipZero k σ'' = !ipZero k σ = false` (only pair `i` flips from `0` to `1`).
      have hip_false : ipZero k σ'' = false := by
        have hσ_ip : innerProdZ2 k (splitLeft σ) (splitRight σ) = 0 := by
          have h := hCons σ hσ
          rw [ipZero_eq_decide, decide_eq_true_eq] at h
          exact h
        have hdiff : innerProdZ2 k (splitLeft σ'') (splitRight σ'') +
            innerProdZ2 k (splitLeft σ) (splitRight σ) = 1 := by
          rw [innerProdZ2_eq_ipQuadZ2, innerProdZ2_eq_ipQuadZ2]
          dsimp only [ipQuadZ2]
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ s : Fin k,
              vecZMod σ'' (xIdx k s) * vecZMod σ'' (yIdx k s) +
                vecZMod σ (xIdx k s) * vecZMod σ (yIdx k s) =
              if s = i then 1 else 0 := by
            intro s
            by_cases hsi : s = i
            · subst hsi
              have hnoAx : ¬ ∃ j ∈ A, xIdx k s = yIdx k j := by
                rintro ⟨j, _, hj⟩; exact xIdx_ne_yIdx k s j hj
              have hnoAy : ¬ ∃ j ∈ A, yIdx k s = yIdx k j := by
                rintro ⟨j, hjA, hj⟩
                have hjs : j = s := yIdx_injective k hj.symm
                exact (mem_filter.1 hjA).2.1 hjs
              have hxs : σ'' (xIdx k s) = true := by simp [σ'', hnoAx, σ']
              have hys : σ'' (yIdx k s) = true := by
                simp [σ'', hnoAy, σ', Function.update_of_ne (xIdx_ne_yIdx k s s).symm, (hσJ s hiJ).2]
              simp [vecZMod, hxs, hys, (hσJ s hiJ).1, (hσJ s hiJ).2]
            · simp only [hsi, ↓reduceIte]
              by_cases hsJ : s ∈ J
              · have hnoAx : ¬ ∃ j ∈ A, xIdx k s = yIdx k j := by
                  rintro ⟨j, _, hj⟩; exact xIdx_ne_yIdx k s j hj
                have hne_xi : xIdx k s ≠ xIdx k i := fun h => hsi (xIdx_injective k h)
                have hxs : σ'' (xIdx k s) = false := by
                  simp [σ'', hnoAx, σ', Function.update_of_ne hne_xi, (hσJ s hsJ).1]
                simp [vecZMod, hxs, (hσJ s hsJ).1]
              · have hxnot : xIdx k s ∉ pairVars J := by
                  rw [mem_pairVars_iff]; rintro (⟨j, hj, heq⟩ | ⟨j, _, heq⟩)
                  · exact hsJ ((xIdx_injective k heq) ▸ hj)
                  · exact xIdx_ne_yIdx k s j heq
                have hynot : yIdx k s ∉ pairVars J := by
                  rw [mem_pairVars_iff]; rintro (⟨j, _, heq⟩ | ⟨j, hj, heq⟩)
                  · exact xIdx_ne_yIdx k j s heq.symm
                  · exact hsJ ((yIdx_injective k heq) ▸ hj)
                dsimp only [vecZMod]
                rw [hσ''_out _ hxnot, hσ''_out _ hynot]
                exact zmod2_self_add _
          rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_ite_eq']
          simp
        rw [hσ_ip, add_zero] at hdiff
        rw [ipZero_eq_decide, hdiff]
        decide
      -- Hence `σ''` falsifies some clause `D ∈ ΦJ ⊆ Ψ`!
      have hnotΦJ : ¬ cnfHolds σ'' ΦJ := by
        intro hholds
        have hholds_φ := (hEquiv_out σ'' hσ''_out).2 hholds
        have htrue := hCons σ'' hholds_φ
        rw [hip_false] at htrue
        exact Bool.noConfusion htrue
      dsimp only [cnfHolds] at hnotΦJ
      push Not at hnotΦJ
      rcases hnotΦJ with ⟨D, hDΦJ, hDfals''⟩
      have hDΨ : D ∈ Ψ := by
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ D, h2 D (mem_filter.1 hDΦJ).1,
          fun z hz => hz D hDΦJ⟩, (mem_filter.1 hDΦJ).2⟩
      -- Key fact: EVERY clause `C ∈ Ψ` falsified by `σ'` is SATISFIED by `σ''`!
      have hσ''_sat_σ'_fals : ∀ C ∈ Ψ, ¬ clauseHolds σ' C → clauseHolds σ'' C := by
        intro C hC hCfals'
        dsimp only [clauseHolds] at hCfals'
        push Not at hCfals'
        -- Since `σ` satisfies `C` and `σ'` differs from `σ` only at `xIdx k i` (`false -> true`),
        -- `⟨xIdx k i, false⟩ ∈ C`.
        rcases (mem_filter.1 (mem_filter.1 hC).1).2.2 σ hσΦJ with ⟨l0, hl0C, hσl0⟩
        have hl0_eq : l0 = ⟨xIdx k i, false⟩ := by
          have hv : l0.var = xIdx k i := by
            by_contra hne
            have h := hCfals' l0 hl0C
            dsimp only [σ'] at h
            rw [Function.update_of_ne hne] at h
            exact h hσl0
          have hb : l0.val = false := by
            rw [hv, (hσJ i hiJ).1] at hσl0; exact hσl0.symm
          cases l0; simp only at hv hb; subst hv hb; rfl
        subst hl0_eq
        -- Since `C.card = 2`, write `C = {⟨xIdx k i, false⟩, ℓ}` with `ℓ ≠ ⟨xIdx k i, false⟩`.
        have hcard2 := hΨ_card2 C hC
        have herase1 : (C.erase ⟨xIdx k i, false⟩).card = 1 := by
          rw [card_erase_of_mem hl0C, hcard2]
        rcases Finset.card_eq_one.1 herase1 with ⟨ℓ, hℓEq⟩
        have hℓC : ℓ ∈ C := (mem_erase.1 (hℓEq.symm ▸ mem_singleton_self ℓ)).2
        have hCeq : C = {⟨xIdx k i, false⟩, ℓ} := by
          ext l
          simp only [mem_insert, mem_singleton]
          by_cases hl : l = ⟨xIdx k i, false⟩
          · subst hl; simp [hl0C]
          · have : l ∈ C.erase ⟨xIdx k i, false⟩ ↔ l = ℓ := by rw [hℓEq, mem_singleton]
            rw [mem_erase] at this
            tauto
        have hℓVar : ℓ.var ∈ pairVars J := (mem_filter.1 hC).2 ℓ hℓC
        have hℓFals' : σ' ℓ.var ≠ ℓ.val := hCfals' ℓ hℓC
        -- Classify `ℓ` by its variable in `pairVars J`:
        rcases (mem_pairVars_iff J ℓ.var).1 hℓVar with ⟨j, hjJ, hℓv⟩ | ⟨j, hjJ, hℓv⟩
        · by_cases hji : j = i
          · -- `ℓ.var = xIdx k i`, `ℓ.val = true` (since `ℓ ≠ ⟨xIdx k i, false⟩`) -> satisfied by `σ'`!
            subst hji
            have hval : ℓ.val = true := by
              cases hlv : ℓ.val
              · exfalso
                have : ℓ = ⟨xIdx k j, false⟩ := by cases ℓ; simp only at hℓv hlv; subst hℓv hlv; rfl
                exact (mem_erase.1 (hℓEq.symm ▸ mem_singleton_self ℓ)).1 this
              · rfl
            exfalso; apply hℓFals'
            rw [hℓv, hval]; simp [σ']
          · -- `ℓ.var = xIdx k j` (`j ≠ i`), falsified by `σ'` (where `σ' (x_j) = false`) => `ℓ = x_j`!
            have hne_xi : xIdx k j ≠ xIdx k i := fun h => hji (xIdx_injective k h)
            have hval : ℓ.val = true := by
              rw [hℓv] at hℓFals'
              simp only [σ', Function.update_of_ne hne_xi, (hσJ j hjJ).1] at hℓFals'
              cases hlv : ℓ.val
              · exact absurd hlv.symm hℓFals'
              · rfl
            have hℓ_eq : ℓ = ⟨xIdx k j, true⟩ := by
              cases ℓ; simp only at hℓv hval; subst hℓv hval; rfl
            rw [hCeq, hℓ_eq] at hC
            exact absurd hC (hNoEdge j hjJ hji)
        · -- `ℓ.var = yIdx k j` (`j ∈ J`), falsified by `σ'` (`σ' (y_j) = true`) => `ℓ = ¬y_j`!
          have hval : ℓ.val = false := by
            rw [hℓv] at hℓFals'
            simp only [σ', Function.update_of_ne (xIdx_ne_yIdx k i j).symm, (hσJ j hjJ).2] at hℓFals'
            cases hlv : ℓ.val
            · rfl
            · exact absurd hlv.symm hℓFals'
          have hℓ_eq : ℓ = ⟨yIdx k j, false⟩ := by
            cases ℓ; simp only at hℓv hval; subst hℓv hval; rfl
          rw [hCeq, hℓ_eq] at hC
          by_cases hji : j = i
          · subst hji; exact absurd hC (hCase1 j hjJ)
          · have hjA : j ∈ A := mem_filter.2 ⟨hjJ, hji, hC⟩
            refine ⟨⟨yIdx k j, false⟩, hℓ_eq ▸ hℓC, ?_⟩
            have hex : ∃ t ∈ A, yIdx k j = yIdx k t := ⟨j, hjA, rfl⟩
            simp [σ'', hex]
      -- Since `D ∈ Ψ` is falsified by `σ''`, `σ'` MUST satisfy `D`!
      have hDsat' : clauseHolds σ' D := by
        by_contra hDfals'
        exact hDfals'' (hσ''_sat_σ'_fals D hDΨ hDfals')
      -- Pick `l1 ∈ D` satisfied by `σ'` and falsified by `σ''`: must be `⟨yIdx k j, true⟩` (`j ∈ A`)!
      rcases hDsat' with ⟨l1, hl1D, hσ'l1⟩
      dsimp only [clauseHolds] at hDfals''
      push Not at hDfals''
      have hσ''l1 : σ'' l1.var ≠ l1.val := hDfals'' l1 hl1D
      have hexA : ∃ j ∈ A, l1.var = yIdx k j := by
        by_contra hno
        have heq : σ'' l1.var = σ' l1.var := by simp [σ'', hno]
        rw [heq] at hσ''l1; exact hσ''l1 hσ'l1
      rcases hexA with ⟨j, hjA, hl1v⟩
      have hl1val : l1.val = true := by
        have hfalse : σ'' l1.var = false := by simp [σ'', show ∃ t ∈ A, l1.var = yIdx k t from ⟨j, hjA, hl1v⟩]
        rw [hfalse] at hσ''l1
        cases hlv : l1.val
        · exact absurd hlv.symm hσ''l1
        · rfl
      have hl1_eq : l1 = ⟨yIdx k j, true⟩ := by
        cases l1; simp only at hl1v hl1val; subst hl1v hl1val; rfl
      subst hl1_eq
      -- Write `D = {⟨yIdx k j, true⟩, ℓ}` using `D.card = 2`.
      have hD2 := hΨ_card2 D hDΨ
      have hDerase1 : (D.erase ⟨yIdx k j, true⟩).card = 1 := by
        rw [card_erase_of_mem hl1D, hD2]
      rcases Finset.card_eq_one.1 hDerase1 with ⟨ℓ, hℓEq⟩
      have hℓD : ℓ ∈ D := (mem_erase.1 (hℓEq.symm ▸ mem_singleton_self ℓ)).2
      have hDeq : D = {⟨yIdx k j, true⟩, ℓ} := by
        ext l
        simp only [mem_insert, mem_singleton]
        by_cases hl : l = ⟨yIdx k j, true⟩
        · subst hl; simp [hl1D]
        · have : l ∈ D.erase ⟨yIdx k j, true⟩ ↔ l = ℓ := by rw [hℓEq, mem_singleton]
          rw [mem_erase] at this
          tauto
      -- Show `σ'` ALSO falsifies `ℓ` (because `σ''` falsifies `ℓ` and `τ` rules out `ℓ = y_t`).
      have hℓFals' : σ' ℓ.var ≠ ℓ.val := by
        have hℓFals'' := hDfals'' ℓ hℓD
        by_cases hexA' : ∃ t ∈ A, ℓ.var = yIdx k t
        · rcases hexA' with ⟨t, htA, hℓv⟩
          have hσ''_f : σ'' ℓ.var = false := by
            simp [σ'', show ∃ u ∈ A, ℓ.var = yIdx k u from ⟨t, htA, hℓv⟩]
          rw [hσ''_f] at hℓFals''
          -- Thus `ℓ.val = true`, so `ℓ = ⟨yIdx k t, true⟩`, making `D = {y_j, y_t}` falsified by `τ`!
          have hℓval : ℓ.val = true := by
            cases hlv : ℓ.val
            · exact absurd hlv.symm hℓFals''
            · rfl
          exfalso
          rcases hτΦJ D hDΦJ with ⟨l, hlD, hτl⟩
          rw [hDeq, mem_insert, mem_singleton] at hlD
          rcases hlD with rfl | rfl
          · rw [(hτJ j (mem_filter.1 hjA).1).2] at hτl; exact Bool.noConfusion hτl
          · rw [hℓv, hℓval, (hτJ t (mem_filter.1 htA).1).2] at hτl; exact Bool.noConfusion hτl
        · have heq : σ'' ℓ.var = σ' ℓ.var := by simp [σ'', hexA']
          rwa [heq] at hℓFals''
      -- Resolve `{¬x_i, ¬y_j} ∈ Ψ` with `D = {y_j, ℓ} ∈ Ψ` to get `R = {¬x_i, ℓ} ∈ Ψ`!
      have hcl_A : ({⟨xIdx k i, false⟩, ⟨yIdx k j, false⟩} : Clause (2 * k)) ∈ Ψ :=
        (mem_filter.1 hjA).2.2
      have hDtc : ({litNeg ⟨yIdx k j, false⟩, ℓ} : Clause (2 * k)) ∈ tc ΦJ := by
        have hneg : litNeg ⟨yIdx k j, false⟩ = ⟨yIdx k j, true⟩ := rfl
        rw [hneg, ← hDeq]
        exact (mem_filter.1 hDΨ).1
      have hRtc : ({⟨xIdx k i, false⟩, ℓ} : Clause (2 * k)) ∈ tc ΦJ :=
        tc_resolve (mem_filter.1 hcl_A).1 hDtc
      have hRΨ : ({⟨xIdx k i, false⟩, ℓ} : Clause (2 * k)) ∈ Ψ := by
        refine mem_filter.2 ⟨hRtc, fun l hl => ?_⟩
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with hl | hl
        · rw [hl]; exact (mem_pairVars_iff J _).2 (Or.inl ⟨i, hiJ, rfl⟩)
        · rw [hl]; exact (mem_filter.1 hDΨ).2 ℓ hℓD
      -- `R` is falsified by BOTH `σ'` and `σ''` — contradicting `hσ''_sat_σ'_fals`!
      have hRfals' : ¬ clauseHolds σ' {⟨xIdx k i, false⟩, ℓ} := by
        rintro ⟨l, hl, hσ'l⟩
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with hl | hl
        · rw [hl] at hσ'l; simp [σ'] at hσ'l
        · rw [hl] at hσ'l; exact hℓFals' hσ'l
      have hRsat'' := hσ''_sat_σ'_fals _ hRΨ hRfals'
      rcases hRsat'' with ⟨l, hl, hσ''l⟩
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with hl | hl
      · rw [hl] at hσ''l
        have hnoAx : ¬ ∃ t ∈ A, xIdx k i = yIdx k t := by
          rintro ⟨t, _, ht⟩; exact xIdx_ne_yIdx k i t ht
        simp [σ'', hnoAx, σ'] at hσ''l
      · rw [hl] at hσ''l; exact hDfals'' ℓ hℓD hσ''l
    -- Step 3: Follow the loop-free directed graph `i ↦ j` inside finite `J` to find a directed cycle!
    let R : Fin k → Fin k → Prop := fun a b =>
      ∀ z : Assignment (2 * k), cnfHolds z φ → z (xIdx k a) = true → z (xIdx k b) = true
    have hR_step : ∀ a ∈ J, ∃ b ∈ J, b ≠ a ∧ R a b := by
      intro a haJ
      rcases hNext a haJ with ⟨b, hbJ, hba, hcl⟩
      refine ⟨b, hbJ, hba, fun z hz hza => ?_⟩
      rcases hΨ_imp_φ _ hcl z hz with ⟨l, hl, hzl⟩
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · rw [hza] at hzl; exact Bool.noConfusion hzl
      · exact hzl
    obtain ⟨i, hiJ, j, hjJ, hij, hRij, hRji⟩ := exists_distinct_mutual_reach hJne
      (fun _ _ _ h => h) (fun _ _ _ h1 h2 z hz ha => h2 z hz (h1 z hz ha)) hR_step
    refine Or.inr ⟨i, hiJ, j, hjJ, hij, fun z hz => ?_⟩
    cases hzi : z (xIdx k i) <;> cases hzj : z (xIdx k j)
    · rfl
    · have h := hRji z hz hzj; rw [hzi] at h; exact Bool.noConfusion h
    · have h := hRij z hz hzi; rw [hzj] at h; exact Bool.noConfusion h
    · rfl

/-- Pair-type signature `(I(σ), J₀(σ))` of an assignment `σ : Assignment (2 * k)`:
`I(σ) = {i | x_i = 1 ∧ y_i = 1}` and `J₀(σ) = {i | x_i = 0 ∧ y_i = 0}`. -/
def pairType {k : ℕ} (σ : Assignment (2 * k)) : Finset (Fin k) × Finset (Fin k) :=
  (Finset.univ.filter fun i : Fin k => σ (xIdx k i) = true ∧ σ (yIdx k i) = true,
   Finset.univ.filter fun i : Fin k => σ (xIdx k i) = false ∧ σ (yIdx k i) = false)

/-- **`[FGT22-E6]` Oriented Corollary of Lemma 30:**
If `φ ≤ ipZero k` has two distinct satisfying assignments `σ ≠ τ` with identical `pairType`,
then either `φ ⊨ (x_i y_i = 0)` for some `i`, or there exists a pair-orientation `swap : Fin k → Bool`
and distinct `i ≠ j` such that `orientCNF swap φ ⊨ (x_i = x_j)`. -/
theorem fgt22_lemma30_general_pairType_collision {k : ℕ} {φ : CNF (2 * k)} (h2 : IsKCNF 2 φ)
    (hCons : ∀ z, cnfHolds z φ → ipZero k z = true)
    {σ τ : Assignment (2 * k)} (hσ : cnfHolds σ φ) (hτ : cnfHolds τ φ)
    (hne : σ ≠ τ) (hpt : pairType σ = pairType τ) :
    (∃ i : Fin k, ∀ z, cnfHolds z φ → ¬ (z (xIdx k i) = true ∧ z (yIdx k i) = true)) ∨
    (∃ (swap : Fin k → Bool) (i j : Fin k), i ≠ j ∧
      ∀ z, cnfHolds z (orientCNF swap φ) → z (xIdx k i) = z (xIdx k j)) := by
  let J : Finset (Fin k) := Finset.univ.filter fun i =>
    σ (xIdx k i) ≠ τ (xIdx k i) ∨ σ (yIdx k i) ≠ τ (yIdx k i)
  have hJne : J.Nonempty := by
    by_contra hempty
    apply hne
    funext idx
    by_cases hlt : idx.val < k
    · let i : Fin k := ⟨idx.val, hlt⟩
      have hidx : idx = xIdx k i := Fin.ext rfl
      rw [hidx]
      by_contra hdiff
      exact hempty ⟨i, mem_filter.2 ⟨mem_univ i, Or.inl hdiff⟩⟩
    · let i : Fin k := ⟨idx.val - k, by omega⟩
      have hidx : idx = yIdx k i := Fin.ext (by dsimp [yIdx, i]; omega)
      rw [hidx]
      by_contra hdiff
      exact hempty ⟨i, mem_filter.2 ⟨mem_univ i, Or.inr hdiff⟩⟩
  -- For every `i ∈ J`, `σ` and `τ` must be opposite `(0, 1)` vs `(1, 0)` because `pairType σ = pairType τ`.
  have hJ_cases : ∀ i ∈ J,
      (σ (xIdx k i) = false ∧ σ (yIdx k i) = true ∧ τ (xIdx k i) = true ∧ τ (yIdx k i) = false) ∨
      (σ (xIdx k i) = true ∧ σ (yIdx k i) = false ∧ τ (xIdx k i) = false ∧ τ (yIdx k i) = true) := by
    intro i hiJ
    have hdiff := (mem_filter.1 hiJ).2
    have hI : (σ (xIdx k i) = true ∧ σ (yIdx k i) = true) ↔
        (τ (xIdx k i) = true ∧ τ (yIdx k i) = true) := by
      have h1 := congrArg (fun p => i ∈ p.1) hpt
      simpa [pairType] using h1
    have hJ0 : (σ (xIdx k i) = false ∧ σ (yIdx k i) = false) ↔
        (τ (xIdx k i) = false ∧ τ (yIdx k i) = false) := by
      have h1 := congrArg (fun p => i ∈ p.2) hpt
      simpa [pairType] using h1
    cases hx1 : σ (xIdx k i) <;> cases hy1 : σ (yIdx k i) <;>
      cases hx2 : τ (xIdx k i) <;> cases hy2 : τ (yIdx k i) <;>
      simp [hx1, hy1, hx2, hy2] at hdiff hI hJ0 ⊢
  -- Define `swap i := σ (xIdx k i)` on `i ∈ J` (swapping `(1, 0)` into `(0, 1)`!).
  let swap : Fin k → Bool := fun i => if i ∈ J then σ (xIdx k i) else false
  let φ' : CNF (2 * k) := orientCNF swap φ
  let σ' : Assignment (2 * k) := orientAssign swap σ
  let τ' : Assignment (2 * k) := orientAssign swap τ
  have hσ' : cnfHolds σ' φ' := (cnfHolds_orientCNF_iff swap φ σ').2 (by simpa [σ'] using hσ)
  have hτ' : cnfHolds τ' φ' := (cnfHolds_orientCNF_iff swap φ τ').2 (by simpa [τ'] using hτ)
  have hσ'J : ∀ i ∈ J, σ' (xIdx k i) = false ∧ σ' (yIdx k i) = true := by
    intro i hiJ
    dsimp only [σ', orientAssign]
    rw [orientPerm_xIdx, orientPerm_yIdx]
    rcases hJ_cases i hiJ with ⟨hx1, hy1, _, _⟩ | ⟨hx1, hy1, _, _⟩
    · simp [swap, hiJ, hx1, hy1]
    · simp [swap, hiJ, hx1, hy1]
  have hτ'J : ∀ i ∈ J, τ' (xIdx k i) = true ∧ τ' (yIdx k i) = false := by
    intro i hiJ
    dsimp only [τ', orientAssign]
    rw [orientPerm_xIdx, orientPerm_yIdx]
    rcases hJ_cases i hiJ with ⟨hx1, _, hx2, hy2⟩ | ⟨hx1, _, hx2, hy2⟩
    · simp [swap, hiJ, hx1, hx2, hy2]
    · simp [swap, hiJ, hx1, hx2, hy2]
  have hOut' : ∀ i : Fin k, i ∉ J →
      σ' (xIdx k i) = τ' (xIdx k i) ∧ σ' (yIdx k i) = τ' (yIdx k i) := by
    intro i hiNot
    have hagree : σ (xIdx k i) = τ (xIdx k i) ∧ σ (yIdx k i) = τ (yIdx k i) := by
      by_contra h
      push Not at h
      by_cases hx : σ (xIdx k i) = τ (xIdx k i)
      · exact hiNot (mem_filter.2 ⟨mem_univ i, Or.inr (h hx)⟩)
      · exact hiNot (mem_filter.2 ⟨mem_univ i, Or.inl hx⟩)
    dsimp only [σ', τ', orientAssign]
    rw [orientPerm_xIdx, orientPerm_yIdx]
    simp [swap, hiNot, hagree.1, hagree.2]
  rcases fgt22_lemma30_aligned_disagree_dichotomy (isKCNF_orientCNF swap h2)
      (orientCNF_consistent swap hCons) hJne hσ' hτ' hσ'J hτ'J hOut' with
    ⟨i, _, hzero⟩ | ⟨i, _, j, _, hij, heq⟩
  · exact Or.inl ⟨i, (orientCNF_pair_zero_iff swap φ i).1 hzero⟩
  · exact Or.inr ⟨swap, i, j, hij, heq⟩

/-! ## Section 3: Single-Pair Restriction, `Claim 32`, Even-Weight Count, & `Theorem 31` -/

/-- Remaining variable indices after deleting pair `i : Fin (k + 1)` (both `x_i` and `y_i`). -/
def remVars1 {k : ℕ} (i : Fin (k + 1)) : Finset (Fin (2 * (k + 1))) :=
  (Finset.univ.erase (xIdx (k + 1) i)).erase (yIdx (k + 1) i)

/-- Explicit inverse of `Fin.succAbove i` on any `s ≠ i` in `Fin (k + 1)`. -/
def predNe {k : ℕ} (i s : Fin (k + 1)) (hne : s ≠ i) : Fin k :=
  if h : s.val < i.val then ⟨s.val, by omega⟩
  else ⟨s.val - 1, by
    have hne_val : s.val ≠ i.val := Fin.val_ne_of_ne hne
    omega⟩

/-- Left inverse law: `predNe i (i.succAbove t) (i.succAbove_ne t) = t`. -/
theorem predNe_succAbove {k : ℕ} (i : Fin (k + 1)) (t : Fin k) :
    predNe i (i.succAbove t) (i.succAbove_ne t) = t := by
  dsimp only [predNe]
  by_cases hlt : t.castSucc < i
  · have hval : (i.succAbove t).val = t.val := by
      rw [Fin.succAbove_of_castSucc_lt i t hlt]; rfl
    have hcond : (i.succAbove t).val < i.val := by rw [hval]; exact hlt
    simp only [hcond, ↓reduceDIte]
    exact Fin.ext hval
  · have hle : i ≤ t.castSucc := le_of_not_gt hlt
    have hval : (i.succAbove t).val = t.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc i t hle]; rfl
    have hcond : ¬ (i.succAbove t).val < i.val := by
      rw [hval]; have : i.val ≤ t.val := hle; omega
    simp only [hcond, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

/-- Right inverse law: `i.succAbove (predNe i s hne) = s`. -/
theorem succAbove_predNe {k : ℕ} (i s : Fin (k + 1)) (hne : s ≠ i) :
    i.succAbove (predNe i s hne) = s := by
  have hne_val : s.val ≠ i.val := Fin.val_ne_of_ne hne
  dsimp only [predNe]
  by_cases h : s.val < i.val
  · simp only [h, ↓reduceDIte]
    have hlt : (⟨s.val, by omega⟩ : Fin k).castSucc < i := h
    rw [Fin.succAbove_of_castSucc_lt i _ hlt]
    exact Fin.ext rfl
  · simp only [h, ↓reduceDIte]
    have hle : i ≤ (⟨s.val - 1, by omega⟩ : Fin k).castSucc := by
      change i.val ≤ s.val - 1; omega
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    exact Fin.ext (by dsimp; omega)

/-- Explicit bijection `Fin (2 * k) ≃ remVars1 i` preserving left (`x`) and right (`y`) pair
structure via `Fin.succAbove i` and `predNe i`. -/
def remVars1Equiv {k : ℕ} (i : Fin (k + 1)) :
    Fin (2 * k) ≃ {v : Fin (2 * (k + 1)) // v ∈ remVars1 i} where
  toFun idx :=
    if h : idx.val < k then
      let s : Fin (k + 1) := i.succAbove ⟨idx.val, h⟩
      ⟨xIdx (k + 1) s, mem_erase.2 ⟨xIdx_ne_yIdx (k + 1) s i,
        mem_erase.2 ⟨fun heq => i.succAbove_ne ⟨idx.val, h⟩ (xIdx_injective (k + 1) heq),
          mem_univ _⟩⟩⟩
    else
      let s : Fin (k + 1) := i.succAbove ⟨idx.val - k, by omega⟩
      ⟨yIdx (k + 1) s, mem_erase.2 ⟨fun heq =>
        i.succAbove_ne ⟨idx.val - k, by omega⟩ (yIdx_injective (k + 1) heq),
        mem_erase.2 ⟨(xIdx_ne_yIdx (k + 1) i s).symm, mem_univ _⟩⟩⟩
  invFun v :=
    if h : v.1.val < k + 1 then
      let s : Fin (k + 1) := ⟨v.1.val, h⟩
      have hne : s ≠ i := fun heq => by
        have hvx : v.1 = xIdx (k + 1) i := Fin.ext (by simpa [xIdx, s] using congrArg Fin.val heq)
        exact (mem_erase.1 (mem_erase.1 v.2).2).1 hvx
      xIdx k (predNe i s hne)
    else
      let s : Fin (k + 1) := ⟨v.1.val - (k + 1), by omega⟩
      have hne : s ≠ i := fun heq => by
        have hvy : v.1 = yIdx (k + 1) i := by
          have hv := congrArg Fin.val heq
          dsimp only [s] at hv
          exact Fin.ext (by dsimp [yIdx]; omega)
        exact (mem_erase.1 v.2).1 hvy
      yIdx k (predNe i s hne)
  left_inv idx := by
    by_cases h : idx.val < k
    · have hlt : (xIdx (k + 1) (i.succAbove ⟨idx.val, h⟩)).val < k + 1 :=
        (i.succAbove ⟨idx.val, h⟩).isLt
      simp only [h, ↓reduceDIte, hlt]
      have h1 : predNe i ⟨(xIdx (k + 1) (i.succAbove ⟨idx.val, h⟩)).val, hlt⟩
          (by intro heq; exact i.succAbove_ne ⟨idx.val, h⟩ (Fin.ext (congrArg Fin.val heq))) =
          ⟨idx.val, h⟩ := by
        simpa [xIdx] using predNe_succAbove i ⟨idx.val, h⟩
      exact Fin.ext (by dsimp only [xIdx]; exact congrArg Fin.val h1)
    · have hnot : ¬ ((yIdx (k + 1) (i.succAbove ⟨idx.val - k, by omega⟩)).val < k + 1) := by
        dsimp [yIdx]; omega
      simp only [h, ↓reduceDIte, hnot]
      have hsub : (⟨(yIdx (k + 1) (i.succAbove ⟨idx.val - k, by omega⟩)).val - (k + 1),
          by omega⟩ : Fin (k + 1)) = i.succAbove ⟨idx.val - k, by omega⟩ :=
        Fin.ext (by dsimp [yIdx]; omega)
      have h1 : predNe i ⟨(yIdx (k + 1) (i.succAbove ⟨idx.val - k, by omega⟩)).val - (k + 1),
          by omega⟩ (by intro heq; exact i.succAbove_ne _ (hsub.symm.trans heq)) =
          ⟨idx.val - k, by omega⟩ := by
        have hp := predNe_succAbove i ⟨idx.val - k, by omega⟩
        convert hp using 2
      have hv : (predNe i ⟨(yIdx (k + 1) (i.succAbove ⟨idx.val - k, by omega⟩)).val - (k + 1),
          by omega⟩ _).val = idx.val - k := congrArg Fin.val h1
      apply Fin.ext
      change k + (predNe i ⟨(yIdx (k + 1) (i.succAbove ⟨idx.val - k, by omega⟩)).val - (k + 1),
        by omega⟩ _).val = idx.val
      rw [hv]; omega
  right_inv v := by
    by_cases h : v.1.val < k + 1
    · simp only [h, ↓reduceDIte]
      have hne : (⟨v.1.val, h⟩ : Fin (k + 1)) ≠ i := fun heq =>
        (mem_erase.1 (mem_erase.1 v.2).2).1 (Fin.ext (by simpa [xIdx] using congrArg Fin.val heq))
      have hlt : (xIdx k (predNe i ⟨v.1.val, h⟩ hne)).val < k := (predNe i ⟨v.1.val, h⟩ hne).isLt
      simp only [hlt, ↓reduceDIte]
      apply Subtype.ext
      apply Fin.ext
      dsimp only [xIdx]
      have hsucc := succAbove_predNe i ⟨v.1.val, h⟩ hne
      have heq1 : (⟨(predNe i ⟨v.1.val, h⟩ hne).val, hlt⟩ : Fin k) = predNe i ⟨v.1.val, h⟩ hne :=
        Fin.ext rfl
      rw [heq1, hsucc]
    · simp only [h, ↓reduceDIte]
      have hne : (⟨v.1.val - (k + 1), by omega⟩ : Fin (k + 1)) ≠ i := fun heq => by
        have hv : v.1.val - (k + 1) = i.val := congrArg Fin.val heq
        exact (mem_erase.1 v.2).1 (Fin.ext (by change v.1.val = k + 1 + i.val; omega))
      have hnot : ¬ ((yIdx k (predNe i ⟨v.1.val - (k + 1), by omega⟩ hne)).val < k) := by
        dsimp [yIdx]; omega
      simp only [hnot, ↓reduceDIte]
      apply Subtype.ext
      apply Fin.ext
      dsimp only [yIdx]
      have hsucc := succAbove_predNe i ⟨v.1.val - (k + 1), by omega⟩ hne
      have heq1 : (⟨k + (predNe i ⟨v.1.val - (k + 1), by omega⟩ hne).val - k,
          by omega⟩ : Fin k) = predNe i ⟨v.1.val - (k + 1), by omega⟩ hne :=
        Fin.ext (by dsimp; omega)
      rw [heq1, hsucc]
      dsimp; omega

/-- Action of `remVars1Equiv i` on `xIdx k s`. -/
@[simp] theorem remVars1Equiv_xIdx {k : ℕ} (i : Fin (k + 1)) (s : Fin k) :
    (remVars1Equiv i (xIdx k s)).1 = xIdx (k + 1) (i.succAbove s) := by
  dsimp only [remVars1Equiv, Equiv.coe_fn_mk, xIdx]
  simp [s.isLt]

/-- Action of `remVars1Equiv i` on `yIdx k s`. -/
@[simp] theorem remVars1Equiv_yIdx {k : ℕ} (i : Fin (k + 1)) (s : Fin k) :
    (remVars1Equiv i (yIdx k s)).1 = yIdx (k + 1) (i.succAbove s) := by
  have hnot : ¬ (yIdx k s).val < k := by dsimp [yIdx]; omega
  dsimp only [remVars1Equiv, Equiv.coe_fn_mk]
  simp only [hnot, ↓reduceDIte]
  exact congrArg (fun t => yIdx (k + 1) (i.succAbove t)) (Fin.ext (by dsimp [yIdx]; omega))

/-- Fixed assignment setting `(x_i, y_i) := (bx, by_)` and `false` elsewhere. -/
def pairFixedAssign {k : ℕ} (i : Fin (k + 1)) (bx by_ : Bool) : Assignment (2 * (k + 1)) :=
  fun v => if v = xIdx (k + 1) i then bx else if v = yIdx (k + 1) i then by_ else false

/-- Restrict a CNF on `2 * (k + 1)` variables by setting pair `i` to `(bx, by_)`. -/
def restrictPair1 {k : ℕ} (i : Fin (k + 1)) (bx by_ : Bool) (φ : CNF (2 * (k + 1))) :
    CNF (2 * k) :=
  restrictCNF (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx by_) φ

/-- `restrictPair1` preserves `IsKCNF 2`. -/
theorem isKCNF_restrictPair1 {k : ℕ} (i : Fin (k + 1)) (bx by_ : Bool) {φ : CNF (2 * (k + 1))}
    (h2 : IsKCNF 2 φ) : IsKCNF 2 (restrictPair1 i bx by_ φ) :=
  isKCNF_restrictCNF _ _ _ h2

/-- Inner product shift under single-pair merging:
`ipQuadZ2 (k + 1) (mergeAssign ... (pairFixedAssign i bx by_) τ) = (bx ∧ by_) + ipQuadZ2 k τ`. -/
theorem innerProdZ2_merge_pair1 {k : ℕ} (i : Fin (k + 1)) (bx by_ : Bool) (τ : Assignment (2 * k)) :
    let σ := mergeAssign (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx by_) τ
    innerProdZ2 (k + 1) (splitLeft σ) (splitRight σ) =
      (if bx && by_ then (1 : ZMod 2) else 0) + innerProdZ2 k (splitLeft τ) (splitRight τ) := by
  intro σ
  rw [innerProdZ2_eq_ipQuadZ2, innerProdZ2_eq_ipQuadZ2]
  dsimp only [ipQuadZ2]
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  · have hxNot : xIdx (k + 1) i ∉ remVars1 i := fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl
    have hyNot : yIdx (k + 1) i ∉ remVars1 i := fun h => (mem_erase.1 h).1 rfl
    have hσx : σ (xIdx (k + 1) i) = bx := by
      dsimp only [σ]; rw [mergeAssign_notMem _ _ _ hxNot]; simp [pairFixedAssign]
    have hσy : σ (yIdx (k + 1) i) = by_ := by
      dsimp only [σ]; rw [mergeAssign_notMem _ _ _ hyNot]
      simp [pairFixedAssign, (xIdx_ne_yIdx (k + 1) i i).symm]
    dsimp only [vecZMod]
    rw [hσx, hσy]
    cases bx <;> cases by_ <;> decide
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hσx : σ (xIdx (k + 1) (i.succAbove s)) = τ (xIdx k s) := by
      dsimp only [σ]
      rw [← remVars1Equiv_xIdx i s, mergeAssign_apply_equiv]
    have hσy : σ (yIdx (k + 1) (i.succAbove s)) = τ (yIdx k s) := by
      dsimp only [σ]
      rw [← remVars1Equiv_yIdx i s, mergeAssign_apply_equiv]
    dsimp only [vecZMod]
    rw [hσx, hσy]

/-- Exact fiber bijection: `{σ ∈ satSet φ | σ(x_i) = bx ∧ σ(y_i) = by_}` has the exact same
cardinality as `satSet (restrictPair1 i bx by_ φ)`. -/
theorem card_fiber_eq_card_restrictPair1 {k : ℕ} (i : Fin (k + 1)) (bx by_ : Bool)
    (φ : CNF (2 * (k + 1))) :
    ((satSet φ).filter fun σ => σ (xIdx (k + 1) i) = bx ∧ σ (yIdx (k + 1) i) = by_).card =
      (satSet (restrictPair1 i bx by_ φ)).card := by
  symm
  apply Finset.card_bij (fun τ _ =>
    mergeAssign (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx by_) τ)
  · intro τ hτ
    have hxNot : xIdx (k + 1) i ∉ remVars1 i := fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl
    have hyNot : yIdx (k + 1) i ∉ remVars1 i := fun h => (mem_erase.1 h).1 rfl
    refine mem_filter.2 ⟨mem_satSet.2 ((cnfHolds_restrictCNF _ _ _ φ τ).1 (mem_satSet.1 hτ)), ?_, ?_⟩
    · rw [mergeAssign_notMem _ _ _ hxNot]; simp [pairFixedAssign]
    · rw [mergeAssign_notMem _ _ _ hyNot]; simp [pairFixedAssign, (xIdx_ne_yIdx (k + 1) i i).symm]
  · intro τ₁ _ τ₂ _ hEq
    funext idx
    have h := congrFun hEq (remVars1Equiv i idx).1
    simpa [mergeAssign_apply_equiv] using h
  · intro σ hσ
    rcases mem_filter.1 hσ with ⟨hσSat, hσx, hσy⟩
    let τ : Assignment (2 * k) := fun idx => σ (remVars1Equiv i idx).1
    have hmerge : mergeAssign (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx by_) τ = σ := by
      funext v
      by_cases hv : v ∈ remVars1 i
      · rw [mergeAssign_mem _ _ _ hv]; dsimp only [τ]; simp
      · rw [mergeAssign_notMem _ _ _ hv]
        by_cases hvx : v = xIdx (k + 1) i
        · subst hvx; simp [pairFixedAssign, hσx]
        · have hvy : v = yIdx (k + 1) i := by
            by_contra hne
            exact hv (mem_erase.2 ⟨hne, mem_erase.2 ⟨hvx, mem_univ v⟩⟩)
          subst hvy; simp [pairFixedAssign, hvx, hσy]
    refine ⟨τ, mem_satSet.2 ((cnfHolds_restrictCNF _ _ _ φ τ).2 (hmerge.symm ▸ mem_satSet.1 hσSat)),
      hmerge⟩

/-- Exact even/odd weighted subset count:
`evenWeightSum k = ∑_{I ⊆ Fin k, Even |I|} 2^{k - |I|}` satisfies `2 * evenWeightSum k = 3 ^ k + 1`. -/
def evenWeightSum (k : ℕ) : ℕ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I => I.card % 2 = 0), 2 ^ (k - I.card)

/-- Odd-cardinality counterpart `oddWeightSum k = ∑_{I ⊆ Fin k, Odd |I|} 2^{k - |I|}`. -/
def oddWeightSum (k : ℕ) : ℕ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I => I.card % 2 = 1), 2 ^ (k - I.card)

/-- Simultaneous inductive identity `evenWeightSum k + oddWeightSum k = 3 ^ k` and
`evenWeightSum k = oddWeightSum k + 1` (hence `2 * evenWeightSum k = 3 ^ k + 1`). -/
theorem evenWeightSum_and_oddWeightSum_exact (k : ℕ) :
    evenWeightSum k + oddWeightSum k = 3 ^ k ∧ evenWeightSum k = oddWeightSum k + 1 := by
  induction k with
  | zero =>
    have hE : evenWeightSum 0 = 1 := by decide
    have hO : oddWeightSum 0 = 0 := by decide
    omega
  | succ k ih =>
    -- Split `Finset (Fin (k + 1))` into subsets NOT containing `0` vs containing `0`.
    let liftNo0 : Finset (Fin k) → Finset (Fin (k + 1)) := fun S => S.map ⟨Fin.succ, Fin.succ_injective k⟩
    let liftYes0 : Finset (Fin k) → Finset (Fin (k + 1)) := fun S => insert 0 (liftNo0 S)
    have h0Not : ∀ S : Finset (Fin k), (0 : Fin (k + 1)) ∉ liftNo0 S := by
      intro S h0; rcases mem_map.1 h0 with ⟨i, _, hi⟩; exact Fin.succ_ne_zero i hi
    have hcardNo0 : ∀ S : Finset (Fin k), (liftNo0 S).card = S.card := fun S => card_map _
    have hcardYes0 : ∀ S : Finset (Fin k), (liftYes0 S).card = S.card + 1 := fun S => by
      rw [card_insert_of_notMem (h0Not S), hcardNo0]
    have hbij_split : ∀ p : ℕ, p < 2 →
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter (fun I => I.card % 2 = p),
            2 ^ (k + 1 - I.card)) =
        2 * (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card % 2 = p),
              2 ^ (k - S.card)) +
            (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card % 2 = 1 - p),
              2 ^ (k - S.card)) := by
      intro p hp
      let F := (Finset.univ : Finset (Finset (Fin (k + 1)))).filter fun I => I.card % 2 = p
      let F0 := F.filter fun I => (0 : Fin (k + 1)) ∉ I
      let F1 := F.filter fun I => (0 : Fin (k + 1)) ∈ I
      have hunion : F = F0 ∪ F1 := by
        ext I; simp only [F0, F1, mem_union, mem_filter]; tauto
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]; intro I h1 h2
        exact (mem_filter.1 h1).2 (mem_filter.1 h2).2
      have hsum0 : ∑ I ∈ F0, 2 ^ (k + 1 - I.card) =
          2 * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card % 2 = p),
            2 ^ (k - S.card) := by
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_bij (fun S _ => liftNo0 S)
        · intro S hS
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h0Not S⟩
          rw [hcardNo0]; exact (mem_filter.1 hS).2
        · intro S₁ _ S₂ _ hEq
          ext i
          have h := congrArg (fun T : Finset (Fin (k + 1)) => i.succ ∈ T) hEq
          simpa [liftNo0, mem_map] using h
        · intro I hI
          have h0 : (0 : Fin (k + 1)) ∉ I := (mem_filter.1 hI).2
          let S : Finset (Fin k) := Finset.univ.filter fun i => i.succ ∈ I
          have hlift : liftNo0 S = I := by
            ext x
            refine Fin.cases ?_ (fun i => ?_) x
            · simp [h0Not S, h0]
            · simp [liftNo0, S, mem_map, mem_filter]
          refine ⟨S, mem_filter.2 ⟨mem_univ S, ?_⟩, hlift⟩
          have := (mem_filter.1 (mem_filter.1 hI).1).2
          rwa [← hlift, hcardNo0] at this
        · intro S _
          have hle : S.card ≤ k := (card_le_univ S).trans (by simp)
          rw [hcardNo0, show k + 1 - S.card = (k - S.card) + 1 by omega, pow_succ, mul_comm]
      have hsum1 : ∑ I ∈ F1, 2 ^ (k + 1 - I.card) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card % 2 = 1 - p),
            2 ^ (k - S.card) := by
        symm
        apply Finset.sum_bij (fun S _ => liftYes0 S)
        · intro S hS
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_insert_self 0 _⟩
          have := (mem_filter.1 hS).2
          rw [hcardYes0]; omega
        · intro S₁ _ S₂ _ hEq
          ext i
          have h := congrArg (fun T : Finset (Fin (k + 1)) => i.succ ∈ T) hEq
          simpa [liftYes0, liftNo0, mem_insert, mem_map, Fin.succ_ne_zero] using h
        · intro I hI
          have h0 : (0 : Fin (k + 1)) ∈ I := (mem_filter.1 hI).2
          let S : Finset (Fin k) := Finset.univ.filter fun i => i.succ ∈ I
          have hlift : liftYes0 S = I := by
            ext x
            refine Fin.cases ?_ (fun i => ?_) x
            · simp [liftYes0, h0]
            · simp [liftYes0, liftNo0, S, mem_insert, mem_map, mem_filter, Fin.succ_ne_zero]
          refine ⟨S, mem_filter.2 ⟨mem_univ S, ?_⟩, hlift⟩
          have := (mem_filter.1 (mem_filter.1 hI).1).2
          rw [← hlift, hcardYes0] at this
          omega
        · intro S _
          rw [hcardYes0, show k + 1 - (S.card + 1) = k - S.card by omega]
      change ∑ I ∈ F, 2 ^ (k + 1 - I.card) = _
      rw [hunion, Finset.sum_union hdisj, hsum0, hsum1]
    have hE := hbij_split 0 (by omega)
    have hO := hbij_split 1 (by omega)
    change evenWeightSum (k + 1) = 2 * evenWeightSum k + oddWeightSum k at hE
    change oddWeightSum (k + 1) = 2 * oddWeightSum k + evenWeightSum k at hO
    rw [pow_succ]
    omega

/-- **Theorem 31 (`fgt22_theorem31_extremal_twocnf_unique` — Uniqueness Stability):**
Let `φ` be a `2`-CNF on `2 * k` variables consistent with `ipZero k` (`φ ≤ IP_k`) attaining the
maximum possible number of satisfying assignments `(satSet φ).card = 3 ^ k`. Then:
1. For every `i : Fin k`, `φ ⊨ (x_i y_i = 0)` (`∀ σ ∈ satSet φ, ¬ (σ (x_i) = true ∧ σ (y_i) = true)`),
2. `satSet φ = satSet (extremalIPTwoCNF k)` (so `φ` is semantically equivalent to
   `⋀_{i=0}^{k-1} (¬x_i ∨ ¬y_i)`). -/
theorem fgt22_theorem31_extremal_twocnf_unique :
    ∀ (k : ℕ) (φ : CNF (2 * k)), IsKCNF 2 φ →
      (∀ σ, cnfHolds σ φ → ipZero k σ = true) →
      (satSet φ).card = 3 ^ k →
      (∀ i : Fin k, ∀ σ, cnfHolds σ φ → ¬ (σ (xIdx k i) = true ∧ σ (yIdx k i) = true)) ∧
      satSet φ = satSet (extremalIPTwoCNF k) := by
  intro k
  induction k with
  | zero =>
    intro φ _ _ hcard
    have hall : ∀ i : Fin 0, ∀ σ, cnfHolds σ φ → ¬ (σ (xIdx 0 i) = true ∧ σ (yIdx 0 i) = true) :=
      fun i => Fin.elim0 i
    have hsub : satSet φ ⊆ satSet (extremalIPTwoCNF 0) := fun σ _ =>
      mem_satSet.2 ((cnfHolds_extremalIPTwoCNF_iff 0 σ).2 fun i => Fin.elim0 i)
    exact ⟨hall, Finset.eq_of_subset_of_card_le hsub
      (by rw [card_satSet_extremalIPTwoCNF, hcard])⟩
  | succ k ih =>
    intro φ h2 hCons hcard
    -- Once we prove part (1), part (2) follows immediately from `card_satSet_extremalIPTwoCNF`!
    suffices hall : ∀ i : Fin (k + 1), ∀ σ, cnfHolds σ φ →
        ¬ (σ (xIdx (k + 1) i) = true ∧ σ (yIdx (k + 1) i) = true) by
      have hsub : satSet φ ⊆ satSet (extremalIPTwoCNF (k + 1)) := fun σ hσ =>
        mem_satSet.2 ((cnfHolds_extremalIPTwoCNF_iff (k + 1) σ).2 fun i => hall i σ (mem_satSet.1 hσ))
      exact ⟨hall, Finset.eq_of_subset_of_card_le hsub
        (by rw [card_satSet_extremalIPTwoCNF, hcard])⟩
    -- **Claim 32** (Case A): if `∃ i, φ ⊨ (x_i y_i = 0)`, then all 3 fibers attain `3^k`, so `ih`
    -- forces `x_s y_s = 0` on EVERY fiber and EVERY `s ≠ i`!
    by_cases hClaim32 : ∃ i : Fin (k + 1), ∀ σ, cnfHolds σ φ →
        ¬ (σ (xIdx (k + 1) i) = true ∧ σ (yIdx (k + 1) i) = true)
    · rcases hClaim32 with ⟨i0, hi0⟩
      let fib (bx by_ : Bool) : Finset (Assignment (2 * (k + 1))) :=
        (satSet φ).filter fun σ => σ (xIdx (k + 1) i0) = bx ∧ σ (yIdx (k + 1) i0) = by_
      -- Partition `satSet φ` into the 3 valid fibers `(0,0)`, `(0,1)`, `(1,0)`.
      have hpart : satSet φ = fib false false ∪ (fib false true ∪ fib true false) := by
        ext σ
        simp only [fib, mem_union, mem_filter]
        constructor
        · intro hσ
          have hno := hi0 σ (mem_satSet.1 hσ)
          cases hx : σ (xIdx (k + 1) i0) <;> cases hy : σ (yIdx (k + 1) i0) <;>
            simp [hσ, hx, hy] at hno ⊢
        · rintro (h | h | h) <;> exact h.1
      have hd1 : Disjoint (fib false true) (fib true false) := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        have h1' := (mem_filter.1 h1).2.1; have h2' := (mem_filter.1 h2).2.1
        rw [h1'] at h2'; exact Bool.noConfusion h2'
      have hd0 : Disjoint (fib false false) (fib false true ∪ fib true false) := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        have h1x := (mem_filter.1 h1).2.1; have h1y := (mem_filter.1 h1).2.2
        rcases mem_union.1 h2 with h2' | h2'
        · have h2y := (mem_filter.1 h2').2.2; rw [h1y] at h2y; exact Bool.noConfusion h2y
        · have h2x := (mem_filter.1 h2').2.1; rw [h1x] at h2x; exact Bool.noConfusion h2x
      have hsum_fib : (fib false false).card + (fib false true).card + (fib true false).card =
          3 ^ (k + 1) := by
        rw [← hcard, hpart, card_union_of_disjoint hd0, card_union_of_disjoint hd1, add_assoc]
      -- Each fiber `(bx, by_)` with `bx && by_ = false` is consistent with `ipZero k`, hence `≤ 3 ^ k`!
      have hfib_cons : ∀ (bx by_ : Bool), (bx && by_) = false →
          ∀ τ, cnfHolds τ (restrictPair1 i0 bx by_ φ) → ipZero k τ = true := by
        intro bx by_ hprod τ hτ
        have hm := (cnfHolds_restrictCNF _ _ _ φ τ).1 hτ
        have hip := hCons _ hm
        rw [ipZero_eq_decide, decide_eq_true_eq] at hip ⊢
        have hshift := innerProdZ2_merge_pair1 i0 bx by_ τ
        dsimp only at hshift
        rw [hprod] at hshift
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hshift
        rw [← hshift, hip]
      have hfib_le : ∀ (bx by_ : Bool), (bx && by_) = false → (fib bx by_).card ≤ 3 ^ k := by
        intro bx by_ hprod
        rw [card_fiber_eq_card_restrictPair1 i0 bx by_ φ]
        exact fgt22_theorem28_ipZero_card_le (isKCNF_restrictPair1 i0 bx by_ h2)
          (hfib_cons bx by_ hprod)
      have hle00 := hfib_le false false rfl
      have hle01 := hfib_le false true rfl
      have hle10 := hfib_le true false rfl
      have h3pow : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by rw [pow_succ]; ring
      -- Tight sum forces ALL THREE fibers to equal `3 ^ k`!
      have heq00 : (satSet (restrictPair1 i0 false false φ)).card = 3 ^ k := by
        have h : (fib false false).card = 3 ^ k := by omega
        exact (card_fiber_eq_card_restrictPair1 i0 false false φ).symm.trans h
      have heq01 : (satSet (restrictPair1 i0 false true φ)).card = 3 ^ k := by
        have h : (fib false true).card = 3 ^ k := by omega
        exact (card_fiber_eq_card_restrictPair1 i0 false true φ).symm.trans h
      have heq10 : (satSet (restrictPair1 i0 true false φ)).card = 3 ^ k := by
        have h : (fib true false).card = 3 ^ k := by omega
        exact (card_fiber_eq_card_restrictPair1 i0 true false φ).symm.trans h
      -- Apply `ih` to ALL THREE restricted formulas!
      have hih00 := (ih _ (isKCNF_restrictPair1 i0 false false h2) (hfib_cons false false rfl) heq00).1
      have hih01 := (ih _ (isKCNF_restrictPair1 i0 false true h2) (hfib_cons false true rfl) heq01).1
      have hih10 := (ih _ (isKCNF_restrictPair1 i0 true false h2) (hfib_cons true false rfl) heq10).1
      intro s σ hσ
      by_cases hsi : s = i0
      · subst hsi; exact hi0 σ hσ
      · -- Project `σ` onto `remVars1 i0` and apply `ih` on its fiber `(σ(x_{i0}), σ(y_{i0}))`!
        let s' : Fin k := predNe i0 s hsi
        have hs_eq : i0.succAbove s' = s := succAbove_predNe i0 s hsi
        let τ : Assignment (2 * k) := fun idx => σ (remVars1Equiv i0 idx).1
        have hτx : τ (xIdx k s') = σ (xIdx (k + 1) s) := by
          dsimp only [τ]; rw [remVars1Equiv_xIdx, hs_eq]
        have hτy : τ (yIdx k s') = σ (yIdx (k + 1) s) := by
          dsimp only [τ]; rw [remVars1Equiv_yIdx, hs_eq]
        have hmerge_of : ∀ (bx by_ : Bool),
            σ (xIdx (k + 1) i0) = bx → σ (yIdx (k + 1) i0) = by_ →
            cnfHolds τ (restrictPair1 i0 bx by_ φ) := by
          intro bx by_ hbx hby
          rw [restrictPair1, cnfHolds_restrictCNF]
          have hm : mergeAssign (remVars1 i0) (remVars1Equiv i0) (pairFixedAssign i0 bx by_) τ = σ := by
            funext v
            by_cases hv : v ∈ remVars1 i0
            · rw [mergeAssign_mem _ _ _ hv]; dsimp only [τ]; simp
            · rw [mergeAssign_notMem _ _ _ hv]
              by_cases hvx : v = xIdx (k + 1) i0
              · subst hvx; simp [pairFixedAssign, hbx]
              · have hvy : v = yIdx (k + 1) i0 := by
                  by_contra hne
                  exact hv (mem_erase.2 ⟨hne, mem_erase.2 ⟨hvx, mem_univ v⟩⟩)
                subst hvy; simp [pairFixedAssign, hvx, hby]
          rwa [hm]
        have hno0 := hi0 σ hσ
        cases hbx : σ (xIdx (k + 1) i0) <;> cases hby : σ (yIdx (k + 1) i0)
        · rw [← hτx, ← hτy]; exact hih00 s' τ (hmerge_of false false hbx hby)
        · rw [← hτx, ← hτy]; exact hih01 s' τ (hmerge_of false true hbx hby)
        · rw [← hτx, ← hτy]; exact hih10 s' τ (hmerge_of true false hbx hby)
        · exact absurd ⟨hbx, hby⟩ hno0
    · -- Neither Case A holds: now split on whether `pairType` collides on `satSet φ`!
      exfalso
      by_cases hColl : ∃ σ ∈ satSet φ, ∃ τ ∈ satSet φ, σ ≠ τ ∧ pairType σ = pairType τ
      · -- **Case B (`[FGT22-E6]`):** Orientation + Lemma 30 gives `φ' ⊨ (x_i = x_j)` (`i ≠ j`),
        -- so 8-fiber double restriction + **Theorem 28** yields `|satSet φ| ≤ 8 · 3^{k-1} < 3^{k+1}`!
        rcases hColl with ⟨σ, hσ, τ, hτ, hne, hpt⟩
        rcases fgt22_lemma30_general_pairType_collision h2 hCons (mem_satSet.1 hσ)
            (mem_satSet.1 hτ) hne hpt with hA | ⟨swap, i, j, hij, hEq_ij⟩
        · exact hClaim32 hA
        · -- Since `i ≠ j : Fin (k + 1)`, we must have `k = m + 1` (`k + 1 = m + 2`).
          cases k with
          | zero => exact hij (Fin.ext (by omega))
          | succ m =>
            let φ' : CNF (2 * (m + 2)) := orientCNF swap φ
            have h2' : IsKCNF 2 φ' := isKCNF_orientCNF swap h2
            have hCons' : ∀ z, cnfHolds z φ' → ipZero (m + 2) z = true :=
              orientCNF_consistent swap hCons
            have hcard' : (satSet φ').card = 3 ^ (m + 2) := by
              rw [card_satSet_orientCNF, hcard]
            -- Restrict first on pair `i` (4 pairs `(bx, byi)`), then on `j' := predNe i j hij.symm`
            -- where `x_{j'} = bx` is FORCED, leaving only 2 choices `byj ∈ Bool` per `(bx, byi)` = 8 fibers!
            let j' : Fin (m + 1) := predNe i j hij.symm
            have hj_eq : i.succAbove j' = j := succAbove_predNe i j hij.symm
            let fib1 (bx byi : Bool) : Finset (Assignment (2 * (m + 2))) :=
              (satSet φ').filter fun z => z (xIdx (m + 2) i) = bx ∧ z (yIdx (m + 2) i) = byi
            have hpart1 : (satSet φ').card =
                (fib1 false false).card + (fib1 false true).card +
                (fib1 true false).card + (fib1 true true).card := by
              let S0 := (satSet φ').filter fun z => z (xIdx (m + 2) i) = false
              let S1 := (satSet φ').filter fun z => z (xIdx (m + 2) i) = true
              have hu : satSet φ' = S0 ∪ S1 := by
                ext z; simp only [S0, S1, mem_union, mem_filter]
                cases z (xIdx (m + 2) i) <;> simp
              have hd : Disjoint S0 S1 := by
                rw [Finset.disjoint_left]; intro z h1 h2
                have h1' := (mem_filter.1 h1).2; have h2' := (mem_filter.1 h2).2
                rw [h1'] at h2'; exact Bool.noConfusion h2'
              have hsplitS : ∀ bx : Bool,
                  ((satSet φ').filter fun z => z (xIdx (m + 2) i) = bx).card =
                    (fib1 bx false).card + (fib1 bx true).card := by
                intro bx
                have hu' : ((satSet φ').filter fun z => z (xIdx (m + 2) i) = bx) =
                    fib1 bx false ∪ fib1 bx true := by
                  ext z; simp only [fib1, mem_union, mem_filter]
                  cases z (yIdx (m + 2) i) <;> simp
                have hd' : Disjoint (fib1 bx false) (fib1 bx true) := by
                  rw [Finset.disjoint_left]; intro z h1 h2
                  have h1' := (mem_filter.1 h1).2.2; have h2' := (mem_filter.1 h2).2.2
                  rw [h1'] at h2'; exact Bool.noConfusion h2'
                rw [hu', card_union_of_disjoint hd']
              rw [hu, card_union_of_disjoint hd, hsplitS false, hsplitS true]; omega
            -- Show EACH of the 4 outer fibers `fib1 bx byi` has cardinality `≤ 2 * 3 ^ m`!
            have hfib1_le : ∀ bx byi : Bool, (fib1 bx byi).card ≤ 2 * 3 ^ m := by
              intro bx byi
              rw [card_fiber_eq_card_restrictPair1 i bx byi φ']
              let ψ : CNF (2 * (m + 1)) := restrictPair1 i bx byi φ'
              have hψ2 : IsKCNF 2 ψ := isKCNF_restrictPair1 i bx byi h2'
              -- Every `τ ∈ satSet ψ` has `τ (xIdx (m + 1) j') = bx` (inherited from `x_i = x_j`)!
              have hψ_xj : ∀ τ, cnfHolds τ ψ → τ (xIdx (m + 1) j') = bx := by
                intro τ hτ
                let z := mergeAssign (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx byi) τ
                have hz : cnfHolds z φ' := (cnfHolds_restrictCNF _ _ _ φ' τ).1 hτ
                have heq_z := hEq_ij z hz
                have hxNot : xIdx (m + 2) i ∉ remVars1 i := fun h =>
                  (mem_erase.1 (mem_erase.1 h).2).1 rfl
                have hzi : z (xIdx (m + 2) i) = bx := by
                  dsimp only [z]; rw [mergeAssign_notMem _ _ _ hxNot]; simp [pairFixedAssign]
                have hzj : z (xIdx (m + 2) j) = τ (xIdx (m + 1) j') := by
                  dsimp only [z]; rw [← hj_eq, ← remVars1Equiv_xIdx i j', mergeAssign_apply_equiv]
                rw [← hzj, ← heq_z, hzi]
              -- Split `satSet ψ` into the 2 fibers `byj = false` and `byj = true` (at `j'`)!
              let fib2 (byj : Bool) : Finset (Assignment (2 * (m + 1))) :=
                (satSet ψ).filter fun τ => τ (xIdx (m + 1) j') = bx ∧ τ (yIdx (m + 1) j') = byj
              have hpart2 : satSet ψ = fib2 false ∪ fib2 true := by
                ext τ
                simp only [fib2, mem_union, mem_filter]
                constructor
                · intro hτ
                  have hxj := hψ_xj τ (mem_satSet.1 hτ)
                  cases hyj : τ (yIdx (m + 1) j') <;> simp [hτ, hxj, hyj]
                · rintro (h | h) <;> exact h.1
              have hd2 : Disjoint (fib2 false) (fib2 true) := by
                rw [Finset.disjoint_left]; intro τ h1 h2
                have h1' := (mem_filter.1 h1).2.2; have h2' := (mem_filter.1 h2).2.2
                rw [h1'] at h2'; exact Bool.noConfusion h2'
              have hfib2_le : ∀ byj : Bool, (fib2 byj).card ≤ 3 ^ m := by
                intro byj
                rw [card_fiber_eq_card_restrictPair1 j' bx byj ψ]
                let χ : CNF (2 * m) := restrictPair1 j' bx byj ψ
                have hχ2 : IsKCNF 2 χ := isKCNF_restrictPair1 j' bx byj hψ2
                -- Determine the exact target parity `pBit = (bx && byi) ^^ (bx && byj)` for `χ`!
                have hshift2 : ∀ w : Assignment (2 * m), cnfHolds w χ →
                    innerProdZ2 m (splitLeft w) (splitRight w) =
                      (if bx && byi then (1 : ZMod 2) else 0) +
                        (if bx && byj then (1 : ZMod 2) else 0) := by
                  intro w hw
                  let τ := mergeAssign (remVars1 j') (remVars1Equiv j') (pairFixedAssign j' bx byj) w
                  have hτ : cnfHolds τ ψ := (cnfHolds_restrictCNF _ _ _ ψ w).1 hw
                  let z := mergeAssign (remVars1 i) (remVars1Equiv i) (pairFixedAssign i bx byi) τ
                  have hz : cnfHolds z φ' := (cnfHolds_restrictCNF _ _ _ φ' τ).1 hτ
                  have hz0 : innerProdZ2 (m + 2) (splitLeft z) (splitRight z) = 0 := by
                    have h := hCons' z hz; rw [ipZero_eq_decide, decide_eq_true_eq] at h; exact h
                  have hs1 := innerProdZ2_merge_pair1 i bx byi τ
                  have hs2 := innerProdZ2_merge_pair1 j' bx byj w
                  dsimp only at hs1 hs2
                  change innerProdZ2 (m + 2) (splitLeft z) (splitRight z) = _ at hs1
                  change innerProdZ2 (m + 1) (splitLeft τ) (splitRight τ) = _ at hs2
                  rw [hz0, hs2] at hs1
                  set a : ZMod 2 := if bx && byi then 1 else 0
                  set b : ZMod 2 := if bx && byj then 1 else 0
                  set c : ZMod 2 := innerProdZ2 m (splitLeft w) (splitRight w)
                  have h0 : a + b + c = 0 := by rw [add_assoc]; exact hs1.symm
                  calc c = (a + b) + (a + b) + c := by rw [zmod2_self_add (a + b), zero_add]
                    _ = (a + b) + (a + b + c) := by ring
                    _ = (a + b) + 0 := by rw [h0]
                    _ = a + b := add_zero _
                -- Apply **Theorem 28** on `ipZero m` (if `a + b = 0`) or `innerProdCube m` (if `a + b = 1`)!
                rcases zmod2_cases ((if bx && byi then (1 : ZMod 2) else 0) +
                    (if bx && byj then (1 : ZMod 2) else 0)) with h0 | h1
                · refine fgt22_theorem28_ipZero_card_le hχ2 fun w hw => ?_
                  rw [ipZero_eq_decide, decide_eq_true_eq, hshift2 w hw, h0]
                · refine fgt22_theorem28_ipOne_card_le hχ2 fun w hw => ?_
                  dsimp only [innerProdCube, innerProdBool]
                  rw [hshift2 w hw, h1]; decide
              rw [hpart2, card_union_of_disjoint hd2]
              have h0 := hfib2_le false
              have h1 := hfib2_le true
              omega
            have h00 := hfib1_le false false
            have h01 := hfib1_le false true
            have h10 := hfib1_le true false
            have h11 := hfib1_le true true
            have h9 : 3 ^ (m + 2) = 9 * 3 ^ m := by
              rw [pow_succ, pow_succ]; ring
            have hpos : 0 < 3 ^ m := Nat.pow_pos (by omega)
            omega
      · -- **Case C:** `pairType` is INJECTIVE on `satSet φ`!
        -- Therefore `2 * (satSet φ).card ≤ 2 * evenWeightSum (k + 1) = 3^(k+1) + 1 < 2 * 3^(k+1)`!
        push Not at hColl
        let evenSets : Finset (Finset (Fin (k + 1))) :=
          Finset.univ.filter fun I => I.card % 2 = 0
        let validPairs : Finset (Finset (Fin (k + 1)) × Finset (Fin (k + 1))) :=
          evenSets.biUnion fun I => (Finset.univ \ I).powerset.image fun J0 => (I, J0)
        have hsub_inj : (satSet φ).card ≤ validPairs.card := by
          apply Finset.card_le_card_of_injOn pairType
          · intro σ hσ
            have hip := hCons σ (mem_satSet.1 hσ)
            dsimp only [ipZero, innerProdCube] at hip
            rw [innerProdBool_eq_card_mod_two] at hip
            have hI_eq : (Finset.univ.filter fun i : Fin (k + 1) =>
                splitLeft σ i = true ∧ splitRight σ i = true) = (pairType σ).1 := rfl
            rw [hI_eq] at hip
            have hI_even : (pairType σ).1.card % 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one (pairType σ).1.card with h0 | h1
              · exact h0
              · simp [h1] at hip
            have hJ0_sub : (pairType σ).2 ⊆ Finset.univ \ (pairType σ).1 := by
              intro i hi
              rcases (mem_filter.1 hi).2 with ⟨hxf, _⟩
              refine mem_sdiff.2 ⟨mem_univ i, fun hI => ?_⟩
              have hxt := (mem_filter.1 hI).2.1
              rw [hxf] at hxt; exact Bool.noConfusion hxt
            exact mem_biUnion.2 ⟨(pairType σ).1, mem_filter.2 ⟨mem_univ _, hI_even⟩,
              mem_image.2 ⟨(pairType σ).2, mem_powerset.2 hJ0_sub, rfl⟩⟩
          · intro σ hσ τ hτ hEq
            by_contra hne
            exact hColl σ hσ τ hτ hne hEq
        have hvalid_le : validPairs.card ≤ evenWeightSum (k + 1) := by
          calc validPairs.card
              ≤ ∑ I ∈ evenSets, ((Finset.univ \ I).powerset.image fun J0 => (I, J0)).card :=
                card_biUnion_le
            _ ≤ ∑ I ∈ evenSets, (Finset.univ \ I).powerset.card :=
                Finset.sum_le_sum fun I _ => card_image_le
            _ = evenWeightSum (k + 1) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [card_powerset, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
        have heven := evenWeightSum_and_oddWeightSum_exact (k + 1)
        have h3ge3 : 3 ≤ 3 ^ (k + 1) := by
          calc 3 = 3 ^ 1 := rfl
            _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

/-- Concrete `k = 2` witness illustrating **Theorem 28** and **Theorem 31**:
`extremalIPTwoCNF 2` is a `2`-CNF consistent with `ipZero 2` having exactly `3 ^ 2 = 9` satisfying
assignments, strictly beating the `8 · 3 ^ 0 = 8` Case-B ceiling (`8 < 9`) and the `(9 + 1) / 2 = 5`
Case-C even-pair-type ceiling (`5 < 9`), and any `2`-CNF `φ ≤ ipZero 2` with `9` solutions equals
`extremalIPTwoCNF 2` semantically. -/
theorem fgt22_theorem31_ip2_concrete_witness :
    IsKCNF 2 (extremalIPTwoCNF 2) ∧
    (∀ σ, cnfHolds σ (extremalIPTwoCNF 2) → ipZero 2 σ = true) ∧
    (satSet (extremalIPTwoCNF 2)).card = 9 ∧
    evenWeightSum 2 = 5 ∧
    8 * 3 ^ 0 < 3 ^ 2 ∧
    (∀ φ : CNF 4, IsKCNF 2 φ → (∀ σ, cnfHolds σ φ → ipZero 2 σ = true) →
      (satSet φ).card = 9 → satSet φ = satSet (extremalIPTwoCNF 2)) := by
  have hev := evenWeightSum_and_oddWeightSum_exact 2
  refine ⟨isKCNF_extremalIPTwoCNF 2, extremalIPTwoCNF_consistent 2,
    card_satSet_extremalIPTwoCNF 2, by omega, by decide, fun φ h2 hCons h9 =>
      (fgt22_theorem31_extremal_twocnf_unique 2 φ h2 hCons h9).2⟩

end PNP.FGT22InnerProductExtremalTwoCNFTheorem
