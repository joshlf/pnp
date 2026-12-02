/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BenSassonTreeSpaceLowerBounds
import PNP.PebblingSubstitutionTimeSpace
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.ResolutionTimeSpaceTradeoffAtlas

/-!
# Ben-Sasson (2009): Unconditional `DAGRes` Size–Space Trade-Offs & Regime Distinctions

Builds on `PNP.BenSassonTreeSpaceLowerBounds` and the published pebbling/space infrastructure
(`PNP.PebblingSubstitutionTimeSpace`, `PNP.ResolutionSpaceTimeGrandAtlas`,
`PNP.ResolutionTimeSpaceTradeoffAtlas`) to establish unconditional **exponential** length–space
trade-offs for general (DAG) Resolution and distinguish the principal Resolution space regimes:

1. **Iterated-Spine Pebbling DAGs (`Section 1`):**
   - `iterSpineDAG m d hm hd : PebDAG` (`m ≥ 1`, `d ≥ 1`) on `1 + m + d * m²` vertices: a base
     source, `m` stage-`0` sources, and `d` recursive stages each containing `m` sequential blocks
     of `m` spine vertices referencing the `m` block-outputs of the previous stage.
2. **Simultaneous Linear-Length and Small-Space Upper Bounds (`Section 2`):**
   - `iterSpine_linear_length_ub`: linear-length (`≤ 26 * numVerts + 5`), width-`≤ 6`
     `ResConfigProof` of `pebXorCNF (iterSpineDAG m d hm hd)` via bottom-up topological evaluation.
   - `iterSpine_small_space_ub`: small clause-space (`≤ 2 * d + 30`, independent of `m`),
     width-`≤ 6` `ResConfigProof` (and `ResSpaceProof`) via recursive depth-first stage
     recomputation, saving `O(d)` clauses at the expense of recomputation length.
3. **Exponential `DAGRes` Length–Space Lower Bound (`Section 3`):**
   - `iterSpine_xor_exp_length_lb`: multi-stage inductive window-survival argument on
     `XORRefutation (iterSpineDAG m d hm hd)`, proving that whenever `1 ≤ q` and
     `(q + 1) * (2 * ref.maxSpace) < m`, the refutation length satisfies
     `q ^ d * (m - 2 * ref.maxSpace - 1) < ref.len`.
   - `iterSpine_dagRes_exp_tradeoff` and `ben_sasson_dagRes_exponential_size_space_tradeoff`:
     explicit `6`-CNF family on `N = Θ(d³)` variables admitting both linear-length `O(N)`
     refutations and `O(d) = O(N^{1/3})` clause-space refutations separately, while every
     `ResConfigProof` or `ResSpaceProof` of clause space `≤ 2 * d + 30` requires length `> 2 ^ d`
     (`2 ^ Ω(N^{1/3})`).
   - `iterSpine_treeRes_exp_tradeoff`: corresponding exponential `TreeRes` size–space trade-off
     via `treeRes_space_size_universal`.
4. **Regime Distinction (`Section 4`):**
   - `resolution_space_tradeoff_regime_distinction`: places (i) pebbling length–clause-space
     trade-offs (exponential `iterSpineDAG` and constant-space polynomial `csTradeoffDAG`),
     (ii) width vs. clause-space separation (`pebXorCNF (treePebDAG h)` vs. Atserias–Dalmau), and
     (iii) total literal space vs. clause space (`phpCNF n`, `bbiFormula n c`, and universal
     ceilings) side by side with exact proved exponents.

## References

- Eli Ben-Sasson (2009), *Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6), 2511–2525,
  `doi:10.1137/080723880` (preliminary version in STOC 2002).
- Paul Beame, Chris Beck, and Russell Impagliazzo (2016), *Time–Space Trade-offs in Resolution:
  Superpolynomial Lower Bounds for Superlinear Space*, SIAM J. Comput. 45(4), 1612–1645.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BenSassonDAGSizeSpaceTradeoffs

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.BenSassonTreeVsDAGSpaceCore
open PNP.BenSassonTreeSpaceLowerBounds
open PNP.BBIKWaySubspaceAndTotalSpaceCore
open PNP.BBISuperlinearSpaceLowerBound
open PNP.BBIClauseVsTotalSpaceHierarchy
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.ResolutionTimeSpaceTradeoffAtlas

/-! ## Section 1: Iterated-Spine Pebbling DAG `iterSpineDAG` -/

/-- Total vertex count `1 + m + d * (m * m)` of the `d`-stage iterated-spine DAG of width `m`. -/
def isNumVerts (m d : Nat) : Nat :=
  1 + m + d * (m * m)

/-- Base source vertex `0` of `iterSpineDAG m d`. -/
def isBaseVert (m d : Nat) : Fin (isNumVerts m d) :=
  ⟨0, by dsimp [isNumVerts]; omega⟩

/-- Stage-`0` source vertex `r` (`0 ≤ r < m`), placed at index `1 + r`. -/
def isSrcVert (m d : Nat) (r : Fin m) : Fin (isNumVerts m d) :=
  ⟨1 + r.val, by dsimp [isNumVerts]; have := r.isLt; omega⟩

/-- Stage vertex at 0-based stage `ℓ < d`, block `j < m`, and within-block offset `r < m`. -/
def isStageVert (m d : Nat) (ℓ : Fin d) (j r : Fin m) : Fin (isNumVerts m d) :=
  ⟨1 + m + ℓ.val * (m * m) + j.val * m + r.val, by
    have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
    have h2 : (ℓ.val + 1) * (m * m) ≤ d * (m * m) := Nat.mul_le_mul_right (m * m) ℓ.isLt
    have hr := r.isLt
    dsimp [isNumVerts]
    rw [Nat.succ_mul] at h1 h2
    omega⟩

/-- Stage vertex at 0-based stage `ℓ < d` and flat offset `k < m * m`. -/
def isStageAt (m d : Nat) (ℓ : Fin d) (k : Nat) (hk : k < m * m) : Fin (isNumVerts m d) :=
  ⟨1 + m + ℓ.val * (m * m) + k, by
    have h2 : (ℓ.val + 1) * (m * m) ≤ d * (m * m) := Nat.mul_le_mul_right (m * m) ℓ.isLt
    dsimp [isNumVerts]
    rw [Nat.succ_mul] at h2
    omega⟩

/-- The `r`-th output feeding into stage `ℓ`: stage-`0` source `isSrcVert m d r` when `ℓ = 0`,
or the final vertex of block `r` in stage `ℓ - 1` when `ℓ > 0`. -/
def isPrevOut (m d : Nat) (hm : 1 ≤ m) (ℓ : Fin d) (r : Fin m) : Fin (isNumVerts m d) :=
  if h : ℓ.val = 0 then isSrcVert m d r
  else isStageVert m d ⟨ℓ.val - 1, by omega⟩ r ⟨m - 1, by omega⟩

private theorem isPrevOut_val_pos {m d : Nat} (hm : 1 ≤ m) (ℓ : Fin d) (r : Fin m) :
    1 ≤ (isPrevOut m d hm ℓ r).val := by
  dsimp only [isPrevOut]
  split_ifs
  · dsimp [isSrcVert]; omega
  · dsimp [isStageVert]; omega

private theorem isPrevOut_val_lt {m d : Nat} (hm : 1 ≤ m) (ℓ : Fin d) (r : Fin m) :
    (isPrevOut m d hm ℓ r).val < 1 + m + ℓ.val * (m * m) := by
  dsimp only [isPrevOut]
  split_ifs with h0
  · dsimp [isSrcVert]; have := r.isLt; rw [h0]; simp
  · dsimp [isStageVert]
    have h1 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
    have hℓ : (ℓ.val - 1 + 1) * (m * m) = ℓ.val * (m * m) := by
      congr 1; omega
    rw [Nat.succ_mul] at h1 hℓ
    omega

private theorem isStageVert_eq_isStageAt {m d : Nat} (ℓ : Fin d) (j r : Fin m) :
    isStageVert m d ℓ j r =
      isStageAt m d ℓ (j.val * m + r.val) (by
        have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
        have hr := r.isLt; rw [Nat.succ_mul] at h1; omega) := by
  ext; dsimp [isStageVert, isStageAt]; omega

private theorem isStageVert_div_mod {m d : Nat} (ℓ : Fin d) (j r : Fin m) :
    let off := (isStageVert m d ℓ j r).val - (1 + m)
    off / (m * m) = ℓ.val ∧
    off % (m * m) = j.val * m + r.val ∧
    (off % (m * m)) / m = j.val ∧
    (off % (m * m)) % m = r.val := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by have := r.isLt; omega)
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
  have hr := r.isLt
  rw [Nat.succ_mul] at h1
  have hrem_lt : j.val * m + r.val < m * m := by omega
  have hoff : (isStageVert m d ℓ j r).val - (1 + m) = (m * m) * ℓ.val + (j.val * m + r.val) := by
    dsimp [isStageVert]; rw [Nat.mul_comm (m * m) ℓ.val]; omega
  have hdiv : ((isStageVert m d ℓ j r).val - (1 + m)) / (m * m) = ℓ.val := by
    rw [hoff, Nat.mul_add_div hm2, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod : ((isStageVert m d ℓ j r).val - (1 + m)) % (m * m) = j.val * m + r.val := by
    rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hj : (j.val * m + r.val) / m = j.val := by
    rw [Nat.mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr' : (j.val * m + r.val) % m = r.val := by
    rw [Nat.mul_comm j.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨hdiv, hmod, hmod ▸ hj, hmod ▸ hr'⟩

private theorem isStageAt_div_mod {m d : Nat} (ℓ : Fin d) {k : Nat} (hk : k < m * m) :
    let off := (isStageAt m d ℓ k hk).val - (1 + m)
    off / (m * m) = ℓ.val ∧ off % (m * m) = k := by
  have hm2 : 0 < m * m := by omega
  have hoff : (isStageAt m d ℓ k hk).val - (1 + m) = (m * m) * ℓ.val + k := by
    dsimp [isStageAt]; rw [Nat.mul_comm (m * m) ℓ.val]; omega
  refine ⟨?_, ?_⟩
  · rw [hoff, Nat.mul_add_div hm2, Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem is_div_m2_lt {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) (v : Fin (isNumVerts m d)) :
    (v.val - (1 + m)) / (m * m) < d := by
  apply Nat.div_lt_of_lt_mul
  have hv : v.val < 1 + m + d * (m * m) := v.isLt
  have hpos : 0 < d * (m * m) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_comm (m * m) d]
  omega

/-- Predecessor map for the `d`-stage iterated-spine DAG of width `m`. -/
def iterSpineParents (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (v : Fin (isNumVerts m d)) : Option (Fin (isNumVerts m d) × Fin (isNumVerts m d)) :=
  if h0 : v.val = 0 then none
  else if hsrc : v.val < 1 + m then none
  else
    let off := v.val - (1 + m)
    let ℓ : Fin d := ⟨off / (m * m), is_div_m2_lt hm hd v⟩
    let rem := off % (m * m)
    let r : Fin m := ⟨rem % m, Nat.mod_lt _ (by omega)⟩
    let pR := isPrevOut m d hm ℓ r
    let pL : Fin (isNumVerts m d) :=
      if rem = 0 then isBaseVert m d else ⟨v.val - 1, by omega⟩
    some (pL, pR)

/-- The `d`-stage iterated-spine pebbling DAG `iterSpineDAG m d hm hd` on `1 + m + d * m²`
vertices: sources are the base vertex `0` and `m` stage-`0` vertices `1 .. m`; each stage
`ℓ ∈ {0, ..., d - 1}` is a spine of `m²` vertices grouped into `m` blocks of length `m`, where
vertex `(ℓ, j, r)` depends on its spine predecessor (or the base vertex at `(ℓ, 0, 0)`) and on
output `r` of stage `ℓ - 1`. -/
def iterSpineDAG (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) : PebDAG where
  numVerts := isNumVerts m d
  hasVert := by dsimp [isNumVerts]; omega
  sink := isStageVert m d ⟨d - 1, by omega⟩ ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩
  parents := iterSpineParents m d hm hd
  acyclic := by
    intro v u w hp
    dsimp only [iterSpineParents] at hp
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceDIte] at hp; cases hp
    · by_cases hsrc : v.val < 1 + m
      · simp only [h0, hsrc, ↓reduceDIte] at hp; cases hp
      · simp only [h0, hsrc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨hu, hw⟩ := hp
        subst hu; subst hw
        have hdm := Nat.div_add_mod (v.val - (1 + m)) (m * m)
        rw [Nat.mul_comm (m * m) _] at hdm
        have hpR := isPrevOut_val_lt hm ⟨(v.val - (1 + m)) / (m * m), is_div_m2_lt hm hd v⟩
          ⟨(v.val - (1 + m)) % (m * m) % m, Nat.mod_lt _ (by omega)⟩
        constructor
        · split_ifs
          · dsimp [isBaseVert]; omega
          · dsimp; omega
        · dsimp only at hpR; omega
  distinct_parents := by
    intro v u w hp
    dsimp only [iterSpineParents] at hp
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceDIte] at hp; cases hp
    · by_cases hsrc : v.val < 1 + m
      · simp only [h0, hsrc, ↓reduceDIte] at hp; cases hp
      · simp only [h0, hsrc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨hu, hw⟩ := hp
        subst hu; subst hw
        have hdm := Nat.div_add_mod (v.val - (1 + m)) (m * m)
        rw [Nat.mul_comm (m * m) _] at hdm
        have hpR_pos := isPrevOut_val_pos hm ⟨(v.val - (1 + m)) / (m * m), is_div_m2_lt hm hd v⟩
          ⟨(v.val - (1 + m)) % (m * m) % m, Nat.mod_lt _ (by omega)⟩
        have hpR_lt := isPrevOut_val_lt hm ⟨(v.val - (1 + m)) / (m * m), is_div_m2_lt hm hd v⟩
          ⟨(v.val - (1 + m)) % (m * m) % m, Nat.mod_lt _ (by omega)⟩
        intro heq
        have hval := congrArg Fin.val heq
        split_ifs at hval with hrem
        · dsimp [isBaseVert] at hval; omega
        · dsimp only at hval hpR_lt; omega

private theorem iterSpineDAG_parents_base {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (iterSpineDAG m d hm hd).parents (isBaseVert m d) = none := by
  simp [iterSpineDAG, iterSpineParents, isBaseVert]

private theorem iterSpineDAG_parents_src {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) (r : Fin m) :
    (iterSpineDAG m d hm hd).parents (isSrcVert m d r) = none := by
  have hr := r.isLt
  have h1 : ¬ (1 + r.val = 0) := by omega
  have h2 : 1 + r.val < 1 + m := by omega
  simp [iterSpineDAG, iterSpineParents, isSrcVert, h1, h2]

private theorem iterSpineDAG_parents_stageAt_zero {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (ℓ : Fin d) :
    (iterSpineDAG m d hm hd).parents
        (isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))) =
      some (isBaseVert m d, isPrevOut m d hm ℓ ⟨0, by omega⟩) := by
  have hdm := isStageAt_div_mod (m := m) (d := d) ℓ (Nat.mul_pos (by omega) (by omega))
  dsimp only [iterSpineDAG, iterSpineParents]
  have h0 : ¬ ((isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))).val = 0) := by
    dsimp [isStageAt]; omega
  have hsrc : ¬ ((isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))).val < 1 + m) := by
    dsimp [isStageAt]; omega
  simp only [h0, hsrc, ↓reduceDIte]
  have hdiv : ((isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))).val - (1 + m)) / (m * m) =
      ℓ.val := hdm.1
  have hmod : ((isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))).val - (1 + m)) % (m * m) =
      0 := hdm.2
  simp only [hmod, ↓reduceIte, Nat.zero_mod, Option.some.injEq, Prod.mk.injEq, true_and]
  have hℓeq : (⟨((isStageAt m d ℓ 0 (Nat.mul_pos (by omega) (by omega))).val - (1 + m)) / (m * m),
      is_div_m2_lt hm hd _⟩ : Fin d) = ℓ := Fin.ext hdiv
  rw [hℓeq]

private theorem iterSpineDAG_parents_stageAt_succ {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (ℓ : Fin d) (k : Nat) (hk : k + 1 < m * m) :
    (iterSpineDAG m d hm hd).parents (isStageAt m d ℓ (k + 1) hk) =
      some (isStageAt m d ℓ k (by omega),
            isPrevOut m d hm ℓ ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  have hdm := isStageAt_div_mod (m := m) (d := d) ℓ hk
  dsimp only [iterSpineDAG, iterSpineParents]
  have h0 : ¬ ((isStageAt m d ℓ (k + 1) hk).val = 0) := by dsimp [isStageAt]; omega
  have hsrc : ¬ ((isStageAt m d ℓ (k + 1) hk).val < 1 + m) := by dsimp [isStageAt]; omega
  simp only [h0, hsrc, ↓reduceDIte]
  have hdiv : ((isStageAt m d ℓ (k + 1) hk).val - (1 + m)) / (m * m) = ℓ.val := hdm.1
  have hmod : ((isStageAt m d ℓ (k + 1) hk).val - (1 + m)) % (m * m) = k + 1 := hdm.2
  have hne0 : ¬ (k + 1 = 0) := by omega
  simp only [hmod, hne0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  refine ⟨by ext; dsimp [isStageAt], ?_⟩
  have hℓeq : (⟨((isStageAt m d ℓ (k + 1) hk).val - (1 + m)) / (m * m),
      is_div_m2_lt hm hd _⟩ : Fin d) = ℓ := Fin.ext hdiv
  rw [hℓeq]

/-! ## Section 2: Simultaneous Linear-Length and Small-Space Refutations of `pebXorCNF` -/

/-- **Linear-Length, Constant-Width Refutation of `pebXorCNF (iterSpineDAG m d)`:**
every iterated-spine XOR pebbling formula admits a weakening-free `ResConfigProof` of linear
length `≤ 26 * numVerts + 5` and maximum clause width `≤ 6`. -/
theorem iterSpine_linear_length_ub (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ π : ResConfigProof (pebXorCNF (iterSpineDAG m d hm hd)),
      π.length ≤ 26 * (iterSpineDAG m d hm hd).numVerts + 5 ∧ π.maxWidth ≤ 6 :=
  pebXorCNF_linear_length_const_width (iterSpineDAG m d hm hd)

private def xorClauseEqv {n : Nat} (c d : Clause n) : Prop :=
  ∀ l, l ∈ c ↔ l ∈ d

private theorem xorClauseWidth_le_of_eqv {n : Nat} {c target : Clause n}
    (heqv : xorClauseEqv c target) (hlen : target.length ≤ 6) : clauseWidth c ≤ 6 :=
  le_trans (clauseWidth_subset_le (fun l hl => (heqv l).mp hl))
    (le_trans (clauseWidth_le_length target) hlen)

private theorem xor_exactResolvent_eqv {n : Nat} {cL cR target : Clause n} {v : Fin n}
    (hL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ target)
    (hR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ target)
    (hT : ∀ l ∈ target, (l ∈ cL ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨v, false⟩)) :
    xorClauseEqv (exactResolvent cL cR v) target := by
  intro l; rw [mem_exactResolvent]
  constructor
  · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
    · rcases hL l hl with rfl | ht; exact absurd rfl hne; exact ht
    · rcases hR l hl with rfl | ht; exact absurd rfl hne; exact ht
  · exact hT l

private structure XorDerState (G : PebDAG) where
  cfg : List (Clause (2 * G.numVerts))
  steps : List (ResConfigStep (2 * G.numVerts))
  hrun : resConfigRun [] steps = cfg
  hvalid : resConfigValid (pebXorCNF G) [] steps = true
  hwidth : ∀ m ∈ resConfigTrace [] steps, ∀ c ∈ m, clauseWidth c ≤ 6

private def XorDerState.init (G : PebDAG) : XorDerState G where
  cfg := []
  steps := []
  hrun := rfl
  hvalid := rfl
  hwidth := by
    intro m hm c hc
    simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; cases hc

private def XorDerState.pushDownload {G : PebDAG} (st : XorDerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6) :
    XorDerState G where
  cfg := st.cfg ++ [c]
  steps := st.steps ++ [.download c]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by rw [resConfigValid_append, st.hvalid, st.hrun]; simp [resConfigValid, ResConfigStep.isValid, hc]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def XorDerState.pushResolve {G : PebDAG} (st : XorDerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6) :
    XorDerState G where
  cfg := st.cfg ++ [exactResolvent cL cR v]
  steps := st.steps ++ [.resolve v iL iR]
  hrun := by
    have hgL : st.cfg.getD iL [] = cL := by simp [List.getD, hL]
    have hgR : st.cfg.getD iR [] = cR := by simp [List.getD, hR]
    rw [resConfigRun_append, st.hrun]; simp only [resConfigRun, ResConfigStep.next, hgL, hgR]
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hL, hR, hvL, hvR]
  hwidth := by
    intro m hm c' hc'
    have hgL : st.cfg.getD iL [] = cL := by simp [List.getD, hL]
    have hgR : st.cfg.getD iR [] = cR := by simp [List.getD, hR]
    rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, hgL, hgR, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def XorDerState.pushErase {G : PebDAG} (st : XorDerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length) : XorDerState G where
  cfg := keep.map (fun i => st.cfg.getD i [])
  steps := st.steps ++ [.erase keep]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp only [resConfigValid, ResConfigStep.isValid, hnd, decide_true, Bool.true_and,
      Bool.and_true, List.all_eq_true, decide_eq_true_eq]
    exact hlt
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        have hi_lt := hlt i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
        exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) _ (List.getElem_mem hi_lt)

private theorem xor_pushDownload_trace {G : PebDAG} (st : XorDerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushDownload c hc hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem xor_pushResolve_trace {G : PebDAG} (st : XorDerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushResolve v iL iR hL hR hvL hvR hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem xor_pushErase_trace {G : PebDAG} (st : XorDerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushErase keep hnd hlt).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ keep.length := by
  rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2
    simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem xor_pushErase_getElem? {G : PebDAG} (st : XorDerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length)
    {r idx : Nat} {c : Clause (2 * G.numVerts)}
    (hk : keep[r]? = some idx) (hc : st.cfg[idx]? = some c) :
    (st.pushErase keep hnd hlt).cfg[r]? = some c := by
  simp only [XorDerState.pushErase, List.getElem?_map, hk, Option.map_some]
  congr 1; simp [List.getD, hc]

private theorem xor_mem_pebXorCNF_true {G : PebDAG} {v : Fin G.numVerts}
    (hp : G.parents v = none) {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorTrueClauses G v) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl ⟨v, by simp [pebXorVertexClauses, hp, hc]⟩

private theorem xor_mem_pebXorCNF_internal {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) (au aw av : Bool) :
    pebXorPropClause G u w v au aw av ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl ⟨v, ?_⟩
  simp only [pebXorVertexClauses, hp, pebXorInternalClauses, List.mem_map]
  refine ⟨(au, aw, av), ?_, rfl⟩
  cases au <;> cases aw <;> cases av <;> decide

private theorem xor_mem_pebXorCNF_sink {G : PebDAG} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorFalseClauses G G.sink) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append]; exact Or.inr hc

private theorem xor_resolvePair {G : PebDAG} (t : Fin G.numVerts)
    (rest : Clause (2 * G.numVerts)) (hrestLen : rest.length ≤ 4)
    (hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX t)
    (hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY t)
    (st : XorDerState G) (iP iN i0 i1 : Nat)
    {cP cN c0 c1 : Clause (2 * G.numVerts)}
    (hP : st.cfg[iP]? = some cP) (hN : st.cfg[iN]? = some cN)
    (h0 : st.cfg[i0]? = some c0) (h1 : st.cfg[i1]? = some c1)
    (heqvP : xorClauseEqv cP [⟨xorVarX t, true⟩, ⟨xorVarY t, true⟩])
    (heqvN : xorClauseEqv cN [⟨xorVarX t, false⟩, ⟨xorVarY t, false⟩])
    (heqv0 : xorClauseEqv c0 (⟨xorVarX t, false⟩ :: ⟨xorVarY t, true⟩ :: rest))
    (heqv1 : xorClauseEqv c1 (⟨xorVarX t, true⟩ :: ⟨xorVarY t, false⟩ :: rest)) :
    ∃ (st' : XorDerState G) (idx : Nat) (out : Clause (2 * G.numVerts)),
      st'.cfg[idx]? = some out ∧
      xorClauseEqv out rest ∧
      (∀ i < st.cfg.length, st'.cfg[i]? = st.cfg[i]?) ∧
      st.cfg.length ≤ idx ∧
      idx < st'.cfg.length ∧
      st'.cfg.length = st.cfg.length + 3 ∧
      (∀ m ∈ resConfigTrace [] st'.steps,
        m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 3) := by
  have hxy : xorVarX t ≠ xorVarY t := xorVarX_ne_xorVarY t t
  let tgt0 : Clause (2 * G.numVerts) := ⟨xorVarY t, true⟩ :: rest
  let d0 := exactResolvent cP c0 (xorVarX t)
  have heqv_d0 : xorClauseEqv d0 tgt0 := xor_exactResolvent_eqv
    (fun l hl => by
      rcases List.mem_cons.mp ((heqvP l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest; subst hrest
        exact Or.inr List.mem_cons_self)
    (fun l hl => by
      rcases List.mem_cons.mp ((heqv0 l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest)
    (fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact Or.inl ⟨(heqvP _).mpr (by simp), fun heq => hxy (congrArg Lit.var heq).symm⟩
      · exact Or.inr ⟨(heqv0 _).mpr (by simp [hmem]), fun heq => hdisjX l hmem (congrArg Lit.var heq)⟩)
  have hw0 : clauseWidth d0 ≤ 6 := xorClauseWidth_le_of_eqv heqv_d0 (by simp [tgt0]; omega)
  let st1 := st.pushResolve (xorVarX t) iP i0 hP h0
    ((heqvP _).mpr (by simp)) ((heqv0 _).mpr (by simp)) hw0
  have h1_lt : i1 < st.cfg.length := (List.getElem?_eq_some_iff.mp h1).1
  have hN_lt : iN < st.cfg.length := (List.getElem?_eq_some_iff.mp hN).1
  have h1_st1 : st1.cfg[i1]? = some c1 := by
    simp [st1, XorDerState.pushResolve, List.getElem?_append_left h1_lt, h1]
  have hN_st1 : st1.cfg[iN]? = some cN := by
    simp [st1, XorDerState.pushResolve, List.getElem?_append_left hN_lt, hN]
  let tgt1 : Clause (2 * G.numVerts) := ⟨xorVarY t, false⟩ :: rest
  let d1 := exactResolvent c1 cN (xorVarX t)
  have heqv_d1 : xorClauseEqv d1 tgt1 := xor_exactResolvent_eqv
    (fun l hl => by
      rcases List.mem_cons.mp ((heqv1 l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest)
    (fun l hl => by
      rcases List.mem_cons.mp ((heqvN l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest; subst hrest
        exact Or.inr List.mem_cons_self)
    (fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact Or.inr ⟨(heqvN _).mpr (by simp), fun heq => hxy (congrArg Lit.var heq).symm⟩
      · exact Or.inl ⟨(heqv1 _).mpr (by simp [hmem]), fun heq => hdisjX l hmem (congrArg Lit.var heq)⟩)
  have hw1 : clauseWidth d1 ≤ 6 := xorClauseWidth_le_of_eqv heqv_d1 (by simp [tgt1]; omega)
  let st2 := st1.pushResolve (xorVarX t) i1 iN h1_st1 hN_st1
    ((heqv1 _).mpr (by simp)) ((heqvN _).mpr (by simp)) hw1
  have hlen1 : st1.cfg.length = st.cfg.length + 1 := by simp [st1, XorDerState.pushResolve]
  have hlen2 : st2.cfg.length = st.cfg.length + 2 := by simp [st2, XorDerState.pushResolve, hlen1]
  have hd0_st1 : st1.cfg[st.cfg.length]? = some d0 := by simp [st1, XorDerState.pushResolve, d0]
  have hd0_st2 : st2.cfg[st.cfg.length]? = some d0 := by
    simp [st2, XorDerState.pushResolve, List.getElem?_append_left (by omega : st.cfg.length < st1.cfg.length),
      hd0_st1]
  have hd1_st2 : st2.cfg[st1.cfg.length]? = some d1 := by simp [st2, XorDerState.pushResolve, d1]
  let out := exactResolvent d0 d1 (xorVarY t)
  have heqv_out : xorClauseEqv out rest := xor_exactResolvent_eqv
    (fun l hl => by
      rcases List.mem_cons.mp ((heqv_d0 l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest)
    (fun l hl => by
      rcases List.mem_cons.mp ((heqv_d1 l).mp hl) with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest)
    (fun l hl => Or.inl ⟨(heqv_d0 _).mpr (List.mem_cons_of_mem _ hl),
      fun heq => hdisjY l hl (congrArg Lit.var heq)⟩)
  have hwOut : clauseWidth out ≤ 6 := xorClauseWidth_le_of_eqv heqv_out (by omega)
  let st3 := st2.pushResolve (xorVarY t) st.cfg.length st1.cfg.length hd0_st2 hd1_st2
    ((heqv_d0 _).mpr (by simp [tgt0])) ((heqv_d1 _).mpr (by simp [tgt1])) hwOut
  refine ⟨st3, st2.cfg.length, out, by simp [st3, XorDerState.pushResolve, out], heqv_out,
    fun i hi => by
      simp [st3, st2, st1, XorDerState.pushResolve, List.getElem?_append_left hi,
        List.getElem?_append_left (by omega : i < st1.cfg.length),
        List.getElem?_append_left (by omega : i < st2.cfg.length)],
    by omega, by simp [st3, XorDerState.pushResolve], by simp [st3, XorDerState.pushResolve, hlen2],
    fun m hm => ?_⟩
  rcases xor_pushResolve_trace st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut hm with h2 | h2
  · rcases xor_pushResolve_trace st1 _ _ _ h1_st1 hN_st1 _ _ hw1 h2 with h1' | h1'
    · rcases xor_pushResolve_trace st _ _ _ hP h0 _ _ hw0 h1' with h0' | h0'
      · exact Or.inl h0'
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private theorem xor_deriveElimU {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) (aw av : Bool)
    (st : XorDerState G) (iPu iNu : Nat) {cPu cNu : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (heqvPu : xorClauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : xorClauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩]) :
    ∃ (st' : XorDerState G) (idx : Nat) (out : Clause (2 * G.numVerts)),
      st'.cfg[idx]? = some out ∧
      xorClauseEqv out [⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩] ∧
      (∀ i < st.cfg.length, st'.cfg[i]? = st.cfg[i]?) ∧
      st.cfg.length ≤ idx ∧ idx < st'.cfg.length ∧
      st'.cfg.length = st.cfg.length + 5 ∧
      (∀ m ∈ resConfigTrace [] st'.steps,
        m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 5) := by
  let rest : Clause (2 * G.numVerts) :=
    [⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  have huw_ne : u ≠ w := G.distinct_parents v u w hp
  have huv_ne : u ≠ v := fun h => by have := (G.acyclic v u w hp).1; subst h; omega
  have hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX u := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact fun h => huw_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY u w).symm
    · exact fun h => huv_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY u v).symm
  have hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY u := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact xorVarX_ne_xorVarY w u
    · exact fun h => huw_ne (xorVarY_inj h).symm
    · exact xorVarX_ne_xorVarY v u
    · exact fun h => huv_ne (xorVarY_inj h).symm
  let c0 := pebXorPropClause G u w v false aw av
  let c1 := pebXorPropClause G u w v true aw av
  have hc0 : c0 ∈ pebXorCNF G := xor_mem_pebXorCNF_internal hp false aw av
  have hc1 : c1 ∈ pebXorCNF G := xor_mem_pebXorCNF_internal hp true aw av
  have hw0 : clauseWidth c0 ≤ 6 := le_trans (clauseWidth_le_length c0) (by simp [c0, pebXorPropClause])
  have hw1 : clauseWidth c1 ≤ 6 := le_trans (clauseWidth_le_length c1) (by simp [c1, pebXorPropClause])
  let st1 := st.pushDownload c0 hc0 hw0
  let st2 := st1.pushDownload c1 hc1 hw1
  have hlen1 : st1.cfg.length = st.cfg.length + 1 := by simp [st1, XorDerState.pushDownload]
  have hlen2 : st2.cfg.length = st.cfg.length + 2 := by simp [st2, XorDerState.pushDownload, hlen1]
  have hiPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hiNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hPu2 : st2.cfg[iPu]? = some cPu := by
    simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left hiPu_lt,
      List.getElem?_append_left (by omega : iPu < st1.cfg.length), hPu]
  have hNu2 : st2.cfg[iNu]? = some cNu := by
    simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left hiNu_lt,
      List.getElem?_append_left (by omega : iNu < st1.cfg.length), hNu]
  have hc0_2 : st2.cfg[st.cfg.length]? = some c0 := by
    simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left (by omega : st.cfg.length < st1.cfg.length)]
  have hc1_2 : st2.cfg[st1.cfg.length]? = some c1 := by simp [st2, XorDerState.pushDownload]
  obtain ⟨st3, idx, out, hget, heqv, hpres, hge, hlt, hlen3, htr3⟩ :=
    xor_resolvePair u rest (by simp [rest]) hdisjX hdisjY st2 iPu iNu st.cfg.length st1.cfg.length
      hPu2 hNu2 hc0_2 hc1_2 heqvPu heqvNu (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  refine ⟨st3, idx, out, hget, heqv, fun i hi => ?_, by omega, hlt, by omega, fun m hm => ?_⟩
  · rw [hpres i (by omega)]
    simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left hi,
      List.getElem?_append_left (by omega : i < st1.cfg.length)]
  · rcases htr3 m hm with h2 | h2
    · rcases xor_pushDownload_trace st1 c1 hc1 hw1 h2 with h1' | h1'
      · rcases xor_pushDownload_trace st c0 hc0 hw0 h1' with h0' | h0'
        · exact Or.inl h0'
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

private theorem xor_deriveOneClause {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) (av : Bool)
    (st : XorDerState G) (iPu iNu iPw iNw : Nat)
    {cPu cNu cPw cNw : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (hPw : st.cfg[iPw]? = some cPw) (hNw : st.cfg[iNw]? = some cNw)
    (heqvPu : xorClauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : xorClauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩])
    (heqvPw : xorClauseEqv cPw [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩])
    (heqvNw : xorClauseEqv cNw [⟨xorVarX w, false⟩, ⟨xorVarY w, false⟩]) :
    ∃ (st' : XorDerState G) (idx : Nat) (out : Clause (2 * G.numVerts)),
      st'.cfg[idx]? = some out ∧
      xorClauseEqv out [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩] ∧
      (∀ i < st.cfg.length, st'.cfg[i]? = st.cfg[i]?) ∧
      st.cfg.length ≤ idx ∧ idx < st'.cfg.length ∧
      st'.cfg.length = st.cfg.length + 13 ∧
      (∀ m ∈ resConfigTrace [] st'.steps,
        m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 13) := by
  have hPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hPw_lt : iPw < st.cfg.length := (List.getElem?_eq_some_iff.mp hPw).1
  have hNw_lt : iNw < st.cfg.length := (List.getElem?_eq_some_iff.mp hNw).1
  obtain ⟨st0, idx0, out0, hget0, heqv0, hpres0, hge0, hlt0, hlen0, htr0⟩ :=
    xor_deriveElimU hp false av st iPu iNu hPu hNu heqvPu heqvNu
  have hPu1 : st0.cfg[iPu]? = some cPu := by rw [hpres0 _ hPu_lt]; exact hPu
  have hNu1 : st0.cfg[iNu]? = some cNu := by rw [hpres0 _ hNu_lt]; exact hNu
  obtain ⟨st1, idx1, out1, hget1, heqv1, hpres1, hge1, hlt1, hlen1, htr1⟩ :=
    xor_deriveElimU hp true av st0 iPu iNu hPu1 hNu1 heqvPu heqvNu
  have hPw2 : st1.cfg[iPw]? = some cPw := by
    rw [hpres1 _ (by omega), hpres0 _ hPw_lt]; exact hPw
  have hNw2 : st1.cfg[iNw]? = some cNw := by
    rw [hpres1 _ (by omega), hpres0 _ hNw_lt]; exact hNw
  have h0_2 : st1.cfg[idx0]? = some out0 := by rw [hpres1 _ hlt0]; exact hget0
  let rest : Clause (2 * G.numVerts) := [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  have hwv_ne : w ≠ v := fun h => by have := (G.acyclic v u w hp).2; subst h; omega
  have hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX w := by
    intro l hl; simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact fun h => hwv_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY w v).symm
  have hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY w := by
    intro l hl; simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact xorVarX_ne_xorVarY v w
    · exact fun h => hwv_ne (xorVarY_inj h).symm
  obtain ⟨st2, idx2, out2, hget2, heqv2, hpres2, hge2, hlt2, hlen2, htr2⟩ :=
    xor_resolvePair w rest (by simp [rest]) hdisjX hdisjY st1 iPw iNw idx0 idx1
      hPw2 hNw2 h0_2 hget1 heqvPw heqvNw heqv0 heqv1
  refine ⟨st2, idx2, out2, hget2, heqv2,
    fun i hi => by rw [hpres2 i (by omega), hpres1 i (by omega), hpres0 i hi],
    by omega, hlt2, by omega, fun m hm => ?_⟩
  rcases htr2 m hm with h2 | h2
  · rcases htr1 m h2 with h1 | h1
    · rcases htr0 m h1 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private theorem xor_deriveVertPair {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w))
    (st : XorDerState G) (iPu iNu iPw iNw : Nat)
    {cPu cNu cPw cNw : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (hPw : st.cfg[iPw]? = some cPw) (hNw : st.cfg[iNw]? = some cNw)
    (heqvPu : xorClauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : xorClauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩])
    (heqvPw : xorClauseEqv cPw [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩])
    (heqvNw : xorClauseEqv cNw [⟨xorVarX w, false⟩, ⟨xorVarY w, false⟩]) :
    ∃ (st' : XorDerState G) (iP iN : Nat) (cP cN : Clause (2 * G.numVerts)),
      st'.cfg[iP]? = some cP ∧ st'.cfg[iN]? = some cN ∧
      xorClauseEqv cP [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] ∧
      xorClauseEqv cN [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩] ∧
      (∀ i < st.cfg.length, st'.cfg[i]? = st.cfg[i]?) ∧
      st.cfg.length ≤ iP ∧ iP < iN ∧ iN < st'.cfg.length ∧
      (∀ m ∈ resConfigTrace [] st'.steps,
        m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 26) := by
  have hPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hPw_lt : iPw < st.cfg.length := (List.getElem?_eq_some_iff.mp hPw).1
  have hNw_lt : iNw < st.cfg.length := (List.getElem?_eq_some_iff.mp hNw).1
  obtain ⟨stP, iP, cP, hP, heqvP, hpresP, hgeP, hltP, hlenP, htrP⟩ :=
    xor_deriveOneClause hp true st iPu iNu iPw iNw hPu hNu hPw hNw heqvPu heqvNu heqvPw heqvNw
  obtain ⟨stN, iN, cN, hN, heqvN, hpresN, hgeN, hltN, hlenN, htrN⟩ :=
    xor_deriveOneClause hp false stP iPu iNu iPw iNw
      (by rw [hpresP _ hPu_lt]; exact hPu) (by rw [hpresP _ hNu_lt]; exact hNu)
      (by rw [hpresP _ hPw_lt]; exact hPw) (by rw [hpresP _ hNw_lt]; exact hNw)
      heqvPu heqvNu heqvPw heqvNw
  refine ⟨stN, iP, iN, cP, cN, by rw [hpresN _ hltP]; exact hP, hN, heqvP, heqvN,
    fun i hi => by rw [hpresN i (by omega), hpresP i hi],
    hgeP, by omega, hltN, fun m hm => ?_⟩
  rcases htrN m hm with h1 | h1
  · rcases htrP m h1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private theorem range_append_two_spec (off a b : Nat) (hab : a < b) (ha : off ≤ a) :
    let keep := List.range off ++ [a, b]
    keep.Nodup ∧
    (∀ idx < off, keep[idx]? = some idx) ∧
    keep[off]? = some a ∧
    keep[off + 1]? = some b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_range, by simp; omega, fun x hx y hy heq => ?_⟩
    simp only [List.mem_range] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    omega
  · intro idx hidx
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_range hidx]
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp)]
    simp

private theorem isDeriveStageAt {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    let G := iterSpineDAG m d hm hd
    ∀ (ℓ : Nat) (hℓ : ℓ < d) (k : Nat) (hk : k < m * m)
      (st : XorDerState G) (off B : Nat),
      st.cfg.length = off → 2 ≤ off → off + 2 * ℓ + 30 ≤ B →
      (∀ cl ∈ resConfigTrace [] st.steps, cl.length ≤ B) →
      st.cfg[0]? = some [⟨xorVarX (G := G) (isBaseVert m d), true⟩,
                         ⟨xorVarY (G := G) (isBaseVert m d), true⟩] →
      st.cfg[1]? = some [⟨xorVarX (G := G) (isBaseVert m d), false⟩,
                         ⟨xorVarY (G := G) (isBaseVert m d), false⟩] →
      ∃ (st' : XorDerState G) (cP cN : Clause (2 * G.numVerts)),
        st'.cfg.length = off + 2 ∧
        (∀ idx < off, st'.cfg[idx]? = st.cfg[idx]?) ∧
        st'.cfg[off]? = some cP ∧ st'.cfg[off + 1]? = some cN ∧
        xorClauseEqv cP [⟨xorVarX (G := G) (isStageAt m d ⟨ℓ, hℓ⟩ k hk), true⟩,
                         ⟨xorVarY (G := G) (isStageAt m d ⟨ℓ, hℓ⟩ k hk), true⟩] ∧
        xorClauseEqv cN [⟨xorVarX (G := G) (isStageAt m d ⟨ℓ, hℓ⟩ k hk), false⟩,
                         ⟨xorVarY (G := G) (isStageAt m d ⟨ℓ, hℓ⟩ k hk), false⟩] ∧
        (∀ cl ∈ resConfigTrace [] st'.steps, cl.length ≤ B) := by
  intro G
  have hBaseEq : ∀ (st : XorDerState G) (off : Nat) (st' : XorDerState G),
      2 ≤ off → (∀ idx < off, st'.cfg[idx]? = st.cfg[idx]?) →
      st.cfg[0]? = some [⟨xorVarX (G := G) (isBaseVert m d), true⟩,
                         ⟨xorVarY (G := G) (isBaseVert m d), true⟩] →
      st.cfg[1]? = some [⟨xorVarX (G := G) (isBaseVert m d), false⟩,
                         ⟨xorVarY (G := G) (isBaseVert m d), false⟩] →
      st'.cfg[0]? = some [⟨xorVarX (G := G) (isBaseVert m d), true⟩,
                          ⟨xorVarY (G := G) (isBaseVert m d), true⟩] ∧
      st'.cfg[1]? = some [⟨xorVarX (G := G) (isBaseVert m d), false⟩,
                          ⟨xorVarY (G := G) (isBaseVert m d), false⟩] :=
    fun _ _ _ hoff hpres h0 h1 => ⟨(hpres 0 (by omega)).trans h0, (hpres 1 (by omega)).trans h1⟩
  intro ℓ
  induction ℓ with
  | zero =>
      intro hℓ k
      induction k with
      | zero =>
          intro hk st off B hoff hoff2 hB htr hB0 hB1
          let v0 : Fin G.numVerts := isSrcVert m d ⟨0, by omega⟩
          let c0P : Clause (2 * G.numVerts) := [⟨xorVarX v0, true⟩, ⟨xorVarY v0, true⟩]
          let c0N : Clause (2 * G.numVerts) := [⟨xorVarX v0, false⟩, ⟨xorVarY v0, false⟩]
          have hv0p : G.parents v0 = none := iterSpineDAG_parents_src hm hd ⟨0, by omega⟩
          have hc0P : c0P ∈ pebXorCNF G := xor_mem_pebXorCNF_true hv0p (by simp [pebXorTrueClauses, c0P])
          have hc0N : c0N ∈ pebXorCNF G := xor_mem_pebXorCNF_true hv0p (by simp [pebXorTrueClauses, c0N])
          have hw0P : clauseWidth c0P ≤ 6 := le_trans (clauseWidth_le_length c0P) (by simp [c0P])
          have hw0N : clauseWidth c0N ≤ 6 := le_trans (clauseWidth_le_length c0N) (by simp [c0N])
          let st1 := st.pushDownload c0P hc0P hw0P
          let st2 := st1.pushDownload c0N hc0N hw0N
          have hlen1 : st1.cfg.length = off + 1 := by simp [st1, XorDerState.pushDownload, hoff]
          have hlen2 : st2.cfg.length = off + 2 := by simp [st2, XorDerState.pushDownload, hlen1]
          have hpres2 : ∀ idx < off, st2.cfg[idx]? = st.cfg[idx]? := fun idx hidx => by
            simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left (by omega : idx < st.cfg.length),
              List.getElem?_append_left (by omega : idx < st1.cfg.length)]
          have htr2 : ∀ cl ∈ resConfigTrace [] st2.steps, cl.length ≤ B := fun cl hcl => by
            rcases xor_pushDownload_trace st1 c0N hc0N hw0N hcl with h1 | h1
            · rcases xor_pushDownload_trace st c0P hc0P hw0P h1 with h0 | h0
              · exact htr cl h0
              · omega
            · omega
          have hst2_off : st2.cfg[off]? = some c0P := by
            simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left (by omega : off < st1.cfg.length), hoff]
          have hst2_off1 : st2.cfg[off + 1]? = some c0N := by
            simp [st2, XorDerState.pushDownload, hlen1]
          have hp0 : G.parents (isStageAt m d ⟨0, hℓ⟩ 0 hk) = some (isBaseVert m d, v0) :=
            (iterSpineDAG_parents_stageAt_zero hm hd ⟨0, hℓ⟩).trans (by dsimp [isPrevOut, v0]; rfl)
          obtain ⟨st3, iP, iN, cP, cN, hP, hN, heP, heN, hpres3, hgeP, hPN, hltN, htr3⟩ :=
            xor_deriveVertPair hp0 st2 0 1 off (off + 1)
              ((hpres2 0 (by omega)).trans hB0) ((hpres2 1 (by omega)).trans hB1)
              hst2_off hst2_off1 (fun _ => Iff.rfl) (fun _ => Iff.rfl)
              (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          let keep := List.range off ++ [iP, iN]
          have hks := range_append_two_spec off iP iN hPN (by omega)
          have hklt : ∀ x ∈ keep, x < st3.cfg.length := fun x hx => by
            simp only [keep, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            omega
          let stF := st3.pushErase keep hks.1 hklt
          refine ⟨stF, cP, cN, by simp [stF, XorDerState.pushErase, keep], fun idx hidx => ?_,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.1 hP,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.2 hN, heP, heN, fun cl hcl => ?_⟩
          · have hidx_st : idx < st.cfg.length := by omega
            have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
            rw [xor_pushErase_getElem? st3 keep hks.1 hklt (hks.2.1 idx hidx)
              (by rw [hpres3 idx (by omega), hpres2 idx hidx]; exact hst_some), ← hst_some]
          · rcases xor_pushErase_trace st3 keep hks.1 hklt hcl with h1 | h1
            · rcases htr3 cl h1 with h0 | h0
              · exact htr2 cl h0
              · omega
            · simp only [keep, List.length_append, List.length_range, List.length_cons,
                List.length_nil] at h1; omega
      | succ k' ihk =>
          intro hk st off B hoff hoff2 hB htr hB0 hB1
          obtain ⟨stP, pP, pN, hlenP, hpresP, hPP, hPN, hePP, hePN, htrP⟩ :=
            ihk (by omega) st off B hoff hoff2 hB htr hB0 hB1
          let r : Fin m := ⟨(k' + 1) % m, Nat.mod_lt _ (by omega)⟩
          let vr : Fin G.numVerts := isSrcVert m d r
          let crP : Clause (2 * G.numVerts) := [⟨xorVarX vr, true⟩, ⟨xorVarY vr, true⟩]
          let crN : Clause (2 * G.numVerts) := [⟨xorVarX vr, false⟩, ⟨xorVarY vr, false⟩]
          have hvrp : G.parents vr = none := iterSpineDAG_parents_src hm hd r
          have hcrP : crP ∈ pebXorCNF G := xor_mem_pebXorCNF_true hvrp (by simp [pebXorTrueClauses, crP])
          have hcrN : crN ∈ pebXorCNF G := xor_mem_pebXorCNF_true hvrp (by simp [pebXorTrueClauses, crN])
          have hwrP : clauseWidth crP ≤ 6 := le_trans (clauseWidth_le_length crP) (by simp [crP])
          have hwrN : clauseWidth crN ≤ 6 := le_trans (clauseWidth_le_length crN) (by simp [crN])
          let st1 := stP.pushDownload crP hcrP hwrP
          let st2 := st1.pushDownload crN hcrN hwrN
          have hlen1 : st1.cfg.length = off + 3 := by simp [st1, XorDerState.pushDownload, hlenP]
          have hlen2 : st2.cfg.length = off + 4 := by simp [st2, XorDerState.pushDownload, hlen1]
          have hpres2 : ∀ idx < off + 2, st2.cfg[idx]? = stP.cfg[idx]? := fun idx hidx => by
            simp [st2, st1, XorDerState.pushDownload, List.getElem?_append_left (by omega : idx < stP.cfg.length),
              List.getElem?_append_left (by omega : idx < st1.cfg.length)]
          have htr2 : ∀ cl ∈ resConfigTrace [] st2.steps, cl.length ≤ B := fun cl hcl => by
            rcases xor_pushDownload_trace st1 crN hcrN hwrN hcl with h1 | h1
            · rcases xor_pushDownload_trace stP crP hcrP hwrP h1 with h0 | h0
              · exact htrP cl h0
              · omega
            · omega
          have hst2_off2 : st2.cfg[off + 2]? = some crP := by
            simp [st2, st1, XorDerState.pushDownload,
              List.getElem?_append_left (by omega : off + 2 < st1.cfg.length), hlenP]
          have hst2_off3 : st2.cfg[off + 3]? = some crN := by
            simp [st2, XorDerState.pushDownload, hlen1]
          have hpS : G.parents (isStageAt m d ⟨0, hℓ⟩ (k' + 1) hk) =
              some (isStageAt m d ⟨0, hℓ⟩ k' (by omega), vr) :=
            (iterSpineDAG_parents_stageAt_succ hm hd ⟨0, hℓ⟩ k' hk).trans
              (by dsimp [isPrevOut, vr, r]; rfl)
          obtain ⟨st3, iP, iN, cP, cN, hP, hN, heP, heN, hpres3, hgeP, hltPN, hltN, htr3⟩ :=
            xor_deriveVertPair hpS st2 off (off + 1) (off + 2) (off + 3)
              ((hpres2 off (by omega)).trans hPP) ((hpres2 (off + 1) (by omega)).trans hPN)
              hst2_off2 hst2_off3 hePP hePN (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          let keep := List.range off ++ [iP, iN]
          have hks := range_append_two_spec off iP iN hltPN (by omega)
          have hklt : ∀ x ∈ keep, x < st3.cfg.length := fun x hx => by
            simp only [keep, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            omega
          let stF := st3.pushErase keep hks.1 hklt
          refine ⟨stF, cP, cN, by simp [stF, XorDerState.pushErase, keep], fun idx hidx => ?_,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.1 hP,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.2 hN, heP, heN, fun cl hcl => ?_⟩
          · have hidx_st : idx < st.cfg.length := by omega
            have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
            rw [xor_pushErase_getElem? st3 keep hks.1 hklt (hks.2.1 idx hidx)
              (by rw [hpres3 idx (by omega), hpres2 idx (by omega), hpresP idx hidx]; exact hst_some),
              ← hst_some]
          · rcases xor_pushErase_trace st3 keep hks.1 hklt hcl with h1 | h1
            · rcases htr3 cl h1 with h0 | h0
              · exact htr2 cl h0
              · omega
            · simp only [keep, List.length_append, List.length_range, List.length_cons,
                List.length_nil] at h1; omega
  | succ ℓ' ihℓ =>
      intro hℓ k
      induction k with
      | zero =>
          intro hk st off B hoff hoff2 hB htr hB0 hB1
          have h0m : 0 * m + (m - 1) < m * m := by
            have h1 : 1 * m ≤ m * m := Nat.mul_le_mul_right m hm; omega
          obtain ⟨st2, qP, qN, hlen2, hpres2, hqP, hqN, heqP, heqN, htr2⟩ :=
            ihℓ (by omega) (0 * m + (m - 1)) h0m st off B hoff hoff2 (by omega) htr hB0 hB1
          have hprev_eq : isStageAt m d ⟨ℓ', by omega⟩ (0 * m + (m - 1)) h0m =
              isPrevOut m d hm ⟨ℓ' + 1, hℓ⟩ ⟨0, by omega⟩ := by
            ext; dsimp [isStageAt, isPrevOut, isStageVert]; simp
          have hp0 : G.parents (isStageAt m d ⟨ℓ' + 1, hℓ⟩ 0 hk) =
              some (isBaseVert m d, isStageAt m d ⟨ℓ', by omega⟩ (0 * m + (m - 1)) h0m) := by
            rw [hprev_eq]; exact iterSpineDAG_parents_stageAt_zero hm hd ⟨ℓ' + 1, hℓ⟩
          have hB2 := hBaseEq st off st2 hoff2 hpres2 hB0 hB1
          obtain ⟨st3, iP, iN, cP, cN, hP, hN, heP, heN, hpres3, hgeP, hPN, hltN, htr3⟩ :=
            xor_deriveVertPair hp0 st2 0 1 off (off + 1) hB2.1 hB2.2 hqP hqN
              (fun _ => Iff.rfl) (fun _ => Iff.rfl) heqP heqN
          let keep := List.range off ++ [iP, iN]
          have hks := range_append_two_spec off iP iN hPN (by omega)
          have hklt : ∀ x ∈ keep, x < st3.cfg.length := fun x hx => by
            simp only [keep, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            omega
          let stF := st3.pushErase keep hks.1 hklt
          refine ⟨stF, cP, cN, by simp [stF, XorDerState.pushErase, keep], fun idx hidx => ?_,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.1 hP,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.2 hN, heP, heN, fun cl hcl => ?_⟩
          · have hidx_st : idx < st.cfg.length := by omega
            have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
            rw [xor_pushErase_getElem? st3 keep hks.1 hklt (hks.2.1 idx hidx)
              (by rw [hpres3 idx (by omega), hpres2 idx hidx]; exact hst_some), ← hst_some]
          · rcases xor_pushErase_trace st3 keep hks.1 hklt hcl with h1 | h1
            · rcases htr3 cl h1 with h0 | h0
              · exact htr2 cl h0
              · omega
            · simp only [keep, List.length_append, List.length_range, List.length_cons,
                List.length_nil] at h1; omega
      | succ k' ihk =>
          intro hk st off B hoff hoff2 hB htr hB0 hB1
          obtain ⟨stP, pP, pN, hlenP, hpresP, hPP, hPN, hePP, hePN, htrP⟩ :=
            ihk (by omega) st off B hoff hoff2 hB htr hB0 hB1
          have hBP := hBaseEq st off stP hoff2 hpresP hB0 hB1
          let r : Fin m := ⟨(k' + 1) % m, Nat.mod_lt _ (by omega)⟩
          have hrm : r.val * m + (m - 1) < m * m := by
            have h1 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
            rw [Nat.succ_mul] at h1; omega
          obtain ⟨st2, qP, qN, hlen2, hpres2, hqP, hqN, heqP, heqN, htr2⟩ :=
            ihℓ (by omega) (r.val * m + (m - 1)) hrm stP (off + 2) B hlenP (by omega) (by omega)
              htrP hBP.1 hBP.2
          have hprev_eq : isStageAt m d ⟨ℓ', by omega⟩ (r.val * m + (m - 1)) hrm =
              isPrevOut m d hm ⟨ℓ' + 1, hℓ⟩ r := by
            ext; dsimp [isStageAt, isPrevOut, isStageVert]; omega
          have hpS : G.parents (isStageAt m d ⟨ℓ' + 1, hℓ⟩ (k' + 1) hk) =
              some (isStageAt m d ⟨ℓ' + 1, hℓ⟩ k' (by omega),
                    isStageAt m d ⟨ℓ', by omega⟩ (r.val * m + (m - 1)) hrm) := by
            rw [hprev_eq]; exact iterSpineDAG_parents_stageAt_succ hm hd ⟨ℓ' + 1, hℓ⟩ k' hk
          obtain ⟨st3, iP, iN, cP, cN, hP, hN, heP, heN, hpres3, hgeP, hltPN, hltN, htr3⟩ :=
            xor_deriveVertPair hpS st2 off (off + 1) (off + 2) (off + 3)
              ((hpres2 off (by omega)).trans hPP) ((hpres2 (off + 1) (by omega)).trans hPN)
              hqP hqN hePP hePN heqP heqN
          let keep := List.range off ++ [iP, iN]
          have hks := range_append_two_spec off iP iN hltPN (by omega)
          have hklt : ∀ x ∈ keep, x < st3.cfg.length := fun x hx => by
            simp only [keep, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            omega
          let stF := st3.pushErase keep hks.1 hklt
          refine ⟨stF, cP, cN, by simp [stF, XorDerState.pushErase, keep], fun idx hidx => ?_,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.1 hP,
            xor_pushErase_getElem? st3 keep hks.1 hklt hks.2.2.2 hN, heP, heN, fun cl hcl => ?_⟩
          · have hidx_st : idx < st.cfg.length := by omega
            have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
            rw [xor_pushErase_getElem? st3 keep hks.1 hklt (hks.2.1 idx hidx)
              (by rw [hpres3 idx (by omega), hpres2 idx (by omega), hpresP idx hidx]; exact hst_some),
              ← hst_some]
          · rcases xor_pushErase_trace st3 keep hks.1 hklt hcl with h1 | h1
            · rcases htr3 cl h1 with h0 | h0
              · exact htr2 cl h0
              · omega
            · simp only [keep, List.length_append, List.length_range, List.length_cons,
                List.length_nil] at h1; omega

private theorem xor_foldl_maxWidth_le {n : Nat} (m : List (Clause n))
    (hw : ∀ c ∈ m, clauseWidth c ≤ 6) : cfgMaxWidth m ≤ 6 := by
  dsimp only [cfgMaxWidth]
  have hgen : ∀ (xs : List (Clause n)) (init : Nat),
      init ≤ 6 → (∀ c ∈ xs, clauseWidth c ≤ 6) →
      xs.foldl (fun acc c => max acc (clauseWidth c)) init ≤ 6 := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall
        exact ih (max init (clauseWidth x)) (Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩)
          (fun c hc => hall c (List.mem_cons_of_mem _ hc))
  exact hgen m 0 (Nat.zero_le 6) hw

/-- **Small-Space, Constant-Width Refutation of `pebXorCNF (iterSpineDAG m d)`:**
for every `m ≥ 1` and `d ≥ 1`, `pebXorCNF (iterSpineDAG m d hm hd)` admits both a
weakening-free `ResConfigProof` and a `ResSpaceProof` with clause space `≤ 2 * d + 30`
(completely independent of `m`) and maximum clause width `≤ 6`. -/
theorem iterSpine_small_space_ub (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (∃ π : ResConfigProof (pebXorCNF (iterSpineDAG m d hm hd)),
      π.clauseSpace ≤ 2 * d + 30 ∧ π.maxWidth ≤ 6) ∧
    (∃ π : ResSpaceProof (pebXorCNF (iterSpineDAG m d hm hd)),
      resClauseSpace π ≤ 2 * d + 30) := by
  let G := iterSpineDAG m d hm hd
  let B := 2 * d + 30
  let cBP : Clause (2 * G.numVerts) := [⟨xorVarX (isBaseVert m d), true⟩, ⟨xorVarY (isBaseVert m d), true⟩]
  let cBN : Clause (2 * G.numVerts) := [⟨xorVarX (isBaseVert m d), false⟩, ⟨xorVarY (isBaseVert m d), false⟩]
  have hbp : G.parents (isBaseVert m d) = none := iterSpineDAG_parents_base hm hd
  have hcBP : cBP ∈ pebXorCNF G := xor_mem_pebXorCNF_true hbp (by simp [pebXorTrueClauses, cBP])
  have hcBN : cBN ∈ pebXorCNF G := xor_mem_pebXorCNF_true hbp (by simp [pebXorTrueClauses, cBN])
  have hwBP : clauseWidth cBP ≤ 6 := le_trans (clauseWidth_le_length cBP) (by simp [cBP])
  have hwBN : clauseWidth cBN ≤ 6 := le_trans (clauseWidth_le_length cBN) (by simp [cBN])
  let st1 := (XorDerState.init G).pushDownload cBP hcBP hwBP
  let st2 := st1.pushDownload cBN hcBN hwBN
  have hlen2 : st2.cfg.length = 2 := by simp [st2, st1, XorDerState.pushDownload, XorDerState.init]
  have htr2 : ∀ cl ∈ resConfigTrace [] st2.steps, cl.length ≤ B := fun cl hcl => by
    rcases xor_pushDownload_trace st1 cBN hcBN hwBN hcl with h1 | h1
    · rcases xor_pushDownload_trace (XorDerState.init G) cBP hcBP hwBP h1 with h0 | h0
      · simp [XorDerState.init, resConfigTrace] at h0; subst h0; simp
      · simp [XorDerState.init] at h0; omega
    · simp [st1, XorDerState.pushDownload, XorDerState.init] at h1; omega
  have hst2_0 : st2.cfg[0]? = some cBP := by
    simp [st2, st1, XorDerState.pushDownload, XorDerState.init]
  have hst2_1 : st2.cfg[1]? = some cBN := by
    simp [st2, st1, XorDerState.pushDownload, XorDerState.init]
  have hlast : (m - 1) * m + (m - 1) < m * m := by
    have h1 : (m - 1 + 1) * m = m * m := by congr 1; omega
    rw [Nat.succ_mul] at h1; omega
  obtain ⟨stS, cP, cN, hlenS, _, hSP, hSN, heSP, heSN, htrS⟩ :=
    isDeriveStageAt hm hd (d - 1) (by omega) ((m - 1) * m + (m - 1)) hlast st2 2 B
      hlen2 le_rfl (by omega) htr2 hst2_0 hst2_1
  have hsink_eq : isStageAt m d ⟨d - 1, by omega⟩ ((m - 1) * m + (m - 1)) hlast = G.sink := by
    ext; dsimp [G, iterSpineDAG, isStageAt, isStageVert]; omega
  rw [hsink_eq] at heSP heSN
  let sf0 : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, true⟩]
  let sf1 : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, false⟩]
  have hsf0 : sf0 ∈ pebXorCNF G := xor_mem_pebXorCNF_sink (by simp [pebXorFalseClauses, sf0])
  have hsf1 : sf1 ∈ pebXorCNF G := xor_mem_pebXorCNF_sink (by simp [pebXorFalseClauses, sf1])
  have hwf0 : clauseWidth sf0 ≤ 6 := le_trans (clauseWidth_le_length sf0) (by simp [sf0])
  have hwf1 : clauseWidth sf1 ≤ 6 := le_trans (clauseWidth_le_length sf1) (by simp [sf1])
  let st3 := stS.pushDownload sf0 hsf0 hwf0
  let st4 := st3.pushDownload sf1 hsf1 hwf1
  have hlen3 : st3.cfg.length = 5 := by simp [st3, XorDerState.pushDownload, hlenS]
  have hlen4 : st4.cfg.length = 6 := by simp [st4, XorDerState.pushDownload, hlen3]
  have hSP4 : st4.cfg[2]? = some cP := by
    simp [st4, st3, XorDerState.pushDownload, List.getElem?_append_left (by omega : 2 < stS.cfg.length),
      List.getElem?_append_left (by omega : 2 < st3.cfg.length), hSP]
  have hSN4 : st4.cfg[3]? = some cN := by
    simp [st4, st3, XorDerState.pushDownload, List.getElem?_append_left (by omega : 3 < stS.cfg.length),
      List.getElem?_append_left (by omega : 3 < st3.cfg.length), hSN]
  have hf0_4 : st4.cfg[4]? = some sf0 := by
    simp [st4, st3, XorDerState.pushDownload, List.getElem?_append_left (by omega : 4 < st3.cfg.length), hlenS]
  have hf1_4 : st4.cfg[5]? = some sf1 := by
    simp [st4, XorDerState.pushDownload, hlen3]
  obtain ⟨stF, idxF, outF, hgetF, heqvF, _, _, _, _, htrF⟩ :=
    xor_resolvePair G.sink [] (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
      st4 2 3 4 5 hSP4 hSN4 hf0_4 hf1_4 heSP heSN (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have houtF_nil : outF = [] := by
    cases outF with
    | nil => rfl
    | cons l ls => cases (heqvF l).mp List.mem_cons_self
  have hnil_mem : [] ∈ resConfigRun [] stF.steps := by
    rw [stF.hrun, ← houtF_nil]
    exact List.mem_of_getElem? hgetF
  let π : ResConfigProof (pebXorCNF G) :=
    { steps := stF.steps, valid := stF.hvalid, derives_nil := hnil_mem }
  have hsp_le : π.clauseSpace ≤ B := by
    apply resConfigTraceClauseSpace_le
    intro cl hcl
    have hlen_cl : cl.length ≤ B := by
      rcases htrF cl hcl with h4 | h4
      · rcases xor_pushDownload_trace st3 sf1 hsf1 hwf1 h4 with h3 | h3
        · rcases xor_pushDownload_trace stS sf0 hsf0 hwf0 h3 with hS' | hS'
          · exact htrS cl hS'
          · omega
        · omega
      · omega
    exact le_trans (cfgResClauseSpace_le_length cl) hlen_cl
  have hw_le : π.maxWidth ≤ 6 :=
    resConfigTraceMaxWidth_le [] stF.steps 6
      (fun cl hcl => xor_foldl_maxWidth_le cl (stF.hwidth cl hcl))
  refine ⟨⟨π, hsp_le, hw_le⟩, ⟨π.toResSpace, ?_⟩⟩
  rw [(resConfig_toResSpace_preserves π).2.1]
  exact hsp_le

/-! ## Section 3: Exponential `DAGRes` Length–Space Lower Bound -/

/-- Block `j` of stage `t` (`0 ≤ t ≤ d`) in `iterSpineDAG m d`: singleton `{isSrcVert m d j}` at
`t = 0`, and the `m`-vertex spine block `{(t - 1, j, r) | r < m}` at `1 ≤ t ≤ d`. -/
def isStageBlock (m d : Nat) (t : Nat) (ht : t ≤ d) (j : Fin m) :
    Finset (Fin (isNumVerts m d)) :=
  if h0 : t = 0 then {isSrcVert m d j}
  else (Finset.univ : Finset (Fin m)).image (fun r => isStageVert m d ⟨t - 1, by omega⟩ j r)

private theorem isStageBlock_disjoint {m d : Nat} {t : Nat} (ht : t ≤ d) {j₁ j₂ : Fin m}
    (hne : j₁ ≠ j₂) :
    Disjoint (isStageBlock m d t ht j₁) (isStageBlock m d t ht j₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  dsimp only [isStageBlock] at h1 h2
  split_ifs at h1 h2 with h0
  · simp only [Finset.mem_singleton] at h1 h2
    rw [h1] at h2
    have hv := congrArg Fin.val h2
    dsimp [isSrcVert] at hv
    exact hne (Fin.ext (by omega))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨r₁, rfl⟩ := h1
    obtain ⟨r₂, heq⟩ := h2
    have hdm1 := (isStageVert_div_mod (m := m) (d := d) ⟨t - 1, by omega⟩ j₁ r₁).2.2.1
    have hdm2 := (isStageVert_div_mod (m := m) (d := d) ⟨t - 1, by omega⟩ j₂ r₂).2.2.1
    rw [heq] at hdm2
    exact hne (Fin.ext (by omega))

/-- Canonical path-cut Boolean vertex assignment `isPathCut m d ℓ J`:
- At `ℓ = 0`, violates only the single stage-`0` source `isSrcVert m d (J 0)` while satisfying
  `z sink = false` and every other vertex propagation axiom `pebVertAx`.
- For `1 ≤ ℓ ≤ d`, depends only on `J ℓ, ..., J d` and agrees with
  `isPathCut m d (ℓ - 1) (Function.update J ⟨ℓ - 1, _⟩ r)` everywhere outside the two blocks
  `isStageBlock m d ℓ _ (J ℓ)` and `isStageBlock m d (ℓ - 1) _ r`. -/
def isPathCut (m d : Nat) (ℓ : Nat) (J : Fin (d + 1) → Fin m)
    (v : Fin (isNumVerts m d)) : Bool :=
  if v.val = 0 then true
  else if v.val < 1 + m then
    if ℓ = 0 then decide (v.val - 1 ≠ (J ⟨0, Nat.zero_lt_succ d⟩).val) else true
  else
    let off := v.val - (1 + m)
    let t := off / (m * m) + 1
    let rem := off % (m * m)
    let j := rem / m
    let r := rem % m
    if ht : t ≤ d then
      if t < ℓ then true
      else if t = ℓ then
        if j < (J ⟨t, by omega⟩).val then true
        else if j = (J ⟨t, by omega⟩).val then false
        else decide (t < d)
      else
        if j < (J ⟨t, by omega⟩).val then true
        else if j = (J ⟨t, by omega⟩).val then decide (r < (J ⟨t - 1, by omega⟩).val)
        else decide (t < d)
    else false

@[simp] private theorem isPathCut_base (m d ℓ : Nat) (J : Fin (d + 1) → Fin m) :
    isPathCut m d ℓ J (isBaseVert m d) = true := by
  simp [isPathCut, isBaseVert]

@[simp] private theorem isPathCut_src (m d ℓ : Nat) (J : Fin (d + 1) → Fin m) (r : Fin m) :
    isPathCut m d ℓ J (isSrcVert m d r) =
      if ℓ = 0 then decide (r.val ≠ (J ⟨0, Nat.zero_lt_succ d⟩).val) else true := by
  have hr := r.isLt
  have h1 : ¬ (1 + r.val = 0) := by omega
  have h2 : 1 + r.val < 1 + m := by omega
  simp only [isPathCut, isSrcVert, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem isPathCut_stage {m d : Nat} (ℓ : Nat) (J : Fin (d + 1) → Fin m)
    (ℓIdx : Fin d) (j r : Fin m) :
    isPathCut m d ℓ J (isStageVert m d ℓIdx j r) =
      if ℓIdx.val + 1 < ℓ then true
      else if ℓIdx.val + 1 = ℓ then
        if j.val < (J ⟨ℓIdx.val + 1, by omega⟩).val then true
        else if j.val = (J ⟨ℓIdx.val + 1, by omega⟩).val then false
        else decide (ℓIdx.val + 1 < d)
      else
        if j.val < (J ⟨ℓIdx.val + 1, by omega⟩).val then true
        else if j.val = (J ⟨ℓIdx.val + 1, by omega⟩).val then
          decide (r.val < (J ⟨ℓIdx.val + 1 - 1, by omega⟩).val)
        else decide (ℓIdx.val + 1 < d) := by
  have hdm := isStageVert_div_mod (m := m) (d := d) ℓIdx j r
  have h0 : ¬ ((isStageVert m d ℓIdx j r).val = 0) := by dsimp [isStageVert]; omega
  have hsrc : ¬ ((isStageVert m d ℓIdx j r).val < 1 + m) := by dsimp [isStageVert]; omega
  have ht : ℓIdx.val + 1 ≤ d := ℓIdx.isLt
  dsimp only [isPathCut]
  simp only [h0, hsrc, ↓reduceIte, hdm.1, hdm.2.2.1, hdm.2.2.2, ht, ↓reduceDIte]

private theorem isPathCut_zero_sink {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (J : Fin (d + 1) → Fin m) :
    isPathCut m d 0 J (iterSpineDAG m d hm hd).sink = false := by
  dsimp only [iterSpineDAG]
  rw [isPathCut_stage]
  dsimp only
  have hlt1 : ¬ (d - 1 + 1 < 0) := by omega
  have heq1 : ¬ (d - 1 + 1 = 0) := by omega
  have hJd := (J ⟨d - 1 + 1, by omega⟩).isLt
  have hJprev := (J ⟨d - 1 + 1 - 1, by omega⟩).isLt
  simp only [hlt1, heq1, ↓reduceIte]
  have hj_nlt : ¬ (m - 1 < (J ⟨d - 1 + 1, by omega⟩).val) := by omega
  have hr_nlt : ¬ (m - 1 < (J ⟨d - 1 + 1 - 1, by omega⟩).val) := by omega
  have hd_nlt : ¬ (d - 1 + 1 < d) := by omega
  simp only [hj_nlt, hr_nlt, hd_nlt, ↓reduceIte, decide_false]
  split_ifs <;> rfl

private theorem isPathCut_zero_pebVertAx {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (J : Fin (d + 1) → Fin m) (v : Fin (isNumVerts m d))
    (hne : v ≠ isSrcVert m d (J ⟨0, Nat.zero_lt_succ d⟩)) :
    pebVertAx (iterSpineDAG m d hm hd) v (isPathCut m d 0 J) := by
  dsimp only [pebVertAx, iterSpineDAG, iterSpineParents]
  by_cases h0 : v.val = 0
  · simp [h0, isPathCut]
  · by_cases hsrc : v.val < 1 + m
    · simp only [h0, hsrc, ↓reduceDIte]
      dsimp only [isPathCut]
      simp only [h0, hsrc, ↓reduceIte, decide_eq_true_eq]
      intro heq
      apply hne; ext; dsimp [isSrcVert]
      have hJ0 : (J 0).val = (J ⟨0, Nat.zero_lt_succ d⟩).val := rfl
      omega
    · simp only [h0, hsrc, ↓reduceDIte, Bool.and_eq_true]
      intro ⟨hL, hR⟩
      let off := v.val - (1 + m)
      have hm2 : 0 < m * m := Nat.mul_pos (by omega) (by omega)
      have hℓ_lt : off / (m * m) < d := is_div_m2_lt hm hd v
      let ℓIdx : Fin d := ⟨off / (m * m), hℓ_lt⟩
      let rem := off % (m * m)
      have hrem_lt : rem < m * m := Nat.mod_lt _ hm2
      have hj_lt : rem / m < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      let j : Fin m := ⟨rem / m, hj_lt⟩
      let r : Fin m := ⟨rem % m, Nat.mod_lt _ (by omega)⟩
      have hv_eq : v = isStageVert m d ℓIdx j r := by
        ext; dsimp [isStageVert, ℓIdx, j, r]
        have h1 := Nat.div_add_mod off (m * m)
        have h2 := Nat.div_add_mod rem m
        rw [Nat.mul_comm (m * m) _] at h1
        rw [Nat.mul_comm m _] at h2
        omega
      have hv_val : v.val = (isStageVert m d ℓIdx j r).val := congrArg Fin.val hv_eq
      have hJt_lt : (J ⟨ℓIdx.val + 1, by omega⟩).val < m := (J _).isLt
      have hJp_lt : (J ⟨ℓIdx.val, by omega⟩).val < m := (J _).isLt
      have hfinP : (⟨ℓIdx.val + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨ℓIdx.val, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel ℓIdx.val 1)
      rw [hv_eq, isPathCut_stage]
      have h1 : ¬ (ℓIdx.val + 1 < 0) := by omega
      have h2 : ¬ (ℓIdx.val + 1 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [hfinP]
      split_ifs with hlt heq
      · rfl
      · -- `j = J (ℓIdx + 1)`: need `r < J ℓIdx`
        simp only [decide_eq_true_eq]
        by_contra hr_ge
        have hr_ge' : (J ⟨ℓIdx.val, by omega⟩).val ≤ r.val := by omega
        rcases Nat.eq_or_lt_of_le hr_ge' with hr_eq | hr_gt
        · -- `r = J ℓIdx`: `pR = isPrevOut ℓIdx r` evaluates to `false`, contradicting `hR`
          change isPathCut m d 0 J (isPrevOut m d hm ℓIdx r) = true at hR
          dsimp only [isPrevOut] at hR
          split_ifs at hR with hℓ0
          · rw [isPathCut_src] at hR
            have hJ0_eq : r.val = (J ⟨0, Nat.zero_lt_succ d⟩).val := by
              have hfin : (⟨ℓIdx.val, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ :=
                Fin.ext hℓ0
              rw [← hfin]; exact hr_eq.symm
            simp only [ite_true, hJ0_eq, ne_eq, not_true_eq_false, decide_false] at hR
            cases hR
          · rw [isPathCut_stage] at hR
            have hℓ_sub : ℓIdx.val - 1 + 1 = ℓIdx.val := by omega
            have hnot1 : ¬ (ℓIdx.val - 1 + 1 < 0) := by omega
            have hnot2 : ¬ (ℓIdx.val - 1 + 1 = 0) := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at hR
            have hr_eq' : r.val = (J ⟨ℓIdx.val - 1 + 1, by omega⟩).val := by
              have hfin : (⟨ℓIdx.val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨ℓIdx.val, by omega⟩ :=
                Fin.ext hℓ_sub
              rw [hfin]; exact hr_eq.symm
            have hJprev2 := (J ⟨ℓIdx.val - 1 + 1 - 1, by omega⟩).isLt
            have hmnlt : ¬ (m - 1 < (J ⟨ℓIdx.val - 1 + 1 - 1, by omega⟩).val) := by omega
            rw [hr_eq'] at hR
            simp only [Nat.lt_irrefl, hmnlt, ↓reduceIte, decide_false] at hR
            cases hR
        · -- `r > J ℓIdx`: `rem ≥ 1`, so `pL = isStageVert ℓIdx j (r - 1)` is `false`, contradicting `hL`
          have hr_pos : 0 < r.val := by omega
          have hrem_ne : rem ≠ 0 := by
            have := Nat.div_add_mod rem m; dsimp [r] at hr_pos; omega
          have hpL_eq : (if rem = 0 then isBaseVert m d else ⟨v.val - 1, by omega⟩) =
              isStageVert m d ℓIdx j ⟨r.val - 1, by omega⟩ := by
            simp only [hrem_ne, ↓reduceIte]
            ext; dsimp [isStageVert] at hv_val ⊢; omega
          rw [hpL_eq, isPathCut_stage] at hL
          simp only [h1, h2, hlt, ↓reduceIte] at hL
          simp only [heq, ↓reduceIte] at hL
          rw [hfinP] at hL
          simp only [decide_eq_true_eq] at hL
          omega
      · -- `j > J (ℓIdx + 1)`: if `ℓIdx + 1 < d` value is `true`; if `ℓIdx + 1 = d`, `pL` is `false`
        by_cases hd_lt : ℓIdx.val + 1 < d
        · simp [hd_lt]
        · exfalso
          have hj_pos : 0 < j.val := by omega
          have hrem_ne : rem ≠ 0 := by
            have := Nat.div_add_mod rem m
            have h1' : 1 * m ≤ j.val * m := Nat.mul_le_mul_right m hj_pos
            dsimp [j] at h1'; rw [Nat.mul_comm m _] at this; omega
          by_cases hr0 : r.val = 0
          · have hpL_eq : (if rem = 0 then isBaseVert m d else ⟨v.val - 1, by omega⟩) =
                isStageVert m d ℓIdx ⟨j.val - 1, by omega⟩ ⟨m - 1, by omega⟩ := by
              simp only [hrem_ne, ↓reduceIte]
              ext; dsimp [isStageVert] at hv_val ⊢
              have h1' : (j.val - 1 + 1) * m = j.val * m := by congr 1; omega
              rw [Nat.succ_mul] at h1'; omega
            rw [hpL_eq, isPathCut_stage] at hL
            simp only [h1, h2, ↓reduceIte] at hL
            rw [hfinP] at hL
            have hj1_nlt : ¬ (j.val - 1 < (J ⟨ℓIdx.val + 1, by omega⟩).val) := by omega
            have hm1_nlt : ¬ (m - 1 < (J ⟨ℓIdx.val, by omega⟩).val) := by omega
            simp only [hj1_nlt, ↓reduceIte, hm1_nlt, decide_false, hd_lt, ite_self] at hL
            cases hL
          · have hpL_eq : (if rem = 0 then isBaseVert m d else ⟨v.val - 1, by omega⟩) =
                isStageVert m d ℓIdx j ⟨r.val - 1, by omega⟩ := by
              simp only [hrem_ne, ↓reduceIte]
              ext; dsimp [isStageVert] at hv_val ⊢; omega
            rw [hpL_eq, isPathCut_stage] at hL
            simp only [h1, h2, ↓reduceIte, hlt, heq, hd_lt, decide_false] at hL
            cases hL

private theorem isPathCut_agree_step {m d : Nat} {ℓ : Nat} (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d)
    (J : Fin (d + 1) → Fin m) (r : Fin m) {v : Fin (isNumVerts m d)}
    (hv1 : v ∉ isStageBlock m d ℓ hℓd (J ⟨ℓ, by omega⟩))
    (hv2 : v ∉ isStageBlock m d (ℓ - 1) (by omega) r) :
    isPathCut m d ℓ J v = isPathCut m d (ℓ - 1) (Function.update J ⟨ℓ - 1, by omega⟩ r) v := by
  let J' := Function.update J ⟨ℓ - 1, by omega⟩ r
  have hJ'_eq : ∀ (k : Fin (d + 1)), k.val ≠ ℓ - 1 → J' k = J k := fun k hk =>
    Function.update_of_ne (fun heq => hk (congrArg Fin.val heq)) r J
  have hJ'_self : J' ⟨ℓ - 1, by omega⟩ = r := Function.update_self ⟨ℓ - 1, by omega⟩ r J
  change isPathCut m d ℓ J v = isPathCut m d (ℓ - 1) J' v
  by_cases h0 : v.val = 0
  · simp [isPathCut, h0]
  · by_cases hsrc : v.val < 1 + m
    · have hv_eq : v = isSrcVert m d ⟨v.val - 1, by omega⟩ := by ext; dsimp [isSrcVert]; omega
      rw [hv_eq, isPathCut_src, isPathCut_src]
      have hℓ0 : ℓ ≠ 0 := by omega
      simp only [hℓ0, ↓reduceIte]
      by_cases hℓ1' : ℓ - 1 = 0
      · simp only [hℓ1', ↓reduceIte]
        have hfin : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = ⟨ℓ - 1, by omega⟩ := Fin.ext hℓ1'.symm
        rw [hfin, hJ'_self, eq_comm, decide_eq_true_eq]
        intro heq; apply hv2
        simp only [isStageBlock, hℓ1', ↓reduceDIte, Finset.mem_singleton]
        rw [hv_eq]; ext; dsimp [isSrcVert]; omega
      · simp [hℓ1']
    · let off := v.val - (1 + m)
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (by have := r.isLt; omega)
      have hd1 : 1 ≤ d := by omega
      have hm2 : 0 < m * m := Nat.mul_pos (by omega) (by omega)
      have hℓ_lt : off / (m * m) < d := is_div_m2_lt hm hd1 v
      let ℓIdx : Fin d := ⟨off / (m * m), hℓ_lt⟩
      let rem := off % (m * m)
      have hrem_lt : rem < m * m := Nat.mod_lt _ hm2
      have hj_lt : rem / m < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      let j : Fin m := ⟨rem / m, hj_lt⟩
      let x : Fin m := ⟨rem % m, Nat.mod_lt _ (by omega)⟩
      have hv_eq : v = isStageVert m d ℓIdx j x := by
        ext; dsimp [isStageVert, ℓIdx, j, x]
        have h1 := Nat.div_add_mod off (m * m)
        have h2 := Nat.div_add_mod rem m
        rw [Nat.mul_comm (m * m) _] at h1
        rw [Nat.mul_comm m _] at h2
        omega
      rw [hv_eq, isPathCut_stage, isPathCut_stage]
      by_cases ht1 : ℓIdx.val + 1 < ℓ - 1
      · have ht2 : ℓIdx.val + 1 < ℓ := by omega
        simp [ht1, ht2]
      · by_cases ht2 : ℓIdx.val + 1 = ℓ - 1
        · have ht_lt_ℓ : ℓIdx.val + 1 < ℓ := by omega
          have ht_nlt : ¬ (ℓIdx.val + 1 < ℓ - 1) := by omega
          have ht_lt_d : ℓIdx.val + 1 < d := by omega
          have hj_ne_r : j.val ≠ r.val := by
            intro heq; apply hv2
            have hℓm1_ne0 : ℓ - 1 ≠ 0 := by omega
            simp only [isStageBlock, hℓm1_ne0, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
              true_and]
            refine ⟨x, ?_⟩
            rw [hv_eq]; ext; dsimp [isStageVert]
            have hsub : ℓ - 1 - 1 = ℓIdx.val := by omega
            rw [hsub, heq]
          have hfin : (⟨ℓIdx.val + 1, by omega⟩ : Fin (d + 1)) = ⟨ℓ - 1, by omega⟩ := Fin.ext ht2
          have hJt : J' ⟨ℓIdx.val + 1, by omega⟩ = r := by rw [hfin]; exact hJ'_self
          rw [hJt]
          simp only [ht_lt_ℓ, ht_nlt, hj_ne_r, ht_lt_d, ↓reduceIte, decide_true]
          simp only [ht2, ↓reduceIte, ite_self]
        · by_cases ht3 : ℓIdx.val + 1 = ℓ
          · have ht_nlt1 : ¬ (ℓIdx.val + 1 < ℓ) := by omega
            have ht_nlt2 : ¬ (ℓIdx.val + 1 < ℓ - 1) := by omega
            have ht_ne2 : ¬ (ℓIdx.val + 1 = ℓ - 1) := by omega
            have hj_ne : j.val ≠ (J ⟨ℓ, by omega⟩).val := by
              intro heq; apply hv1
              have hℓ_ne0 : ℓ ≠ 0 := by omega
              simp only [isStageBlock, hℓ_ne0, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
                true_and]
              refine ⟨x, ?_⟩
              rw [hv_eq]; ext; dsimp [isStageVert]
              have hsub : ℓ - 1 = ℓIdx.val := by omega
              rw [hsub, heq]
            have hJt : J' ⟨ℓIdx.val + 1, by omega⟩ = J ⟨ℓIdx.val + 1, by omega⟩ :=
              hJ'_eq _ (by dsimp; omega)
            have hfin : (⟨ℓIdx.val + 1, by omega⟩ : Fin (d + 1)) = ⟨ℓ, by omega⟩ := Fin.ext ht3
            have hj_ne' : j.val ≠ (J ⟨ℓIdx.val + 1, by omega⟩).val := by rw [hfin]; exact hj_ne
            rw [hJt]
            simp only [ht_nlt1, ht_nlt2, ht_ne2, hj_ne', ↓reduceIte]
            simp only [ht3, ↓reduceIte]
          · have ht_gt : ℓ < ℓIdx.val + 1 := by omega
            have ht_nlt1 : ¬ (ℓIdx.val + 1 < ℓ) := by omega
            have ht_nlt2 : ¬ (ℓIdx.val + 1 < ℓ - 1) := by omega
            have hJt : J' ⟨ℓIdx.val + 1, by omega⟩ = J ⟨ℓIdx.val + 1, by omega⟩ :=
              hJ'_eq _ (by dsimp; omega)
            have hJp : J' ⟨ℓIdx.val + 1 - 1, by omega⟩ = J ⟨ℓIdx.val + 1 - 1, by omega⟩ :=
              hJ'_eq _ (by dsimp; omega)
            simp only [ht_nlt1, ht3, ht_nlt2, ht2, ↓reduceIte, hJt, hJp]

private theorem is_disjoint_hit_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset β) (B : α → Finset β) (bad : Finset α)
    (hbad : ∀ a ∈ bad, ¬ Disjoint (B a) U)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (B a₁) (B a₂)) :
    bad.card ≤ U.card := by
  classical
  have hpick : ∀ a ∈ bad, ∃ v ∈ U, v ∈ B a := fun a ha => by
    obtain ⟨v, hvB, hvU⟩ := Finset.not_disjoint_iff.mp (hbad a ha)
    exact ⟨v, hvU, hvB⟩
  by_cases hE : bad = ∅
  · simp [hE]
  · obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    obtain ⟨v0, hv0U, _⟩ := hpick a0 ha0
    let g : α → β := fun a => if ha : a ∈ bad then Classical.choose (hpick a ha) else v0
    exact Finset.card_le_card_of_injOn g
      (fun a ha => by
        have ha' : a ∈ bad := Finset.mem_coe.mp ha
        rw [Finset.mem_coe]; simp only [g, ha', ↓reduceDIte]
        exact (Classical.choose_spec (hpick a ha')).1)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 : a₁ ∈ bad := Finset.mem_coe.mp ha₁
        have h2 : a₂ ∈ bad := Finset.mem_coe.mp ha₂
        simp only [g, h1, h2, ↓reduceDIte] at heq
        by_contra hne
        have hv1 := (Classical.choose_spec (hpick a₁ h1)).2
        have hv2 := (Classical.choose_spec (hpick a₂ h2)).2
        rw [heq] at hv1
        exact Finset.disjoint_left.mp (hdisj _ _ hne) hv1 hv2)

/-- **Exponential Length–Space Lower Bound for `XORRefutation (iterSpineDAG m d)`:**
for every `m ≥ 1`, `d ≥ 1`, branching factor `q ≥ 1`, and semantic `XORRefutation` of
`iterSpineDAG m d hm hd` with `(q + 1) * (2 * ref.maxSpace) < m`, the refutation length
satisfies `q ^ d * (m - 2 * ref.maxSpace - 1) < ref.len`. -/
theorem iterSpine_xor_exp_length_lb {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (ref : XORRefutation (iterSpineDAG m d hm hd)) (q : Nat) (_hq1 : 1 ≤ q)
    (hq : (q + 1) * (2 * ref.maxSpace) < m) :
    q ^ d * (m - 2 * ref.maxSpace - 1) < ref.len := by
  classical
  have hlen_pos : 0 < ref.len := by
    by_contra h0; have hlen0 : ref.len = 0 := by omega
    have hbad : (Set.univ : Set (Fin (iterSpineDAG m d hm hd).numVerts → Bool)) = ∅ := by
      rw [← ref.start_univ, ← hlen0, ref.end_empty]
    have hmem : (fun (_ : Fin (iterSpineDAG m d hm hd).numVerts) => false) ∈
        (∅ : Set (Fin (iterSpineDAG m d hm hd).numVerts → Bool)) := by
      rw [← hbad]; exact Set.mem_univ _
    exact Set.notMem_empty _ hmem
  by_cases hbase_small : m - 2 * ref.maxSpace ≤ 1
  · have hz : m - 2 * ref.maxSpace - 1 = 0 := by omega
    rw [hz, Nat.mul_zero]; exact hlen_pos
  · let M := m - 2 * ref.maxSpace - 1
    have hM_pos : 1 ≤ M := by omega
    let W : Nat → Nat := fun ℓ => q ^ (ℓ - 1) * M
    -- Main window-survival invariant for every stage `1 ≤ ℓ ≤ d`:
    -- if `b - a ≤ W ℓ` and `stageBlock ℓ (J ℓ)` avoids `supports a ∪ supports b`,
    -- then `pathCut ℓ J ∈ sets a → pathCut ℓ J ∈ sets b`.
    have hsurv : ∀ (ℓ : Nat) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d),
        ∀ (a b : Nat), a ≤ b → b ≤ ref.len → b - a ≤ W ℓ →
        ∀ (J : Fin (d + 1) → Fin m),
          Disjoint (isStageBlock m d ℓ hℓd (J ⟨ℓ, by omega⟩)) (ref.supports a ∪ ref.supports b) →
          isPathCut m d ℓ J ∈ ref.sets a → isPathCut m d ℓ J ∈ ref.sets b := by
      intro ℓ
      induction ℓ with
      | zero => intro hℓ1; omega
      | succ ℓ' ih =>
          intro hℓ1 hℓd a b hab hblen hba J hJ_disj ha
          by_cases hℓ'0 : ℓ' = 0
          · -- Base stage `ℓ = 1`: `b - a ≤ M = m - 2 * s - 1`, so `b - a < m - 2 * s`.
            subst hℓ'0
            have hba_lt : b - a < m - 2 * ref.maxSpace := by
              have hW1 : W (0 + 1) = m - 2 * ref.maxSpace - 1 := by simp [W, M]
              omega
            let U := ref.supports a ∪ ref.supports b
            have hU_card : U.card ≤ 2 * ref.maxSpace := le_trans (Finset.card_union_le _ _)
              (by have := ref.support_card_le a (by omega); have := ref.support_card_le b hblen; omega)
            let badR : Finset (Fin m) := Finset.univ.filter
              (fun r => ¬ Disjoint (isStageBlock m d 0 (Nat.zero_le d) r) U)
            have hbadR_le : badR.card ≤ U.card :=
              is_disjoint_hit_le U (isStageBlock m d 0 (Nat.zero_le d)) badR
                (fun _ hr => (Finset.mem_filter.mp hr).2)
                (fun _ _ h => isStageBlock_disjoint (Nat.zero_le d) h)
            let goodR : Finset (Fin m) := Finset.univ \ badR
            have hgoodR_ge : m - 2 * ref.maxSpace ≤ goodR.card := by
              have hsub : goodR.card = m - badR.card := by
                simp [goodR, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
              omega
            let verts := goodR.image (isSrcVert m d)
            have hverts_card : m - 2 * ref.maxSpace ≤ verts.card := by
              rw [Finset.card_image_of_injOn (fun r₁ _ r₂ _ heq => by
                have hv := congrArg Fin.val heq; dsimp [isSrcVert] at hv; exact Fin.ext (by omega))]
              exact hgoodR_ge
            let dlVert : Nat → Fin (isNumVerts m d) := fun t =>
              if ht : t < ref.len then
                if h2 : ∃ v, ref.sets t ∩ { z | pebVertAx (iterSpineDAG m d hm hd) v z } ⊆
                    ref.sets (t + 1) ∧ ref.sets (t + 1) ⊆ ref.sets t
                then Classical.choose h2 else isBaseVert m d
              else isBaseVert m d
            have hlt_card : ((Finset.Ico a b).image dlVert).card < verts.card :=
              lt_of_le_of_lt (le_trans Finset.card_image_le (by rw [Nat.card_Ico])) (by omega)
            obtain ⟨vStar, hvStar_verts, hvStar_ndl⟩ :=
              Finset.exists_mem_notMem_of_card_lt_card hlt_card
            simp only [verts, Finset.mem_image] at hvStar_verts
            obtain ⟨rStar, hrStar_good, rfl⟩ := hvStar_verts
            have hrStar_disj : Disjoint (isStageBlock m d 0 (Nat.zero_le d) rStar) U := by
              by_contra hnd; apply (Finset.mem_sdiff.mp hrStar_good).2; simp [badR, hnd]
            let J' := Function.update J ⟨0, Nat.zero_lt_succ d⟩ rStar
            have ha_cut : isPathCut m d 0 J' ∈ ref.sets a := by
              apply ref.local_sets a (by omega) (isPathCut m d 1 J) _ _ ha
              intro v hv
              exact (isPathCut_agree_step le_rfl hℓd J rStar
                (Finset.disjoint_right.mp hJ_disj (Finset.mem_union_left _ hv))
                (Finset.disjoint_right.mp hrStar_disj (Finset.mem_union_left _ hv))).symm
            have hstep_cut : ∀ t, a ≤ t → t ≤ b → isPathCut m d 0 J' ∈ ref.sets t := by
              intro t hat
              induction t with
              | zero =>
                  intro _
                  have ha0 : a = 0 := by omega
                  subst ha0; exact ha_cut
              | succ t ih_t =>
                  intro htb
                  by_cases hta : a = t + 1
                  · rw [← hta]; exact ha_cut
                  · have ht_mem := ih_t (by omega) (by omega)
                    have ht_lt : t < ref.len := by omega
                    rcases ref.step_valid t ht_lt with h1 | h2 | h3
                    · exact h1 ht_mem
                    · have hne : Classical.choose h2 ≠
                          isSrcVert m d (J' ⟨0, Nat.zero_lt_succ d⟩) := by
                        have hJ'0 : J' ⟨0, Nat.zero_lt_succ d⟩ = rStar := by
                          dsimp only [J']; exact Function.update_self _ _ _
                        rw [hJ'0]
                        intro heq; apply hvStar_ndl
                        simp only [Finset.mem_image, Finset.mem_Ico]
                        exact ⟨t, ⟨by omega, by omega⟩,
                          by simp only [dlVert, ht_lt, h2, ↓reduceDIte]; exact heq⟩
                      exact (Classical.choose_spec h2).1
                        ⟨ht_mem, isPathCut_zero_pebVertAx hm hd J' _ hne⟩
                    · exact h3.1 ⟨ht_mem, isPathCut_zero_sink hm hd J'⟩
            exact ref.local_sets b hblen _ _ (fun v hv =>
              isPathCut_agree_step le_rfl hℓd J rStar
                (Finset.disjoint_right.mp hJ_disj (Finset.mem_union_right _ hv))
                (Finset.disjoint_right.mp hrStar_disj (Finset.mem_union_right _ hv)))
              (hstep_cut b hab le_rfl)
          · -- Inductive stage `ℓ = ℓ' + 1` with `1 ≤ ℓ'`: partition `[a, b]` into `q` sub-windows of length `W ℓ'`!
            have hℓ'1 : 1 ≤ ℓ' := by omega
            have hℓ'd : ℓ' ≤ d := by omega
            let killed : Nat → Finset (Fin m) := fun t =>
              Finset.univ.filter (fun r =>
                isPathCut m d ℓ' (Function.update J ⟨ℓ', by omega⟩ r) ∉ ref.sets t)
            -- At time `a`, every `r ∈ killed a` must hit `ref.supports a`, so `(killed a).card ≤ s`.
            have hka_le : (killed a).card ≤ ref.maxSpace := by
              have hhit : ∀ r ∈ killed a,
                  ¬ Disjoint (isStageBlock m d ℓ' hℓ'd r) (ref.supports a) := fun r hr hdisj => by
                have hnot := (Finset.mem_filter.mp hr).2
                apply hnot
                apply ref.local_sets a (by omega) (isPathCut m d (ℓ' + 1) J) _ _ ha
                intro v hv
                exact (isPathCut_agree_step (by omega) hℓd J r
                  (Finset.disjoint_right.mp hJ_disj (Finset.mem_union_left _ hv))
                  (Finset.disjoint_right.mp hdisj hv)).symm
              exact le_trans
                (is_disjoint_hit_le (ref.supports a) (isStageBlock m d ℓ' hℓ'd) (killed a)
                  hhit (fun _ _ h => isStageBlock_disjoint hℓ'd h))
                (ref.support_card_le a (by omega))
            -- Across any sub-window `[t₁, t₂]` of length `≤ W ℓ'`, at most `2 * s` new `r` are killed.
            have hkill_step : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ ref.len → t₂ - t₁ ≤ W ℓ' →
                (killed t₂).card ≤ (killed t₁).card + 2 * ref.maxSpace := by
              intro t₁ t₂ h12 h2len hstep
              let newly := killed t₂ \ killed t₁
              have hhit : ∀ r ∈ newly,
                  ¬ Disjoint (isStageBlock m d ℓ' hℓ'd r) (ref.supports t₁ ∪ ref.supports t₂) := by
                intro r hr hdisj
                obtain ⟨hr2, hr1⟩ := Finset.mem_sdiff.mp hr
                have hnot2 := (Finset.mem_filter.mp hr2).2
                have hin1 : isPathCut m d ℓ' (Function.update J ⟨ℓ', by omega⟩ r) ∈ ref.sets t₁ := by
                  by_contra hno; exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
                have hdisj' : Disjoint
                    (isStageBlock m d ℓ' hℓ'd ((Function.update J ⟨ℓ', by omega⟩ r) ⟨ℓ', by omega⟩))
                    (ref.supports t₁ ∪ ref.supports t₂) := by
                  simpa only [Function.update_self] using hdisj
                exact hnot2 (ih hℓ'1 hℓ'd t₁ t₂ h12 h2len hstep _ hdisj' hin1)
              have hnew_le : newly.card ≤ 2 * ref.maxSpace :=
                le_trans (is_disjoint_hit_le (ref.supports t₁ ∪ ref.supports t₂)
                    (isStageBlock m d ℓ' hℓ'd) newly hhit (fun _ _ h => isStageBlock_disjoint hℓ'd h))
                  (le_trans (Finset.card_union_le _ _)
                    (by have := ref.support_card_le t₁ (by omega)
                        have := ref.support_card_le t₂ h2len; omega))
              have hsub : killed t₂ ⊆ killed t₁ ∪ newly := fun r hr => by
                by_cases hr1 : r ∈ killed t₁
                · exact Finset.mem_union_left _ hr1
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hr1⟩)
              exact le_trans (Finset.card_le_card hsub)
                (le_trans (Finset.card_union_le _ _) (by omega))
            -- Iterate `hkill_step` over `c = 0 .. q` steps of size `W ℓ'`.
            have hkill_iter : ∀ c : Nat,
                (killed (min b (a + c * W ℓ'))).card ≤
                  (killed a).card + c * (2 * ref.maxSpace) := by
              intro c
              induction c with
              | zero => simp [Nat.min_eq_right hab]
              | succ c ih_c =>
                  let t₁ := min b (a + c * W ℓ')
                  let t₂ := min b (a + (c + 1) * W ℓ')
                  have h12 : t₁ ≤ t₂ := by
                    dsimp [t₁, t₂]; rw [Nat.succ_mul]; omega
                  have h2len : t₂ ≤ ref.len := le_trans (Nat.min_le_left _ _) hblen
                  have hdiff : t₂ - t₁ ≤ W ℓ' := by
                    dsimp [t₁, t₂]; rw [Nat.succ_mul]; omega
                  have hst := hkill_step t₁ t₂ h12 h2len hdiff
                  dsimp only [t₁, t₂] at hst
                  rw [Nat.succ_mul c (2 * ref.maxSpace)]
                  omega
            have hW_step : q * W ℓ' = W (ℓ' + 1) := by
              dsimp only [W]
              have hsub1 : ℓ' + 1 - 1 = (ℓ' - 1) + 1 := by omega
              rw [hsub1, Nat.pow_succ, Nat.mul_comm (q ^ (ℓ' - 1)) q, Nat.mul_assoc]
            have hmin_b : min b (a + q * W ℓ') = b := by
              rw [hW_step]; exact Nat.min_eq_left (by omega)
            have hkb_le : (killed b).card ≤ ref.maxSpace + q * (2 * ref.maxSpace) := by
              have h1 := hkill_iter q
              rw [hmin_b] at h1
              omega
            let badB : Finset (Fin m) := Finset.univ.filter
              (fun r => ¬ Disjoint (isStageBlock m d ℓ' hℓ'd r) (ref.supports b))
            have hbadB_le : badB.card ≤ ref.maxSpace :=
              le_trans (is_disjoint_hit_le (ref.supports b) (isStageBlock m d ℓ' hℓ'd) badB
                  (fun _ hr => (Finset.mem_filter.mp hr).2)
                  (fun _ _ h => isStageBlock_disjoint hℓ'd h))
                (ref.support_card_le b hblen)
            have hunion_lt : (killed b ∪ badB).card < (Finset.univ : Finset (Fin m)).card := by
              have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
              have hcu := Finset.card_union_le (killed b) badB
              have hmul : (q + 1) * (2 * ref.maxSpace) = q * (2 * ref.maxSpace) + 2 * ref.maxSpace := by
                rw [Nat.succ_mul]
              omega
            obtain ⟨rStar, _, hrStar_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
            have hrStar_alive : isPathCut m d ℓ' (Function.update J ⟨ℓ', by omega⟩ rStar) ∈ ref.sets b := by
              by_contra hno
              exact hrStar_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩))
            have hrStar_disj : Disjoint (isStageBlock m d ℓ' hℓ'd rStar) (ref.supports b) := by
              by_contra hnd
              exact hrStar_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩))
            exact ref.local_sets b hblen _ _ (fun v hv =>
              isPathCut_agree_step (by omega) hℓd J rStar
                (Finset.disjoint_right.mp hJ_disj (Finset.mem_union_right _ hv))
                (Finset.disjoint_right.mp hrStar_disj hv))
              hrStar_alive
    -- Top-level pigeonhole at stage `d` over `t ∈ [0, ref.len]`:
    -- if `ref.len ≤ q * W d = q ^ d * M`, then at most `q * (2 * s) < m` blocks can be killed,
    -- contradicting `ref.sets ref.len = ∅`!
    by_contra hle_len
    have hlen_le : ref.len ≤ q * W d := by
      have hpow : q * q ^ (d - 1) = q ^ d := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (q ^ ·) (by omega)
      have hWd : q * W d = q ^ d * (m - 2 * ref.maxSpace - 1) := by
        dsimp only [W, M]
        rw [← Nat.mul_assoc, hpow]
      omega
    let killedTop : Nat → Finset (Fin m) := fun t =>
      Finset.univ.filter (fun r => isPathCut m d d (fun _ => r) ∉ ref.sets t)
    have hkt0 : (killedTop 0).card = 0 := by
      have : killedTop 0 = ∅ := by
        ext r
        simp only [killedTop, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_not, ref.start_univ]
        exact Set.mem_univ _
      simp [this]
    have hktEnd : (killedTop ref.len).card = m := by
      have : killedTop ref.len = Finset.univ := by
        ext r; simp [killedTop, ref.end_empty]
      simp [this]
    have hkt_step : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ ref.len → t₂ - t₁ ≤ W d →
        (killedTop t₂).card ≤ (killedTop t₁).card + 2 * ref.maxSpace := by
      intro t₁ t₂ h12 h2len hstep
      let newly := killedTop t₂ \ killedTop t₁
      have hhit : ∀ r ∈ newly,
          ¬ Disjoint (isStageBlock m d d le_rfl r) (ref.supports t₁ ∪ ref.supports t₂) := by
        intro r hr hdisj
        obtain ⟨hr2, hr1⟩ := Finset.mem_sdiff.mp hr
        have hnot2 := (Finset.mem_filter.mp hr2).2
        have hin1 : isPathCut m d d (fun _ => r) ∈ ref.sets t₁ := by
          by_contra hno; exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        exact hnot2 (hsurv d hd le_rfl t₁ t₂ h12 h2len hstep (fun _ => r) hdisj hin1)
      have hnew_le : newly.card ≤ 2 * ref.maxSpace :=
        le_trans (is_disjoint_hit_le (ref.supports t₁ ∪ ref.supports t₂)
            (isStageBlock m d d le_rfl) newly hhit (fun _ _ h => isStageBlock_disjoint le_rfl h))
          (le_trans (Finset.card_union_le _ _)
            (by have := ref.support_card_le t₁ (by omega)
                have := ref.support_card_le t₂ h2len; omega))
      have hsub : killedTop t₂ ⊆ killedTop t₁ ∪ newly := fun r hr => by
        by_cases hr1 : r ∈ killedTop t₁
        · exact Finset.mem_union_left _ hr1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hr1⟩)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hkt_iter : ∀ c : Nat, (killedTop (min ref.len (c * W d))).card ≤ c * (2 * ref.maxSpace) := by
      intro c
      induction c with
      | zero => simp [hkt0]
      | succ c ih_c =>
          let t₁ := min ref.len (c * W d)
          let t₂ := min ref.len ((c + 1) * W d)
          have h12 : t₁ ≤ t₂ := by dsimp [t₁, t₂]; rw [Nat.succ_mul]; omega
          have h2len : t₂ ≤ ref.len := Nat.min_le_left _ _
          have hdiff : t₂ - t₁ ≤ W d := by dsimp [t₁, t₂]; rw [Nat.succ_mul]; omega
          have hst := hkt_step t₁ t₂ h12 h2len hdiff
          dsimp only [t₁, t₂] at hst
          rw [Nat.succ_mul c (2 * ref.maxSpace)]
          omega
    have hfinal := hkt_iter q
    rw [Nat.min_eq_left hlen_le, hktEnd] at hfinal
    have hmul : (q + 1) * (2 * ref.maxSpace) = q * (2 * ref.maxSpace) + 2 * ref.maxSpace := by
      rw [Nat.succ_mul]
    omega

/-- **Parametric Exponential `DAGRes` Length–Space Trade-Off (`iterSpine_dagRes_exp_tradeoff`):**
for every `m ≥ 1` and `d ≥ 1`, `pebXorCNF (iterSpineDAG m d hm hd)` is an unsatisfiable `6`-CNF
admitting BOTH a linear-length width-`≤ 6` refutation (`≤ 26 * numVerts + 5`) and a small-space
width-`≤ 6` refutation (`≤ 2 * d + 30`), yet EVERY `ResConfigProof` and `ResSpaceProof` of clause
space `s` satisfying `(q + 1) * (2 * s) < m` (`q ≥ 1`) has length `> q ^ d * (m - 2 * s - 1)`. -/
theorem iterSpine_dagRes_exp_tradeoff (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    let G := iterSpineDAG m d hm hd
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
    (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 2 * d + 30 ∧ p2.maxWidth ≤ 6) ∧
    (∃ p2s : ResSpaceProof (pebXorCNF G), resClauseSpace p2s ≤ 2 * d + 30) ∧
    (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat), 1 ≤ q →
      (q + 1) * (2 * π.clauseSpace) < m → q ^ d * (m - 2 * π.clauseSpace - 1) < π.length) ∧
    (∀ (π : ResSpaceProof (pebXorCNF G)) (q : Nat), 1 ≤ q →
      (q + 1) * (2 * resClauseSpace π) < m →
        q ^ d * (m - 2 * resClauseSpace π - 1) < π.steps.length) := by
  intro G
  obtain ⟨hsp_cfg, hsp_sp⟩ := iterSpine_small_space_ub m d hm hd
  have hcfg_lb : ∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat), 1 ≤ q →
      (q + 1) * (2 * π.clauseSpace) < m → q ^ d * (m - 2 * π.clauseSpace - 1) < π.length := by
    intro π q hq1 hq
    obtain ⟨ref, hlen, hsp⟩ := resConfig_to_xorRefutation π
    rw [← hlen, ← hsp]
    exact iterSpine_xor_exp_length_lb hm hd ref q hq1 (hsp.symm ▸ hq)
  refine ⟨cnfWidth_pebXorCNF_le_6 G, pebXorCNF_unsat G,
    iterSpine_linear_length_ub m d hm hd, hsp_cfg, hsp_sp, hcfg_lb, ?_⟩
  intro π q hq1 hq
  let π' := resSpace_to_resConfig π
  have hp := resSpace_to_resConfig_preserves π
  have hq' : (q + 1) * (2 * π'.clauseSpace) < m := by
    have hmul : (q + 1) * (2 * π'.clauseSpace) ≤ (q + 1) * (2 * resClauseSpace π) :=
      Nat.mul_le_mul_left (q + 1) (Nat.mul_le_mul_left 2 hp.2.1)
    omega
  have hlb := hcfg_lb π' q hq1 hq'
  have hsp_le : π'.clauseSpace ≤ resClauseSpace π := hp.2.1
  have hsub : m - 2 * resClauseSpace π - 1 ≤ m - 2 * π'.clauseSpace - 1 := by omega
  have hmul : q ^ d * (m - 2 * resClauseSpace π - 1) ≤ q ^ d * (m - 2 * π'.clauseSpace - 1) :=
    Nat.mul_le_mul_left (q ^ d) hsub
  exact lt_of_le_of_lt hmul (lt_of_lt_of_le hlb hp.1)

/-- **Ben-Sasson Exponential `DAGRes` Size–Space Trade-Off
(`ben_sasson_dagRes_exponential_size_space_tradeoff`):**
for every depth parameter `d ≥ 1`, setting `m = 6 * (2 * d + 30) + 1` yields an explicit
unsatisfiable `6`-CNF formula `pebXorCNF (iterSpineDAG m d)` on
`N = 2 * (1 + m + d * m²) = Θ(d³)` variables that simultaneously admits:
1. a **linear-length**, constant-width (`≤ 6`) `DAGRes` refutation (`length ≤ 26 * numVerts + 5`),
2. a **small-space** (`clauseSpace ≤ 2 * d + 30 = O(N^{1/3})`), width-`≤ 6` refutation,
yet EVERY `ResConfigProof` and `ResSpaceProof` with clause space `≤ 2 * d + 30` requires
**exponential length `> 2 ^ d`** (`2 ^ Ω(N^{1/3})`). -/
theorem ben_sasson_dagRes_exponential_size_space_tradeoff (d : Nat) (hd : 1 ≤ d) :
    let m := 6 * (2 * d + 30) + 1
    let hm : 1 ≤ m := by omega
    let G := iterSpineDAG m d hm hd
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    G.numVerts = 1 + m + d * (m * m) ∧
    (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
    (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 2 * d + 30 ∧ p2.maxWidth ≤ 6) ∧
    (∀ π : ResConfigProof (pebXorCNF G), π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length) ∧
    (∀ π : ResSpaceProof (pebXorCNF G), resClauseSpace π ≤ 2 * d + 30 → 2 ^ d < π.steps.length) := by
  intro m hm G
  obtain ⟨hw, hunsat, hlin, hsp_cfg, _, hcfg_lb, hsp_lb⟩ :=
    iterSpine_dagRes_exp_tradeoff m d hm hd
  refine ⟨hw, hunsat, rfl, hlin, hsp_cfg, ?_, ?_⟩
  · intro π hsp
    have hq : (2 + 1) * (2 * π.clauseSpace) < m := by omega
    have hlb := hcfg_lb π 2 (by omega) hq
    have hcoef : 1 ≤ m - 2 * π.clauseSpace - 1 := by omega
    have hmul : 2 ^ d ≤ 2 ^ d * (m - 2 * π.clauseSpace - 1) := Nat.le_mul_of_pos_right _ hcoef
    omega
  · intro π hsp
    have hq : (2 + 1) * (2 * resClauseSpace π) < m := by omega
    have hlb := hsp_lb π 2 (by omega) hq
    have hcoef : 1 ≤ m - 2 * resClauseSpace π - 1 := by omega
    have hmul : 2 ^ d ≤ 2 ^ d * (m - 2 * resClauseSpace π - 1) := Nat.le_mul_of_pos_right _ hcoef
    omega

/-- **Exponential `TreeRes` Size–Space Trade-Off on `iterSpineDAG`:**
via the universal Strahler-to-blackboard simulation (`treeRes_space_size_universal`), any
`TreeResProof` of `pebXorCNF (iterSpineDAG m d hm hd)` whose tree-like blackboard space `s`
satisfies `(q + 1) * (2 * (s + 1)) < m` (`q ≥ 1`) must have tree size satisfying
`q ^ d * (m - 2 * (s + 1) - 1) < 2 * π.tree.size`. -/
theorem iterSpine_treeRes_exp_tradeoff (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (π : TreeResProof (pebXorCNF (iterSpineDAG m d hm hd)))
    (π_bb : TreeResBBProof (pebXorCNF (iterSpineDAG m d hm hd)))
    (hmatch : strahlerRank (treeResToBinTree π.tree) ≤ π_bb.clauseSpace)
    (q : Nat) (hq1 : 1 ≤ q)
    (hq : (q + 1) * (2 * (π_bb.clauseSpace + 1)) < m) :
    q ^ d * (m - 2 * (π_bb.clauseSpace + 1) - 1) < 2 * π.tree.size := by
  obtain ⟨_, _, _, _, _, ⟨p, hp_sp, hp_len⟩⟩ := treeRes_space_size_universal π
  have hsp_le : p.clauseSpace ≤ π_bb.clauseSpace + 1 := by omega
  have hq' : (q + 1) * (2 * p.clauseSpace) < m := by
    have hmul : (q + 1) * (2 * p.clauseSpace) ≤ (q + 1) * (2 * (π_bb.clauseSpace + 1)) :=
      Nat.mul_le_mul_left (q + 1) (Nat.mul_le_mul_left 2 hsp_le)
    omega
  have hlb := (iterSpine_dagRes_exp_tradeoff m d hm hd).2.2.2.2.2.1 p q hq1 hq'
  have hsub : m - 2 * (π_bb.clauseSpace + 1) - 1 ≤ m - 2 * p.clauseSpace - 1 := by omega
  have hmul : q ^ d * (m - 2 * (π_bb.clauseSpace + 1) - 1) ≤
      q ^ d * (m - 2 * p.clauseSpace - 1) := Nat.mul_le_mul_left (q ^ d) hsub
  exact lt_of_le_of_lt hmul (lt_of_lt_of_le hlb hp_len)

/-! ## Section 4: Distinction Between Pebbling Clause-Space, Width–Space, and Total-Space Regimes -/

/-- **Resolution Space–Trade-Off Regime Distinction
(`resolution_space_tradeoff_regime_distinction`):**
separates and records the exact proved bounds across the three principal Resolution space regimes:
1. **Pebbling Length vs. Clause-Space Trade-Offs (Ben-Sasson / Carlson–Savage):**
   - *Exponential `DAGRes` trade-off* (`iterSpineDAG`): `O(N)` length and `O(N^{1/3})` clause space
     separately, yet `> 2 ^ d = 2 ^ Ω(N^{1/3})` length at space `≤ 2 * d + 30`.
   - *Constant-space polynomial `DAGRes` trade-off* (`csTradeoffDAG`): `O(N)` length and `≤ 34`
     constant clause space separately, yet `q * ((k - 2 * s) * L - 1) < length` whenever
     `q * (2 * s) < m`.
2. **Clause-Space vs. Width Separation (Atserias–Dalmau vs. Tree Pebbling):**
   - For every target `W`, `pebXorCNF (treePebDAG (2 * W + 2))` has constant width `≤ 6` and linear
     length `O(N)`, yet requires clause space `> W` in every `ResConfigProof` and `ResSpaceProof`
     (whereas Atserias–Dalmau bounds clause space below only by `width - k`).
3. **Total Literal Space vs. Clause Space (Bonacina–Galesi–Thapen & Beame–Beck–Impagliazzo):**
   - Universal ceilings `clauseSpace ≤ N + 2` and `totalSpace ≤ 2 * N * (N + 2)`.
   - Quadratic total-space floor `n ^ 2 / 4 ≤ totalSpace` vs. linear `Ω(n)` clause space on
     `phpCNF n`.
   - Sublinear-space superlinear-length trade-off on `bbiFormula n c` for both clause space and
     total space (`n ^ (2 * c + 1) < 16 * s * L`). -/
theorem resolution_space_tradeoff_regime_distinction :
    -- Regime 1a: Exponential DAGRes length–clause-space trade-off (`iterSpineDAG`)
    (∀ (d : Nat) (hd : 1 ≤ d),
      let m := 6 * (2 * d + 30) + 1
      let hm : 1 ≤ m := by omega
      let G := iterSpineDAG m d hm hd
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 2 * d + 30 ∧ p2.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length)) ∧
    -- Regime 1b: Constant-space polynomial DAGRes length–clause-space trade-off (`csTradeoffDAG`)
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
      (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length)) ∧
    -- Regime 2: Strict Clause-Space vs. Width Separation (`pebXorCNF (treePebDAG h)`)
    (∀ W : Nat,
      let h := 2 * W + 2
      let hh : 1 ≤ h := by omega
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π)) ∧
    -- Regime 3: Total-Space vs. Clause-Space Ceilings, PHP Floor & BBI Sublinear-Space Trade-Off
    (∀ {N : Nat} {cnf : CNF N}, cnf.Unsatisfiable →
      ∃ π : ResConfigProof cnf, π.clauseSpace ≤ N + 2 ∧ π.totalSpace ≤ 2 * N * (N + 2)) ∧
    (∀ n : Nat, ∀ π : ResConfigProof (phpCNF n),
      n / 4 < π.clauseSpace + 6 ∧ n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ (n c : Nat), 1 ≤ c → ∀ (hn : 2 ≤ n),
      (∃ π : ResConfigProof (bbiFormula n c hn), π.length ≤ 13 * bbiNumVars n c hn + 5) ∧
      (∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34) ∧
      (∀ π : ResConfigProof (bbiFormula n c hn), 4 * π.clauseSpace ≤ n →
        n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have h := ben_sasson_dagRes_exponential_size_space_tradeoff d hd
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro k L m hk hL hm
    have h := pebbling_resolution_time_space_tradeoff k L m hk hL hm
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro W
    have h := clauseSpace_strictly_exceeds_width_with_witness W
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro N cnf hunsat
    exact res_universal_space_ceilings hunsat
  · intro n π
    exact (cross_system_php_space_dichotomy n).2.2.2 π
  · intro n c hc hn
    have h := explicit_tradeoff_pillar n c hc hn
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end PNP.BenSassonDAGSizeSpaceTradeoffs
