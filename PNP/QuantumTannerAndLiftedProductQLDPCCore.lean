/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group
import PNP.TensorCodeRobustTestabilityDELMCore

/-!
# Non-Abelian Lifted-Product and Quantum Tanner `qLDPC` Codes, Small-Set-Flip Decoding, and
`ABN '23` `NLTS` from Low-Energy Clustering

This module formalizes the quantum side of the good-code constructions of Panteleev–Kalachev and
Leverrier–Zémor and connects them to the `NLTS` theorem of Anshu–Breuckmann–Nirkhe through the live
interfaces of `PNP.ABNNLTSAndCCNNTGateLowerBoundCore`.

1. **`𝔽₂` Inner Products as `ZMod 2` Sums (`Section 1`):** `b2z_f2Dot` rewrites the Boolean inner
   product `f2Dot` as a `Finset` sum in `ZMod 2`, the bridge used by every orthogonality proof below.
2. **Two-Block Group-Algebra (Lifted-Product) CSS Codes over Any Finite Group (`Section 2`):**
   - For a finite group `G` and group-algebra elements `α, β ∈ 𝔽₂[G]`, `twoBlockCSS` builds the CSS
     code `H_X = [L_α | R_β]`, `H_Z = [R_βᵀ | L_αᵀ]`, where `L_α` is left multiplication and `R_β`
     right multiplication. Its commutation relation `H_X H_Zᵀ = L_α R_β + R_β L_α = 0`
     (`twoBlock_css_ortho`) holds for *every*, possibly non-abelian, group because left and right
     multiplications commute; this is the same associativity that makes the left-right Cayley
     complex well defined. Every check has weight exactly `|α| + |β|` (`twoBlockHX_weight`,
     `twoBlockHZ_weight`).
3. **Quantum Tanner Local Commutation (`Section 3`):** `matDot_outer` factors the inner product of
   outer products, `⟨x ⊗ y, u ⊗ v⟩ = ⟨x, u⟩ ⟨y, v⟩`, so the local codes `C_A ⊗ C_B` and
   `C_A^⊥ ⊗ C_B^⊥` of a quantum Tanner code are orthogonal (`tanner_local_commutation`).
4. **A Concrete Non-Abelian `[[12, 2, 3]]` Code on `D₃ ≅ S₃` (`Section 4`):** with `α` two
   reflections and `β` three reflections plus a rotation, `d3Code` has check weight `6`, both check
   matrices of rank `5` (so `k = 12 - 5 - 5 = 2`), `|ker H_X| = |ker H_Z| = 2^7`, and minimum
   distance `3` in both bases with explicit weight-`3` logical operators (`d3Code_parameters`), all
   certified by `decide`.
5. **Small-Set-Flip Decoding (`Section 5`):** `ssfDecode` repeatedly applies any listed local flip
   that strictly lowers the syndrome weight, the step used in the linear-time decoder of
   Dinur–Hsieh–Lin–Vidick. It never increases the syndrome (`ssfDecode_syndrome_le`), halts at a
   local minimum after at most `syndromeWeight` rounds (`ssfDecode_stuck`), and corrects every
   single-qubit error of `d3Code` to zero syndrome (`d3_ssf_returns_to_codespace`), while also
   exhibiting a logical failure on this small, non-expanding instance
   (`d3_greedy_ssf_logical_failure`).
6. **`ABN '23` `NLTS` from Low-Energy Clustering, without `qLTC` or `qPCP` (`Section 6`):**
   - `LowEnergyClustering C κ η` asks for soundness only on words of normalized syndrome `≤ η`;
     it is implied by `LocallyTestableCSS` (`lowEnergyClustering_of_ltc`) and by two-sided quantum
     local testability (`lowEnergyClustering_of_twoSided`), but is strictly less demanding.
   - `clusters_of_lowEnergyClustering` re-derives the `ABN '23` clustering lemma from this weaker
     hypothesis; `nlts_two_cluster_depth_lb` combines it with code distance and the live
     `two_cluster_variance_lb` / `lightcone_hamming_variance_ub` to bound circuit depth with an
     arbitrary second cluster made of *all other* codeword neighbourhoods; and
     `abn23_nlts_from_clustering` / `abn23_nlts_log2_depth_from_clustering` deliver the
     `4 β² (d - 2 r)² ≤ n k^{2D}` and `Nat.log2 (n / C) ≤ 2 D (log₂ k + 1)` conclusions of
     `PNP.ABNNLTSAndCCNNTGateLowerBoundCore.abn23_nlts_log_depth_lb` and
     `abn23_nlts_linear_dist_log2_depth`.
   - **Scope guard.** `C3QLTCStatement` records the statement shape of the `c³`-quantum-LTC
     conjecture; no theorem in this module assumes it, and the Quantum PCP conjecture is likewise
     neither assumed nor claimed.
7. **`GF(2)` Linear-Algebra Collapse (`Section 7`):** both CSS kernels have exact size
   `2^(n - rank)` via the `PNP.ResXorLinearAlgebraCore` RREF engine
   (`css_xker_card_via_rref'`, `css_zker_card_via_rref`), syndrome fibres are cosets of the kernel
   (`same_syndrome_diff_inKer`), and Gaussian elimination on an `m × n` parity-check system costs at
   most `m n (m + n) ≤ (m + n)³` row operations (`gaussianEliminationOps_le_cube`). The constraint
   system of any CSS, LTC, or `qLDPC` code is therefore decided in polynomial time by linear
   algebra, in contrast to the exponential `DAG`-resolution, `SoS`, and polynomial-calculus lower
   bounds on expander `𝔽₂` systems.

## Literature

- Pavel Panteleev and Gleb Kalachev, *Asymptotically Good Quantum and Locally Testable Classical
  LDPC Codes*, *STOC '22*, `doi:10.1145/3519935.3520017`.
- Anthony Leverrier and Gilles Zémor, *Quantum Tanner Codes*, *FOCS '22*,
  `doi:10.1109/FOCS54457.2022.00117`, `arXiv:2202.13641`.
- Irit Dinur, Min-Hsiu Hsieh, Ting-Chun Lin, and Thomas Vidick, *Good Quantum LDPC Codes with
  Linear Time Decoders*, *STOC '23*, `doi:10.1145/3564246.3585101`, `arXiv:2206.07750`.
- Anurag Anshu, Nikolas P. Breuckmann, and Chinmay Nirkhe, *NLTS Hamiltonians from Good Quantum
  Codes*, *STOC '23*, `doi:10.1145/3564246.3585114`; *SIAM J. Comput.*, `doi:10.1137/23M1608045`,
  `arXiv:2206.13228`.
- Prior Lean 4 work credited: https://github.com/facebookresearch/atlas-lean
  (`CSLibExt/Coding/CSSCode.lean`, `StabilizerCode.lean`, `LowDensityParityCheck.lean`) and
  https://github.com/Ajwebdevs/qldpc-w6-formal-frontier (finite CSS distance certificates).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.QuantumTannerAndLiftedProductQLDPCCore

open PNP.ResXorLinearAlgebraCore
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.ParhamRobustInfectiousnessMH1Core
open PNP.LeftRightCayleySquareComplexCore
open PNP.TensorCodeRobustTestabilityDELMCore

/-! ## Section 1: `𝔽₂` Inner Products as `ZMod 2` Sums -/

/-- The embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `b2z` turns `xor` into addition. -/
theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

/-- `b2z` turns `&&` into multiplication. -/
theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

/-- `b2z b = 0` exactly when `b = false`. -/
theorem b2z_eq_zero_iff (b : Bool) : b2z b = 0 ↔ b = false := by
  cases b <;> decide

/-- Every element of `ZMod 2` is its own negative. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

/-- A right fold of `xor` maps to the list sum in `ZMod 2`. -/
theorem b2z_foldr_xor {α : Type} (f : α → Bool) (l : List α) :
    b2z (l.foldr (fun i acc => xor (f i) acc) false) = (l.map fun i => b2z (f i)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => rw [List.foldr_cons, b2z_xor, ih, List.map_cons, List.sum_cons]

/-- **`f2Dot` as a `ZMod 2` Sum (`b2z_f2Dot`).** -/
theorem b2z_f2Dot {n : Nat} (u a : F2Vec n) :
    b2z (f2Dot u a) = Finset.univ.sum fun i => b2z (u i) * b2z (a i) := by
  unfold f2Dot
  rw [b2z_foldr_xor, Fin.sum_univ_def]
  simp only [b2z_and]

/-- `f2Dot u a = false` exactly when the `ZMod 2` sum vanishes. -/
theorem f2Dot_eq_false_iff {n : Nat} (u a : F2Vec n) :
    f2Dot u a = false ↔ (Finset.univ.sum fun i => b2z (u i) * b2z (a i)) = 0 := by
  rw [← b2z_f2Dot, b2z_eq_zero_iff]

/-! ## Section 2: Two-Block Group-Algebra (Lifted-Product) CSS Codes over Any Finite Group -/

section TwoBlock

variable {G : Type*} [Group G] [Fintype G] {N : Nat}

/-- Row `r` of the left-multiplication matrix `L_α`: entry `j` is `α(j r⁻¹)`. -/
def gaLeftRow (e : G ≃ Fin N) (α : G → Bool) (r : Fin N) : F2Vec N :=
  fun j => α (e.symm j * (e.symm r)⁻¹)

/-- Row `r` of the right-multiplication matrix `R_β`: entry `j` is `β(r⁻¹ j)`. -/
def gaRightRow (e : G ≃ Fin N) (β : G → Bool) (r : Fin N) : F2Vec N :=
  fun j => β ((e.symm r)⁻¹ * e.symm j)

/-- Row `r` of `R_βᵀ`: entry `j` is `β(j⁻¹ r)`. -/
def gaRightCol (e : G ≃ Fin N) (β : G → Bool) (r : Fin N) : F2Vec N :=
  fun j => β ((e.symm j)⁻¹ * e.symm r)

/-- Row `r` of `L_αᵀ`: entry `j` is `α(r j⁻¹)`. -/
def gaLeftCol (e : G ≃ Fin N) (α : G → Bool) (r : Fin N) : F2Vec N :=
  fun j => α (e.symm r * (e.symm j)⁻¹)

/-- `X`-checks `H_X = [L_α | R_β]` of the two-block group-algebra code. -/
def twoBlockHX (e : G ≃ Fin N) (α β : G → Bool) (r : Fin N) : F2Vec (N + N) :=
  Fin.append (gaLeftRow e α r) (gaRightRow e β r)

/-- `Z`-checks `H_Z = [R_βᵀ | L_αᵀ]` of the two-block group-algebra code. -/
def twoBlockHZ (e : G ≃ Fin N) (α β : G → Bool) (r : Fin N) : F2Vec (N + N) :=
  Fin.append (gaRightCol e β r) (gaLeftCol e α r)

/-- The involutive reindexing `g ↦ r' g⁻¹ r` used to match `L_α R_β` with `R_β L_α`. -/
def flipEquiv (r r' : G) : G ≃ G where
  toFun g := r' * g⁻¹ * r
  invFun h := (r'⁻¹ * h * r⁻¹)⁻¹
  left_inv g := by simp only; group
  right_inv h := by simp only; group

/-- **Left and Right Multiplications Commute (`left_right_mult_commute_sum`):** for every finite
group, `∑_g α(g r⁻¹) β(g⁻¹ r') = ∑_g β(r⁻¹ g) α(r' g⁻¹)` in `ZMod 2`, i.e. the `(r, r')` entries of
`L_α R_β` and `R_β L_α` agree. -/
theorem left_right_mult_commute_sum (α β : G → Bool) (r r' : G) :
    (Finset.univ.sum fun g : G => b2z (α (g * r⁻¹)) * b2z (β (g⁻¹ * r'))) =
      Finset.univ.sum fun g : G => b2z (β (r⁻¹ * g)) * b2z (α (r' * g⁻¹)) := by
  symm
  refine Fintype.sum_equiv (flipEquiv r r') _ _ fun g => ?_
  have h1 : r' * g⁻¹ * r * r⁻¹ = r' * g⁻¹ := by group
  have h2 : (r' * g⁻¹ * r)⁻¹ * r' = r⁻¹ * g := by group
  show b2z (β (r⁻¹ * g)) * b2z (α (r' * g⁻¹)) =
    b2z (α (r' * g⁻¹ * r * r⁻¹)) * b2z (β ((r' * g⁻¹ * r)⁻¹ * r'))
  rw [h1, h2, mul_comm]

/-- **Non-Abelian Lifted-Product Commutation (`twoBlock_css_ortho`):** for every finite group `G`
and all `α, β : G → Bool`, every `X`-check of the two-block code is orthogonal to every `Z`-check:
`H_X H_Zᵀ = L_α R_β + R_β L_α = 2 L_α R_β = 0` over `𝔽₂`. -/
theorem twoBlock_css_ortho (e : G ≃ Fin N) (α β : G → Bool) (r r' : Fin N) :
    f2Dot (twoBlockHX e α β r) (twoBlockHZ e α β r') = false := by
  rw [f2Dot_eq_false_iff, Fin.sum_univ_add]
  simp only [twoBlockHX, twoBlockHZ, Fin.append_left, Fin.append_right, gaLeftRow, gaRightRow,
    gaRightCol, gaLeftCol]
  have hL : (Finset.univ.sum fun j : Fin N =>
        b2z (α (e.symm j * (e.symm r)⁻¹)) * b2z (β ((e.symm j)⁻¹ * e.symm r'))) =
      Finset.univ.sum fun g : G => b2z (α (g * (e.symm r)⁻¹)) * b2z (β (g⁻¹ * e.symm r')) :=
    Equiv.sum_comp e.symm (fun g : G => b2z (α (g * (e.symm r)⁻¹)) * b2z (β (g⁻¹ * e.symm r')))
  have hR : (Finset.univ.sum fun j : Fin N =>
        b2z (β ((e.symm r)⁻¹ * e.symm j)) * b2z (α (e.symm r' * (e.symm j)⁻¹))) =
      Finset.univ.sum fun g : G => b2z (β ((e.symm r)⁻¹ * g)) * b2z (α (e.symm r' * g⁻¹)) :=
    Equiv.sum_comp e.symm (fun g : G => b2z (β ((e.symm r)⁻¹ * g)) * b2z (α (e.symm r' * g⁻¹)))
  rw [hL, hR, ← left_right_mult_commute_sum α β (e.symm r) (e.symm r'), zmod2_add_self]

/-- Size `|α|` of the support of a group-algebra element. -/
def gaWeight (α : G → Bool) : Nat :=
  (Finset.univ.filter fun g => α g = true).card

/-- The weight of a reindexed indicator equals the weight of the indicator. -/
theorem weight_comp_equiv (e : G ≃ Fin N) (σ : G ≃ G) (α : G → Bool) :
    f2Weight (fun j : Fin N => α (σ (e.symm j))) = gaWeight α := by
  rw [f2Weight_eq_sum, gaWeight, Finset.card_filter]
  rw [Equiv.sum_comp e.symm (fun g : G => if α (σ g) = true then 1 else 0)]
  exact Equiv.sum_comp σ (fun g : G => if α g = true then 1 else 0)

/-- Weight of a concatenation is the sum of the weights. -/
theorem f2Weight_append {m k : Nat} (u : F2Vec m) (v : F2Vec k) :
    f2Weight (Fin.append u v) = f2Weight u + f2Weight v := by
  rw [f2Weight_eq_sum, f2Weight_eq_sum, f2Weight_eq_sum, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **Exact `X`-Check Weight (`twoBlockHX_weight`):** every `X`-check has weight `|α| + |β|`. -/
theorem twoBlockHX_weight (e : G ≃ Fin N) (α β : G → Bool) (r : Fin N) :
    f2Weight (twoBlockHX e α β r) = gaWeight α + gaWeight β := by
  rw [twoBlockHX, f2Weight_append]
  congr 1
  · exact weight_comp_equiv e (Equiv.mulRight (e.symm r)⁻¹) α
  · exact weight_comp_equiv e (Equiv.mulLeft (e.symm r)⁻¹) β

/-- **Exact `Z`-Check Weight (`twoBlockHZ_weight`):** every `Z`-check has weight `|α| + |β|`. -/
theorem twoBlockHZ_weight (e : G ≃ Fin N) (α β : G → Bool) (r : Fin N) :
    f2Weight (twoBlockHZ e α β r) = gaWeight α + gaWeight β := by
  rw [twoBlockHZ, f2Weight_append, Nat.add_comm]
  congr 1
  · exact weight_comp_equiv e ((Equiv.inv G).trans (Equiv.mulLeft (e.symm r))) α
  · exact weight_comp_equiv e ((Equiv.inv G).trans (Equiv.mulRight (e.symm r))) β

/-- **Two-Block Group-Algebra CSS Code (`twoBlockCSS`):** the lifted-product code
`[[2 |G|, k, d]]` with `H_X = [L_α | R_β]`, `H_Z = [R_βᵀ | L_αᵀ]` and check weight `|α| + |β|`,
valid for every finite group. -/
def twoBlockCSS (e : G ≃ Fin N) (α β : G → Bool) : CSSCode (N + N) N N where
  hx := twoBlockHX e α β
  hz := twoBlockHZ e α β
  css_ortho := twoBlock_css_ortho e α β
  checkWeight := gaWeight α + gaWeight β
  hx_ldpc := fun r => le_of_eq (twoBlockHX_weight e α β r)
  hz_ldpc := fun r => le_of_eq (twoBlockHZ_weight e α β r)

end TwoBlock

/-! ## Section 3: Quantum Tanner Local Commutation -/

/-- `ZMod 2` inner product of two matrices. -/
def matDot {mA mB : Nat} (M P : F2Mat mA mB) : ZMod 2 :=
  Finset.univ.sum fun i => Finset.univ.sum fun j => b2z (M i j) * b2z (P i j)

/-- **Factorization (`matDot_outer`):** `⟨x ⊗ y, u ⊗ v⟩ = ⟨x, u⟩ · ⟨y, v⟩`. -/
theorem matDot_outer {mA mB : Nat} (x u : F2Vec mA) (y v : F2Vec mB) :
    matDot (outer x y) (outer u v) = b2z (f2Dot x u) * b2z (f2Dot y v) := by
  rw [b2z_f2Dot, b2z_f2Dot, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [outer, b2z_and]
  ring

/-- **Quantum Tanner Local Commutation (`tanner_local_commutation`):** if `x ⟂ u` (for instance
`x ∈ C_A` and `u ∈ C_A^⊥`), then every local generator `x ⊗ y` of `C_A ⊗ C_B` is orthogonal to every
local generator `u ⊗ v` of `C_A^⊥ ⊗ C_B^⊥`. -/
theorem tanner_local_commutation {mA mB : Nat} (x u : F2Vec mA) (y v : F2Vec mB)
    (hxu : f2Dot x u = false) : matDot (outer x y) (outer u v) = 0 := by
  rw [matDot_outer, hxu]
  simp [b2z]

/-! ## Section 4: A Concrete Non-Abelian `[[12, 2, 3]]` Code on `D₃ ≅ S₃` -/

/-- Indexing `D₃ → Fin 6`: rotations `r i ↦ i`, reflections `sr i ↦ 3 + i`. -/
def d3ToFin : D3 → Fin (3 + 3)
  | .r i => Fin.castAdd 3 (show Fin 3 from i)
  | .sr i => Fin.natAdd 3 (show Fin 3 from i)

/-- Inverse indexing `Fin 6 → D₃`. -/
def d3OfFin (j : Fin (3 + 3)) : D3 :=
  Fin.addCases (fun i => DihedralGroup.r i) (fun i => DihedralGroup.sr i) j

/-- The explicit bijection `D₃ ≃ Fin 6`. -/
def d3Equiv : D3 ≃ Fin (3 + 3) where
  toFun := d3ToFin
  invFun := d3OfFin
  left_inv := by decide
  right_inv := by decide

/-- `α = sr 0 + sr 1 ∈ 𝔽₂[D₃]` (two reflections). -/
def d3Alpha (g : D3) : Bool := decide (g = .sr 0 ∨ g = .sr 1)

/-- `β = sr 0 + sr 1 + sr 2 + r 1 ∈ 𝔽₂[D₃]` (three reflections and a rotation). -/
def d3Beta (g : D3) : Bool := decide (g = .sr 0 ∨ g = .sr 1 ∨ g = .sr 2 ∨ g = .r 1)

/-- The concrete non-abelian two-block code on `D₃` (`12` qubits, check weight `6`). -/
def d3Code : CSSCode (6 + 6) 6 6 :=
  twoBlockCSS d3Equiv d3Alpha d3Beta

/-- Row-space membership test via the RREF dimension. -/
def inRowSpace {n m : Nat} (H : Fin m → F2Vec n) (x : F2Vec n) : Bool :=
  f2Dim (x :: List.ofFn H) == f2Dim (List.ofFn H)

/-- Explicit `X`-logical operator of weight `3` (support `{0, 1, 11}`). -/
def d3LogicalX : F2Vec (6 + 6) := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 11)

/-- Explicit `Z`-logical operator of weight `3` (support `{0, 1, 2}`). -/
def d3LogicalZ : F2Vec (6 + 6) := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2)

/-- Check weight `6` and `rank H_X = rank H_Z = 5` (so `k = 12 - 5 - 5 = 2`), by `decide`. -/
theorem d3Code_weight_and_rank :
    d3Code.checkWeight = 6 ∧
    f2Dim (List.ofFn d3Code.hx) = 5 ∧ f2Dim (List.ofFn d3Code.hz) = 5 := by
  decide

set_option maxRecDepth 100000 in
/-- `|ker H_X| = 2^7 = 128`, by kernel `decide` over all `2^12` words. -/
theorem d3Code_xker_card : ((allF2Vecs (6 + 6)).filter (inKer d3Code.hx)).length = 128 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `|ker H_Z| = 2^7 = 128`, by kernel `decide` over all `2^12` words. -/
theorem d3Code_zker_card : ((allF2Vecs (6 + 6)).filter (inKer d3Code.hz)).length = 128 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- No nontrivial `Z`-logical operator of weight `1` or `2`: every word of `ker H_X` of weight
`< 3` lies in the row space of `H_Z` (kernel `decide` over all `2^12` words). -/
theorem d3Code_zDistance_ge_three :
    (allF2Vecs (6 + 6)).all (fun x => !inKer d3Code.hx x || decide (f2Weight x = 0) ||
      decide (3 ≤ f2Weight x) || inRowSpace d3Code.hz x) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- No nontrivial `X`-logical operator of weight `1` or `2`: every word of `ker H_Z` of weight
`< 3` lies in the row space of `H_X` (kernel `decide` over all `2^12` words). -/
theorem d3Code_xDistance_ge_three :
    (allF2Vecs (6 + 6)).all (fun x => !inKer d3Code.hz x || decide (f2Weight x = 0) ||
      decide (3 ≤ f2Weight x) || inRowSpace d3Code.hx x) = true := by
  decide +kernel

/-- Explicit weight-`3` logical operators `d3LogicalX ∈ ker H_Z \ row(H_X)` and
`d3LogicalZ ∈ ker H_X \ row(H_Z)`, so both distances equal `3`. -/
theorem d3Code_explicit_logicals :
    (inKer d3Code.hz d3LogicalX && !inRowSpace d3Code.hx d3LogicalX) = true ∧
    f2Weight d3LogicalX = 3 ∧
    (inKer d3Code.hx d3LogicalZ && !inRowSpace d3Code.hz d3LogicalZ) = true ∧
    f2Weight d3LogicalZ = 3 := by
  decide

/-- **Concrete Parameters `[[12, 2, 3]]` (`d3Code_parameters`):** check weight `6`,
`rank H_X = rank H_Z = 5` (so `k = 2`), `|ker H_X| = |ker H_Z| = 128`, no nontrivial logical
operator of weight `≤ 2` in either basis, and explicit weight-`3` logical operators in both bases. -/
theorem d3Code_parameters :
    d3Code.checkWeight = 6 ∧
    f2Dim (List.ofFn d3Code.hx) = 5 ∧ f2Dim (List.ofFn d3Code.hz) = 5 ∧
    ((allF2Vecs (6 + 6)).filter (inKer d3Code.hx)).length = 128 ∧
    ((allF2Vecs (6 + 6)).filter (inKer d3Code.hz)).length = 128 ∧
    (allF2Vecs (6 + 6)).all (fun x => !inKer d3Code.hx x || decide (f2Weight x = 0) ||
      decide (3 ≤ f2Weight x) || inRowSpace d3Code.hz x) = true ∧
    (allF2Vecs (6 + 6)).all (fun x => !inKer d3Code.hz x || decide (f2Weight x = 0) ||
      decide (3 ≤ f2Weight x) || inRowSpace d3Code.hx x) = true ∧
    (inKer d3Code.hz d3LogicalX && !inRowSpace d3Code.hx d3LogicalX) = true ∧
    f2Weight d3LogicalX = 3 ∧
    (inKer d3Code.hx d3LogicalZ && !inRowSpace d3Code.hz d3LogicalZ) = true ∧
    f2Weight d3LogicalZ = 3 :=
  ⟨d3Code_weight_and_rank.1, d3Code_weight_and_rank.2.1, d3Code_weight_and_rank.2.2,
    d3Code_xker_card, d3Code_zker_card, d3Code_zDistance_ge_three, d3Code_xDistance_ge_three,
    d3Code_explicit_logicals.1, d3Code_explicit_logicals.2.1, d3Code_explicit_logicals.2.2.1,
    d3Code_explicit_logicals.2.2.2⟩

/-- The group `D₃` underlying `d3Code` is non-abelian, while the code still satisfies the CSS
condition by `twoBlock_css_ortho`. -/
theorem d3Code_nonabelian_css :
    (DihedralGroup.r 1 : D3) * DihedralGroup.sr 0 ≠ DihedralGroup.sr 0 * DihedralGroup.r 1 ∧
    ∀ i j : Fin 6, f2Dot (d3Code.hx i) (d3Code.hz j) = false :=
  ⟨d3_nonabelian, d3Code.css_ortho⟩

/-! ## Section 5: Small-Set-Flip Decoding -/

/-- A candidate flip `f` strictly lowers the syndrome weight of `x`. -/
def improves {n m : Nat} (H : Fin m → F2Vec n) (x f : F2Vec n) : Bool :=
  decide (syndromeWeight H (f2Add x f) < syndromeWeight H x)

/-- One small-set-flip step: apply the first listed flip that strictly lowers the syndrome. -/
def ssfStep {n m : Nat} (H : Fin m → F2Vec n) (flips : List (F2Vec n)) (x : F2Vec n) :
    Option (F2Vec n) :=
  (flips.find? (improves H x)).map (f2Add x)

/-- Iterated small-set-flip decoding with `k` rounds of fuel. -/
def ssfDecode {n m : Nat} (H : Fin m → F2Vec n) (flips : List (F2Vec n)) :
    Nat → F2Vec n → F2Vec n
  | 0, x => x
  | k + 1, x =>
      match ssfStep H flips x with
      | none => x
      | some y => ssfDecode H flips k y

/-- Every successful step strictly lowers the syndrome weight. -/
theorem ssfStep_decreases {n m : Nat} (H : Fin m → F2Vec n) (flips : List (F2Vec n))
    {x y : F2Vec n} (h : ssfStep H flips x = some y) :
    syndromeWeight H y < syndromeWeight H x := by
  unfold ssfStep at h
  cases hf : flips.find? (improves H x) with
  | none => rw [hf] at h; cases h
  | some f =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have := List.find?_some hf
      simpa [improves] using this

/-- **Monotonicity (`ssfDecode_syndrome_le`):** decoding never increases the syndrome weight. -/
theorem ssfDecode_syndrome_le {n m : Nat} (H : Fin m → F2Vec n) (flips : List (F2Vec n)) :
    ∀ (k : Nat) (x : F2Vec n), syndromeWeight H (ssfDecode H flips k x) ≤ syndromeWeight H x := by
  intro k
  induction k with
  | zero => intro x; exact Nat.le_refl _
  | succ k ih =>
      intro x
      simp only [ssfDecode]
      cases hs : ssfStep H flips x with
      | none => exact Nat.le_refl _
      | some y => exact Nat.le_trans (ih y) (Nat.le_of_lt (ssfStep_decreases H flips hs))

/-- **Termination at a Local Minimum (`ssfDecode_stuck`):** with at least `syndromeWeight H x`
rounds, the decoder halts at a word where no listed flip lowers the syndrome. -/
theorem ssfDecode_stuck {n m : Nat} (H : Fin m → F2Vec n) (flips : List (F2Vec n)) :
    ∀ (k : Nat) (x : F2Vec n), syndromeWeight H x ≤ k →
      ssfStep H flips (ssfDecode H flips k x) = none := by
  intro k
  induction k with
  | zero =>
      intro x hx
      simp only [ssfDecode]
      cases hs : ssfStep H flips x with
      | none => rfl
      | some y => exact absurd (ssfStep_decreases H flips hs) (by omega)
  | succ k ih =>
      intro x hx
      simp only [ssfDecode]
      cases hs : ssfStep H flips x with
      | none => simp only [hs]
      | some y =>
          have := ssfStep_decreases H flips hs
          exact ih y (by omega)

/-- Single-qubit flips `e_0, …, e_{n-1}`. -/
def unitFlips (n : Nat) : List (F2Vec n) :=
  (List.finRange n).map (f2Unit n)

set_option maxRecDepth 100000 in
/-- **Concrete Decoding (`d3_ssf_returns_to_codespace`):** greedy small-set-flip decoding with
single-qubit flips against the `Z`-checks of `d3Code` returns every single-qubit `X`-error `e_i` to
zero syndrome within two rounds. -/
theorem d3_ssf_returns_to_codespace :
    (List.finRange (6 + 6)).all (fun i =>
      syndromeWeight d3Code.hz (ssfDecode d3Code.hz (unitFlips (6 + 6)) 2 (f2Unit (6 + 6) i))
        == 0) = true := by
  decide

set_option maxRecDepth 100000 in
/-- **Why Expansion Is Needed (`d3_greedy_ssf_logical_failure`):** on the small code `d3Code`,
greedy decoding of the single error `e_1` reaches zero syndrome at a word outside the row space of
`H_X`, i.e. it applies a logical operator. The linear-time decoders of Dinur–Hsieh–Lin–Vidick rely
on the small-set expansion of the large square complexes, which such tiny instances lack. -/
theorem d3_greedy_ssf_logical_failure :
    (inKer d3Code.hz (ssfDecode d3Code.hz (unitFlips (6 + 6)) 2 (f2Unit (6 + 6) 1)) &&
      !inRowSpace d3Code.hx (ssfDecode d3Code.hz (unitFlips (6 + 6)) 2 (f2Unit (6 + 6) 1)))
      = true := by
  decide

/-! ## Section 6: `ABN '23` `NLTS` from Low-Energy Clustering, without `qLTC` or `qPCP` -/

/-- **Low-Energy Clustering (`LowEnergyClustering C κ η`):** soundness is required only for words
whose syndrome weight is at most `η · mZ`; this is the property of good `qLDPC` codes used by
Anshu–Breuckmann–Nirkhe, weaker than full local testability. -/
structure LowEnergyClustering {n mX mZ : Nat} (C : CSSCode n mX mZ) (κ η : Rat) where
  -- Soundness constant `κ > 0`.
  kappa_pos : 0 < κ
  -- Nonempty check matrix.
  mZ_pos : 0 < mZ
  -- Soundness restricted to low-syndrome words.
  sound_low : ∀ x : F2Vec n, (syndromeWeight C.hz x : Rat) ≤ η * (mZ : Rat) →
    ∃ c : F2Vec n, inKer C.hz c = true ∧
      (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ (syndromeWeight C.hz x : Rat) * (n : Rat)

/-- Full local testability implies low-energy clustering at every threshold. -/
theorem lowEnergyClustering_of_ltc {n mX mZ d : Nat} {C : CSSCode n mX mZ} {κ : Rat}
    (LTC : LocallyTestableCSS C κ d) (η : Rat) : LowEnergyClustering C κ η where
  kappa_pos := LTC.kappa_pos
  mZ_pos := LTC.mZ_pos
  sound_low := fun x _ => LTC.sound x

/-- Two-sided quantum local testability: soundness for both the `Z`-checks and the `X`-checks. -/
structure TwoSidedLocallyTestable {n mX mZ : Nat} (C : CSSCode n mX mZ) (κ : Rat) where
  -- `Z`-side soundness.
  zSide : LocallyTestableCSS C κ n
  -- Nonempty `X`-checks.
  mX_pos : 0 < mX
  -- `X`-side soundness.
  xSound : ∀ x : F2Vec n, ∃ c : F2Vec n, inKer C.hx c = true ∧
    (hammingDist x c : Rat) * κ * (mX : Rat) ≤ (syndromeWeight C.hx x : Rat) * (n : Rat)

/-- Two-sided quantum local testability implies low-energy clustering (so a `c³`-quantum LTC
would suffice, but the route below only needs the weaker clustering property). -/
theorem lowEnergyClustering_of_twoSided {n mX mZ : Nat} {C : CSSCode n mX mZ} {κ : Rat}
    (Q : TwoSidedLocallyTestable C κ) (η : Rat) : LowEnergyClustering C κ η :=
  lowEnergyClustering_of_ltc Q.zSide η

/-- **Scope guard: statement shape of the open `c³`-quantum-LTC conjecture.** There are `κ > 0`,
`w`, and `ρ > 0` such that arbitrarily long CSS codes exist with check weight `≤ w`, at least
`ρ n` logical qubits, and two-sided soundness `κ`. No theorem in this repository assumes it. -/
def C3QLTCStatement : Prop :=
  ∃ (κ ρ : Rat) (w : Nat), 0 < κ ∧ 0 < ρ ∧ ∀ n₀ : Nat, ∃ (n mX mZ : Nat) (C : CSSCode n mX mZ),
    n₀ ≤ n ∧ C.checkWeight ≤ w ∧
    ρ * (n : Rat) ≤ (n : Rat) - (f2Dim (List.ofFn C.hx) : Rat) - (f2Dim (List.ofFn C.hz) : Rat) ∧
    TwoSidedLocallyTestable C κ

/-- **Clustering from Low-Energy Clustering (`clusters_of_lowEnergyClustering`):** if the expected
normalized syndrome of `μ` is at most `ε` and `α ε ≤ η`, then the `α ε n / κ`-neighbourhood of the
code carries mass at least `1 - 1/α`. -/
theorem clusters_of_lowEnergyClustering {n mX mZ : Nat} {C : CSSCode n mX mZ} {κ η : Rat}
    (LEC : LowEnergyClustering C κ η) (μ : ProbF2 n) {ε α : Rat} (hε : 0 < ε) (hα : 0 < α)
    (hαη : α * ε ≤ η)
    (henergy : expectF2 μ (fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)) ≤ ε) :
    1 - 1 / α ≤ probEvent μ (codeNeighborhood C (α * ε * (n : Rat) / κ)) := by
  let g : F2Vec n → Rat := fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)
  let bad : Finset (F2Vec n) := Finset.univ.filter fun x => α * ε ≤ g x
  have hmZ : (0 : Rat) < (mZ : Rat) := by exact_mod_cast LEC.mZ_pos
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
    have hsyn_le : (syndromeWeight C.hz x : Rat) ≤ α * ε * (mZ : Rat) := by
      have hle : (syndromeWeight C.hz x : Rat) / (mZ : Rat) ≤ α * ε := le_of_lt hlt
      exact (div_le_iff₀ hmZ).mp hle
    have hlow : (syndromeWeight C.hz x : Rat) ≤ η * (mZ : Rat) :=
      le_trans hsyn_le (mul_le_mul_of_nonneg_right hαη (le_of_lt hmZ))
    obtain ⟨c, hcKer, hsound⟩ := LEC.sound_low x hlow
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, c, hcKer, ?_⟩
    have hmul : (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ α * ε * (mZ : Rat) * (n : Rat) :=
      le_trans hsound (mul_le_mul_of_nonneg_right hsyn_le (Nat.cast_nonneg n))
    have hdist_le : (hammingDist x c : Rat) * κ ≤ α * ε * (n : Rat) := by
      have hkm : (hammingDist x c : Rat) * κ * (mZ : Rat) ≤ (α * ε * (n : Rat)) * (mZ : Rat) := by
        linarith
      exact le_of_mul_le_mul_right hkm hmZ
    exact (le_div_iff₀ LEC.kappa_pos).mpr hdist_le
  have hmono : probEvent μ badᶜ ≤ probEvent μ (codeNeighborhood C (α * ε * (n : Rat) / κ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => μ.nonneg x
  rw [probEvent_compl] at hmono
  linarith

/-- The Hamming ball `B(c, r)` inside `𝔽₂^n`. -/
def hammingBall {n : Nat} (c : F2Vec n) (r : Nat) : Finset (F2Vec n) :=
  Finset.univ.filter fun x => hammingDist x c ≤ r

/-- Code neighbourhoods are monotone in the radius. -/
theorem codeNeighborhood_mono {n mX mZ : Nat} (C : CSSCode n mX mZ) {r s : Rat} (hrs : r ≤ s) :
    codeNeighborhood C r ⊆ codeNeighborhood C s := by
  intro x hx
  obtain ⟨_, c, hc, hle⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, c, hc, le_trans hle hrs⟩

/-- The ball around a codeword lies in the code neighbourhood of the same radius. -/
theorem hammingBall_subset_codeNeighborhood {n mX mZ : Nat} (C : CSSCode n mX mZ) {c : F2Vec n}
    (hc : inKer C.hz c = true) (r : Nat) : hammingBall c r ⊆ codeNeighborhood C (r : Rat) := by
  intro x hx
  have hle : hammingDist x c ≤ r := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, c, hc, by exact_mod_cast hle⟩

/-- **Two-Cluster Depth Bound against All Other Codewords (`nlts_two_cluster_depth_lb`):** if
distinct codewords of `C` are at distance `≥ d > 2 r` and `μ` respects a depth-`D`, `k`-local
lightcone graph, then for every codeword `c₁`, with `S₁ = B(c₁, r)` and `S₂` the rest of the
radius-`r` code neighbourhood, `4 μ(S₁) μ(S₂) (d - 2 r)² ≤ n k^{2D}`. -/
theorem nlts_two_cluster_depth_lb {n mX mZ D k d r : Nat} (C : CSSCode n mX mZ)
    (hdist : ∀ c₁ c₂ : F2Vec n, inKer C.hz c₁ = true → inKer C.hz c₂ = true → c₁ ≠ c₂ →
      d ≤ hammingDist c₁ c₂)
    (hr : 2 * r < d) (μ : ProbF2 n) (G : LightconeGraph n D k) (hL : RespectsLightcones μ G)
    (c₁ : F2Vec n) (hc₁ : inKer C.hz c₁ = true) :
    4 * probEvent μ (hammingBall c₁ r) *
        probEvent μ (codeNeighborhood C (r : Rat) \ hammingBall c₁ r) *
        ((d - 2 * r : Nat) : Rat) ^ 2 ≤
      (n : Rat) * ((k ^ (2 * D) : Nat) : Rat) := by
  let S₁ := hammingBall c₁ r
  let S₂ := codeNeighborhood C (r : Rat) \ hammingBall c₁ r
  have h1 : ∀ x ∈ S₁, (hammingDist c₁ x : Rat) ≤ (r : Rat) := fun x hx => by
    rw [hammingDist_comm]
    exact_mod_cast (Finset.mem_filter.mp hx).2
  have h2 : ∀ y ∈ S₂, ((d - r : Nat) : Rat) ≤ (hammingDist c₁ y : Rat) := fun y hy => by
    obtain ⟨hyN, hyB⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨_, c, hc, hle⟩ := Finset.mem_filter.mp hyN
    have hle' : hammingDist y c ≤ r := by exact_mod_cast hle
    have hne : c₁ ≠ c := by
      intro hcc
      subst hcc
      exact hyB (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle'⟩)
    have hd := hdist c₁ c hc₁ hc hne
    have htri := hammingDist_triangle c₁ y c
    have hge : d - r ≤ hammingDist c₁ y := by omega
    exact_mod_cast hge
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

/-- **`ABN '23` `NLTS` from Low-Energy Clustering (`abn23_nlts_from_clustering`):** let `C` have
low-energy clustering `(κ, η)` and distance `d > 2 r` between distinct codewords, and let `μ` be the
output distribution of a depth-`D`, `k`-local circuit (`RespectsLightcones μ G`) with expected
normalized syndrome `≤ ε`, where `α ε ≤ η` and `α ε n / κ ≤ r`. If the ball `B(c₁, r)` around some
codeword carries mass between `β` and `1 - 1/α - β`, then `4 β² (d - 2 r)² ≤ n k^{2D}`. No quantum
local testability or Quantum PCP hypothesis is used. -/
theorem abn23_nlts_from_clustering {n mX mZ D k d r : Nat} {C : CSSCode n mX mZ} {κ η : Rat}
    (LEC : LowEnergyClustering C κ η)
    (hdist : ∀ c₁ c₂ : F2Vec n, inKer C.hz c₁ = true → inKer C.hz c₂ = true → c₁ ≠ c₂ →
      d ≤ hammingDist c₁ c₂)
    (hr : 2 * r < d) (μ : ProbF2 n) (G : LightconeGraph n D k) (hL : RespectsLightcones μ G)
    {ε α β : Rat} (hε : 0 < ε) (hα : 0 < α) (hαη : α * ε ≤ η)
    (hrad : α * ε * (n : Rat) / κ ≤ (r : Rat))
    (henergy : expectF2 μ (fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)) ≤ ε)
    (c₁ : F2Vec n) (hc₁ : inKer C.hz c₁ = true) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ probEvent μ (hammingBall c₁ r))
    (hβ₂ : probEvent μ (hammingBall c₁ r) ≤ 1 - 1 / α - β) :
    4 * β ^ 2 * ((d - 2 * r : Nat) : Rat) ^ 2 ≤ (n : Rat) * ((k ^ (2 * D) : Nat) : Rat) := by
  have hclu := clusters_of_lowEnergyClustering LEC μ hε hα hαη henergy
  have hmono : probEvent μ (codeNeighborhood C (α * ε * (n : Rat) / κ)) ≤
      probEvent μ (codeNeighborhood C (r : Rat)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (codeNeighborhood_mono C hrad) fun x _ _ => μ.nonneg x
  have hsub := hammingBall_subset_codeNeighborhood C hc₁ r
  have hsd : probEvent μ (codeNeighborhood C (r : Rat) \ hammingBall c₁ r) +
      probEvent μ (hammingBall c₁ r) = probEvent μ (codeNeighborhood C (r : Rat)) :=
    Finset.sum_sdiff hsub
  have hp₂ : β ≤ probEvent μ (codeNeighborhood C (r : Rat) \ hammingBall c₁ r) := by linarith
  have hlb := nlts_two_cluster_depth_lb C hdist hr μ G hL c₁ hc₁
  have hprod : β * β ≤ probEvent μ (hammingBall c₁ r) *
      probEvent μ (codeNeighborhood C (r : Rat) \ hammingBall c₁ r) :=
    mul_le_mul hβ₁ hp₂ hβ (le_trans hβ hβ₁)
  have hsq : (0 : Rat) ≤ ((d - 2 * r : Nat) : Rat) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hprod (mul_nonneg (by norm_num : (0 : Rat) ≤ 4) hsq)
  nlinarith [hmul, hlb]

/-- **Logarithmic Depth from Clustering (`abn23_nlts_log2_depth_from_clustering`):** under the
hypotheses of `abn23_nlts_from_clustering`, if linear distance and constant cluster mass give
`n² ≤ C · 4 β² (d - 2 r)²`, then `Nat.log2 (n / C) ≤ 2 D (Nat.log2 k + 1)`, i.e. `D = Ω(log n)`,
via the live `abn23_nlts_linear_dist_log2_depth`. -/
theorem abn23_nlts_log2_depth_from_clustering {n mX mZ D k d r Cst : Nat}
    {C : CSSCode n mX mZ} {κ η : Rat} (LEC : LowEnergyClustering C κ η)
    (hdist : ∀ c₁ c₂ : F2Vec n, inKer C.hz c₁ = true → inKer C.hz c₂ = true → c₁ ≠ c₂ →
      d ≤ hammingDist c₁ c₂)
    (hr : 2 * r < d) (μ : ProbF2 n) (G : LightconeGraph n D k) (hL : RespectsLightcones μ G)
    {ε α β : Rat} (hε : 0 < ε) (hα : 0 < α) (hαη : α * ε ≤ η)
    (hrad : α * ε * (n : Rat) / κ ≤ (r : Rat))
    (henergy : expectF2 μ (fun x => (syndromeWeight C.hz x : Rat) / (mZ : Rat)) ≤ ε)
    (c₁ : F2Vec n) (hc₁ : inKer C.hz c₁ = true) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ probEvent μ (hammingBall c₁ r))
    (hβ₂ : probEvent μ (hammingBall c₁ r) ≤ 1 - 1 / α - β)
    (hCst : 0 < Cst) (hk : 1 ≤ k) (hn : 0 < n)
    (hlin : (n : Rat) * (n : Rat) ≤ (Cst : Rat) * (4 * β ^ 2 * ((d - 2 * r : Nat) : Rat) ^ 2)) :
    Nat.log2 (n / Cst) ≤ 2 * D * (Nat.log2 k + 1) := by
  have h := abn23_nlts_from_clustering LEC hdist hr μ G hL hε hα hαη hrad henergy c₁ hc₁ hβ hβ₁ hβ₂
  have hn' : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hC0 : (0 : Rat) ≤ (Cst : Rat) := Nat.cast_nonneg Cst
  have h2 : (n : Rat) * (n : Rat) ≤ (n : Rat) * ((Cst : Rat) * ((k ^ (2 * D) : Nat) : Rat)) := by
    have := mul_le_mul_of_nonneg_left h hC0
    nlinarith [this, hlin]
  have h3 : (n : Rat) ≤ (Cst : Rat) * ((k ^ (2 * D) : Nat) : Rat) := le_of_mul_le_mul_left h2 hn'
  have h4 : n ≤ Cst * k ^ (2 * D) := by exact_mod_cast h3
  exact abn23_nlts_linear_dist_log2_depth hCst hk h4

/-! ## Section 7: `GF(2)` Linear-Algebra Collapse -/

/-- Exchanging the roles of `X`- and `Z`-checks of a CSS code. -/
def cssSwapXZ {n mX mZ : Nat} (C : CSSCode n mX mZ) : CSSCode n mZ mX where
  hx := C.hz
  hz := C.hx
  css_ortho := fun i j => by rw [f2Dot_comm]; exact C.css_ortho j i
  checkWeight := C.checkWeight
  hx_ldpc := C.hz_ldpc
  hz_ldpc := C.hx_ldpc

/-- **Exact `X`-Kernel Cardinality via RREF (`css_xker_card_via_rref'`):** the companion of the
live `css_zker_card_via_rref`: `|ker H_X| = 2^(n - rank H_X)`. -/
theorem css_xker_card_via_rref' {n mX mZ : Nat} (C : CSSCode n mX mZ) :
    ((allF2Vecs n).filter (inKer C.hx)).length = 2 ^ (n - f2Dim (List.ofFn C.hx)) :=
  css_zker_card_via_rref (cssSwapXZ C)

/-- Words with identical syndromes differ by a kernel element: syndrome fibres are cosets. -/
theorem same_syndrome_diff_inKer {n m : Nat} (H : Fin m → F2Vec n) (x y : F2Vec n)
    (h : ∀ j, f2Dot (H j) x = f2Dot (H j) y) : inKer H (f2Add x y) = true := by
  rw [inKer_iff]
  intro j
  rw [f2Dot_add_right, h j]
  cases f2Dot (H j) y <;> rfl

/-- Row-operation count `m · n · (m + n)` of Gaussian elimination on an `m × n` system over `𝔽₂`. -/
def gaussianEliminationOps (m n : Nat) : Nat := m * n * (m + n)

/-- Gaussian elimination costs at most `(m + n)³` row operations. -/
theorem gaussianEliminationOps_le_cube (m n : Nat) : gaussianEliminationOps m n ≤ (m + n) ^ 3 := by
  unfold gaussianEliminationOps
  have h1 : m * n ≤ (m + n) * (m + n) :=
    Nat.mul_le_mul (Nat.le_add_right m n) (Nat.le_add_left n m)
  calc m * n * (m + n) ≤ (m + n) * (m + n) * (m + n) := Nat.mul_le_mul_right _ h1
    _ = (m + n) ^ 3 := by ring

/-- **`GF(2)` Collapse of CSS Constraint Systems (`css_gf2_linear_collapse`):** for every CSS code,
both kernels are linear subspaces of exact size `2^(n - rank)` computed by RREF, syndrome fibres
are cosets of the kernel, and elimination costs at most `(m + n)³` row operations. -/
theorem css_gf2_linear_collapse {n mX mZ : Nat} (C : CSSCode n mX mZ) :
    ((allF2Vecs n).filter (inKer C.hz)).length = 2 ^ (n - f2Dim (List.ofFn C.hz)) ∧
    ((allF2Vecs n).filter (inKer C.hx)).length = 2 ^ (n - f2Dim (List.ofFn C.hx)) ∧
    (∀ x y : F2Vec n, inKer C.hz x = true → inKer C.hz y = true →
      inKer C.hz (f2Add x y) = true) ∧
    (∀ x y : F2Vec n, (∀ j, f2Dot (C.hz j) x = f2Dot (C.hz j) y) →
      inKer C.hz (f2Add x y) = true) ∧
    gaussianEliminationOps mZ n ≤ (mZ + n) ^ 3 :=
  ⟨css_zker_card_via_rref C, css_xker_card_via_rref' C, fun _ _ hx hy => inKer_add C.hz hx hy,
    fun x y h => same_syndrome_diff_inKer C.hz x y h, gaussianEliminationOps_le_cube mZ n⟩

end PNP.QuantumTannerAndLiftedProductQLDPCCore
