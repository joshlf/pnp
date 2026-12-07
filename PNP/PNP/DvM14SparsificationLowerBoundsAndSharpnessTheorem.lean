/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DvM14OracleCommProtocolCore
import PNP.DvM14BlockPackingHittingSetAndSATCore

/-!
# Dell–van Melkebeek (2014) Sparsification Lower Bounds, Vertex Cover Kernelization, and Sharpness

This module assembles the flagship sparsification and kernelization lower bounds of
Holger Dell and Dieter van Melkebeek (2014), *"Satisfiability Allows No Nontrivial
Sparsification Unless the Polynomial-Time Hierarchy Collapses"*, *Journal of the ACM*
61(4):Art. 24 (`doi:10.1145/2629620`; conference version: *42nd ACM STOC '10*, pp. 251–260,
`doi:10.1145/1806689.1806725`), together with exact sharpness theorems and executable `decide`
witnesses.

## Main Results

1. **Pure-`ℕ` Exponent Domination (`dvm14_sub_d_beats_t`)**: For any integer `d ≥ 2`, precision
   denominator `q ≥ 1` (representing `ε = 1 / q`), constant `C ≥ 1`, and per-block multiplier
   `K ≥ 1`, setting `s ≥ 2 ^ q * (C * K ^ (q * d - 1) + 1)` guarantees that any cost `c`
   satisfying `c ^ q ≤ C * (K * s) ^ (q * d - 1)` obeys `c + 1 ≤ s ^ d`, yielding a
   polynomial-size `OR_{s^d}` oracle communication protocol with strictly fewer than `s ^ d` bits.
2. **Flagship Theorem 1 (`dvm14_dCNFSAT_no_nontrivial_protocol`,
   `dvm14_dCNFSAT_no_nontrivial_sparsification`)**: For every `d ≥ 3`, `q ≥ 1`, and `C ≥ 1`,
   if `d`-CNF-SAT admits an `O(n ^ (d - 1 / q))`-bit oracle communication protocol or
   sparsification (encoded in pure `ℕ` as `(cost N) ^ q ≤ C * N ^ (q * d - 1)` for `N ≥ 1`),
   then unconditionally `compLang threeCNFSATLang ∈ InNPPoly`, and under `NPHard threeCNFSATLang`
   (Cook–Levin for `WordProg`), `co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`.
3. **Flagship Theorem 2 (`dvm14_dHittingSet_no_nontrivial_protocol`,
   `dvm14_dHittingSet_and_vertexCover_no_nontrivial_kernel`,
   `dvm14_vertexCover_no_subquadratic_kernel`)**: For every `d ≥ 2`, `q ≥ 1`, and `C ≥ 1`,
   any `O(N ^ (d - 1 / q))`-bit oracle communication protocol or kernelization for `d`-Hitting Set
   — and in particular any `O(N ^ (2 - 1 / q))`-bit kernel for Vertex Cover (`d = 2`) —
   implies `compLang threeCNFSATLang ∈ InNPPoly` unconditionally and collapses
   `co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P` under `NPHard threeCNFSATLang`.
4. **Exact Sharpness Results**:
   - *Exponent `d` tightness*: Every valid `d`-CNF on `n` variables deduplicates to at most
     `(2 * n + 1) ^ d` clauses (`dCNF_dedup_card_le`), every uniform `d`-hypergraph on `N`
     vertices deduplicates to at most `N ^ d` edges (`dHypergraph_dedup_edges_le`), and
     `dCNFSATLang d` admits an explicit `((2 * n + 1) ^ d + 1)`-bit oracle communication protocol
     (`dCNFSAT_trivial_upper_bound_protocol`).
   - *Threshold `d = 2` vs `d ≥ 3`*: `2`-CNF-SAT belongs to `InP` via Krom's implication-graph
     characterization (`twoCNFSATLang_inP`) and therefore admits a `0`-bit oracle communication
     protocol (`twoCNFSATLang_zero_cost_protocol`), contrasting sharply with the `Ω(N ^ (2 - 1/q))`
     barrier for Vertex Cover (`dHSLang 2`).
   - *Threshold `c < t` vs `c = t`*: The product-set halving bound fails when `M = |S| ^ t`
     (`product_set_halving_sharp_at_exact_cardinality`), and `orLang L (fun _ => t)` admits an
     unconditional `(m * t + 1)`-bit oracle communication protocol (`orLang_full_slice_protocol`),
     which uses `t + 1` bits on `1`-bit slices (`1` bit per sub-instance plus `1` validity bit).
5. **Executable `decide` Witnesses**: Concrete `d = 2` Vertex Cover packing (both SAT and UNSAT),
   concrete `d = 3` `3`-CNF-SAT Tseitin packing, and concrete product-set transcript halving.
-/

namespace PNP.DvM14SparsificationLowerBoundsAndSharpnessTheorem

open PNP.DvM14OracleCommProtocolCore
open PNP.DvM14BlockPackingHittingSetAndSATCore

/-! ## Section 1: Pure-`ℕ` Sub-`d` Exponent Domination and Parameter Selection -/

/-- Elementary pure-`ℕ` inequality `(c + 1) ^ q ≤ 2 ^ q * (c ^ q + 1)` for all `c, q : Nat`. -/
theorem succ_pow_le_two_pow_mul (c q : Nat) :
    (c + 1) ^ q ≤ 2 ^ q * (c ^ q + 1) := by
  cases c with
  | zero =>
    simp only [Nat.zero_add, one_pow]
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have h2 : 1 ≤ 0 ^ q + 1 := Nat.le_add_left 1 (0 ^ q)
    calc
      1 = 1 * 1 := (one_mul 1).symm
      _ ≤ 2 ^ q * (0 ^ q + 1) := Nat.mul_le_mul h1 h2
  | succ k =>
    have hle : k + 1 + 1 ≤ 2 * (k + 1) := by omega
    have hpow : (k + 1 + 1) ^ q ≤ (2 * (k + 1)) ^ q := Nat.pow_le_pow_left hle q
    rw [Nat.mul_pow] at hpow
    calc
      (k + 1 + 1) ^ q ≤ 2 ^ q * (k + 1) ^ q := hpow
      _ ≤ 2 ^ q * ((k + 1) ^ q + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Pure-`ℕ` Exponent Domination Lemma (`dvm14_sub_d_beats_t`):
for any `d ≥ 2`, `q ≥ 1`, `C`, `K`, and any block parameter
`s ≥ 2 ^ q * (C * K ^ (q * d - 1) + 1)`, every cost `c` satisfying
`c ^ q ≤ C * (K * s) ^ (q * d - 1)` obeys `c + 1 ≤ s ^ d`. -/
theorem dvm14_sub_d_beats_t {d q C K s c : Nat}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hs : 2 ^ q * (C * K ^ (q * d - 1) + 1) ≤ s)
    (hc : c ^ q ≤ C * (K * s) ^ (q * d - 1)) :
    c + 1 ≤ s ^ d := by
  have hs_pos : 1 ≤ s := by
    have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have h1 : 1 ≤ C * K ^ (q * d - 1) + 1 := by omega
    have : 1 * 1 ≤ 2 ^ q * (C * K ^ (q * d - 1) + 1) := Nat.mul_le_mul h2q h1
    omega
  have hqd : 1 ≤ q * d := by nlinarith
  have hqd_eq : q * d = (q * d - 1) + 1 := by omega
  have hspow_pos : 1 ≤ s ^ (q * d - 1) := Nat.one_le_pow _ _ hs_pos
  have hKs : (K * s) ^ (q * d - 1) = K ^ (q * d - 1) * s ^ (q * d - 1) := Nat.mul_pow K s _
  have h1 : c ^ q + 1 ≤ (C * K ^ (q * d - 1) + 1) * s ^ (q * d - 1) := by
    rw [hKs] at hc
    have hstep : C * (K ^ (q * d - 1) * s ^ (q * d - 1)) + 1 ≤
        C * K ^ (q * d - 1) * s ^ (q * d - 1) + 1 * s ^ (q * d - 1) := by
      have : C * (K ^ (q * d - 1) * s ^ (q * d - 1)) =
          C * K ^ (q * d - 1) * s ^ (q * d - 1) := by ring
      omega
    rw [← Nat.add_mul] at hstep
    omega
  have hpow_le : (c + 1) ^ q ≤ (s ^ d) ^ q := by
    calc
      (c + 1) ^ q ≤ 2 ^ q * (c ^ q + 1) := succ_pow_le_two_pow_mul c q
      _ ≤ 2 ^ q * ((C * K ^ (q * d - 1) + 1) * s ^ (q * d - 1)) := Nat.mul_le_mul_left _ h1
      _ = (2 ^ q * (C * K ^ (q * d - 1) + 1)) * s ^ (q * d - 1) := by ring
      _ ≤ s * s ^ (q * d - 1) := Nat.mul_le_mul_right _ hs
      _ = s ^ ((q * d - 1) + 1) := (pow_succ' s (q * d - 1)).symm
      _ = s ^ (q * d) := by rw [← hqd_eq]
      _ = (s ^ d) ^ q := by rw [mul_comm q d, Nat.pow_mul]
  exact le_of_pow_le_pow_left_nat hq hpow_le

/-- Polynomial block-count parameter `sPoly` tailored to linear multiplier bound `K(m) ≤ A * (m + 1)`. -/
def dvm14BlockParamPoly (d q C A : Nat) : PolyBound :=
  ⟨2 ^ q * (C * A ^ (q * d - 1) + 1), q * d - 1⟩

/-- `dvm14BlockParamPoly` is everywhere at least `1`. -/
theorem dvm14BlockParamPoly_pos (d q C A m : Nat) :
    1 ≤ (dvm14BlockParamPoly d q C A).eval m := by
  unfold dvm14BlockParamPoly PolyBound.eval
  dsimp only
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
  have h2 : 1 ≤ C * A ^ (q * d - 1) + 1 := by omega
  have h3 : 1 ≤ 2 ^ q * (C * A ^ (q * d - 1) + 1) := by
    simpa using Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ (m + 1) ^ (q * d - 1) := Nat.one_le_pow _ _ (by omega)
  have h5 : 1 ≤ (2 ^ q * (C * A ^ (q * d - 1) + 1)) * (m + 1) ^ (q * d - 1) := by
    simpa using Nat.mul_le_mul h3 h4
  omega

/-- `dvm14BlockParamPoly d q C A` dominates `2 ^ q * (C * K ^ (q * d - 1) + 1)` whenever
`K ≤ A * (m + 1)`. -/
theorem dvm14BlockParamPoly_ge {d q C A K m : Nat} (hK : K ≤ A * (m + 1)) :
    2 ^ q * (C * K ^ (q * d - 1) + 1) ≤ (dvm14BlockParamPoly d q C A).eval m := by
  unfold dvm14BlockParamPoly PolyBound.eval
  dsimp only
  have hKpow : K ^ (q * d - 1) ≤ (A * (m + 1)) ^ (q * d - 1) := Nat.pow_le_pow_left hK _
  rw [Nat.mul_pow] at hKpow
  have hm1 : 1 ≤ (m + 1) ^ (q * d - 1) := Nat.one_le_pow _ _ (by omega)
  have hinner : C * K ^ (q * d - 1) + 1 ≤
      (C * A ^ (q * d - 1) + 1) * (m + 1) ^ (q * d - 1) := by
    have hmul : C * K ^ (q * d - 1) ≤ C * (A ^ (q * d - 1) * (m + 1) ^ (q * d - 1)) :=
      Nat.mul_le_mul_left C hKpow
    have hassoc : C * (A ^ (q * d - 1) * (m + 1) ^ (q * d - 1)) =
        C * A ^ (q * d - 1) * (m + 1) ^ (q * d - 1) := by ring
    rw [Nat.add_mul, one_mul]
    omega
  have hfull : 2 ^ q * (C * K ^ (q * d - 1) + 1) ≤
      (2 ^ q * (C * A ^ (q * d - 1) + 1)) * (m + 1) ^ (q * d - 1) := by
    calc
      2 ^ q * (C * K ^ (q * d - 1) + 1) ≤
          2 ^ q * ((C * A ^ (q * d - 1) + 1) * (m + 1) ^ (q * d - 1)) :=
        Nat.mul_le_mul_left _ hinner
      _ = (2 ^ q * (C * A ^ (q * d - 1) + 1)) * (m + 1) ^ (q * d - 1) := by ring
  omega

/-- Converts a `sizeFn` bound `(sizeFn N) ^ q ≤ C * N ^ (q * d - 1)` for `N ≥ 1` into a `+ 1`
protocol cost bound `(sizeFn N + 1) ^ q ≤ (2 ^ q * (C + 1)) * N ^ (q * d - 1)`. -/
theorem sparsify_bound_add_one {d q C N sz : Nat} (hN : 1 ≤ N)
    (hsz : sz ^ q ≤ C * N ^ (q * d - 1)) :
    (sz + 1) ^ q ≤ (2 ^ q * (C + 1)) * N ^ (q * d - 1) := by
  have hNpow : 1 ≤ N ^ (q * d - 1) := Nat.one_le_pow _ _ hN
  calc
    (sz + 1) ^ q ≤ 2 ^ q * (sz ^ q + 1) := succ_pow_le_two_pow_mul sz q
    _ ≤ 2 ^ q * (C * N ^ (q * d - 1) + 1 * N ^ (q * d - 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (2 ^ q * (C + 1)) * N ^ (q * d - 1) := by ring

/-! ## Section 2: Flagship Lower Bound Theorem 1 — `d`-CNF-SAT (`∀ d ≥ 3`) -/

/-- Unconditional Dell–van Melkebeek (2014) protocol lower bound for `d`-CNF-SAT (`∀ d ≥ 3`):
if `dCNFSATLang d` admits an oracle communication protocol whose bit-cost depends on the variable
count `N = dCNFVarCount w` and satisfies `(costFn N) ^ q ≤ C * N ^ (q * d - 1)` for all `N ≥ 1`,
then `compLang threeCNFSATLang ∈ InNPPoly`. -/
theorem dvm14_dCNFSAT_protocol_implies_coNP_in_NPPoly {d q C : Nat}
    (hd : 3 ≤ d) (hq : 1 ≤ q)
    {costFn : Nat → Nat}
    (P : OracleCommProtocol (dCNFSATLang d) (fun w => costFn (dCNFVarCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (costFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    InNPPoly (compLang threeCNFSATLang) := by
  let A := 2 * (d + 5)
  let sPoly := dvm14BlockParamPoly d q C A
  have hs_pos : ∀ m : Nat, 1 ≤ sPoly.eval m := fun m => dvm14BlockParamPoly_pos d q C A m
  have hspec := dCNFSATPackProg_spec hd sPoly hs_pos
  let Q := P.pullback (dCNFSATPackProg d sPoly) hspec.1
  let tFn : Nat → Nat := fun m => (sPoly.eval m) ^ d
  have ht_pos : ∀ m : Nat, 1 ≤ tFn m := fun m => Nat.one_le_pow d _ (hs_pos m)
  have ht_le : ∀ m : Nat, tFn m ≤ (sPoly.pow d).eval m := fun m => sPoly.le_pow d m
  have hcost : ∀ (m : Nat) (xs : List Word),
      xs.length = tFn m → (∀ y ∈ xs, y.length = m) →
      costFn (dCNFVarCount ((dCNFSATPackProg d sPoly).eval
        (pairWord (unary m) (encodeWordList xs)))) + 1 ≤ tFn m := by
    intro m xs hlen hm
    rw [hspec.2 m xs hlen hm]
    set s := sPoly.eval m
    set K := 2 * (2 * (m + 1) + 3 * (m + 1) + (d - 2))
    have hN_eq : satPackVarCount d s (m + 1) (m + 1) = K * s := by
      unfold satPackVarCount packMainVerts
      dsimp only [K]
      ring
    have hK_pos : 1 ≤ K := by dsimp only [K]; omega
    have hK_le : K ≤ A * (m + 1) := by
      dsimp only [K, A]
      have hd2 : d - 2 + 2 = d := by omega
      have h1 : 2 * (m + 1) + 3 * (m + 1) + (d - 2) ≤ (d + 5) * (m + 1) := by nlinarith
      calc
        2 * (2 * (m + 1) + 3 * (m + 1) + (d - 2)) ≤ 2 * ((d + 5) * (m + 1)) :=
          Nat.mul_le_mul_left 2 h1
        _ = 2 * (d + 5) * (m + 1) := by ring
    have hs_ge : 2 ^ q * (C * K ^ (q * d - 1) + 1) ≤ s := dvm14BlockParamPoly_ge hK_le
    have hN_pos : 1 ≤ K * s := by
      simpa using Nat.mul_le_mul hK_pos (hs_pos m)
    rw [hN_eq]
    exact dvm14_sub_d_beats_t (by omega) hq hs_ge (hsub (K * s) hN_pos)
  have hcost_unif : ∀ (m : Nat) (xs₁ xs₂ : List Word),
      xs₁.length = tFn m → xs₂.length = tFn m →
      (∀ y ∈ xs₁, y.length = m) → (∀ y ∈ xs₂, y.length = m) →
      costFn (dCNFVarCount ((dCNFSATPackProg d sPoly).eval
          (pairWord (unary m) (encodeWordList xs₁)))) =
        costFn (dCNFVarCount ((dCNFSATPackProg d sPoly).eval
          (pairWord (unary m) (encodeWordList xs₂)))) := by
    intro m xs₁ xs₂ h1 h2 hm1 hm2
    rw [hspec.2 m xs₁ h1 hm1, hspec.2 m xs₂ h2 hm2]
  exact dvm14_or_protocol_implies_coNP_in_NPPoly Q (sPoly.pow d) ht_pos ht_le hcost hcost_unif

/-- Flagship Theorem 1 (Protocol Form — Dell & van Melkebeek 2014, `doi:10.1145/2629620`):
for every integer `d ≥ 3` and every rational exponent gap `1 / q` (`q ≥ 1`), assuming Cook–Levin
`NP`-hardness of `threeCNFSATLang`, if `d`-CNF-SAT admits an `O(n ^ (d - 1 / q))`-bit oracle
communication protocol then `co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_dCNFSAT_no_nontrivial_protocol {d q C : Nat}
    (hd : 3 ≤ d) (hq : 1 ≤ q)
    (hHard : NPHard threeCNFSATLang)
    {costFn : Nat → Nat}
    (P : OracleCommProtocol (dCNFSATLang d) (fun w => costFn (dCNFVarCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (costFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  have hCompl := dvm14_dCNFSAT_protocol_implies_coNP_in_NPPoly hd hq P hsub
  have hCoNP := coNP_subset_inNPPoly_of_npHard_compl hHard hCompl
  have hPH := dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3 hCoNP
  exact ⟨hCoNP, hPH.1, hPH.2⟩

/-- Flagship Theorem 1 (Sparsification / Kernelization Form — Dell & van Melkebeek 2014):
for every `d ≥ 3`, `q ≥ 1`, and ANY target language `L'`, if `d`-CNF-SAT admits an
`O(n ^ (d - 1 / q))`-bit polynomial-time sparsification into `L'`, then unconditionally
`compLang threeCNFSATLang ∈ InNPPoly`, and under `NPHard threeCNFSATLang`,
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_dCNFSAT_no_nontrivial_sparsification {d q C : Nat}
    (hd : 3 ≤ d) (hq : 1 ≤ q)
    (hHard : NPHard threeCNFSATLang)
    {L' : Lang} {sizeFn : Nat → Nat}
    (S : Sparsifies (dCNFSATLang d) L' (fun w => sizeFn (dCNFVarCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    InNPPoly (compLang threeCNFSATLang) ∧
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  let P := sparsifies_to_protocol S
  have hsub' : ∀ N : Nat, 1 ≤ N → (sizeFn N + 1) ^ q ≤ (2 ^ q * (C + 1)) * N ^ (q * d - 1) :=
    fun N hN => sparsify_bound_add_one hN (hsub N hN)
  have hCompl := dvm14_dCNFSAT_protocol_implies_coNP_in_NPPoly hd hq P hsub'
  have hCoNP := coNP_subset_inNPPoly_of_npHard_compl hHard hCompl
  have hPH := dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3 hCoNP
  exact ⟨hCompl, hCoNP, hPH.1, hPH.2⟩

/-! ## Section 3: Flagship Lower Bound Theorem 2 — `d`-Hitting Set (`∀ d ≥ 2`) & Vertex Cover -/

/-- Unconditional Dell–van Melkebeek (2014) protocol lower bound for `d`-Hitting Set (`∀ d ≥ 2`,
including Vertex Cover at `d = 2`): if `dHSLang d` admits an oracle communication protocol whose
bit-cost depends on the vertex count `N = dHSVertCount w` and satisfies
`(costFn N) ^ q ≤ C * N ^ (q * d - 1)` for all `N ≥ 1`, then
`compLang threeCNFSATLang ∈ InNPPoly`. -/
theorem dvm14_dHittingSet_protocol_implies_coNP_in_NPPoly {d q C : Nat}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    {costFn : Nat → Nat}
    (P : OracleCommProtocol (dHSLang d) (fun w => costFn (dHSVertCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (costFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    InNPPoly (compLang threeCNFSATLang) := by
  let A := (d - 1) * (d + 5)
  let sPoly := dvm14BlockParamPoly d q C A
  have hs_pos : ∀ m : Nat, 1 ≤ sPoly.eval m := fun m => dvm14BlockParamPoly_pos d q C A m
  have hspec := dHSPackProg_spec hd sPoly hs_pos
  let Q := P.pullback (dHSPackProg d sPoly) hspec.1
  let tFn : Nat → Nat := fun m => (sPoly.eval m) ^ d
  have ht_pos : ∀ m : Nat, 1 ≤ tFn m := fun m => Nat.one_le_pow d _ (hs_pos m)
  have ht_le : ∀ m : Nat, tFn m ≤ (sPoly.pow d).eval m := fun m => sPoly.le_pow d m
  have hcost : ∀ (m : Nat) (xs : List Word),
      xs.length = tFn m → (∀ y ∈ xs, y.length = m) →
      costFn (dHSVertCount ((dHSPackProg d sPoly).eval
        (pairWord (unary m) (encodeWordList xs)))) + 1 ≤ tFn m := by
    intro m xs hlen hm
    rw [hspec.2 m xs hlen hm]
    set s := sPoly.eval m
    set K := (d - 1) * (2 * (m + 1) + 3 * (m + 1) + (d - 2))
    have hN_eq : hsPackVertCount d s (m + 1) (m + 1) = K * s := by
      unfold hsPackVertCount packMainVerts
      dsimp only [K]
      ring
    have hK_pos : 1 ≤ K := by
      dsimp only [K]
      have h1 : 1 ≤ d - 1 := by omega
      have h2 : 1 ≤ 2 * (m + 1) + 3 * (m + 1) + (d - 2) := by omega
      simpa using Nat.mul_le_mul h1 h2
    have hK_le : K ≤ A * (m + 1) := by
      dsimp only [K, A]
      have hd2 : d - 2 + 2 = d := by omega
      have h1 : 2 * (m + 1) + 3 * (m + 1) + (d - 2) ≤ (d + 5) * (m + 1) := by nlinarith
      calc
        (d - 1) * (2 * (m + 1) + 3 * (m + 1) + (d - 2)) ≤ (d - 1) * ((d + 5) * (m + 1)) :=
          Nat.mul_le_mul_left (d - 1) h1
        _ = (d - 1) * (d + 5) * (m + 1) := by ring
    have hs_ge : 2 ^ q * (C * K ^ (q * d - 1) + 1) ≤ s := dvm14BlockParamPoly_ge hK_le
    have hN_pos : 1 ≤ K * s := by
      simpa using Nat.mul_le_mul hK_pos (hs_pos m)
    rw [hN_eq]
    exact dvm14_sub_d_beats_t hd hq hs_ge (hsub (K * s) hN_pos)
  have hcost_unif : ∀ (m : Nat) (xs₁ xs₂ : List Word),
      xs₁.length = tFn m → xs₂.length = tFn m →
      (∀ y ∈ xs₁, y.length = m) → (∀ y ∈ xs₂, y.length = m) →
      costFn (dHSVertCount ((dHSPackProg d sPoly).eval
          (pairWord (unary m) (encodeWordList xs₁)))) =
        costFn (dHSVertCount ((dHSPackProg d sPoly).eval
          (pairWord (unary m) (encodeWordList xs₂)))) := by
    intro m xs₁ xs₂ h1 h2 hm1 hm2
    rw [hspec.2 m xs₁ h1 hm1, hspec.2 m xs₂ h2 hm2]
  exact dvm14_or_protocol_implies_coNP_in_NPPoly Q (sPoly.pow d) ht_pos ht_le hcost hcost_unif

/-- Flagship Theorem 2 (Protocol Form — Dell & van Melkebeek 2014):
for every `d ≥ 2` and `q ≥ 1`, assuming `NPHard threeCNFSATLang`, any `O(N ^ (d - 1 / q))`-bit
oracle communication protocol for `d`-Hitting Set collapses `co-NP ⊆ NP/poly` and
`PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_dHittingSet_no_nontrivial_protocol {d q C : Nat}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hHard : NPHard threeCNFSATLang)
    {costFn : Nat → Nat}
    (P : OracleCommProtocol (dHSLang d) (fun w => costFn (dHSVertCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (costFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  have hCompl := dvm14_dHittingSet_protocol_implies_coNP_in_NPPoly hd hq P hsub
  have hCoNP := coNP_subset_inNPPoly_of_npHard_compl hHard hCompl
  have hPH := dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3 hCoNP
  exact ⟨hCoNP, hPH.1, hPH.2⟩

/-- Flagship Theorem 2 (Kernelization / Sparsification Form — Dell & van Melkebeek 2014):
for every `d ≥ 2`, `q ≥ 1`, and ANY target language `L'`, if `d`-Hitting Set admits an
`O(N ^ (d - 1 / q))`-bit polynomial-time kernelization or sparsification into `L'`, then
unconditionally `compLang threeCNFSATLang ∈ InNPPoly`, and under `NPHard threeCNFSATLang`,
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_dHittingSet_and_vertexCover_no_nontrivial_kernel {d q C : Nat}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hHard : NPHard threeCNFSATLang)
    {L' : Lang} {sizeFn : Nat → Nat}
    (S : Sparsifies (dHSLang d) L' (fun w => sizeFn (dHSVertCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    InNPPoly (compLang threeCNFSATLang) ∧
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  let P := sparsifies_to_protocol S
  have hsub' : ∀ N : Nat, 1 ≤ N → (sizeFn N + 1) ^ q ≤ (2 ^ q * (C + 1)) * N ^ (q * d - 1) :=
    fun N hN => sparsify_bound_add_one hN (hsub N hN)
  have hCompl := dvm14_dHittingSet_protocol_implies_coNP_in_NPPoly hd hq P hsub'
  have hCoNP := coNP_subset_inNPPoly_of_npHard_compl hHard hCompl
  have hPH := dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3 hCoNP
  exact ⟨hCompl, hCoNP, hPH.1, hPH.2⟩

/-- Vertex Cover (`2`-Hitting Set) as the exact `d = 2` specialization of `dHSLang`. -/
abbrev vertexCoverLang : Lang := dHSLang 2

/-- Vertex Cover Kernelization Barrier (Dell & van Melkebeek 2014, Corollary at `d = 2`):
for every `q ≥ 1` (`ε = 1 / q`) and `C ≥ 1`, if Vertex Cover admits an `O(N ^ (2 - 1 / q))`-bit
kernelization or sparsification into ANY target language `L'`, then unconditionally
`compLang threeCNFSATLang ∈ InNPPoly`, and under `NPHard threeCNFSATLang`,
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_vertexCover_no_subquadratic_kernel {q C : Nat}
    (hq : 1 ≤ q) (hHard : NPHard threeCNFSATLang)
    {L' : Lang} {sizeFn : Nat → Nat}
    (S : Sparsifies vertexCoverLang L' (fun w => sizeFn (dHSVertCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (2 * q - 1)) :
    InNPPoly (compLang threeCNFSATLang) ∧
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  have hsub' : ∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * 2 - 1) := by
    intro N hN
    rw [mul_comm q 2]
    exact hsub N hN
  exact dvm14_dHittingSet_and_vertexCover_no_nontrivial_kernel (d := 2) (le_refl 2) hq hHard S hsub'

/-! ## Section 4: Exact Sharpness Theorems

We establish three sharpness results matching every parameter boundary of the lower bounds:
1. **Exponent `d` tightness**: Deduplication bounds `≤ (2 * n + 1) ^ d` for `d`-CNF-SAT and
   `≤ N ^ d` for `d`-Hitting Set, plus an explicit `((2 * n + 1) ^ d + 1)`-bit oracle
   communication protocol for `dCNFSATLang d`.
2. **Arity threshold `d = 2` vs `d ≥ 3`**: `2`-CNF-SAT lies in `InP` (Krom's theorem) and hence
   admits a `0`-bit protocol, sharply separating `dCNFSATLang 2` from `vertexCoverLang = dHSLang 2`.
3. **Bit-budget threshold `c < t` vs `c = t`**: The product-set covering halving property fails
   at `M = |S| ^ t`, and `orLang L (fun _ => t)` admits an unconditional `(m * t + 1)`-bit oracle
   communication protocol (`t + 1` bits on `1`-bit slices).
-/

/-! ### Section 4A: Trivial `O(n ^ d)` Upper Bound Sharpness -/

/-- Canonical padded width-`d` literal signature of a clause over `n` variables, encoded as a
`Fin d`-indexed tuple of optional literals `Option (Fin n × Bool)` (`2 * n + 1` choices per slot). -/
def dClauseSig (d n : Nat) (c : Clause) : Fin d → Option (Fin n × Bool) :=
  fun i =>
    match c[i.val]? with
    | none => none
    | some l => if h : l.var < n then some (⟨l.var, h⟩, l.neg) else none

/-- Exact cardinality of the `d`-clause signature space: `(2 * n + 1) ^ d`. -/
theorem card_dClauseSig_space (d n : Nat) :
    Fintype.card (Fin d → Option (Fin n × Bool)) = (2 * n + 1) ^ d := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Two valid clauses over `n` variables with the same `dClauseSig d n` are identically equal. -/
theorem dClauseSig_injective_on_valid {d n : Nat} {c₁ c₂ : Clause}
    (hc₁ : c₁.length ≤ d ∧ ∀ l ∈ c₁, l.var < n)
    (hc₂ : c₂.length ≤ d ∧ ∀ l ∈ c₂, l.var < n)
    (hsig : dClauseSig d n c₁ = dClauseSig d n c₂) :
    c₁ = c₂ := by
  have hget : ∀ i : Nat, c₁[i]? = c₂[i]? := by
    intro i
    by_cases hi : i < d
    · have h := congrFun hsig ⟨i, hi⟩
      unfold dClauseSig at h
      cases h1 : c₁[i]? with
      | none =>
        cases h2 : c₂[i]? with
        | none => rfl
        | some l₂ =>
          have hv₂ : l₂.var < n := hc₂.2 l₂ (List.mem_of_getElem? h2)
          simp [h1, h2, hv₂] at h
      | some l₁ =>
        have hv₁ : l₁.var < n := hc₁.2 l₁ (List.mem_of_getElem? h1)
        cases h2 : c₂[i]? with
        | none => simp [h1, h2, hv₁] at h
        | some l₂ =>
          have hv₂ : l₂.var < n := hc₂.2 l₂ (List.mem_of_getElem? h2)
          simp only [h1, h2, hv₁, hv₂, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
            Fin.mk.injEq] at h
          cases l₁; cases l₂
          simp only [Option.some.injEq, Lit.mk.injEq]
          exact h
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  apply List.ext_getElem?
  exact hget

/-- Sharpness 1A (`d`-CNF deduplication bound): every valid `DCNF d` on `n` variables is
semantically equivalent (preserving both `Valid` and exact evaluation under every assignment `α`)
to a deduplicated `DCNF d` having at most `(2 * n + 1) ^ d` clauses. -/
theorem dCNF_dedup_card_le {d : Nat} (φ : DCNF d) (hval : φ.Valid) :
    ∃ φ' : DCNF d,
      φ'.numVars = φ.numVars ∧
      φ'.Valid ∧
      (∀ α : Nat → Bool, φ'.eval α = φ.eval α) ∧
      φ'.clauses.length ≤ (2 * φ.numVars + 1) ^ d := by
  let φ' : DCNF d := ⟨φ.numVars, φ.clauses.dedup⟩
  refine ⟨φ', rfl, ?_, ?_, ?_⟩
  · intro c hc
    exact hval c (List.mem_dedup.mp hc)
  · intro α
    rw [Bool.eq_iff_iff, DCNF.eval_eq_true_iff, DCNF.eval_eq_true_iff]
    constructor
    · intro h c hc; exact h c (List.mem_dedup.mpr hc)
    · intro h c hc; exact h c (List.mem_dedup.mp hc)
  · have hnodup : φ'.clauses.Nodup := List.nodup_dedup φ.clauses
    have hfin : φ'.clauses.toFinset.card = φ'.clauses.length := List.toFinset_card_of_nodup hnodup
    have hinj : Set.InjOn (dClauseSig d φ.numVars) (φ'.clauses.toFinset : Set Clause) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hm₁ : c₁ ∈ φ.clauses := List.mem_dedup.mp (List.mem_toFinset.mp hc₁)
      have hm₂ : c₂ ∈ φ.clauses := List.mem_dedup.mp (List.mem_toFinset.mp hc₂)
      exact dClauseSig_injective_on_valid (hval c₁ hm₁) (hval c₂ hm₂) heq
    calc
      φ'.clauses.length = φ'.clauses.toFinset.card := hfin.symm
      _ = (φ'.clauses.toFinset.image (dClauseSig d φ.numVars)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin d → Option (Fin φ.numVars × Bool)) := Finset.card_le_univ _
      _ = (2 * φ.numVars + 1) ^ d := card_dClauseSig_space d φ.numVars

/-- Sharpness 1B (`d`-Hitting Set deduplication bound): every uniform `DHypergraph d` on `N`
vertices is hitting-set equivalent (for every budget `B`) to a uniform `DHypergraph d` having at
most `N ^ d` edges. -/
theorem dHypergraph_dedup_edges_le {d : Nat} (H : DHypergraph d) (hunif : H.Uniform) :
    ∃ H' : DHypergraph d,
      H'.numVerts = H.numVerts ∧
      H'.Uniform ∧
      (∀ B : Nat, HasHittingSet H' B ↔ HasHittingSet H B) ∧
      H'.edges.length ≤ H.numVerts ^ d := by
  let H' : DHypergraph d := ⟨H.numVerts, H.edges.dedup⟩
  refine ⟨H', rfl, ?_, ?_, ?_⟩
  · intro e he; exact hunif e (List.mem_dedup.mp he)
  · intro B
    constructor
    · rintro ⟨S, hSc, hSsub, hShits⟩
      exact ⟨S, hSc, hSsub, fun e he => hShits e (List.mem_dedup.mpr he)⟩
    · rintro ⟨S, hSc, hSsub, hShits⟩
      exact ⟨S, hSc, hSsub, fun e he => hShits e (List.mem_dedup.mp he)⟩
  · by_cases hN0 : H.numVerts = 0
    · cases he : H'.edges with
      | nil => simp
      | cons e tl =>
        have hmem : e ∈ H.edges :=
          List.mem_dedup.mp (by change e ∈ H'.edges; rw [he]; simp)
        have hlen := (hunif e hmem).1
        cases d with
        | zero =>
          have hnil : e = [] := List.eq_nil_of_length_eq_zero hlen
          have htl_nil : tl = [] := by
            cases tl with
            | nil => rfl
            | cons e₂ tl₂ =>
              have hnodup : (e :: e₂ :: tl₂).Nodup := by rw [← he]; exact List.nodup_dedup _
              have hmem₂ : e₂ ∈ H.edges :=
                List.mem_dedup.mp (by change e₂ ∈ H'.edges; rw [he]; simp)
              have hnil₂ : e₂ = [] := List.eq_nil_of_length_eq_zero (hunif e₂ hmem₂).1
              subst hnil; subst hnil₂
              simp at hnodup
          simp [htl_nil]
        | succ d' =>
          have hpos : 0 < e.length := by omega
          have hlt := (hunif e hmem).2 (e[0]'hpos) (List.getElem_mem hpos)
          omega
    · have hNpos : 0 < H.numVerts := by omega
      let sig : List Nat → (Fin d → Fin H.numVerts) := fun e i =>
        if h : e.getD i.val 0 < H.numVerts then ⟨e.getD i.val 0, h⟩ else ⟨0, hNpos⟩
      have hnodup : H'.edges.Nodup := List.nodup_dedup H.edges
      have hfin : H'.edges.toFinset.card = H'.edges.length := List.toFinset_card_of_nodup hnodup
      have hinj : Set.InjOn sig (H'.edges.toFinset : Set (List Nat)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hu₁ := hunif e₁ (List.mem_dedup.mp (List.mem_toFinset.mp he₁))
        have hu₂ := hunif e₂ (List.mem_dedup.mp (List.mem_toFinset.mp he₂))
        apply List.ext_getElem (by omega)
        intro i hi₁ hi₂
        have hi_d : i < d := by omega
        have h := congrFun heq ⟨i, hi_d⟩
        have hg₁ : e₁.getD i 0 = e₁[i]'hi₁ := by simp [List.getD_eq_getElem?_getD, hi₁]
        have hg₂ : e₂.getD i 0 = e₂[i]'hi₂ := by simp [List.getD_eq_getElem?_getD, hi₂]
        have hv₁ : e₁.getD i 0 < H.numVerts := by rw [hg₁]; exact hu₁.2 _ (List.getElem_mem hi₁)
        have hv₂ : e₂.getD i 0 < H.numVerts := by rw [hg₂]; exact hu₂.2 _ (List.getElem_mem hi₂)
        simp only [sig, hv₁, hv₂, ↓reduceDIte, Fin.mk.injEq] at h
        omega
      calc
        H'.edges.length = H'.edges.toFinset.card := hfin.symm
        _ = (H'.edges.toFinset.image sig).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin d → Fin H.numVerts) := Finset.card_le_univ _
        _ = H.numVerts ^ d := by simp

/-- Encodes a single `Lit` as a code in `1 .. 2 * n` (used for fixed-width clause signatures). -/
def litCode (l : Lit) : Nat :=
  2 * l.var + (if l.neg then 1 else 0) + 1

/-- Decodes a nonzero `litCode` back to a `Lit`. -/
def decodeLitCode (code : Nat) : Lit :=
  ⟨(code - 1) / 2, decide ((code - 1) % 2 = 1)⟩

/-- `decodeLitCode (litCode l) = l`. -/
@[simp] theorem decodeLitCode_litCode (l : Lit) : decodeLitCode (litCode l) = l := by
  cases l with
  | mk v neg =>
    unfold decodeLitCode litCode
    cases neg
    · simp
    · simp; omega

/-- `litCode l < 2 * n + 1` whenever `l.var < n`. -/
theorem litCode_lt {l : Lit} {n : Nat} (hv : l.var < n) : litCode l < 2 * n + 1 := by
  unfold litCode; cases l.neg <;> simp <;> omega

/-- Encodes a clause `c` as a length-`d` list of natural codes in `[0, 2 * n]`:
`0` marks unused positions `i ≥ c.length`, and `litCode (c[i])` marks literal positions. -/
def clauseCodeTuple (d : Nat) (c : Clause) : List Nat :=
  (List.range d).map fun i =>
    match c[i]? with
    | none => 0
    | some l => litCode l

/-- Decodes a length-`d` natural-code tuple back to a `Clause` by dropping `0` padding entries. -/
def decodeClauseCodeTuple (t : List Nat) : Clause :=
  t.filterMap fun code => if code = 0 then none else some (decodeLitCode code)

/-- `decodeClauseCodeTuple (clauseCodeTuple d c) = c` for every clause of width `≤ d`. -/
theorem decodeClauseCodeTuple_clauseCodeTuple {d : Nat} {c : Clause} (hlen : c.length ≤ d) :
    decodeClauseCodeTuple (clauseCodeTuple d c) = c := by
  unfold decodeClauseCodeTuple clauseCodeTuple
  rw [List.filterMap_map]
  have hsplit : List.range d = List.range c.length ++ (List.range (d - c.length)).map (c.length + ·) := by
    have h := @List.range_add c.length (d - c.length)
    rwa [Nat.add_sub_cancel' hlen] at h
  rw [hsplit, List.filterMap_append]
  set f : Nat → Option Lit :=
    (fun code => if code = 0 then none else some (decodeLitCode code)) ∘
      fun i => match c[i]? with | none => 0 | some l => litCode l
  have hright : ((List.range (d - c.length)).map (c.length + ·)).filterMap f = [] := by
    rw [List.filterMap_map]
    apply List.filterMap_eq_nil_iff.mpr
    intro j _
    simp only [f, Function.comp_apply, List.getElem?_eq_none (Nat.le_add_right c.length j),
      ↓reduceIte]
  rw [hright, List.append_nil]
  have hleft : (List.range c.length).filterMap f = (List.finRange c.length).map (fun i => c[i.val]'i.isLt) := by
    have hrg : List.range c.length = (List.finRange c.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    rw [hrg, List.filterMap_map]
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr]
    intro i _
    have hne : litCode (c[i.val]'i.isLt) ≠ 0 := by unfold litCode; omega
    simp only [f, Function.comp_apply, List.getElem?_eq_getElem i.isLt, hne, ↓reduceIte,
      decodeLitCode_litCode]
  rw [hleft]
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂; simp

/-- Every valid clause of width `≤ d` over `n` variables maps into `lexTuples d (2 * n + 1)`. -/
theorem clauseCodeTuple_mem_lexTuples {d n : Nat} {c : Clause}
    (hvars : ∀ l ∈ c, l.var < n) :
    clauseCodeTuple d c ∈ lexTuples d (2 * n + 1) := by
  rw [mem_lexTuples_iff]
  refine ⟨by simp [clauseCodeTuple], ?_⟩
  intro x hx
  simp only [clauseCodeTuple, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, _, rfl⟩
  cases h : c[i]? with
  | none => dsimp only; omega
  | some l => exact litCode_lt (hvars l (List.mem_of_getElem? h))

/-- `WordProg` combinator testing whether any element of list `listP` satisfies predicate `predP`
(which receives `pairWord orig elem`). -/
def anyListProg (listP predP : WordProg) : WordProg :=
  let filtBody : WordProg := .ite predP (.consList (.const []) (.const [])) (.const [])
  .lenLt (.const []) (.lenList (.comp (.flatMapList filtBody) (.pair .id listP)))

/-- Exact semantics of `anyListProg`. -/
theorem accepts_anyListProg (listP predP : WordProg) (w : Word) :
    (anyListProg listP predP).accepts w = true ↔
      ∃ x ∈ decodeWordList (listP.eval w), predP.accepts (pairWord w x) = true := by
  have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
  unfold anyListProg WordProg.accepts
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
    List.length_nil, unary_length, wordToBool_singleton, decide_eq_true_eq, Nat.pos_iff_ne_zero,
    ne_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  push Not
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases h : wordToBool (predP.eval (pairWord w x)) <;> simp [hdec_nil]

/-- `WordProg` combinator testing whether every element of `listP` satisfies `predP`
(receiving `pairWord orig elem`). -/
def allListProg (listP predP : WordProg) : WordProg :=
  (anyListProg listP predP.notB).notB

/-- Exact semantics of `allListProg`. -/
theorem accepts_allListProg (listP predP : WordProg) (w : Word) :
    (allListProg listP predP).accepts w = true ↔
      ∀ x ∈ decodeWordList (listP.eval w), predP.accepts (pairWord w x) = true := by
  unfold allListProg
  rw [WordProg.accepts_notB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, accepts_anyListProg]
  push Not
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [WordProg.accepts_notB]
  cases predP.accepts (pairWord w x) <;> simp

/-- `WordProg` deciding whether `(decodeDCNF d w).Valid` holds on input `w`. -/
def dCNFValidProg (d : Nat) : WordProg :=
  let litOk : WordProg :=
    .lenLt (.comp .fst .snd) (.comp .fst (.comp .fst .fst))
  let clauseOk : WordProg :=
    (WordProg.lenLt (.lenList .snd) (.const (unary (d + 1)))).andB (allListProg .snd litOk)
  allListProg .snd clauseOk

/-- Exact semantics of `dCNFValidProg`. -/
theorem accepts_dCNFValidProg (d : Nat) (w : Word) :
    (dCNFValidProg d).accepts w = true ↔ (decodeDCNF d w).Valid := by
  unfold dCNFValidProg DCNF.Valid decodeDCNF
  rw [accepts_allListProg]
  simp only [WordProg.eval, List.mem_map]
  constructor
  · rintro h c ⟨cw, hcw, hce⟩
    subst hce
    have h1 := h cw hcw
    rw [WordProg.accepts_andB, Bool.and_eq_true] at h1
    refine ⟨?_, ?_⟩
    · have hlt := h1.1
      simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, unary_length,
        wordToBool_singleton, decide_eq_true_eq] at hlt
      simp only [List.length_map]
      omega
    · intro l hl
      obtain ⟨lw, hlw, rfl⟩ := List.mem_map.mp hl
      have hall := (accepts_allListProg _ _ _).mp h1.2 lw (by simpa [WordProg.eval] using hlw)
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, decide_eq_true_eq] at hall
      exact hall
  · intro h cw hcw
    have hc := h ((decodeWordList cw).map decodeLit) ⟨cw, hcw, rfl⟩
    rw [WordProg.accepts_andB, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, unary_length,
        wordToBool_singleton, decide_eq_true_eq]
      have hlen := hc.1
      simp only [List.length_map] at hlen
      omega
    · rw [accepts_allListProg]
      intro lw hlw
      simp only [WordProg.eval, sndWord_pairWord] at hlw
      have hv := hc.2 (decodeLit lw) (List.mem_map.mpr ⟨lw, hlw, rfl⟩)
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, decide_eq_true_eq, decodeLit] at hv ⊢
      exact hv

/-- `WordProg` computing `encodeWordList ((clauseCodeTuple d cl).map unary)` from encoded clause
word `cw` (`decodeWordList cw` = encoded literals). -/
def clauseCodeTupleProg (d : Nat) : WordProg :=
  let posBody : WordProg :=
    let cw := WordProg.fst
    let i := WordProg.snd
    let lw := WordProg.nthList i cw
    let code := WordProg.addLen
      (.addLen (.mulLen (.const (unary 2)) (.comp .fst lw))
        (.ite (.comp .snd lw) (.const [true]) (.const [])))
      (.const [true])
    .ite (.lenLt i (.lenList cw)) code (.const [])
  .comp (.mapList posBody) (.pair .id (.rangeList (.const (unary d))))

/-- Exact evaluation of `clauseCodeTupleProg`. -/
theorem eval_clauseCodeTupleProg (d : Nat) (cw : Word) :
    (clauseCodeTupleProg d).eval cw =
      encodeWordList ((clauseCodeTuple d ((decodeWordList cw).map decodeLit)).map unary) := by
  unfold clauseCodeTupleProg clauseCodeTuple
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    decodeWordList_encodeWordList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, unary_length, wordToBool_singleton, decide_eq_true_eq,
    List.getElem?_map]
  by_cases hi : i < (decodeWordList cw).length
  · simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.map_some, litCode, decodeLit,
      List.getD_eq_getElem?_getD, Option.getD_some, List.length_singleton]
    cases wordToBool (sndWord ((decodeWordList cw)[i]'hi)) <;> simp
  · have hge : (decodeWordList cw).length ≤ i := by omega
    simp only [hi, ↓reduceIte, List.getElem?_eq_none hge, Option.map_none]
    rfl

/-- Strict monotonicity of `n ↦ (2 * n + 1) ^ d + 1` for `d ≥ 1`. -/
theorem sigBudget_injective {d n₁ n₂ : Nat} (hd : 1 ≤ d)
    (heq : (2 * n₁ + 1) ^ d + 1 = (2 * n₂ + 1) ^ d + 1) :
    n₁ = n₂ := by
  have h1 : (2 * n₁ + 1) ^ d = (2 * n₂ + 1) ^ d := by omega
  have hle₁ : 2 * n₁ + 1 ≤ 2 * n₂ + 1 := le_of_pow_le_pow_left_nat hd (le_of_eq h1)
  have hle₂ : 2 * n₂ + 1 ≤ 2 * n₁ + 1 := le_of_pow_le_pow_left_nat hd (le_of_eq h1.symm)
  omega

/-- Sharpness 1C (Exact `O(n ^ d)` Protocol Upper Bound): for every `d ≥ 1`, `dCNFSATLang d`
admits a concrete clocked `OracleCommProtocol` sending exactly `(2 * dCNFVarCount w + 1) ^ d + 1`
bits (round `0` sends validity, and rounds `1 .. (2 * n + 1) ^ d` send the characteristic vector
of present clauses), proving the exponent `d` in `dvm14_dCNFSAT_no_nontrivial_protocol` is exact. -/
noncomputable def dCNFSAT_trivial_upper_bound_protocol {d : Nat} (hd : 1 ≤ d) :
    OracleCommProtocol (dCNFSATLang d) (fun w => (2 * dCNFVarCount w + 1) ^ d + 1) :=
  let wP : WordProg := .fst
  let rP : WordProg := .lenList .snd
  let nP : WordProg := .comp .fst wP
  let domSizeP : WordProg := .addLen (.mulLen (.const (unary 2)) nP) (.const [true])
  let sigsP : WordProg := .comp (lexTuplesProg d) domSizeP
  let sigAtP : WordProg := .nthList (.subLen rP (.const [true])) sigsP
  let hasClauseP : WordProg :=
    anyListProg (.comp .snd wP)
      (.eqW (.comp (clauseCodeTupleProg d) .snd) (.comp sigAtP .fst))
  let qP : WordProg := .ite (.eqW rP (.const [])) (.comp (dCNFValidProg d) wP) hasClauseP
  let dP : WordProg := .comp .snd (.comp .fst .snd)
  let ora : Word → Word := fun qRev =>
    [by
      classical
      exact decide (∃ n : Nat,
        qRev.length = (2 * n + 1) ^ d + 1 ∧
        let qFwd := qRev.reverse
        qFwd.getD 0 false = true ∧
        let clauses : List Clause :=
          ((List.range ((2 * n + 1) ^ d)).filter (fun i => qFwd.getD (i + 1) false)).map
            (fun i => decodeClauseCodeTuple ((lexTuples d (2 * n + 1)).getD i []))
        (⟨n, clauses⟩ : DCNF d).sat)]
  { ansBound := PolyBound.const 1
    queryProg := qP
    decideProg := dP
    tQuery := Classical.choose qP.exists_clock
    tDecide := Classical.choose dP.exists_clock
    clocked_query := Classical.choose_spec qP.exists_clock
    clocked_decide := Classical.choose_spec dP.exists_clock
    oracle := ora
    oracle_len := fun _ => by simp [ora, PolyBound.const, PolyBound.eval]
    correct := by
      intro w
      set n := dCNFVarCount w
      set M := (2 * n + 1) ^ d
      let bitFn : Nat → Bool := fun r =>
        if r = 0 then (dCNFValidProg d).accepts w
        else decide (∃ cw ∈ decodeWordList (sndWord w),
          encodeWordList ((clauseCodeTuple d ((decodeWordList cw).map decodeLit)).map unary) =
            ((lexTuples d (2 * n + 1)).map (fun t => encodeWordList (t.map unary))).getD (r - 1) [])
      have hqBit : ∀ r : Nat, ∀ hist : Word,
          (decodeWordList hist).length = r →
          qP.accepts (pairWord w hist) = bitFn r := by
        intro r hist hr
        unfold qP
        by_cases hr0 : r = 0
        · subst hr0
          have hnil : unary 0 = [] := rfl
          simp only [rP, wP, WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
            hr, hnil, decide_true, wordToBool_singleton, ↓reduceIte, bitFn]
        · have hne : unary r ≠ [] := fun h => hr0 (by simpa using congrArg List.length h)
          have hite : qP.accepts (pairWord w hist) = hasClauseP.accepts (pairWord w hist) := by
            simp only [qP, rP, WordProg.accepts, WordProg.eval, sndWord_pairWord, hr, hne,
              decide_false, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
          rw [hite]
          simp only [bitFn, hr0, ↓reduceIte]
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          unfold hasClauseP
          rw [accepts_anyListProg]
          simp only [wP, WordProg.eval, fstWord_pairWord]
          refine exists_congr fun cw => and_congr_right fun _ => ?_
          simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
            eval_clauseCodeTupleProg, sigAtP, sigsP, domSizeP, rP, nP, wP, hr, unary_length,
            List.length_singleton, eval_lexTuplesProg, wordToBool_singleton, decide_eq_true_eq,
            n, dCNFVarCount]
      have hstream : ∀ r : Nat,
          (runProtocolState qP ora w r).1 = ((List.range r).map bitFn).reverse := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [runProtocolState]
          have hlenHist : (decodeWordList (runProtocolState qP ora w r).2).length = r := by
            rw [runProtocolState_snd_eq, decodeWordList_encodeWordList, List.length_reverse,
              runProtocolEntries_length]
          rw [hqBit r _ hlenHist, ih, List.range_succ, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hfinal_dec :
          dP.accepts (pairWord w (runProtocolState qP ora w (M + 1)).2) = true ↔
            wordToBool (ora (runProtocolState qP ora w (M + 1)).1) = true := by
        simp only [dP, runProtocolState, WordProg.accepts, WordProg.eval, sndWord_pairWord,
          fstWord_pairWord]
      rw [hfinal_dec, hstream (M + 1)]
      simp only [ora, wordToBool_singleton, decide_eq_true_eq, List.length_reverse, List.length_map,
        List.length_range, List.reverse_reverse]
      constructor
      · rintro ⟨n', hlen', hv0, hsat'⟩
        have hn_eq : n = n' := sigBudget_injective hd hlen'
        subst hn_eq
        have hvalid : (decodeDCNF d w).Valid := by
          have hv0' : bitFn 0 = true := by
            simpa [List.getD_eq_getElem?_getD] using hv0
          exact (accepts_dCNFValidProg d w).mp hv0'
        refine ⟨hvalid, ?_⟩
        obtain ⟨α, hα⟩ := hsat'
        refine ⟨α, ?_⟩
        rw [DCNF.eval_eq_true_iff] at hα ⊢
        intro cl hcl
        obtain ⟨cw, hcw, rfl⟩ := List.mem_map.mp hcl
        have hcval := hvalid _ hcl
        have htup_mem : clauseCodeTuple d ((decodeWordList cw).map decodeLit) ∈
            lexTuples d (2 * n + 1) :=
          clauseCodeTuple_mem_lexTuples hcval.2
        set tup := clauseCodeTuple d ((decodeWordList cw).map decodeLit)
        set idx := (lexTuples d (2 * n + 1)).idxOf tup
        have hidx_lt : idx < M := by
          dsimp only [M]
          rw [← lexTuples_length d (2 * n + 1)]
          exact List.idxOf_lt_length_iff.mpr htup_mem
        have hget_tup : (lexTuples d (2 * n + 1)).getD idx [] = tup := by
          have hlt' : idx < (lexTuples d (2 * n + 1)).length := by
            rw [lexTuples_length]; exact hidx_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
          exact List.getElem_idxOf hlt'
        have hbit_true : bitFn (idx + 1) = true := by
          simp only [bitFn, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_eq_true_eq]
          refine ⟨cw, hcw, ?_⟩
          have hlt' : idx < (lexTuples d (2 * n + 1)).length := by
            rw [lexTuples_length]; exact hidx_lt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
          rw [List.getElem_idxOf hlt']
        have hmem_filt : ((decodeWordList cw).map decodeLit) ∈
            ((List.range M).filter (fun i => ((List.range (M + 1)).map bitFn).getD (i + 1) false)).map
              (fun i => decodeClauseCodeTuple ((lexTuples d (2 * n + 1)).getD i [])) := by
          rw [List.mem_map]
          refine ⟨idx, ?_, ?_⟩
          · rw [List.mem_filter]
            refine ⟨List.mem_range.mpr hidx_lt, ?_⟩
            have hlt1 : idx + 1 < M + 1 := by omega
            simpa [List.getD_eq_getElem?_getD, hlt1] using hbit_true
          · rw [hget_tup]
            exact decodeClauseCodeTuple_clauseCodeTuple hcval.1
        exact hα _ hmem_filt
      · rintro ⟨hvalid, α, hα⟩
        refine ⟨n, rfl, ?_, α, ?_⟩
        · have hv0' : bitFn 0 = true := (accepts_dCNFValidProg d w).mpr hvalid
          simpa [List.getD_eq_getElem?_getD] using hv0'
        · rw [DCNF.eval_eq_true_iff] at hα ⊢
          intro cl hcl
          rw [List.mem_map] at hcl
          rcases hcl with ⟨idx, hidx_mem, rfl⟩
          rw [List.mem_filter, List.mem_range] at hidx_mem
          rcases hidx_mem with ⟨hidx_lt, hbit⟩
          have hlt1 : idx + 1 < M + 1 := by omega
          have hbit' : bitFn (idx + 1) = true := by
            simpa [List.getD_eq_getElem?_getD, hlt1] using hbit
          simp only [bitFn, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            decide_eq_true_eq] at hbit'
          obtain ⟨cw, hcw, heq⟩ := hbit'
          have hlt' : idx < (lexTuples d (2 * n + 1)).length := by
            rw [lexTuples_length]; exact hidx_lt
          have hget_map :
              ((lexTuples d (2 * n + 1)).map (fun t => encodeWordList (t.map unary))).getD idx [] =
              encodeWordList (((lexTuples d (2 * n + 1)).getD idx []).map unary) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some]
          rw [hget_map] at heq
          have hlist_eq : ((clauseCodeTuple d ((decodeWordList cw).map decodeLit)).map unary) =
              ((lexTuples d (2 * n + 1)).getD idx []).map unary :=
            encodeWordList_injective heq
          have htup_eq : clauseCodeTuple d ((decodeWordList cw).map decodeLit) =
              (lexTuples d (2 * n + 1)).getD idx [] := by
            have hinj : Function.Injective unary := fun a b h => by
              simpa using congrArg List.length h
            exact List.map_injective_iff.mpr hinj hlist_eq
          have hcw_mem : (decodeWordList cw).map decodeLit ∈ (decodeDCNF d w).clauses :=
            List.mem_map.mpr ⟨cw, hcw, rfl⟩
          have hcw_len := (hvalid _ hcw_mem).1
          rw [← htup_eq, decodeClauseCodeTuple_clauseCodeTuple hcw_len]
          exact hα _ hcw_mem }

/-! ### Section 4B: `d = 2` vs `d ≥ 3` Sharpness (`2`-CNF-SAT in `InP` vs Vertex Cover) -/

/-- Literal node index `2 * v + (if neg then 1 else 0)` in `{0, ..., 2 * n - 1}`. -/
def litNode (l : Lit) : Nat :=
  2 * l.var + (if l.neg then 1 else 0)

/-- Complement of a literal node index (`2 * v ↔ 2 * v + 1`). -/
def flipNode (u : Nat) : Nat :=
  if u % 2 = 0 then u + 1 else u - 1

/-- `flipNode` is an involution on `Nat`. -/
@[simp] theorem flipNode_flipNode (u : Nat) : flipNode (flipNode u) = u := by
  unfold flipNode; split_ifs <;> omega

/-- `flipNode u < 2 * n` whenever `u < 2 * n`. -/
theorem flipNode_lt {u n : Nat} (h : u < 2 * n) : flipNode u < 2 * n := by
  unfold flipNode; split_ifs <;> omega

/-- Evaluates a literal node `u` under assignment `α : Nat → Bool`. -/
def nodeEval (α : Nat → Bool) (u : Nat) : Bool :=
  if u % 2 = 0 then α (u / 2) else !α (u / 2)

/-- `nodeEval α (litNode l) = l.eval α`. -/
@[simp] theorem nodeEval_litNode (α : Nat → Bool) (l : Lit) :
    nodeEval α (litNode l) = l.eval α := by
  cases l with
  | mk v neg =>
    unfold nodeEval litNode Lit.eval
    cases neg
    · simp
    · have hdiv : (2 * v + 1) / 2 = v := by omega
      simp [hdiv]

/-- `nodeEval α (flipNode u) = !nodeEval α u`. -/
@[simp] theorem nodeEval_flipNode (α : Nat → Bool) (u : Nat) :
    nodeEval α (flipNode u) = !nodeEval α u := by
  unfold nodeEval flipNode
  split_ifs with h1 h2
  · omega
  · have : (u + 1) / 2 = u / 2 := by omega
    rw [this]
  · have : (u - 1) / 2 = u / 2 := by omega
    rw [this]; simp
  · omega

/-- Directed implication edge `u → v` induced by a `2`-CNF clause list `cs` on `2 * n` nodes:
a unit clause `[l]` contributes `flipNode (litNode l) → litNode l`, and a binary clause
`[l₁, l₂]` contributes `flipNode (litNode l₁) → litNode l₂` and
`flipNode (litNode l₂) → litNode l₁`. -/
def twoSATEdge (cs : List Clause) (u v : Nat) : Bool :=
  cs.any fun c =>
    match c with
    | [l] => decide (u = flipNode (litNode l) ∧ v = litNode l)
    | [l₁, l₂] =>
      decide ((u = flipNode (litNode l₁) ∧ v = litNode l₂) ∨
              (u = flipNode (litNode l₂) ∧ v = litNode l₁))
    | _ => false

/-- Contrapositive (skew-symmetry) of `twoSATEdge`: `u → v` iff `flipNode v → flipNode u`. -/
theorem twoSATEdge_flip (cs : List Clause) (u v : Nat) :
    twoSATEdge cs (flipNode v) (flipNode u) = twoSATEdge cs u v := by
  unfold twoSATEdge
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  cases c with
  | nil => simp
  | cons l₁ tl =>
    cases tl with
    | nil =>
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have hu : u = flipNode (litNode l₁) := by rw [← flipNode_flipNode u, h2]
        have hv : v = litNode l₁ := by rw [← flipNode_flipNode v, h1, flipNode_flipNode]
        exact ⟨hu, hv⟩
      · rintro ⟨rfl, rfl⟩; simp
    | cons l₂ tl₂ =>
      cases tl₂ with
      | nil =>
        simp only [decide_eq_true_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · right
            exact ⟨by rw [← flipNode_flipNode u, h2],
                   by rw [← flipNode_flipNode v, h1, flipNode_flipNode]⟩
          · left
            exact ⟨by rw [← flipNode_flipNode u, h2],
                   by rw [← flipNode_flipNode v, h1, flipNode_flipNode]⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · right; simp
          · left; simp
      | cons _ _ => simp

/-- Every satisfying assignment preserves implication edges of `twoSATEdge`. -/
theorem twoSATEdge_sound {cs : List Clause} {α : Nat → Bool}
    (hsat : ∀ c ∈ cs, Clause.eval α c = true) {u v : Nat}
    (he : twoSATEdge cs u v = true) (hu : nodeEval α u = true) :
    nodeEval α v = true := by
  rw [twoSATEdge, List.any_eq_true] at he
  obtain ⟨c, hc, hce⟩ := he
  have hcl := hsat c hc
  cases c with
  | nil => simp at hce
  | cons l₁ tl =>
    cases tl with
    | nil =>
      simp only [decide_eq_true_eq] at hce
      rcases hce with ⟨rfl, rfl⟩
      simpa [Clause.eval] using hcl
    | cons l₂ tl₂ =>
      cases tl₂ with
      | nil =>
        simp only [decide_eq_true_eq] at hce
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hcl
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [nodeEval_flipNode, nodeEval_litNode, Bool.not_eq_true'] at hu
          rcases hcl with h1 | h2
          · rw [hu] at h1; cases h1
          · simpa using h2
        · simp only [nodeEval_flipNode, nodeEval_litNode, Bool.not_eq_true'] at hu
          rcases hcl with h1 | h2
          · simpa using h1
          · rw [hu] at h2; cases h2
      | cons _ _ => simp at hce

/-- `k`-step reachability in the `2`-SAT implication graph on `{0, ..., 2 * n - 1}` (as a
`List Bool` bitvector of length `2 * n`). -/
def twoSATStep (n : Nat) (cs : List Clause) (vec : Word) : Word :=
  (List.range (2 * n)).map fun v =>
    vec.getD v false || (List.range (2 * n)).any (fun u => vec.getD u false && twoSATEdge cs u v)

/-- `k`-fold iteration of `twoSATStep` starting from singleton `{s}`. -/
def twoSATReachVec (n : Nat) (cs : List Clause) (s : Nat) : Nat → Word
  | 0 => (List.range (2 * n)).map (fun v => decide (v = s))
  | k + 1 => twoSATStep n cs (twoSATReachVec n cs s k)

/-- Length of `twoSATReachVec n cs s k` is always `2 * n`. -/
theorem twoSATReachVec_length (n : Nat) (cs : List Clause) (s k : Nat) :
    (twoSATReachVec n cs s k).length = 2 * n := by
  cases k <;> simp [twoSATReachVec, twoSATStep]

/-- Inductive reachability predicate `TwoSATPath n cs u v`: directed walk within `{0, ..., 2*n-1}`. -/
inductive TwoSATPath (n : Nat) (cs : List Clause) : Nat → Nat → Prop where
  -- Zero-step reflexive path at any valid node `u < 2 * n`.
  | refl {u : Nat} (hu : u < 2 * n) : TwoSATPath n cs u u
  -- One-step extension along an implication edge `w → v` (`v < 2 * n`).
  | step {u w v : Nat} (hp : TwoSATPath n cs u w) (he : twoSATEdge cs w v = true)
      (hv : v < 2 * n) : TwoSATPath n cs u v

/-- Transitivity of `TwoSATPath`. -/
theorem TwoSATPath.trans {n : Nat} {cs : List Clause} {a b c : Nat}
    (h1 : TwoSATPath n cs a b) (h2 : TwoSATPath n cs b c) : TwoSATPath n cs a c := by
  induction h2 with
  | refl _ => exact h1
  | step _ he hv ih => exact TwoSATPath.step ih he hv

/-- Every endpoint of a `TwoSATPath` lies strictly below `2 * n`. -/
theorem TwoSATPath.right_lt {n : Nat} {cs : List Clause} {u v : Nat}
    (h : TwoSATPath n cs u v) : v < 2 * n := by
  cases h with
  | refl hu => exact hu
  | step _ _ hv => exact hv

/-- Skew-symmetry of `TwoSATPath`: `u →* v` implies `flipNode v →* flipNode u`. -/
theorem TwoSATPath.flip {n : Nat} {cs : List Clause} {u v : Nat}
    (h : TwoSATPath n cs u v) : TwoSATPath n cs (flipNode v) (flipNode u) := by
  induction h with
  | refl hu => exact TwoSATPath.refl (flipNode_lt hu)
  | @step w v' hp he hv ih =>
    have hw := hp.right_lt
    have he' : twoSATEdge cs (flipNode v') (flipNode w) = true := by
      rw [twoSATEdge_flip]; exact he
    exact (TwoSATPath.step (TwoSATPath.refl (flipNode_lt hv)) he' (flipNode_lt hw)).trans ih

/-- Every node reached by `twoSATReachVec` is `TwoSATPath`-reachable. -/
theorem twoSATReachVec_sound {n : Nat} {cs : List Clause} {s k v : Nat}
    (hs : s < 2 * n) (h : (twoSATReachVec n cs s k).getD v false = true) :
    TwoSATPath n cs s v := by
  induction k generalizing v with
  | zero =>
    by_cases hv : v < 2 * n
    · simp only [twoSATReachVec, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv, Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      subst h
      exact TwoSATPath.refl hs
    · have hlen : (twoSATReachVec n cs s 0).length = 2 * n := twoSATReachVec_length n cs s 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)] at h
      simp at h
  | succ k ih =>
    by_cases hv : v < 2 * n
    · simp only [twoSATReachVec, twoSATStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
      rcases h with hprev | ⟨u, _, hu, he⟩
      · exact ih hprev
      · exact TwoSATPath.step (ih hu) he hv
    · have hlen : (twoSATStep n cs (twoSATReachVec n cs s k)).length = 2 * n := by
        simp [twoSATStep]
      rw [twoSATReachVec, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hlen]; omega)] at h
      simp at h

/-- `twoSATReachVec` is monotone in step count `k`. -/
theorem twoSATReachVec_mono {n : Nat} {cs : List Clause} {s k v : Nat}
    (h : (twoSATReachVec n cs s k).getD v false = true) :
    (twoSATReachVec n cs s (k + 1)).getD v false = true := by
  by_cases hv : v < 2 * n
  · simp only [twoSATReachVec, twoSATStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true]
    exact Or.inl h
  · have hlen := twoSATReachVec_length n cs s k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)] at h
    simp at h

/-- Fixed-point saturation: after `2 * n` steps, `twoSATReachVec n cs s (2 * n)` is closed under
one more `twoSATStep` (hence captures exact `TwoSATPath` reachability!). -/
theorem twoSATReachVec_complete {n : Nat} {cs : List Clause} {s v : Nat}
    (h : TwoSATPath n cs s v) :
    (twoSATReachVec n cs s (2 * n)).getD v false = true := by
  -- First show that `twoSATReachVec` reaches a fixed point at some `k₀ ≤ 2 * n`.
  let countTrue : Nat → Nat := fun k =>
    ((Finset.range (2 * n)).filter (fun u => (twoSATReachVec n cs s k).getD u false = true)).card
  have hcount_le : ∀ k, countTrue k ≤ 2 * n := fun k =>
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hcount_mono : ∀ k, countTrue k ≤ countTrue (k + 1) := fun k => by
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, twoSATReachVec_mono hu.2⟩
  have hfixed : ∃ k ≤ 2 * n, ∀ u < 2 * n,
      (twoSATReachVec n cs s (k + 1)).getD u false = true →
      (twoSATReachVec n cs s k).getD u false = true := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ 2 * n, countTrue k < countTrue (k + 1) := by
      intro k hk
      obtain ⟨u, hu, h1, h0⟩ := hno k hk
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, twoSATReachVec_mono hx.2⟩
      · have hmem : u ∈ (Finset.range (2 * n)).filter
            (fun x => (twoSATReachVec n cs s (k + 1)).getD x false = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, h1⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact h0 hmem.2
    have hge : ∀ k ≤ 2 * n + 1, k ≤ countTrue k := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hbad := hge (2 * n + 1) (le_refl _)
    have htop := hcount_le (2 * n + 1)
    omega
  obtain ⟨k₀, hk₀, hclosed⟩ := hfixed
  have hmono_le : ∀ {k₁ k₂ u}, k₁ ≤ k₂ →
      (twoSATReachVec n cs s k₁).getD u false = true →
      (twoSATReachVec n cs s k₂).getD u false = true := by
    intro k₁ k₂ u hle
    induction hle with
    | refl => exact id
    | step _ ih => intro hx; exact twoSATReachVec_mono (ih hx)
  have hreach_k0 : ∀ w, TwoSATPath n cs s w → (twoSATReachVec n cs s k₀).getD w false = true := by
    intro w hw
    induction hw with
    | refl hu =>
      have h0 : (twoSATReachVec n cs s 0).getD s false = true := by
        simp [twoSATReachVec, List.getD_eq_getElem?_getD, hu]
      exact hmono_le (Nat.zero_le k₀) h0
    | step hp he hv ih =>
      apply hclosed _ hv
      have hw_lt := hp.right_lt
      simp only [twoSATReachVec, twoSATStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inr ⟨_, hw_lt, ih, he⟩
  exact hmono_le hk₀ (hreach_k0 v h)

/-- Krom's Theorem (1967): a valid `2`-CNF formula `φ` (with no empty clauses) is satisfiable
iff no variable `v < φ.numVars` has both `2 * v →* 2 * v + 1` and `2 * v + 1 →* 2 * v`. -/
theorem twoCNF_sat_iff_no_contradictory_cycle (φ : DCNF 2) (hval : φ.Valid) :
    φ.sat ↔
      ([] ∉ φ.clauses) ∧
      ∀ v < φ.numVars,
        ¬ (TwoSATPath φ.numVars φ.clauses (2 * v) (2 * v + 1) ∧
           TwoSATPath φ.numVars φ.clauses (2 * v + 1) (2 * v)) := by
  set n := φ.numVars
  set cs := φ.clauses
  constructor
  · rintro ⟨α, hα⟩
    rw [DCNF.eval_eq_true_iff] at hα
    refine ⟨fun hnil => by have h0 := hα [] hnil; simp [Clause.eval] at h0, ?_⟩
    intro v hv ⟨hp1, hp2⟩
    have hsound : ∀ {u w}, TwoSATPath n cs u w → nodeEval α u = true → nodeEval α w = true := by
      intro u w hp
      induction hp with
      | refl _ => exact id
      | step _ he _ ih => intro hu; exact twoSATEdge_sound hα he (ih hu)
    cases hαv : α v with
    | true =>
      have h1 : nodeEval α (2 * v) = true := by
        unfold nodeEval; simp [hαv]
      have h2 := hsound hp1 h1
      have hodd : (2 * v + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * v + 1) / 2 = v := by omega
      simp only [nodeEval, hodd, ↓reduceIte, hdiv, hαv, Bool.not_true] at h2
      cases h2
    | false =>
      have hodd : (2 * v + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * v + 1) / 2 = v := by omega
      have h1 : nodeEval α (2 * v + 1) = true := by
        simp only [nodeEval, hodd, ↓reduceIte, hdiv, hαv, Bool.not_false]
      have h2 := hsound hp2 h1
      simp only [nodeEval, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2),
        hαv] at h2
      cases h2
  · rintro ⟨hno_nil, hno_cyc⟩
    -- Greedy closed-set construction: extend a closed consistent set `T ⊆ range (2*n)` until
    -- every variable `v < n` has either `2*v ∈ T` or `2*v+1 ∈ T`.
    let IsGood (T : Finset Nat) : Prop :=
      (∀ u ∈ T, u < 2 * n) ∧
      (∀ u ∈ T, ∀ w, TwoSATPath n cs u w → w ∈ T) ∧
      (∀ u ∈ T, flipNode u ∉ T)
    have hstep : ∀ T : Finset Nat, IsGood T →
        (∃ v < n, 2 * v ∉ T ∧ 2 * v + 1 ∉ T) →
        ∃ T' : Finset Nat, IsGood T' ∧ T.card < T'.card := by
      intro T ⟨hTlt, hTclosed, hTcons⟩ ⟨v, hv, h0, h1⟩
      -- Pick a literal `ℓ₀ ∈ {2*v, 2*v+1}` that cannot reach its own complement.
      have hex_lit : ∃ ℓ₀ < 2 * n, ℓ₀ ∉ T ∧ flipNode ℓ₀ ∉ T ∧
          ¬ TwoSATPath n cs ℓ₀ (flipNode ℓ₀) := by
        by_cases hp : TwoSATPath n cs (2 * v) (2 * v + 1)
        · refine ⟨2 * v + 1, by omega, h1, ?_, ?_⟩
          · have hf : flipNode (2 * v + 1) = 2 * v := by unfold flipNode; split_ifs <;> omega
            rw [hf]; exact h0
          · have hf : flipNode (2 * v + 1) = 2 * v := by unfold flipNode; split_ifs <;> omega
            rw [hf]; exact fun hp' => hno_cyc v hv ⟨hp, hp'⟩
        · refine ⟨2 * v, by omega, h0, ?_, ?_⟩
          · have hf : flipNode (2 * v) = 2 * v + 1 := by unfold flipNode; split_ifs <;> omega
            rw [hf]; exact h1
          · have hf : flipNode (2 * v) = 2 * v + 1 := by unfold flipNode; split_ifs <;> omega
            rw [hf]; exact hp
      obtain ⟨ℓ₀, hℓ₀_lt, hℓ₀_not, hfl_not, hno_self⟩ := hex_lit
      classical
      let R : Finset Nat := (Finset.range (2 * n)).filter (fun w => TwoSATPath n cs ℓ₀ w)
      let T' : Finset Nat := T ∪ R
      refine ⟨T', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u hu
        rcases Finset.mem_union.mp hu with hT | hR
        · exact hTlt u hT
        · exact Finset.mem_range.mp (Finset.mem_filter.mp hR).1
      · intro u hu w hpw
        have hw_lt : w < 2 * n := by
          cases hpw with
          | refl h' => exact h'
          | step _ _ h' => exact h'
        rcases Finset.mem_union.mp hu with hT | hR
        · exact Finset.mem_union_left _ (hTclosed u hT w hpw)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt,
              (Finset.mem_filter.mp hR).2.trans hpw⟩)
      · intro u hu hfu
        rcases Finset.mem_union.mp hu with hT | hR
        · rcases Finset.mem_union.mp hfu with hfT | hfR
          · exact hTcons u hT hfT
          · have hp : TwoSATPath n cs ℓ₀ (flipNode u) := (Finset.mem_filter.mp hfR).2
            have hp' : TwoSATPath n cs u (flipNode ℓ₀) := by
              simpa only [flipNode_flipNode] using hp.flip
            exact hfl_not (hTclosed u hT _ hp')
        · rcases Finset.mem_union.mp hfu with hfT | hfR
          · have hp : TwoSATPath n cs ℓ₀ u := (Finset.mem_filter.mp hR).2
            have hp' : TwoSATPath n cs (flipNode u) (flipNode ℓ₀) := hp.flip
            exact hfl_not (hTclosed _ hfT _ hp')
          · have hp1 : TwoSATPath n cs ℓ₀ u := (Finset.mem_filter.mp hR).2
            have hp2 : TwoSATPath n cs ℓ₀ (flipNode u) := (Finset.mem_filter.mp hfR).2
            have hp2' : TwoSATPath n cs u (flipNode ℓ₀) := by
              simpa only [flipNode_flipNode] using hp2.flip
            exact hno_self (hp1.trans hp2')
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq => ?_⟩
        have hmem : ℓ₀ ∈ T' := Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ₀_lt, TwoSATPath.refl hℓ₀_lt⟩)
        rw [← heq] at hmem
        exact hℓ₀_not hmem
    -- Induct on `2 * n - T.card` to obtain a complete good set `T*`.
    have hcomplete : ∀ rem : Nat, ∀ T : Finset Nat, IsGood T → 2 * n - T.card ≤ rem →
        ∃ T' : Finset Nat, IsGood T' ∧ ∀ v < n, 2 * v ∈ T' ∨ 2 * v + 1 ∈ T' := by
      intro rem
      induction rem with
      | zero =>
        intro T hG hle
        refine ⟨T, hG, fun v hv => ?_⟩
        by_contra hnone
        push Not at hnone
        obtain ⟨T', hG', hlt⟩ := hstep T hG ⟨v, hv, hnone.1, hnone.2⟩
        have hT'_le : T'.card ≤ 2 * n := by
          have hsub : T' ⊆ Finset.range (2 * n) := fun u hu => Finset.mem_range.mpr (hG'.1 u hu)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        omega
      | succ rem ih =>
        intro T hG hle
        by_cases hall : ∀ v < n, 2 * v ∈ T ∨ 2 * v + 1 ∈ T
        · exact ⟨T, hG, hall⟩
        · push Not at hall
          obtain ⟨T', hG', hlt⟩ := hstep T hG hall
          exact ih T' hG' (by omega)
    have hgood0 : IsGood ∅ :=
      ⟨fun _ h => absurd h (by simp),
       fun _ h => absurd h (by simp),
       fun _ h => absurd h (by simp)⟩
    obtain ⟨T, ⟨_, hTclosed, hTcons⟩, hTtot⟩ := hcomplete (2 * n) ∅ hgood0 (by simp)
    classical
    let α : Nat → Bool := fun v => decide (2 * v ∈ T)
    refine ⟨α, ?_⟩
    rw [DCNF.eval_eq_true_iff]
    intro cl hcl
    have ⟨hcl_len, hcl_vars⟩ := hval cl hcl
    have hnode_in : ∀ l : Lit, l.var < n → (l.eval α = true ↔ litNode l ∈ T) := by
      intro l hv
      unfold Lit.eval litNode
      cases l.neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, α, decide_eq_true_eq]
      | true =>
        simp only [↓reduceIte, Bool.not_eq_true', α, decide_eq_false_iff_not]
        have hf : flipNode (2 * l.var) = 2 * l.var + 1 := by unfold flipNode; split_ifs <;> omega
        constructor
        · intro hnot
          rcases hTtot l.var hv with h0 | h1
          · exact False.elim (hnot h0)
          · exact h1
        · intro h1 h0
          exact hTcons (2 * l.var) h0 (by rw [hf]; exact h1)
    cases cl with
    | nil => exact False.elim (hno_nil hcl)
    | cons l₁ tl =>
      cases tl with
      | nil =>
        have hv₁ : l₁.var < n := hcl_vars l₁ (by simp)
        have hlt₁ : litNode l₁ < 2 * n := by unfold litNode; cases l₁.neg <;> simp <;> omega
        have he : twoSATEdge cs (flipNode (litNode l₁)) (litNode l₁) = true := by
          rw [twoSATEdge, List.any_eq_true]
          exact ⟨[l₁], hcl, by simp⟩
        have hmem₁ : litNode l₁ ∈ T := by
          by_contra hnot
          have hfl : flipNode (litNode l₁) ∈ T := by
            have h01 := hTtot l₁.var hv₁
            unfold litNode at hnot
            unfold flipNode litNode
            cases hneg : l₁.neg with
            | false =>
              simp only [hneg, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_mod_right] at hnot ⊢
              rcases h01 with h0 | h1
              · exact False.elim (hnot h0)
              · exact h1
            | true =>
              have hodd : (2 * l₁.var + 1) % 2 ≠ 0 := by omega
              simp only [hneg, ↓reduceIte, hodd, Nat.add_sub_cancel] at hnot ⊢
              rcases h01 with h0 | h1
              · exact h0
              · exact False.elim (hnot h1)
          have hreach := TwoSATPath.step (TwoSATPath.refl (flipNode_lt hlt₁)) he hlt₁
          exact hnot (hTclosed _ hfl _ hreach)
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
        exact (hnode_in l₁ hv₁).mpr hmem₁
      | cons l₂ tl₂ =>
        cases tl₂ with
        | nil =>
          have hv₁ : l₁.var < n := hcl_vars l₁ (by simp)
          have hv₂ : l₂.var < n := hcl_vars l₂ (by simp)
          have hlt₁ : litNode l₁ < 2 * n := by unfold litNode; cases l₁.neg <;> simp <;> omega
          have hlt₂ : litNode l₂ < 2 * n := by unfold litNode; cases l₂.neg <;> simp <;> omega
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
          rw [hnode_in l₁ hv₁, hnode_in l₂ hv₂]
          by_cases h1 : litNode l₁ ∈ T
          · exact Or.inl h1
          · right
            have hfl₁ : flipNode (litNode l₁) ∈ T := by
              have h01 := hTtot l₁.var hv₁
              unfold litNode at h1
              unfold flipNode litNode
              cases hneg : l₁.neg with
              | false =>
                simp only [hneg, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_mod_right] at h1 ⊢
                rcases h01 with h0 | h2
                · exact False.elim (h1 h0)
                · exact h2
              | true =>
                have hodd : (2 * l₁.var + 1) % 2 ≠ 0 := by omega
                simp only [hneg, ↓reduceIte, hodd, Nat.add_sub_cancel] at h1 ⊢
                rcases h01 with h0 | h2
                · exact h0
                · exact False.elim (h1 h2)
            have he : twoSATEdge cs (flipNode (litNode l₁)) (litNode l₂) = true := by
              rw [twoSATEdge, List.any_eq_true]
              exact ⟨[l₁, l₂], hcl, by simp⟩
            exact hTclosed _ hfl₁ _ (TwoSATPath.step (TwoSATPath.refl (flipNode_lt hlt₁)) he hlt₂)
        | cons _ _ => simp at hcl_len

/-- Generic `WordProg` bitvector builder: given `lenP` (yielding `unary L`) and `bitP` (receiving
`pairWord orig (unary i)` and emitting a 1-bit word `[f orig i]`), constructs the exact length-`L`
word `(List.range L).map (f orig)`. -/
def buildBitsProg (lenP bitP : WordProg) : WordProg :=
  let stepP : WordProg :=
    let orig := WordProg.fst
    let k := WordProg.comp .fst .snd
    let acc := WordProg.comp .snd .snd
    .app (.comp bitP (.pair orig k)) acc
  .iter lenP lenP (.const []) stepP

/-- Exact evaluation of `buildBitsProg`. -/
theorem eval_buildBitsProg (lenP bitP : WordProg) (orig : Word)
    (h1bit : ∀ i < (lenP.eval orig).length, (bitP.eval (pairWord orig (unary i))).length = 1) :
    (buildBitsProg lenP bitP).eval orig =
      (List.range (lenP.eval orig).length).map (fun i => bitP.accepts (pairWord orig (unary i))) := by
  set L := (lenP.eval orig).length
  let stepFn : Word → Word :=
    (WordProg.app (.comp bitP (.pair .fst (.comp .fst .snd))) (.comp .snd .snd)).eval
  have hinv : ∀ j ≤ L,
      iterEval stepFn orig L j
        ((List.range (L - j)).map (fun i => bitP.accepts (pairWord orig (unary (j + i))))) =
      (List.range L).map (fun i => bitP.accepts (pairWord orig (unary i))) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [iterEval, Nat.sub_zero, Nat.zero_add]
      exact List.take_of_length_le (by simp)
    | succ j ih =>
      intro hj
      have hj_lt : j < L := by omega
      have hlen1 := h1bit j hj_lt
      have hb_eq : bitP.eval (pairWord orig (unary j)) =
          [bitP.accepts (pairWord orig (unary j))] := by
        cases h : bitP.eval (pairWord orig (unary j)) with
        | nil => rw [h] at hlen1; simp at hlen1
        | cons b tl =>
          rw [h] at hlen1
          have htl : tl = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
          subst htl
          simp [WordProg.accepts, h]
      have hnext :
          stepFn (pairWord orig (pairWord (unary j)
            ((List.range (L - (j + 1))).map
              (fun i => bitP.accepts (pairWord orig (unary (j + 1 + i))))))) =
          (List.range (L - j)).map (fun i => bitP.accepts (pairWord orig (unary (j + i)))) := by
        simp only [stepFn, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hb_eq,
          List.singleton_append]
        have hsub : L - j = (L - (j + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _; simp only [Function.comp_apply]; congr 3; omega
      have hlen_le : ((List.range (L - j)).map
          (fun i => bitP.accepts (pairWord orig (unary (j + i))))).length ≤ L := by
        simp only [List.length_map, List.length_range]; omega
      simp only [iterEval, hnext, List.take_of_length_le hlen_le]
      exact ih (by omega)
  unfold buildBitsProg
  simp only [WordProg.eval]
  change iterEval stepFn orig L L [] = _
  simpa only [Nat.sub_self, List.range_zero, List.map_nil] using hinv L (le_refl L)

/-- `WordProg` computing `unary (litNode (decodeLit lw))` from encoded literal `lw`. -/
def litNodeProg (lwP : WordProg) : WordProg :=
  .addLen (.mulLen (.const (unary 2)) (.comp .fst lwP))
    (.ite (.comp .snd lwP) (.const [true]) (.const []))

/-- `WordProg` computing `unary (flipNode (decodeLit lw))` from encoded literal `lw`. -/
def flipLitNodeProg (lwP : WordProg) : WordProg :=
  .addLen (.mulLen (.const (unary 2)) (.comp .fst lwP))
    (.ite (.comp .snd lwP) (.const []) (.const [true]))

/-- Exact evaluation of `litNodeProg` and `flipLitNodeProg`. -/
private theorem eval_litNodeProg (p : WordProg) (lw : Word) :
    (litNodeProg p).eval lw = unary (litNode (decodeLit (p.eval lw))) ∧
    (flipLitNodeProg p).eval lw = unary (flipNode (litNode (decodeLit (p.eval lw)))) := by
  unfold litNodeProg flipLitNodeProg litNode flipNode decodeLit
  simp only [WordProg.eval, unary_length]
  rcases Bool.eq_false_or_eq_true (wordToBool (sndWord (p.eval lw))) with hb | hb
  · simp [hb]
  · simp [hb]

/-- `WordProg` deciding `twoSATEdge (decodeDCNF 2 w).clauses u v` on input
`pairWord w (pairWord (unary u) (unary v))`. -/
def twoSATEdgeProg : WordProg :=
  let wP : WordProg := .fst
  let uP : WordProg := .comp .fst .snd
  let vP : WordProg := .comp .snd .snd
  let clCheck : WordProg :=
    let orig := WordProg.fst
    let cw := WordProg.snd
    let u := WordProg.comp uP orig
    let v := WordProg.comp vP orig
    let l1 := WordProg.nthList (.const []) cw
    let l2 := WordProg.nthList (.const [true]) cw
    let unitMatch : WordProg :=
      (WordProg.eqW u (flipLitNodeProg l1)).andB (WordProg.eqW v (litNodeProg l1))
    let binMatch1 : WordProg :=
      (WordProg.eqW u (flipLitNodeProg l1)).andB (WordProg.eqW v (litNodeProg l2))
    let binMatch2 : WordProg :=
      (WordProg.eqW u (flipLitNodeProg l2)).andB (WordProg.eqW v (litNodeProg l1))
    .ite (.eqW (.lenList cw) (.const [true])) unitMatch
      (.ite (.eqW (.lenList cw) (.const (unary 2))) (binMatch1.orB binMatch2) (.const [false]))
  anyListProg (.comp .snd wP) clCheck

/-- Exact semantics of `twoSATEdgeProg`. -/
theorem accepts_twoSATEdgeProg (w : Word) (u v : Nat) :
    twoSATEdgeProg.accepts (pairWord w (pairWord (unary u) (unary v))) =
      twoSATEdge (decodeDCNF 2 w).clauses u v := by
  rw [Bool.eq_iff_iff]
  unfold twoSATEdgeProg twoSATEdge decodeDCNF
  rw [accepts_anyListProg, List.any_eq_true]
  simp only [WordProg.eval, fstWord_pairWord, List.mem_map]
  have hun_eq : ∀ a b : Nat, (unary a = unary b) ↔ a = b := fun a b =>
    ⟨fun h => by simpa using congrArg List.length h, fun h => h ▸ rfl⟩
  have heval_ln : ∀ (p : WordProg) (lw : Word),
      (litNodeProg p).eval lw = unary (litNode (decodeLit (p.eval lw))) :=
    fun p lw => (eval_litNodeProg p lw).1
  have heval_fln : ∀ (p : WordProg) (lw : Word),
      (flipLitNodeProg p).eval lw = unary (flipNode (litNode (decodeLit (p.eval lw)))) :=
    fun p lw => (eval_litNodeProg p lw).2
  constructor
  · rintro ⟨cw, hcw, hok⟩
    refine ⟨(decodeWordList cw).map decodeLit, ⟨cw, hcw, rfl⟩, ?_⟩
    cases hcwL : decodeWordList cw with
    | nil =>
      have hne1 : unary 0 ≠ [true] := by simp [unary]
      have hne2 : unary 0 ≠ unary 2 := by simp [unary]
      simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, hcwL,
        List.length_nil, hne1, hne2, decide_false, wordToBool_singleton, Bool.false_eq_true,
        ↓reduceIte] at hok
    | cons lw₁ tl =>
      cases tl with
      | nil =>
        have heq1 : unary 1 = [true] := rfl
        have hok' :
            ((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const []) .snd))).andB
              (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const []) .snd)))).accepts
              (pairWord (pairWord w (pairWord (unary u) (unary v))) cw) = true := by
          simpa only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hcwL,
            List.length_cons, List.length_nil, Nat.zero_add, heq1, decide_true,
            wordToBool_singleton, ↓reduceIte] using hok
        rw [WordProg.accepts_andB, Bool.and_eq_true] at hok'
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, heval_fln,
          heval_ln, hcwL, List.length_nil, List.getD_cons_zero, wordToBool_singleton,
          decide_eq_true_eq, hun_eq] at hok'
        simpa [List.map_cons, List.map_nil] using hok'
      | cons lw₂ tl₂ =>
        cases tl₂ with
        | nil =>
          have hne1 : unary 2 ≠ [true] := by simp [unary]
          have hok' :
              (((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const []) .snd))).andB
                (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const [true]) .snd)))).orB
               ((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const [true]) .snd))).andB
                (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const []) .snd))))).accepts
                (pairWord (pairWord w (pairWord (unary u) (unary v))) cw) = true := by
            simpa only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hcwL,
              List.length_cons, List.length_nil, Nat.zero_add, hne1, decide_false, decide_true,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte] using hok
          rw [WordProg.accepts_orB, WordProg.accepts_andB, WordProg.accepts_andB] at hok'
          simp only [Bool.or_eq_true, Bool.and_eq_true, WordProg.accepts, WordProg.eval,
            fstWord_pairWord, sndWord_pairWord, heval_fln, heval_ln, hcwL, List.length_nil,
            List.length_singleton, List.getD_cons_zero, List.getD_cons_succ, wordToBool_singleton,
            decide_eq_true_eq, hun_eq] at hok'
          simpa [List.map_cons, List.map_nil] using hok'
        | cons lw₃ tl₃ =>
          have hne1 : unary (tl₃.length + 3) ≠ [true] := fun h => by
            have := congrArg List.length h; simp at this
          have hne2 : unary (tl₃.length + 3) ≠ unary 2 := fun h => by
            have := congrArg List.length h; simp at this
          simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, hcwL,
            List.length_cons, hne1, hne2, decide_false, wordToBool_singleton, Bool.false_eq_true,
            ↓reduceIte] at hok
  · rintro ⟨cl, ⟨cw, hcw, rfl⟩, hmatch⟩
    refine ⟨cw, hcw, ?_⟩
    cases hcwL : decodeWordList cw with
    | nil => simp [hcwL] at hmatch
    | cons lw₁ tl =>
      cases tl with
      | nil =>
        simp only [hcwL, List.map_cons, List.map_nil, decide_eq_true_eq] at hmatch
        have heq1 : unary 1 = [true] := rfl
        have hgoal :
            ((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const []) .snd))).andB
              (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const []) .snd)))).accepts
              (pairWord (pairWord w (pairWord (unary u) (unary v))) cw) = true := by
          rw [WordProg.accepts_andB, Bool.and_eq_true]
          simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, heval_fln,
            heval_ln, hcwL, List.length_nil, List.getD_cons_zero, wordToBool_singleton,
            decide_eq_true_eq, hun_eq]
          exact hmatch
        simpa only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hcwL,
          List.length_cons, List.length_nil, Nat.zero_add, heq1, decide_true,
          wordToBool_singleton, ↓reduceIte] using hgoal
      | cons lw₂ tl₂ =>
        cases tl₂ with
        | nil =>
          simp only [hcwL, List.map_cons, List.map_nil, decide_eq_true_eq] at hmatch
          have hne1 : unary 2 ≠ [true] := by simp [unary]
          have hgoal :
              (((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const []) .snd))).andB
                (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const [true]) .snd)))).orB
               ((WordProg.eqW (.comp (.comp .fst .snd) .fst) (flipLitNodeProg (.nthList (.const [true]) .snd))).andB
                (WordProg.eqW (.comp (.comp .snd .snd) .fst) (litNodeProg (.nthList (.const []) .snd))))).accepts
                (pairWord (pairWord w (pairWord (unary u) (unary v))) cw) = true := by
            rw [WordProg.accepts_orB, WordProg.accepts_andB, WordProg.accepts_andB]
            simp only [Bool.or_eq_true, Bool.and_eq_true, WordProg.accepts, WordProg.eval,
              fstWord_pairWord, sndWord_pairWord, heval_fln, heval_ln, hcwL, List.length_nil,
              List.length_singleton, List.getD_cons_zero, List.getD_cons_succ, wordToBool_singleton,
              decide_eq_true_eq, hun_eq]
            exact hmatch
          simpa only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hcwL,
            List.length_cons, List.length_nil, Nat.zero_add, hne1, decide_false, decide_true,
            wordToBool_singleton, Bool.false_eq_true, ↓reduceIte] using hgoal
        | cons _ _ => simp [hcwL] at hmatch

/-- `WordProg` computing `twoSATReachVec (decodeDCNF 2 w).numVars (decodeDCNF 2 w).clauses s (2*n)`
on input `pairWord w (unary s)`. -/
def twoSATReachProg : WordProg :=
  let twoNP : WordProg := .mulLen (.const (unary 2)) (.comp .fst .fst)
  let initVecP : WordProg :=
    buildBitsProg twoNP (.eqW .snd (.comp .snd .fst))
  let stepBitP : WordProg :=
    -- Input `pairWord (pairWord orig acc) (unary v)` where `orig = pairWord w (unary s)`.
    let orig := WordProg.comp .fst .fst
    let wP := WordProg.comp .fst orig
    let acc := WordProg.comp .snd .fst
    let vP := WordProg.snd
    let already : WordProg := .bitAt vP acc
    let hasPred : WordProg :=
      anyListProg (.rangeList (.mulLen (.const (unary 2)) (.comp .fst wP)))
        ((WordProg.bitAt .snd (.comp acc .fst)).andB
          (.comp twoSATEdgeProg (.pair (.comp wP .fst) (.pair .snd (.comp vP .fst)))))
    already.orB hasPred
  let oneStepP : WordProg :=
    -- `iter` step receives `pairWord orig (pairWord (unary k) acc)`.
    let orig := WordProg.fst
    let acc := WordProg.comp .snd .snd
    .comp (buildBitsProg (.comp twoNP .fst) stepBitP) (.pair orig acc)
  .iter twoNP twoNP initVecP oneStepP

/-- Exact evaluation of `twoSATReachProg`. -/
theorem eval_twoSATReachProg (w : Word) (s : Nat) :
    twoSATReachProg.eval (pairWord w (unary s)) =
      twoSATReachVec (decodeDCNF 2 w).numVars (decodeDCNF 2 w).clauses s
        (2 * (decodeDCNF 2 w).numVars) := by
  set n := (decodeDCNF 2 w).numVars
  set cs := (decodeDCNF 2 w).clauses
  have hn_eq : (fstWord w).length = n := rfl
  let twoNP : WordProg := .mulLen (.const (unary 2)) (.comp .fst .fst)
  let stepBitP : WordProg :=
    let orig := WordProg.comp .fst .fst
    let wP := WordProg.comp .fst orig
    let acc := WordProg.comp .snd .fst
    let vP := WordProg.snd
    let already : WordProg := .bitAt vP acc
    let hasPred : WordProg :=
      anyListProg (.rangeList (.mulLen (.const (unary 2)) (.comp .fst wP)))
        ((WordProg.bitAt .snd (.comp acc .fst)).andB
          (.comp twoSATEdgeProg (.pair (.comp wP .fst) (.pair .snd (.comp vP .fst)))))
    already.orB hasPred
  have h1bit_or : ∀ (p q : WordProg) (x : Word), (p.orB q).eval x = [(p.orB q).accepts x] := by
    intro p q x
    unfold WordProg.orB WordProg.accepts
    simp only [WordProg.eval]
    cases wordToBool (p.eval x) <;> cases wordToBool (q.eval x) <;> rfl
  have hinit :
      (buildBitsProg twoNP (.eqW .snd (.comp .snd .fst))).eval (pairWord w (unary s)) =
        twoSATReachVec n cs s 0 := by
    rw [eval_buildBitsProg _ _ _ (fun _ _ => by simp [WordProg.eval])]
    simp only [twoNP, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, hn_eq,
      twoSATReachVec, WordProg.accepts, wordToBool_singleton]
    apply List.map_congr_left
    intro v _
    by_cases hv : v = s
    · subst hv; simp
    · have hne : unary v ≠ unary s := fun h => hv (by simpa using congrArg List.length h)
      simp [hv, hne]
  have hstep_eq : ∀ (k : Nat) (acc : Word),
      (WordProg.comp (buildBitsProg (.comp twoNP .fst) stepBitP) (.pair .fst (.comp .snd .snd))).eval
        (pairWord (pairWord w (unary s)) (pairWord (unary k) acc)) =
        twoSATStep n cs acc := by
    intro k acc
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    rw [eval_buildBitsProg _ _ _ (fun _ _ => by rw [h1bit_or]; rfl)]
    simp only [twoNP, WordProg.eval, fstWord_pairWord, unary_length, hn_eq,
      twoSATStep]
    apply List.map_congr_left
    intro v _
    dsimp only [stepBitP]
    rw [WordProg.accepts_orB]
    congr 1
    · simp [WordProg.accepts, WordProg.eval]
    · rw [Bool.eq_iff_iff, accepts_anyListProg, List.any_eq_true]
      simp only [WordProg.eval, fstWord_pairWord, unary_length,
        decodeWordList_encodeWordList, List.mem_map, List.mem_range, hn_eq]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hok⟩
        rw [WordProg.accepts_andB, Bool.and_eq_true] at hok
        refine ⟨u, hu, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
        · simpa [WordProg.accepts, WordProg.eval] using hok.1
        · have h2 := hok.2
          rw [WordProg.accepts_comp] at h2
          simpa [WordProg.eval, accepts_twoSATEdgeProg] using h2
      · rintro ⟨u, hu, hok⟩
        rw [Bool.and_eq_true] at hok
        refine ⟨unary u, ⟨u, hu, rfl⟩, ?_⟩
        rw [WordProg.accepts_andB, Bool.and_eq_true]
        refine ⟨by simpa [WordProg.accepts, WordProg.eval] using hok.1, ?_⟩
        rw [WordProg.accepts_comp]
        simpa [WordProg.eval, accepts_twoSATEdgeProg] using hok.2
  have hiter : ∀ k j : Nat,
      iterEval (WordProg.comp (buildBitsProg (.comp twoNP .fst) stepBitP)
        (.pair .fst (.comp .snd .snd))).eval (pairWord w (unary s)) (2 * n) j
        (twoSATReachVec n cs s k) =
      twoSATReachVec n cs s (k + j) := by
    intro k j
    induction j generalizing k with
    | zero =>
      simp only [iterEval, Nat.add_zero]
      exact List.take_of_length_le (by rw [twoSATReachVec_length])
    | succ j ih =>
      simp only [iterEval, hstep_eq]
      have hlen : (twoSATStep n cs (twoSATReachVec n cs s k)).length ≤ 2 * n := by
        simp [twoSATStep]
      rw [List.take_of_length_le hlen]
      have hsucc := ih (k + 1)
      simpa only [twoSATReachVec, Nat.add_assoc, Nat.add_comm 1 j] using hsucc
  unfold twoSATReachProg
  change iterEval (WordProg.comp (buildBitsProg (.comp twoNP .fst) stepBitP)
      (.pair .fst (.comp .snd .snd))).eval (pairWord w (unary s))
      (twoNP.eval (pairWord w (unary s))).length
      (twoNP.eval (pairWord w (unary s))).length
      ((buildBitsProg twoNP (.eqW .snd (.comp .snd .fst))).eval (pairWord w (unary s))) = _
  have h2n_len : (twoNP.eval (pairWord w (unary s))).length = 2 * n := by
    simp [twoNP, WordProg.eval, hn_eq]
  rw [h2n_len, hinit]
  simpa only [Nat.zero_add] using hiter 0 (2 * n)

/-- Concrete clocked `WordProg` deciding `dCNFSATLang 2` (`2`-CNF-SAT) via Krom's theorem. -/
def twoCNFSATProg : WordProg :=
  let noEmpty : WordProg := allListProg .snd (.lenLt (.const []) (.lenList .snd))
  let noCycle : WordProg :=
    let varOk : WordProg :=
      let wP := WordProg.fst
      let vP := WordProg.snd
      let posN := WordProg.mulLen (.const (unary 2)) vP
      let negN := WordProg.addLen posN (.const [true])
      let posToNeg := WordProg.bitAt negN (.comp twoSATReachProg (.pair wP posN))
      let negToPos := WordProg.bitAt posN (.comp twoSATReachProg (.pair wP negN))
      (posToNeg.andB negToPos).notB
    allListProg (.rangeList .fst) varOk
  ((dCNFValidProg 2).andB noEmpty).andB noCycle

/-- Sharpness 2A (`2`-CNF-SAT ∈ `P`): `dCNFSATLang 2` belongs to `InP`. -/
theorem twoCNFSATLang_inP : InP (dCNFSATLang 2) := by
  obtain ⟨tP, htP⟩ := twoCNFSATProg.exists_clock
  refine ⟨twoCNFSATProg, tP, htP, fun w => ?_⟩
  unfold twoCNFSATProg dCNFSATLang
  rw [WordProg.accepts_andB, WordProg.accepts_andB]
  simp only [Bool.and_eq_true, accepts_dCNFValidProg]
  rw [accepts_allListProg, accepts_allListProg]
  simp only [WordProg.eval, decodeWordList_encodeWordList, List.mem_map, List.mem_range]
  set φ := decodeDCNF 2 w
  have hno_empty :
      (∀ x ∈ decodeWordList (sndWord w),
        (WordProg.lenLt (.const []) (.lenList .snd)).accepts (pairWord w x) = true) ↔
      [] ∉ φ.clauses := by
    simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, List.length_nil, unary_length,
      wordToBool_singleton, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, List.length_eq_zero_iff,
      φ, decodeDCNF, List.mem_map]
    constructor
    · rintro h ⟨cw, hcw, heq⟩
      have hne := h cw hcw
      have := List.map_eq_nil_iff.mp heq
      exact hne this
    · intro h cw hcw hnil
      exact h ⟨cw, hcw, by simp [hnil]⟩
  have hno_cyc :
      (∀ x, (∃ v < (fstWord w).length, unary v = x) →
        (((WordProg.bitAt (.addLen (.mulLen (.const (unary 2)) .snd) (.const [true]))
            (.comp twoSATReachProg (.pair .fst (.mulLen (.const (unary 2)) .snd)))).andB
          (WordProg.bitAt (.mulLen (.const (unary 2)) .snd)
            (.comp twoSATReachProg (.pair .fst
              (.addLen (.mulLen (.const (unary 2)) .snd) (.const [true])))))).notB).accepts
          (pairWord w x) = true) ↔
      ∀ v < φ.numVars,
        ¬ (TwoSATPath φ.numVars φ.clauses (2 * v) (2 * v + 1) ∧
           TwoSATPath φ.numVars φ.clauses (2 * v + 1) (2 * v)) := by
    have hn_eq : (fstWord w).length = φ.numVars := rfl
    constructor
    · intro h v hv ⟨hp1, hp2⟩
      have h1 := h (unary v) ⟨v, by rwa [hn_eq], rfl⟩
      rw [WordProg.accepts_notB, WordProg.accepts_andB, Bool.not_eq_true', Bool.and_eq_false_iff] at h1
      have hr1 := twoSATReachVec_complete hp1
      have hr2 := twoSATReachVec_complete hp2
      rcases h1 with hf1 | hf2
      · simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, List.length_singleton, eval_twoSATReachProg, wordToBool_singleton] at hf1
        rw [hr1] at hf1; cases hf1
      · simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, List.length_singleton, eval_twoSATReachProg, wordToBool_singleton] at hf2
        rw [hr2] at hf2; cases hf2
    · rintro h x ⟨v, hv, hvx⟩
      subst hvx
      rw [WordProg.accepts_notB, WordProg.accepts_andB, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, Bool.and_eq_true]
      rintro ⟨h1, h2⟩
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, List.length_singleton, eval_twoSATReachProg, wordToBool_singleton] at h1 h2
      have hv' : v < φ.numVars := by rwa [← hn_eq]
      exact h v hv' ⟨twoSATReachVec_sound (by omega) h1, twoSATReachVec_sound (by omega) h2⟩
  rw [hno_empty, hno_cyc]
  constructor
  · rintro ⟨hval, hsat⟩
    have ⟨hne, hnc⟩ := (twoCNF_sat_iff_no_contradictory_cycle φ hval).mp hsat
    exact ⟨⟨hval, hne⟩, hnc⟩
  · rintro ⟨⟨hval, hne⟩, hnc⟩
    exact ⟨hval, (twoCNF_sat_iff_no_contradictory_cycle φ hval).mpr ⟨hne, hnc⟩⟩

/-- Sharpness 2B (`d = 2` vs `d ≥ 3` contrast): `2`-CNF-SAT admits a `0`-bit oracle communication
protocol (via `twoCNFSATLang_inP`), whereas `2`-Hitting Set (`vertexCoverLang = dHSLang 2`)
exhibits the `Ω(N ^ (2 - 1 / q))` barrier unless `co-NP ⊆ NP/poly` and `PH = Σ_3^P`. -/
noncomputable def twoCNFSATLang_zero_cost_protocol :
    OracleCommProtocol (dCNFSATLang 2) (fun _ => 0) :=
  inP_admits_zero_cost_protocol twoCNFSATLang_inP

/-! ### Section 4C: `c < t` vs `c = t` Covering & Protocol Sharpness -/

/-- Sharpness 3A (Combinatorial Covering Threshold): on the `3`-element set
`S = Finset.univ : Finset (Fin 3)`, at `M = 3 ^ t = |S| ^ t` there exists a transcript map
`tr : (Fin t → Fin 3) → Fin (3 ^ t)` (a bijection) whose fiber on the constant-`0` tuple
has cardinality `1` and leaves `2` of the `3` elements of `S` uncovered (`2 * |U| = 4 > 3 = |S|`),
showing that halving fails once `M` reaches `|S| ^ t`. -/
theorem product_set_halving_sharp_at_exact_cardinality (t : Nat) :
    ∃ (tr : (Fin t → Fin 3) → Fin (3 ^ t)),
      Function.Bijective tr ∧
      let S : Finset (Fin 3) := Finset.univ
      let Dom : Finset (Fin t → Fin 3) := Fintype.piFinset (fun _ : Fin t => S)
      let τ₀ := tr (fun _ => 0)
      let A := Dom.filter (fun v => tr v = τ₀)
      let U := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin t, v j ≠ x)
      A.card = 1 ∧ 2 * U.card > S.card := by
  have hcard : Fintype.card (Fin t → Fin 3) = Fintype.card (Fin (3 ^ t)) := by simp
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  refine ⟨e, e.bijective, ?_, ?_⟩
  · have hA : (Fintype.piFinset (fun _ : Fin t => (Finset.univ : Finset (Fin 3)))).filter
        (fun v => e v = e (fun _ => 0)) = {fun _ => 0} := by
      ext v
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and,
        Finset.mem_singleton]
      exact ⟨fun h => e.injective h, fun h => h ▸ rfl⟩
    rw [hA, Finset.card_singleton]
  · have hU : (Finset.univ : Finset (Fin 3)).filter
        (fun x => ∀ v ∈ (Fintype.piFinset (fun _ : Fin t => (Finset.univ : Finset (Fin 3)))).filter
          (fun v => e v = e (fun _ => 0)), ∀ j : Fin t, v j ≠ x) =
        if t = 0 then Finset.univ else {1, 2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, implies_true]
      split_ifs with ht0
      · subst ht0
        simp only [Finset.mem_univ, iff_true]
        intro _ _ j; exact Fin.elim0 j
      · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          have h0 := h (fun _ => 0) rfl ⟨0, hpos⟩
          match x with
          | ⟨0, _⟩ => exact False.elim (h0 rfl)
          | ⟨1, _⟩ => exact Or.inl rfl
          | ⟨2, _⟩ => exact Or.inr rfl
        · intro hx v hv j
          have hv0 : v = fun _ => 0 := e.injective hv
          rw [hv0]
          dsimp only
          rcases hx with rfl | rfl <;> decide
    rw [hU]
    split_ifs <;> decide

/-- `WordProg` concatenating an encoded list of words into a single flat bitstring
(`xs.flatten`). -/
def flattenListProg (xsP lenBoundP : WordProg) : WordProg :=
  let stepP : WordProg :=
    let xs := WordProg.comp xsP .fst
    let k := WordProg.comp .fst .snd
    let acc := WordProg.comp .snd .snd
    .app (.nthList k xs) acc
  .iter (.lenList xsP) lenBoundP (.const []) stepP

/-- Exact evaluation of `flattenListProg` whenever `(xs.flatten).length ≤ clamp`. -/
theorem eval_flattenListProg (xsP lenBoundP : WordProg) (orig : Word)
    (hclamp : (decodeWordList (xsP.eval orig)).flatten.length ≤ (lenBoundP.eval orig).length) :
    (flattenListProg xsP lenBoundP).eval orig = (decodeWordList (xsP.eval orig)).flatten := by
  set xs := decodeWordList (xsP.eval orig)
  set clamp := (lenBoundP.eval orig).length
  let stepFn : Word → Word :=
    (WordProg.app (.nthList (.comp .fst .snd) (.comp xsP .fst)) (.comp .snd .snd)).eval
  have hinv : ∀ j ≤ xs.length,
      iterEval stepFn orig clamp j (xs.drop j).flatten = xs.flatten := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [iterEval, List.drop_zero]
      exact List.take_of_length_le hclamp
    | succ j ih =>
      intro hj
      have hj_lt : j < xs.length := by omega
      have hdrop : xs.drop j = xs[j]'hj_lt :: xs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have hget : xs.getD j [] = xs[j]'hj_lt := by simp [List.getD_eq_getElem?_getD, hj_lt]
      have hnext :
          stepFn (pairWord orig (pairWord (unary j) (xs.drop (j + 1)).flatten)) =
            (xs.drop j).flatten := by
        simp only [stepFn, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, xs,
          hget, hdrop, List.flatten_cons]
      have hlen_drop : (xs.drop j).flatten.length ≤ clamp := by
        have hsplit : xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
        have hfl : xs.flatten.length = (xs.take j).flatten.length + (xs.drop j).flatten.length := by
          conv_lhs => rw [hsplit, List.flatten_append, List.length_append]
        omega
      simp only [iterEval, hnext, List.take_of_length_le hlen_drop]
      exact ih (by omega)
  unfold flattenListProg
  simp only [WordProg.eval, unary_length]
  change iterEval stepFn orig clamp xs.length [] = _
  simpa only [List.drop_length, List.flatten_nil] using hinv xs.length (le_refl _)

/-- Splits a flat word of length `t * m` into `t` consecutive chunks of length `m`. -/
def unflattenWords (m : Nat) : Nat → Word → List Word
  | 0, _ => []
  | t + 1, w => w.take m :: unflattenWords m t (w.drop m)

/-- `unflattenWords m xs.length xs.flatten = xs` when every word in `xs` has length `m`. -/
theorem unflattenWords_flatten (m : Nat) (xs : List Word) (hm : ∀ y ∈ xs, y.length = m) :
    unflattenWords m xs.length xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons y tl ih =>
    have hy : y.length = m := hm y (by simp)
    have htl : ∀ z ∈ tl, z.length = m := fun z hz => hm z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons, List.flatten_cons, unflattenWords, List.take_append_of_le_length
      (le_of_eq hy.symm), List.take_of_length_le (le_of_eq hy), List.drop_append_of_le_length
      (le_of_eq hy.symm), List.drop_eq_nil_of_le (le_of_eq hy), List.nil_append, ih htl]

/-- Length of `xs.flatten` is `xs.length * m` when every word in `xs` has length `m`. -/
theorem flatten_length_of_uniform (m : Nat) (xs : List Word) (hm : ∀ y ∈ xs, y.length = m) :
    xs.flatten.length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons y tl ih =>
    have hy : y.length = m := hm y (by simp)
    have htl : ∀ z ∈ tl, z.length = m := fun z hz => hm z (List.mem_cons_of_mem _ hz)
    simp only [List.flatten_cons, List.length_append, List.length_cons, hy, ih htl]
    ring

/-- Sharpness 3B (Exact `c = t` Payload Bit Protocol on `1`-Bit Slices, and General `m * t + 1`
Protocol): for ANY language `L : Lang` (even `NP`-complete or undecidable!) and ANY constant
`t ≥ 1`, `orLang L (fun _ => t)` admits a concrete clocked `OracleCommProtocol` of cost
`(fstWord w).length * t + 1` (`1` validity bit plus `m * t` raw payload bits — which is literally
`t + 1` bits on `1`-bit slices `m = 1`, i.e., `1` bit per instance), with zero complexity collapse. -/
noncomputable def orLang_full_slice_protocol (L : Lang) {t : Nat} (ht : 1 ≤ t) :
    OracleCommProtocol (orLang L (fun _ => t)) (fun w => (fstWord w).length * t + 1) :=
  let wP : WordProg := .fst
  let mP : WordProg := .comp .fst wP
  let xsP : WordProg := .comp .snd wP
  let rP : WordProg := .lenList .snd
  let validP : WordProg :=
    ((WordProg.eqW wP (.pair (.unaryLen mP) (.appendList xsP (.const [])))).andB
      (.eqW (.lenList xsP) (.const (unary t)))).andB
    (.comp WordProg.allLenEqProg (.pair mP xsP))
  let flatP : WordProg := flattenListProg xsP (.mulLen (.const (unary t)) mP)
  let qP : WordProg :=
    .ite (.eqW rP (.const [])) validP (.bitAt (.subLen rP (.const [true])) flatP)
  let dP : WordProg := .comp .snd (.comp .fst .snd)
  let ora : Word → Word := fun qRev =>
    [by
      classical
      exact decide (
        let qFwd := qRev.reverse
        qFwd.getD 0 false = true ∧
        let payload := qFwd.drop 1
        let m := payload.length / t
        ∃ y ∈ unflattenWords m t payload, L y)]
  { ansBound := PolyBound.const 1
    queryProg := qP
    decideProg := dP
    tQuery := Classical.choose qP.exists_clock
    tDecide := Classical.choose dP.exists_clock
    clocked_query := Classical.choose_spec qP.exists_clock
    clocked_decide := Classical.choose_spec dP.exists_clock
    oracle := ora
    oracle_len := fun _ => by simp [ora, PolyBound.const, PolyBound.eval]
    correct := by
      intro w
      have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
      set m := (fstWord w).length
      have hvalid_iff : validP.accepts (pairWord w []) = true ↔
          ∃ xs : List Word,
            w = pairWord (unary m) (encodeWordList xs) ∧ xs.length = t ∧ ∀ y ∈ xs, y.length = m := by
        unfold validP
        rw [WordProg.accepts_andB, WordProg.accepts_andB, Bool.and_eq_true, Bool.and_eq_true,
          WordProg.accepts_comp]
        constructor
        · rintro ⟨⟨hcanon, hlen⟩, hslice⟩
          simp only [wP, mP, xsP, WordProg.accepts, WordProg.eval, fstWord_pairWord,
            hdec_nil, List.append_nil, wordToBool_singleton, decide_eq_true_eq] at hcanon hlen
          have hlen' : (decodeWordList (sndWord w)).length = t := by
            simpa using congrArg List.length hlen
          have hall : ∀ y ∈ decodeWordList (sndWord w), y.length = m := by
            have h1 : (WordProg.pair mP xsP).eval (pairWord w []) =
                pairWord (fstWord w) (sndWord w) := by simp [mP, xsP, wP, WordProg.eval]
            rw [h1, WordProg.accepts_allLenEqProg] at hslice
            exact hslice
          exact ⟨decodeWordList (sndWord w), hcanon, hlen', hall⟩
        · rintro ⟨xs, hw, hlen, hm⟩
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hw]
            simp [wP, mP, xsP, WordProg.accepts, WordProg.eval, hdec_nil]
          · rw [hw]
            simp [wP, xsP, WordProg.accepts, WordProg.eval, hlen]
          · have h1 : (WordProg.pair mP xsP).eval (pairWord w []) =
                pairWord (fstWord w) (sndWord w) := by simp [mP, xsP, wP, WordProg.eval]
            rw [h1, WordProg.accepts_allLenEqProg, hw, fstWord_pairWord, sndWord_pairWord,
              decodeWordList_encodeWordList, unary_length]
            exact hm
      have hvalid_indep : ∀ hist : Word, validP.accepts (pairWord w hist) =
          validP.accepts (pairWord w []) := by
        intro hist
        unfold validP
        rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
          WordProg.accepts_andB, WordProg.accepts_comp, WordProg.accepts_comp]
        simp only [wP, mP, xsP, WordProg.accepts, WordProg.eval, fstWord_pairWord]
      have hflat_indep : ∀ hist : Word, flatP.eval (pairWord w hist) = flatP.eval (pairWord w []) := by
        intro hist
        unfold flatP flattenListProg
        simp only [WordProg.eval, xsP, mP, wP, fstWord_pairWord]
        have hstep_eq : ∀ orig₁ orig₂ clamp j acc,
            fstWord orig₁ = fstWord orig₂ →
            iterEval (WordProg.app (.nthList (.comp .fst .snd) (.comp xsP .fst)) (.comp .snd .snd)).eval
              orig₁ clamp j acc =
            iterEval (WordProg.app (.nthList (.comp .fst .snd) (.comp xsP .fst)) (.comp .snd .snd)).eval
              orig₂ clamp j acc := by
          intro orig₁ orig₂ clamp j
          induction j with
          | zero => intro acc _; rfl
          | succ j ih =>
            intro acc hfst
            simp only [iterEval]
            have h1 :
                (WordProg.app (.nthList (.comp .fst .snd) (.comp xsP .fst)) (.comp .snd .snd)).eval
                  (pairWord orig₁ (pairWord (unary j) acc)) =
                (WordProg.app (.nthList (.comp .fst .snd) (.comp xsP .fst)) (.comp .snd .snd)).eval
                  (pairWord orig₂ (pairWord (unary j) acc)) := by
              simp [WordProg.eval, xsP, wP, hfst]
            rw [h1]
            exact ih _ hfst
        exact hstep_eq _ _ _ _ _ (by simp)
      let bitFn : Nat → Bool := fun r =>
        if r = 0 then validP.accepts (pairWord w [])
        else (flatP.eval (pairWord w [])).getD (r - 1) false
      have hqBit : ∀ r hist, (decodeWordList hist).length = r →
          qP.accepts (pairWord w hist) = bitFn r := by
        intro r hist hr
        by_cases hr0 : r = 0
        · subst hr0
          have hnil : unary 0 = [] := rfl
          simp only [qP, rP, WordProg.accepts, WordProg.eval, sndWord_pairWord, hr, hnil,
            decide_true, wordToBool_singleton, ↓reduceIte, bitFn]
          exact hvalid_indep hist
        · have hne : unary r ≠ [] := fun h => hr0 (by simpa using congrArg List.length h)
          simp only [qP, rP, WordProg.accepts, WordProg.eval, sndWord_pairWord, hr, hne,
            decide_false, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, unary_length,
            List.length_singleton, bitFn, hr0, hflat_indep hist]
      have hstream : ∀ r : Nat,
          (runProtocolState qP ora w r).1 = ((List.range r).map bitFn).reverse := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [runProtocolState]
          have hlenHist : (decodeWordList (runProtocolState qP ora w r).2).length = r := by
            rw [runProtocolState_snd_eq, decodeWordList_encodeWordList, List.length_reverse,
              runProtocolEntries_length]
          rw [hqBit r _ hlenHist, ih, List.range_succ, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hfinal_dec :
          dP.accepts (pairWord w (runProtocolState qP ora w (m * t + 1)).2) = true ↔
            wordToBool (ora (runProtocolState qP ora w (m * t + 1)).1) = true := by
        simp only [dP, runProtocolState, WordProg.accepts, WordProg.eval, sndWord_pairWord,
          fstWord_pairWord]
      rw [hfinal_dec, hstream (m * t + 1)]
      simp only [ora, wordToBool_singleton, decide_eq_true_eq, List.reverse_reverse]
      have hfwd_0 : ((List.range (m * t + 1)).map bitFn).getD 0 false =
          validP.accepts (pairWord w []) := by
        simp [List.getD_eq_getElem?_getD, bitFn]
      have hfwd_drop : (((List.range (m * t + 1)).map bitFn).drop 1) =
          (List.range (m * t)).map (fun i => (flatP.eval (pairWord w [])).getD i false) := by
        rw [List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map]
        apply List.map_congr_left
        intro i _; simp [Function.comp_apply, bitFn]
      rw [hfwd_0, hfwd_drop]
      simp only [List.length_map, List.length_range, Nat.mul_div_cancel m ht]
      constructor
      · rintro ⟨hv, y, hy, hLy⟩
        obtain ⟨xs, hw, hlen, hm⟩ := hvalid_iff.mp hv
        have hfl_len : xs.flatten.length = t * m := by
          rw [flatten_length_of_uniform m xs hm, hlen]
        have hflat_eq : flatP.eval (pairWord w []) = xs.flatten := by
          have hcl : (decodeWordList (xsP.eval (pairWord w []))).flatten.length ≤
              ((WordProg.mulLen (.const (unary t)) mP).eval (pairWord w [])).length := by
            simp only [xsP, mP, wP, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hw,
              decodeWordList_encodeWordList, unary_length, hfl_len, le_refl]
          have hev := eval_flattenListProg xsP (.mulLen (.const (unary t)) mP) (pairWord w []) hcl
          simpa only [xsP, wP, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hw,
            decodeWordList_encodeWordList] using hev
        have hpay : (List.range (m * t)).map (fun i => (flatP.eval (pairWord w [])).getD i false) =
            xs.flatten := by
          rw [hflat_eq]
          apply List.ext_getElem (by rw [List.length_map, List.length_range, hfl_len, mul_comm])
          intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi₂, Option.getD_some]
        rw [hpay, ← hlen, unflattenWords_flatten m xs hm] at hy
        exact ⟨m, xs, hw, hlen, hm, y, hy, hLy⟩
      · rintro ⟨m', xs, hw, hlen, hm, y, hy, hLy⟩
        dsimp only at hlen
        have hm_eq : m = m' := by simp [m, hw]
        subst hm_eq
        have hv : validP.accepts (pairWord w []) = true := hvalid_iff.mpr ⟨xs, hw, hlen, hm⟩
        have hfl_len : xs.flatten.length = t * m := by
          rw [flatten_length_of_uniform m xs hm, hlen]
        have hflat_eq : flatP.eval (pairWord w []) = xs.flatten := by
          have hcl : (decodeWordList (xsP.eval (pairWord w []))).flatten.length ≤
              ((WordProg.mulLen (.const (unary t)) mP).eval (pairWord w [])).length := by
            simp only [xsP, mP, wP, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hw,
              decodeWordList_encodeWordList, unary_length, hfl_len, le_refl]
          have hev := eval_flattenListProg xsP (.mulLen (.const (unary t)) mP) (pairWord w []) hcl
          simpa only [xsP, wP, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hw,
            decodeWordList_encodeWordList] using hev
        have hpay : (List.range (m * t)).map (fun i => (flatP.eval (pairWord w [])).getD i false) =
            xs.flatten := by
          rw [hflat_eq]
          apply List.ext_getElem (by rw [List.length_map, List.length_range, hfl_len, mul_comm])
          intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi₂, Option.getD_some]
        refine ⟨hv, y, ?_, hLy⟩
        rw [hpay, ← hlen, unflattenWords_flatten m xs hm]
        exact hy }

/-! ## Section 5: Executable `decide` Witnesses -/

/-- Concrete `3`-CNF witness: satisfiable `(x_0 ∨ x_0 ∨ x_0)`. -/
def witSatCNF : ThreeCNF :=
  [⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩]

/-- Concrete `3`-CNF witness: unsatisfiable `(x_0 ∨ x_0 ∨ x_0) ∧ (¬ x_0 ∨ ¬ x_0 ∨ ¬ x_0)`. -/
def witUnsatCNF : ThreeCNF :=
  [⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩, ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩]

/-- Concrete `d = 2` (Vertex Cover) packing of `s ^ 2 = 4` `3`-CNF instances (`s = 2, n = 1, M = 1`)
where block tuple `[1, 0]` carries `witSatCNF`. -/
def witVCInsts : List Nat → ThreeCNF :=
  fun t =>
    if t = [1, 0] then witSatCNF
    else [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩]

/-- Concrete hitting set `S` of size `8 = hsPackBudget 2 2 1 1` on `10` vertices witnessing
satisfiability of `witVCInsts [1, 0]` with `α 0 = true` (leaving main vertices `3` and `4`
uncovered). -/
def witVCHittingSet : List Nat :=
  (List.range 10).filter (fun x => x ≠ 3 ∧ x ≠ 4)

/-- Executable `decide` Witness 1A (`d = 2` Vertex Cover SAT Packing):
`witVCHittingSet` has length `8 = hsPackBudget 2 2 1 1`, lies in `0 .. 9`, and hits every
forbidden-pair edge and every instance-conflict edge of `dHSPackHypergraph 2 2 1 1 witVCInsts`
(all `4` packed instances over `s = 2` blocks). -/
theorem dvm14_witness_vertexCover_packing_sat :
    let pairs := hsForbiddenPairs 2 2 1 1
    let confs := (lexTuples 2 2).flatMap (fun t => hsInstanceConflictEdges 2 2 1 1 t (witVCInsts t))
    hsPackVertCount 2 2 1 1 = 10 ∧
    hsPackBudget 2 2 1 1 = 8 ∧
    witVCHittingSet.length = 8 ∧
    pairs.all (fun uv => uv.1 < 10 && uv.2 < 10 &&
      (witVCHittingSet.contains uv.1 || witVCHittingSet.contains uv.2)) = true ∧
    confs.all (fun e => e.length = 2 ∧ e.all (fun u => u < 10) ∧
      e.any (fun u => witVCHittingSet.contains u)) = true := by
  decide

/-- Executable `decide` Witness 1B (`d = 2` Vertex Cover UNSAT Exhaustive Packing):
on `s = 1, n = 1, M = 2` (`N = 8` vertices, budget `B = 5`), with `witUnsatCNF` packed at `[0, 0]`,
every 8-bit subset mask (`hi * 16 + lo` for `hi, lo < 16`) of Hamming weight `≤ 5` misses at
least one edge of `dHSPackHypergraph 2 1 1 2 (fun _ => witUnsatCNF)`. -/
theorem dvm14_witness_vertexCover_packing_unsat :
    let edges := (hsForbiddenPairs 2 1 1 2).map (fun uv => [uv.1, uv.2]) ++
      hsInstanceConflictEdges 2 1 1 2 [0, 0] witUnsatCNF
    hsPackVertCount 2 1 1 2 = 8 ∧
    hsPackBudget 2 1 1 2 = 5 ∧
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let mask := hi * 16 + lo
        let card := ((List.range 8).filter (fun i => (mask / (2 ^ i)) % 2 == 1)).length
        card > 5 || edges.any (fun e => e.all (fun u => (mask / (2 ^ u)) % 2 == 0)))) = true := by
  decide

/-- Concrete `d = 3` (`3`-CNF-SAT) packing of `s ^ 3 = 8` `3`-CNF instances (`s = 2, n = 1, M = 1`)
where block tuple `[1, 0, 1]` holds `(x_0 ∨ x_0 ∨ x_0)`. -/
def wit3SATInsts : List Nat → ThreeCNF :=
  fun t =>
    if t = [1, 0, 1] then [⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩]
    else [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩]

/-- Concrete truth assignment on `24` variables (`12` main + `12` Tseitin auxiliaries) satisfying
`dCNFSATPackFormula 3 2 1 1 wit3SATInsts` for tuple `[1, 0, 1]` with `α 0 = true`. -/
def wit3SATAssign (x : Nat) : Bool :=
  -- Main active vertices (`12` total): var `(a0=1, v=0, b=true) => 3`, clause `(a1=0, c=0, ℓ=0) => 4`,
  -- selector `(p=0, a2=1) => 11`; Tseitin prefix-ORs on `[12..15]`, `[16..21]`, `[22..23]`.
  x == 3 || x == 4 || x == 11 ||
  x == 15 ||
  (16 ≤ x && x ≤ 21) ||
  x == 23

/-- Executable `decide` Witness 2 (`d = 3` `3`-CNF-SAT Tseitin OR-Chain Packing):
`dCNFSATPackFormula 3 2 1 1 wit3SATInsts` has `24` variables, every clause has width `≤ 3` and
variables `< 24`, and `wit3SATAssign` satisfies every clause. -/
theorem dvm14_witness_3CNFSAT_packing :
    let Φ := dCNFSATPackFormula 3 2 1 1 wit3SATInsts
    Φ.numVars = 24 ∧
    Φ.clauses.all (fun c => c.length ≤ 3 ∧ c.all (fun l => l.var < 24)) = true ∧
    Φ.eval wit3SATAssign = true := by
  decide

/-- Executable `decide` Witness 3 (Product-Set Transcript Halving):
for `S = {0, 1, 2, 3} : Finset (Fin 4)`, `t = 3`, `M = 4 ≤ 2 ^ (3 - 1)`, and transcript map
`tr v = v 0 + v 1 + v 2`, the fiber of `τ = 0` has size `16` (`4 * 16 ≥ 4 ^ 3`) and covers all
`4` elements of `S` (`2 * |U| = 0 ≤ 4 = |S|`). -/
theorem dvm14_witness_product_set_halving :
    let S : Finset (Fin 4) := Finset.univ
    let Dom : Finset (Fin 3 → Fin 4) := Fintype.piFinset (fun _ : Fin 3 => S)
    let tr : (Fin 3 → Fin 4) → Fin 4 := fun v => v 0 + v 1 + v 2
    let A := Dom.filter (fun v => tr v = 0)
    let U := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin 3, v j ≠ x)
    A.card = 16 ∧ 4 * A.card ≥ S.card ^ 3 ∧ 2 * U.card ≤ S.card := by
  decide

end PNP.DvM14SparsificationLowerBoundsAndSharpnessTheorem
