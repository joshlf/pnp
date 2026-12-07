/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicGraphColoringEncodingCore
import PNP.LN17KColoringReductionFromXORCSP
import PNP.OneInThreeSATAllFieldLowerBounds
import PNP.AlekhnovichRazborovExpanderPC
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.CEIResWidthToPCDegreeAndAutom
import PNP.AlgebraicProofSimulations

/-!
# Lauria–Nordström All-Field Algebraic Graph `k`-Coloring & Gröbner-Basis Lower Bounds

Formalizes the main algebraic proof-complexity lower bounds of Lauria & Nordström (*CCC 2017*,
`doi:10.4230/LIPIcs.CCC.2017.2`), refuting the De Loera–Lee–Malkin–Margulies (*JSC 2011*)
Gröbner-basis / Nullstellensatz (`NulLA`) heuristic for graph `k`-colorability over **every**
field `F` (characteristic `0`, `2`, `3`, and all primes `p`), paired with the sharp `k = 2`
constant-degree algebraic collapse:

1. **Explicit Hard Bounded-Degree Graph Family (`lnHardGraph n k`):**
   Composes the field-independent hard `1-in-3 SAT` expander CSP `oneInThreeExpanderCSP n`
   (`PNP.OneInThreeSATAllFieldLowerBounds`) with the constant-degree Lauria–Nordström gadget
   reduction `lnColorGraph` (`PNP.LN17KColoringReductionFromXORCSP`). For every `k ≥ 3` and `n`:
   - `lnHardGraph n k` is non-`k`-colorable (`lnHardGraph_not_kColorable`),
   - has `O_k(n)` vertices (`lnHardVerts_le`: `≤ 2500000 * (k^2 + 3 * k + 9) * (n + 2)`),
   - has constant maximum vertex degree `≤ 3 * k + 9` (`lnHardGraph_maxDeg`), and
   - has linear `kColorCNF` and `kColorFuncCNF` symbol size `O_k(n)` and clause length `≤ k`.

2. **All-Field Linear `Ω(n)` Degree Lower Bounds (`lauria_nordstrom_kColor_pc_linear_degree_lb`):**
   For every `k ≥ 3`, every field `[Field F]`, and every `n ≥ 160000 * k + 4000000`, every
   refutation of `lnHardGraph n k` requires degree `> n / 40000` simultaneously across:
   - `PC_F` and `AlgNS_F` on `kColorBoolPoly F (lnHardGraph n k) k`,
   - `PC_F`, `PCR_F`, and `AlgNS_F` on both `kColorCNF` and `kColorFuncCNF`, and
   - `PurePCProof F` and `PureNSRefutation F` on the Bayer–De Loera roots-of-unity encoding
     `kColorRootPoly F (lnHardGraph n k) k ω` for any primitive `k`-th root of unity `ω : F`.

3. **Exponential `2^{Ω_k(n)}` Monomial-Size Lower Bounds & CEI Gröbner / NulLA Defeat
   (`lauria_nordstrom_kColor_groebner_exp_lb`):**
   Applying the Impagliazzo–Pudlák–Sgall size–degree theorem (`pcr_degree_to_monomial_size_lb`)
   and `p`-simulation transfer (`exp_lb_of_pSimulates`, `pcr_p_simulates_pc`,
   `pcr_p_simulates_algNS`), `lnHardGraph n k` requires `2^{Ω_k(n)}` monomial size in `PCR_F`,
   `PC_F`, and `AlgNS_F` over every field `F`, and defeats Clegg–Edmonds–Impagliazzo degree-bounded
   Gröbner proof search (`ceiGroebnerSearch`, `ceiGroebnerSearchCNF`, `ceiGroebnerSearchPCR`,
   `ceiPCSizeAutomate`, `ceiPCRSizeAutomate`) for all degrees `d ≤ n / 40000`.

4. **Sharp `k = 2` vs. `k ≥ 3` Algebraic Phase Transition (`kColor_algebraic_dichotomy_k2_vs_k3`):**
   Contrasts universal `k = 2` constant-degree solvability (degree-`≤ 2`, size-`≤ 156 * n + 20`
   `PC_F` and degree-`≤ 3` `AlgNS_F` on `kColorBoolPoly`, plus guaranteed CEI Gröbner success at
   degree `2` on `kColorBoolPoly` and degree `3` on `kColorCNF` / `PCR_F` over every field `F`)
   against `k ≥ 3` linear degree, exponential monomial size, and CEI Gröbner defeat.

## Verification Notes
- Every theorem is machine-checked in Lean 4 with zero `sorry`, zero custom axioms, and only the
  standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PNP.LauriaNordstromColoringGroebnerLB

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BussFregePHP (cnfSize)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all)
open PNP.BoundaryExpanderKCNFCore (universalExpanderKCNF universalExpanderKCNF_props)
open PNP.AlekhnovichRazborovExpanderPC
open PNP.OneInThreeSATAllFieldLowerBounds
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.CEIResWidthToPCDegreeAndAutom
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.LN17KColoringReductionFromXORCSP

/-! ## Section 1: Hard Bounded-Degree Graph Family `lnHardGraph n k` & Size Bounds -/

section HardGraphFamily

/-- Number of vertices in the Lauria–Nordström hard `k`-coloring graph `lnHardGraph n k`. -/
def lnHardVerts (n k : Nat) : Nat :=
  lnNumVerts (oneInThreeExpanderCSP n).constraints.length k

/-- Explicit Lauria–Nordström bounded-degree non-`k`-colorable graph family `lnHardGraph n k`,
obtained by applying the `lnColorGraph` gadget compiler to `oneInThreeExpanderCSP n`. -/
def lnHardGraph (n k : Nat) : SimpleGraphSpec (lnHardVerts n k) :=
  lnColorGraph (oneInThreeExpanderCSP n) k

private theorem universalExpanderKCNF_maxLen_le_44_local (n : Nat) :
    cnfMaxLen (universalExpanderKCNF n) ≤ 44 := by
  refine cnfMaxLen_le_of_all fun c hc => ?_
  by_cases hn : 8 ≤ n
  · exact le_trans ((universalExpanderKCNF_props n).2.1 hn c hc) (by decide)
  · have hnd := (universalExpanderKCNF_props n).1 c hc
    let enc : Lit (3 * n + 1) → Nat := fun l => 2 * l.var.val + if l.sign then 1 else 0
    have henc_inj : ∀ l₁ l₂ : Lit (3 * n + 1), enc l₁ = enc l₂ → l₁ = l₂ := by
      intro l₁ l₂ heq
      dsimp only [enc] at heq
      rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp at heq ⊢ <;> omega
    have hnd_map : (c.map enc).Nodup := by
      clear hn hc
      induction c with
      | nil => simp
      | cons l ls ih =>
          obtain ⟨hl, hls⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih hls⟩
          intro hm
          obtain ⟨l', hl', heq⟩ := List.mem_map.mp hm
          exact hl ((henc_inj l' l heq).symm ▸ hl')
    have hsub : c.map enc ⊆ List.range (2 * (3 * n + 1)) := by
      intro x hx
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range]
      dsimp only [enc]
      have hl := l.var.isLt
      cases l.sign <;> simp <;> omega
    have hlen : (c.map enc).length ≤ (List.range (2 * (3 * n + 1))).length :=
      le_trans (List.toFinset_card_of_nodup hnd_map).symm.le
        (le_trans
          (Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
          (List.toFinset_card_le _))
    rw [List.length_map, List.length_range] at hlen
    omega

/-- Linear upper bound on the constraint count of `oneInThreeExpanderCSP n`. -/
theorem oneInThreeExpanderCSP_constraints_length_le (n : Nat) :
    (oneInThreeExpanderCSP n).constraints.length ≤ 2500000 * (n + 2) := by
  have h1 := cnfToOneInThreeCSP_constraints_length_le (universalExpanderKCNF n)
  have hml := universalExpanderKCNF_maxLen_le_44_local n
  have hcl := (universalExpanderKCNF_props n).2.2.2
  have h2 : 4 * max 2 (cnfMaxLen (universalExpanderKCNF n)) ≤ 176 := by omega
  calc (oneInThreeExpanderCSP n).constraints.length
      ≤ 1 + (3 * n + 1) + (universalExpanderKCNF n).length * 176 :=
        le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)
    _ ≤ 3 * n + 2 + (13635 * n + 2) * 176 :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_right 176 hcl)
    _ ≤ 2500000 * (n + 2) := by omega

/-- Linear-in-`n` vertex-count upper bound for `lnHardGraph n k` (`3 ≤ k`). -/
theorem lnHardVerts_le (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    lnHardVerts n k ≤ 2500000 * (k * k + 3 * k + 9) * (n + 2) := by
  dsimp only [lnHardVerts, lnNumVerts]
  rw [lnBlockSize_eq hk]
  have hM := oneInThreeExpanderCSP_constraints_length_le n
  calc (oneInThreeExpanderCSP n).constraints.length * (k * k + 3 * k + 9)
      ≤ (2500000 * (n + 2)) * (k * k + 3 * k + 9) := Nat.mul_le_mul_right _ hM
    _ = 2500000 * (k * k + 3 * k + 9) * (n + 2) := by ring

/-- Every graph `lnHardGraph n k` (`3 ≤ k`) is non-`k`-colorable. -/
theorem lnHardGraph_not_kColorable (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    ¬ IsKColorable (lnHardGraph n k) k :=
  (lnColorGraph_not_kColorable_iff (oneInThreeExpanderCSP n) hk).mpr (oneInThreeExpanderCSP_unsat n)

/-- Every graph `lnHardGraph n k` (`3 ≤ k`) has constant maximum vertex degree `≤ 3 * k + 9`. -/
theorem lnHardGraph_maxDeg (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    HasMaxDeg (lnHardGraph n k) (3 * k + 9) :=
  lnColorGraph_maxDeg (oneInThreeExpanderCSP n) hk

/-- Since `lnHardGraph n k` (`3 ≤ k`) is non-`k`-colorable, it has at least one vertex. -/
theorem lnHardVerts_pos (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    0 < lnHardVerts n k := by
  by_contra h0
  apply lnHardGraph_not_kColorable n hk
  refine ⟨fun u => False.elim (by have := u.isLt; omega), fun u _ _ => ?_⟩
  exact False.elim (by have := u.isLt; omega)

private theorem length_flatMap_le_local {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

/-- Any finite graph of maximum degree `Δ` on `n` vertices has at most `n * Δ` undirected edges. -/
theorem edgeCount_le_of_hasMaxDeg {n Δ : Nat} {G : SimpleGraphSpec n} (hΔ : HasMaxDeg G Δ) :
    edgeCount G ≤ n * Δ := by
  dsimp only [edgeCount, orderedEdges]
  have hbound := length_flatMap_le_local (List.finRange n)
    (fun u => ((List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v))
    Δ fun u _ => by
      rw [List.length_map]
      let l := (List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v
      have hnd : l.Nodup := (List.nodup_finRange n).filter _
      have hsub : ∀ v ∈ l, v ∈ nbrs G u := fun v hv => by
        have hmem := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
        exact (mem_nbrs_iff G u v).mpr hmem.2
      have hcard : l.toFinset.card ≤ (nbrs G u).toFinset.card :=
        Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (nodup_nbrs G u)] at hcard
      exact le_trans hcard (hΔ u)
  simpa only [List.length_finRange] using hbound

/-- For every `k ≥ 2`, every clause in `kColorCNF G k` has length at most `k`. -/
theorem cnfMaxLen_kColorCNF_le {n k : Nat} (G : SimpleGraphSpec n) (hk : 2 ≤ k) :
    cnfMaxLen (kColorCNF G k) ≤ k := by
  refine cnfMaxLen_le_of_all fun cl hcl => ?_
  rcases (mem_kColorCNF_iff G k cl).mp hcl with ⟨v, rfl⟩ | ⟨u, v, c, _, _, rfl⟩
  · simp [colorTotalityClause, List.length_finRange]
  · simpa [edgeConflictClause] using hk

/-- For every `k ≥ 2`, every clause in `kColorFuncCNF G k` has length at most `k`. -/
theorem cnfMaxLen_kColorFuncCNF_le {n k : Nat} (G : SimpleGraphSpec n) (hk : 2 ≤ k) :
    cnfMaxLen (kColorFuncCNF G k) ≤ k := by
  refine cnfMaxLen_le_of_all fun cl hcl => ?_
  rcases (mem_kColorFuncCNF_iff G k cl).mp hcl with hkcl | ⟨v, c₁, c₂, _, rfl⟩
  · rcases (mem_kColorCNF_iff G k cl).mp hkcl with ⟨v, rfl⟩ | ⟨u, v, c, _, _, rfl⟩
    · simp [colorTotalityClause, List.length_finRange]
    · simpa [edgeConflictClause] using hk
  · simpa [atMostOneClause] using hk

/-- Linear-in-`n` symbol-size bound for `kColorCNF (lnHardGraph n k) k` (`3 ≤ k`). -/
theorem cnfSize_kColorCNF_lnHardGraph_le (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    cnfSize (kColorCNF (lnHardGraph n k) k) ≤
      2500000 * (k * k + 3 * k + 9) * (k + 1 + (3 * k + 9) * k * 3) * (n + 2) := by
  have h1 := cnfSize_kColorCNF_le (lnHardGraph n k) (k := k)
  have he : edgeCount (lnHardGraph n k) ≤ lnHardVerts n k * (3 * k + 9) :=
    edgeCount_le_of_hasMaxDeg (lnHardGraph_maxDeg n hk)
  have hV := lnHardVerts_le n hk
  calc cnfSize (kColorCNF (lnHardGraph n k) k)
      ≤ lnHardVerts n k * (k + 1) + edgeCount (lnHardGraph n k) * k * 3 := h1
    _ ≤ lnHardVerts n k * (k + 1) + (lnHardVerts n k * (3 * k + 9)) * k * 3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right k he)) _
    _ = lnHardVerts n k * (k + 1 + (3 * k + 9) * k * 3) := by ring
    _ ≤ (2500000 * (k * k + 3 * k + 9) * (n + 2)) * (k + 1 + (3 * k + 9) * k * 3) :=
        Nat.mul_le_mul_right _ hV
    _ = 2500000 * (k * k + 3 * k + 9) * (k + 1 + (3 * k + 9) * k * 3) * (n + 2) := by ring

/-- Linear-in-`n` symbol-size bound for `kColorFuncCNF (lnHardGraph n k) k` (`3 ≤ k`). -/
theorem cnfSize_kColorFuncCNF_lnHardGraph_le (n : Nat) {k : Nat} (hk : 3 ≤ k) :
    cnfSize (kColorFuncCNF (lnHardGraph n k) k) ≤
      2500000 * (k * k + 3 * k + 9) * (k + 1 + (3 * k + 9) * k * 3 + k * k * 3) * (n + 2) := by
  have h1 := cnfSize_kColorFuncCNF_le (lnHardGraph n k) (k := k)
  have he : edgeCount (lnHardGraph n k) ≤ lnHardVerts n k * (3 * k + 9) :=
    edgeCount_le_of_hasMaxDeg (lnHardGraph_maxDeg n hk)
  have hV := lnHardVerts_le n hk
  calc cnfSize (kColorFuncCNF (lnHardGraph n k) k)
      ≤ lnHardVerts n k * (k + 1) + edgeCount (lnHardGraph n k) * k * 3 +
          lnHardVerts n k * k * k * 3 := h1
    _ ≤ lnHardVerts n k * (k + 1) + (lnHardVerts n k * (3 * k + 9)) * k * 3 +
          lnHardVerts n k * k * k * 3 :=
        Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right k he)) _) _
    _ = lnHardVerts n k * (k + 1 + (3 * k + 9) * k * 3 + k * k * 3) := by ring
    _ ≤ (2500000 * (k * k + 3 * k + 9) * (n + 2)) *
          (k + 1 + (3 * k + 9) * k * 3 + k * k * 3) :=
        Nat.mul_le_mul_right _ hV
    _ = 2500000 * (k * k + 3 * k + 9) *
          (k + 1 + (3 * k + 9) * k * 3 + k * k * 3) * (n + 2) := by ring

end HardGraphFamily

/-! ## Section 2: All-Field Linear `Ω(n)` Degree Lower Bounds Across All Encodings -/

section LinearDegreeLowerBounds

private theorem baseCSP_deg_margin {n k : Nat} (hn : 160000 * k + 4000000 ≤ n) :
    n / 40000 + k + 10 ≤ ((n / 604) / 3 - 1 - 68) / 17 := by
  omega

/-- Exact margin-preserving `PCR` degree lower bound on `kColorCNF (lnHardGraph n k) k`
and `kColorFuncCNF (lnHardGraph n k) k`, giving `n / 40000 + k + 2 ≤ π.deg` for every field `F`
and `n ≥ 160000 * k + 4000000`. -/
theorem lnHardGraph_pcr_deg_lb_margin (F : Type) [Field F] {n k : Nat}
    (hk : 3 ≤ k) (hn : 160000 * k + 4000000 ≤ n) :
    (∀ π : PCRProof F (kColorCNF (lnHardGraph n k) k), n / 40000 + k + 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (kColorFuncCNF (lnHardGraph n k) k), n / 40000 + k + 2 ≤ π.deg) := by
  have hbase := (oneInThreeExpanderCSP_pc_pcr_deg_lb (F := F) (n := n) (by omega)).1
  have hmar := baseCSP_deg_margin hn
  have hred := pc_kColor_to_baseCSP_degree_preserve F (oneInThreeExpanderCSP n) hk
  refine ⟨fun π => ?_, fun π => ?_⟩
  · dsimp only [lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.2.2.2.2.1 π
    have hlb := hbase π'
    omega
  · dsimp only [lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.2.2.2.2.2.1 π
    have hlb := hbase π'
    omega

/-- **Lauria–Nordström All-Field Linear Degree Lower Bound
(`lauria_nordstrom_kColor_pc_linear_degree_lb`):**
For every `3 ≤ k`, every field `[Field F]` (char `0`, `2`, `3`, and all primes `p`), and every
`n ≥ 160000 * k + 4000000`:
1. `lnHardGraph n k` is non-`k`-colorable, has `O_k(n)` vertices
   (`≤ 2500000 * (k^2 + 3 * k + 9) * (n + 2)`), and has constant maximum degree `≤ 3 * k + 9`.
2. Every `PC_F` and `AlgNS_F` refutation of `kColorBoolPoly F (lnHardGraph n k) k` requires
   degree `> n / 40000`.
3. Every `PC_F`, `PCR_F`, and `AlgNS_F` refutation of both `kColorCNF (lnHardGraph n k) k` and
   `kColorFuncCNF (lnHardGraph n k) k` requires degree `> n / 40000`.
4. For any primitive `k`-th root of unity `ω : F` (`IsPrimKthRoot ω k`), every `PurePCProof F` and
   `PureNSRefutation F` of the Bayer–De Loera roots-of-unity encoding
   `kColorRootPoly F (lnHardGraph n k) k ω` requires degree `> n / 40000`. -/
theorem lauria_nordstrom_kColor_pc_linear_degree_lb (F : Type) [Field F] {n k : Nat}
    (hk : 3 ≤ k) (hn : 160000 * k + 4000000 ≤ n) :
    let G := lnHardGraph n k
    (¬ IsKColorable G k ∧
      HasMaxDeg G (3 * k + 9) ∧
      lnHardVerts n k ≤ 2500000 * (k * k + 3 * k + 9) * (n + 2)) ∧
    (∀ π : PCProof F (kColorBoolPoly F G k), n / 40000 < π.deg) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k), n / 40000 < π.deg) ∧
    (∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
    (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
    (∀ π : PCRProof F (kColorCNF G k), n / 40000 < π.deg) ∧
    (∀ π : PCRProof F (kColorFuncCNF G k), n / 40000 < π.deg) ∧
    (∀ π : AlgNSRefutation F ((kColorCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
    (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
    (∀ {ω : F}, IsPrimKthRoot ω k →
      (∀ π : PurePCProof F (kColorRootPoly F G k ω), n / 40000 < π.deg) ∧
      (∀ π : PureNSRefutation F (kColorRootPoly F G k ω), n / 40000 < π.deg)) := by
  intro G
  have hbase := (oneInThreeExpanderCSP_pc_pcr_deg_lb (F := F) (n := n) (by omega)).1
  have hmar := baseCSP_deg_margin hn
  have hred := pc_kColor_to_baseCSP_degree_preserve F (oneInThreeExpanderCSP n) hk
  have hpcCNF : ∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)), n / 40000 < π.deg :=
    fun π => by
      dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
      obtain ⟨π', hdeg'⟩ := hred.2.2.2.1 π
      have hlb := hbase π'
      omega
  refine ⟨⟨lnHardGraph_not_kColorable n hk, lnHardGraph_maxDeg n hk, lnHardVerts_le n hk⟩,
    ?_, ?_, hpcCNF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π
    dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.1 π
    have hlb := hbase π'
    omega
  · intro π
    dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.2.1 π
    obtain ⟨π_pc, hpc⟩ := algNS_to_pc_deg π'
    have hlb := hbase π_pc
    omega
  · intro π
    dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.2.2.1 π
    have hlb := hbase π'
    omega
  · intro π
    have h := (lnHardGraph_pcr_deg_lb_margin F hk hn).1 π
    omega
  · intro π
    have h := (lnHardGraph_pcr_deg_lb_margin F hk hn).2 π
    omega
  · intro π
    obtain ⟨π_pc, hpc⟩ := algNS_to_pc_deg π
    have hlb := hpcCNF π_pc
    omega
  · intro π
    dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
    obtain ⟨π', hdeg'⟩ := hred.2.2.2.2.2.2.1 π
    obtain ⟨π_pc, hpc⟩ := algNS_to_pc_deg π'
    have hlb := hbase π_pc
    omega
  · intro ω hω
    have hR := hred.2.2.2.2.2.2.2 hω
    refine ⟨fun π => ?_, fun π => ?_⟩
    · dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
      obtain ⟨π', hdeg'⟩ := hR.1 π
      have hlb := hbase π'
      omega
    · dsimp only [G, lnHardGraph, lnHardVerts] at π ⊢
      obtain ⟨π', hdeg'⟩ := hR.2 π
      obtain ⟨π_pc, hpc⟩ := algNS_to_pc_deg π'
      have hlb := hbase π_pc
      omega

end LinearDegreeLowerBounds

/-! ## Section 3: Exponential `2^{Ω_k(n)}` Monomial Size & CEI Gröbner / NulLA Defeat -/

section ExponentialSizeAndCEIDefeat

/-- Explicit field-independent constant `lnPCRConst k` for the exponential `2 ^ (n / lnPCRConst k)`
`PCR_F` monomial-size lower bound on `lnHardGraph n k`. -/
def lnPCRConst (k : Nat) : Nat :=
  64000000000000000 * k * (k * k + 3 * k + 9)

/-- `lnPCRConst k ≥ 160000 * k + 4000000` for every `3 ≤ k`. -/
theorem lnPCRConst_ge_deg_thresh {k : Nat} (hk : 3 ≤ k) :
    160000 * k + 4000000 ≤ lnPCRConst k := by
  dsimp only [lnPCRConst]
  have h1 : 27 ≤ k * k + 3 * k + 9 := by nlinarith
  have h2 : 81 ≤ k * (k * k + 3 * k + 9) := by nlinarith
  nlinarith

private theorem sq_div_ge_of_mul_le {q D B : Nat} (hB_pos : 0 < B) (hB_le : B ≤ D * q) :
    q / D ≤ q ^ 2 / B := by
  refine (Nat.le_div_iff_mul_le hB_pos).mpr ?_
  calc (q / D) * B
      ≤ (q / D) * (D * q) := Nat.mul_le_mul_left _ hB_le
    _ = ((q / D) * D) * q := by ring
    _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q D)
    _ = q ^ 2 := (sq q).symm

/-- **Uniform Field-Independent `PCR_F` Exponential Size & CEI Gröbner Defeat
(`lauria_nordstrom_kColor_pcr_and_cei_exp_lb`):**
For every `3 ≤ k`, letting `C := lnPCRConst k`:
for every `n ≥ C`, every field `[Field F]`:
1. Every `PCRProof F (kColorCNF (lnHardGraph n k) k)` and every
   `PCRProof F (kColorFuncCNF (lnHardGraph n k) k)` requires degree `> n / 40000` and monomial
   size `≥ 2 ^ (n / C)`.
2. For every `[DecidableEq F]` and every degree bound `d ≤ n / 40000`, ALL of the following
   return `none`:
   - `ceiGroebnerSearch (kColorBoolPoly F (lnHardGraph n k) k) d`,
   - `ceiGroebnerSearchCNF F (kColorCNF (lnHardGraph n k) k) d`,
   - `ceiGroebnerSearchCNF F (kColorFuncCNF (lnHardGraph n k) k) d`,
   - `ceiGroebnerSearchPCR F (kColorCNF (lnHardGraph n k) k) d`,
   - `ceiGroebnerSearchPCR F (kColorFuncCNF (lnHardGraph n k) k) d`,
   - `ceiPCSizeAutomate F (kColorCNF (lnHardGraph n k) k) d`, and
   - `ceiPCRSizeAutomate F (kColorCNF (lnHardGraph n k) k) d`. -/
theorem lauria_nordstrom_kColor_pcr_and_cei_exp_lb {k : Nat} (hk : 3 ≤ k) :
    let C := lnPCRConst k
    1 ≤ C ∧
    ∀ {n : Nat}, C ≤ n →
      ∀ (F : Type) [Field F],
        let G := lnHardGraph n k
        (∀ π : PCRProof F (kColorCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : PCRProof F (kColorFuncCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ [DecidableEq F] (d : Nat), d ≤ n / 40000 →
          ceiGroebnerSearch (kColorBoolPoly F G k) d = none ∧
          ceiGroebnerSearchCNF F (kColorCNF G k) d = none ∧
          ceiGroebnerSearchCNF F (kColorFuncCNF G k) d = none ∧
          ceiGroebnerSearchPCR F (kColorCNF G k) d = none ∧
          ceiGroebnerSearchPCR F (kColorFuncCNF G k) d = none ∧
          ceiPCSizeAutomate F (kColorCNF G k) d = none ∧
          ceiPCRSizeAutomate F (kColorCNF G k) d = none) := by
  intro C
  have hC_ge : 160000 * k + 4000000 ≤ C := lnPCRConst_ge_deg_thresh hk
  refine ⟨by omega, fun {n} hn F _ => ?_⟩
  intro G
  have hn_deg : 160000 * k + 4000000 ≤ n := le_trans hC_ge hn
  have hmar := lnHardGraph_pcr_deg_lb_margin F hk hn_deg
  have hlin := lauria_nordstrom_kColor_pc_linear_degree_lb F hk hn_deg
  let D := 1600000000000 * k * (k * k + 3 * k + 9)
  have hCD : C = 40000 * D := by
    dsimp only [C, lnPCRConst, D]; ring
  let q := n / 40000
  have hq_pos : 1 ≤ q := by dsimp only [q]; omega
  have hn_le_q : n + 2 ≤ 80000 * q := by dsimp only [q]; omega
  have hV_pos : 0 < lnHardVerts n k := lnHardVerts_pos n hk
  have hB_pos : 0 < 8 * (lnHardVerts n k * k) := by
    have hk_pos : 0 < k := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos hV_pos hk_pos)
  have hB_le : 8 * (lnHardVerts n k * k) ≤ D * q := by
    have hV := lnHardVerts_le n hk
    calc 8 * (lnHardVerts n k * k)
        ≤ 8 * ((2500000 * (k * k + 3 * k + 9) * (n + 2)) * k) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right k hV)
      _ = 20000000 * k * (k * k + 3 * k + 9) * (n + 2) := by ring
      _ ≤ 20000000 * k * (k * k + 3 * k + 9) * (80000 * q) :=
          Nat.mul_le_mul_left _ hn_le_q
      _ = D * q := by dsimp only [D]; ring
  have hexp_q : n / C ≤ q ^ 2 / (8 * (lnHardVerts n k * k)) := by
    rw [hCD, ← Nat.div_div_eq_div_mul]
    exact sq_div_ge_of_mul_le hB_pos hB_le
  refine ⟨fun π => ?_, fun π => ?_, fun d hd => ?_⟩
  · have hdeg : n / 40000 < π.deg := hlin.2.2.2.2.2.1 π
    have hsz := pcr_degree_to_monomial_size_lb hmar.1 π
    have hml : cnfMaxLen (kColorCNF G k) ≤ k := cnfMaxLen_kColorCNF_le G (by omega)
    have hsub : q ≤ n / 40000 + k + 2 - (cnfMaxLen (kColorCNF G k) + 1) := by
      dsimp only [q]; omega
    have hpow_le : n / C ≤
        (n / 40000 + k + 2 - (cnfMaxLen (kColorCNF G k) + 1)) ^ 2 /
          (8 * (lnHardVerts n k * k)) :=
      le_trans hexp_q (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2))
    exact ⟨hdeg, le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hsz⟩
  · have hdeg : n / 40000 < π.deg := hlin.2.2.2.2.2.2.1 π
    have hsz := pcr_degree_to_monomial_size_lb hmar.2 π
    have hml : cnfMaxLen (kColorFuncCNF G k) ≤ k := cnfMaxLen_kColorFuncCNF_le G (by omega)
    have hsub : q ≤ n / 40000 + k + 2 - (cnfMaxLen (kColorFuncCNF G k) + 1) := by
      dsimp only [q]; omega
    have hpow_le : n / C ≤
        (n / 40000 + k + 2 - (cnfMaxLen (kColorFuncCNF G k) + 1)) ^ 2 /
          (8 * (lnHardVerts n k * k)) :=
      le_trans hexp_q (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2))
    exact ⟨hdeg, le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hsz⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hs : ceiGroebnerSearch (kColorBoolPoly F G k) d with
      | none => rfl
      | some π =>
          have h1 := ceiGroebnerSearch_sound hs
          have h2 := hlin.2.1 π
          omega
    · cases hs : ceiGroebnerSearchCNF F (kColorCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ceiGroebnerSearch_sound hs
          have h2 := hlin.2.2.2.1 π
          omega
    · cases hs : ceiGroebnerSearchCNF F (kColorFuncCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ceiGroebnerSearch_sound hs
          have h2 := hlin.2.2.2.2.1 π
          omega
    · cases hs : ceiGroebnerSearchPCR F (kColorCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ceiGroebnerSearch_sound hs
          have h2 := hlin.2.2.2.2.2.1 π
          omega
    · cases hs : ceiGroebnerSearchPCR F (kColorFuncCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ceiGroebnerSearch_sound hs
          have h2 := hlin.2.2.2.2.2.2.1 π
          omega
    · cases hs : ceiPCSizeAutomate F (kColorCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ((cei_automates_pc_from_res F (kColorCNF G k)).1 d π hs).1
          have h2 := hlin.2.2.2.1 π
          omega
    · cases hs : ceiPCRSizeAutomate F (kColorCNF G k) d with
      | none => rfl
      | some π =>
          have h1 := ((cei_subexp_automates_pcr F (kColorCNF G k)).1 d π hs).1
          have h2 := hlin.2.2.2.2.2.1 π
          omega

/-- **All-Field Exponential Monomial-Size & Gröbner-Basis Lower Bound
(`lauria_nordstrom_kColor_groebner_exp_lb`):**
For every `3 ≤ k`:
1. **Field-independent `PCR_F` exponential size and CEI Gröbner defeat:** with uniform constant
   `C := lnPCRConst k`, for every `n ≥ C` and every field `F`, `PCR_F` on both `kColorCNF` and
   `kColorFuncCNF` of `lnHardGraph n k` requires degree `> n / 40000` and monomial size
   `≥ 2 ^ (n / C)`, and all degree-`d` (`d ≤ n / 40000`) CEI Gröbner searches and automators
   return `none`.
2. **All-field `PC_F` and `AlgNS_F` exponential monomial-size lower bounds:** for every field `F`,
   there exists `C_F ≥ 1` such that for all `n ≥ C_F`, every `PCProof F` and every
   `AlgNSRefutation F` of both `kColorCNF (lnHardGraph n k) k` and
   `kColorFuncCNF (lnHardGraph n k) k` requires monomial size `≥ 2 ^ (n / C_F)`. -/
theorem lauria_nordstrom_kColor_groebner_exp_lb {k : Nat} (hk : 3 ≤ k) :
    let C := lnPCRConst k
    (1 ≤ C ∧
      ∀ {n : Nat}, C ≤ n →
        ∀ (F : Type) [Field F],
          let G := lnHardGraph n k
          (∀ π : PCRProof F (kColorCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
          (∀ π : PCRProof F (kColorFuncCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
          (∀ [DecidableEq F] (d : Nat), d ≤ n / 40000 →
            ceiGroebnerSearch (kColorBoolPoly F G k) d = none ∧
            ceiGroebnerSearchCNF F (kColorCNF G k) d = none ∧
            ceiGroebnerSearchCNF F (kColorFuncCNF G k) d = none ∧
            ceiGroebnerSearchPCR F (kColorCNF G k) d = none ∧
            ceiGroebnerSearchPCR F (kColorFuncCNF G k) d = none ∧
            ceiPCSizeAutomate F (kColorCNF G k) d = none ∧
            ceiPCRSizeAutomate F (kColorCNF G k) d = none)) ∧
    (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧
      ∀ {n : Nat}, C_F ≤ n →
        let G := lnHardGraph n k
        (∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
        (∀ π : AlgNSRefutation F ((kColorCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
        (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
        (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
          2 ^ (n / C_F) ≤ π.size)) := by
  have hpcr := lauria_nordstrom_kColor_pcr_and_cei_exp_lb hk
  refine ⟨hpcr, fun F _ => ?_⟩
  let V : Nat → Nat := fun n => lnHardVerts n k * k
  have hV : ∀ n, V n ≤ (2500000 * (k * k + 3 * k + 9) * k) * (n + 2) := fun n => by
    dsimp only [V]
    calc lnHardVerts n k * k
        ≤ (2500000 * (k * k + 3 * k + 9) * (n + 2)) * k :=
          Nat.mul_le_mul_right k (lnHardVerts_le n hk)
      _ = 2500000 * (k * k + 3 * k + 9) * k * (n + 2) := by ring
  obtain ⟨C1, hC1, hpc1⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
    V (fun n => kColorCNF (lnHardGraph n k) k) hpcr.1 hV
    (fun n => cnfSize_kColorCNF_lnHardGraph_le n hk)
    (fun n hn π => (hpcr.2 hn F).1 π |>.2)
  obtain ⟨C2, hC2, hns1⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
    V (fun n => kColorCNF (lnHardGraph n k) k) hpcr.1 hV
    (fun n => cnfSize_kColorCNF_lnHardGraph_le n hk)
    (fun n hn π => (hpcr.2 hn F).1 π |>.2)
  obtain ⟨C3, hC3, hpc2⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
    V (fun n => kColorFuncCNF (lnHardGraph n k) k) hpcr.1 hV
    (fun n => cnfSize_kColorFuncCNF_lnHardGraph_le n hk)
    (fun n hn π => (hpcr.2 hn F).2.1 π |>.2)
  obtain ⟨C4, hC4, hns2⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
    V (fun n => kColorFuncCNF (lnHardGraph n k) k) hpcr.1 hV
    (fun n => cnfSize_kColorFuncCNF_lnHardGraph_le n hk)
    (fun n hn π => (hpcr.2 hn F).2.1 π |>.2)
  let CF := max C1 (max C2 (max C3 C4))
  have h1 : C1 ≤ CF := le_max_left _ _
  have h2 : C2 ≤ CF := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : C3 ≤ CF := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h4 : C4 ≤ CF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨CF, le_trans hC1 h1, fun {n} hn => ?_⟩
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_, fun π => ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left h1 hC1))
      (hpc1 n (le_trans h1 hn) π)
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left h2 hC2))
      (hns1 n (le_trans h2 hn) π)
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left h3 hC3))
      (hpc2 n (le_trans h3 hn) π)
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left h4 hC4))
      (hns2 n (le_trans h4 hn) π)

end ExponentialSizeAndCEIDefeat

/-! ## Section 4: Sharp `k = 2` vs. `k ≥ 3` Algebraic Phase Transition -/

section AlgebraicPhaseTransition

/-- **Universal `k = 2` Constant-Degree CEI Gröbner Automator Success
(`twoColor_cei_const_degree_ub`):**
Over **every** field `[Field F] [DecidableEq F]`, for **every** finite non-`2`-colorable graph
`G` on `n` vertices:
1. `kColorBoolPoly F G 2` admits a degree-`≤ 2`, linear-size (`≤ 156 * n + 20`) `PC_F` refutation
   and a degree-`≤ 3` `AlgNS_F` refutation;
2. `ceiGroebnerSearch (kColorBoolPoly F G 2) 2` succeeds and emits a degree-`≤ 2` `PC_F`
   refutation;
3. `ceiGroebnerSearchCNF F (kColorCNF G 2) 3` and `ceiGroebnerSearchPCR F (kColorCNF G 2) 3` both
   succeed and emit degree-`≤ 3` `PC_F` and `PCR_F` refutations. -/
theorem twoColor_cei_const_degree_ub (F : Type) [Field F] [DecidableEq F] {n : Nat}
    {G : SimpleGraphSpec n} (hnot : ¬ IsKColorable G 2) :
    (∃ π : PCProof F (kColorBoolPoly F G 2), π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
    (∃ π_ns : AlgNSRefutation F (kColorBoolPoly F G 2), π_ns.deg ≤ 3) ∧
    (∃ π : PCProof F (kColorBoolPoly F G 2),
      ceiGroebnerSearch (kColorBoolPoly F G 2) 2 = some π ∧ π.deg ≤ 2) ∧
    (∃ π : PCProof F ((kColorCNF G 2).map (clausePoly F)),
      ceiGroebnerSearchCNF F (kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3) ∧
    (∃ π : PCRProof F (kColorCNF G 2),
      ceiGroebnerSearchPCR F (kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3) := by
  obtain ⟨⟨π_pc, hdeg_pc, hsz_pc⟩, ⟨π_ns, hdeg_ns⟩⟩ := twoColor_pc_const_degree_ub F hnot
  obtain ⟨π_ceiB, hceiB, hdegB⟩ := ceiGroebnerSearch_complete π_pc hdeg_pc
  obtain ⟨π_res, hw_res, _⟩ := twoColorCNF_poly_dagRes hnot
  have hml2 : cnfMaxLen (kColorCNF G 2) ≤ 2 := cnfMaxLen_kColorCNF_le G (by decide)
  have hsim := dagRes_width_to_pcr_and_pc_degree F π_res
  obtain ⟨π_pcr0, hdeg_pcr0, _⟩ := hsim.1
  obtain ⟨π_pc0, hdeg_pc0⟩ := hsim.2.1
  have hdeg_pcr3 : π_pcr0.deg ≤ 3 := le_trans hdeg_pcr0 (max_le (by omega) (by omega))
  have hdeg_pc3 : π_pc0.deg ≤ 3 := le_trans hdeg_pc0 (max_le (by omega) (by omega))
  obtain ⟨π_ceiCNF, hceiCNF, hdegCNF⟩ := ceiGroebnerSearch_complete π_pc0 hdeg_pc3
  obtain ⟨π_ceiPCR, hceiPCR, hdegPCR⟩ := ceiGroebnerSearch_complete π_pcr0 hdeg_pcr3
  exact ⟨⟨π_pc, hdeg_pc, hsz_pc⟩, ⟨π_ns, hdeg_ns⟩,
    ⟨π_ceiB, hceiB, hdegB⟩, ⟨π_ceiCNF, hceiCNF, hdegCNF⟩, ⟨π_ceiPCR, hceiPCR, hdegPCR⟩⟩

/-- **Sharp `k = 2` vs. `k ≥ 3` Algebraic & Gröbner-Basis Phase Transition
(`kColor_algebraic_dichotomy_k2_vs_k3`):**
Unifies the universal `k = 2` constant-degree algebraic collapse (every non-`2`-colorable graph,
every field `F`) against the Lauria–Nordström `k ≥ 3` bounded-degree hardness wall (`Ω(n)` degree
across Boolean, CNF, FuncCNF, and Bayer–De Loera roots-of-unity encodings; `2^{Ω_k(n)}` monomial
size in `PCR_F`, `PC_F`, `AlgNS_F`; complete CEI Gröbner defeat for all `d ≤ n / 40000`). -/
theorem kColor_algebraic_dichotomy_k2_vs_k3 :
    -- k = 2: universal constant-degree collapse over every field
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} {G : SimpleGraphSpec n},
      ¬ IsKColorable G 2 →
      (∃ π : PCProof F (kColorBoolPoly F G 2), π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
      (∃ π_ns : AlgNSRefutation F (kColorBoolPoly F G 2), π_ns.deg ≤ 3) ∧
      (∃ π : PCProof F (kColorBoolPoly F G 2),
        ceiGroebnerSearch (kColorBoolPoly F G 2) 2 = some π ∧ π.deg ≤ 2) ∧
      (∃ π : PCProof F ((kColorCNF G 2).map (clausePoly F)),
        ceiGroebnerSearchCNF F (kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3) ∧
      (∃ π : PCRProof F (kColorCNF G 2),
        ceiGroebnerSearchPCR F (kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3)) ∧
    -- k >= 3: bounded-degree all-field linear degree, exponential size, and CEI defeat
    (∀ {k : Nat}, 3 ≤ k →
      (∀ (F : Type) [Field F] {n : Nat}, 160000 * k + 4000000 ≤ n →
        let G := lnHardGraph n k
        (¬ IsKColorable G k ∧
          HasMaxDeg G (3 * k + 9) ∧
          lnHardVerts n k ≤ 2500000 * (k * k + 3 * k + 9) * (n + 2)) ∧
        (∀ π : PCProof F (kColorBoolPoly F G k), n / 40000 < π.deg) ∧
        (∀ π : AlgNSRefutation F (kColorBoolPoly F G k), n / 40000 < π.deg) ∧
        (∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
        (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
        (∀ π : PCRProof F (kColorCNF G k), n / 40000 < π.deg) ∧
        (∀ π : PCRProof F (kColorFuncCNF G k), n / 40000 < π.deg) ∧
        (∀ π : AlgNSRefutation F ((kColorCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
        (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)), n / 40000 < π.deg) ∧
        (∀ {ω : F}, IsPrimKthRoot ω k →
          (∀ π : PurePCProof F (kColorRootPoly F G k ω), n / 40000 < π.deg) ∧
          (∀ π : PureNSRefutation F (kColorRootPoly F G k ω), n / 40000 < π.deg))) ∧
      (let C := lnPCRConst k
       1 ≤ C ∧
       ∀ {n : Nat}, C ≤ n →
         ∀ (F : Type) [Field F],
           let G := lnHardGraph n k
           (∀ π : PCRProof F (kColorCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
           (∀ π : PCRProof F (kColorFuncCNF G k), n / 40000 < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
           (∀ [DecidableEq F] (d : Nat), d ≤ n / 40000 →
             ceiGroebnerSearch (kColorBoolPoly F G k) d = none ∧
             ceiGroebnerSearchCNF F (kColorCNF G k) d = none ∧
             ceiGroebnerSearchCNF F (kColorFuncCNF G k) d = none ∧
             ceiGroebnerSearchPCR F (kColorCNF G k) d = none ∧
             ceiGroebnerSearchPCR F (kColorFuncCNF G k) d = none ∧
             ceiPCSizeAutomate F (kColorCNF G k) d = none ∧
             ceiPCRSizeAutomate F (kColorCNF G k) d = none)) ∧
      (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧
        ∀ {n : Nat}, C_F ≤ n →
          let G := lnHardGraph n k
          (∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
          (∀ π : AlgNSRefutation F ((kColorCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
          (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
          (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
            2 ^ (n / C_F) ≤ π.size))) :=
  ⟨fun F _ _ {_ _} hnot => twoColor_cei_const_degree_ub F hnot,
   fun {_} hk =>
     ⟨fun F _ {_} hn => lauria_nordstrom_kColor_pc_linear_degree_lb F hk hn,
      (lauria_nordstrom_kColor_groebner_exp_lb hk).1,
      (lauria_nordstrom_kColor_groebner_exp_lb hk).2⟩⟩

end AlgebraicPhaseTransition

end PNP.LauriaNordstromColoringGroebnerLB
