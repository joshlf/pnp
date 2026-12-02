/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResolutionDepthAndSearchTreeCore
import PNP.UrquhartDepthAdversaryEngine
import PNP.AlekhnovichRazborovTseitinWidthLB
import PNP.AlekhnovichRazborovExpanderPC
import PNP.BonetGalesiWidthOptimalityLB
import PNP.ResXorLinearAlgebraCore
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Unconditional Resolution Depth Lower Bounds: Tseitin, `PHP_n`, Pebbling, & `MGT(G)`

Establishes four unconditional resolution-depth lower-bound and separation theorems matching
Urquhart (*Studia Logica* 99(1–3):349–364, 2011), Ben-Sasson–Wigderson (2001), and
Esteban–Torán (2001):

1. **Tseitin Expanders & `Res(⊕)` / `PC_{𝔽₂}` Contrast (`Section 1`):**
   - `explicit_mgt_tseitin_depth_lb`: on `G := simpleGraphToTseitin (explicitMGTGraph n)`
     (`n ≥ 64`, max degree `≤ 22`, `N = G.numE ≤ 22 * n` variables), every `DAGResProof`,
     `TreeResProof`, and `SearchDT` of `tseitinCNF G charge` (odd total charge) requires
     linear depth `≥ n / 93` (hence `≥ N / 2046 = Ω(N)`) and exponential `DAGRes` size
     `≥ 2 ^ ((n / 93 - 22) ^ 2 / (176 * n))`, while `ParityExtendedResProof` refutes it in
     `≤ 2 * n + 1` steps and `DAGResXorProof` (`Res(⊕)`) refutes it in polynomial size.
   - `expanderMod2_depth_vs_pcF2`: on `expanderMod2CNF n` (`n ≥ 1208`), every `DAGResProof`
     requires linear depth `≥ 2 * ((n / 604) / 2 + 1) = Ω(n)` and exponential size `2^{Ω(n)}`,
     while `PC_{𝔽₂}` and `PCR_{𝔽₂}` refute it in polynomial size.
   - `grid4_tseitin_depth_vs_resXor`: on `gridTseitinCNF m hm`, `dagResDepth ≥ m ^ 3 / 9`
     vs. `≤ 2 * m ^ 4 + 1` `ParityExtendedResProof` steps.

2. **Pigeonhole Principle `phpCNF n` Exact Asymptotic Depth `Θ(n²) = Θ(N)` (`Section 2`):**
   - `phpGreedyAdversary`: greedy matching `DepthAdversary (phpCNF n) (2 * n - 1)` for `1 ≤ n`,
     giving `2 * n ≤ dagResDepth π` (hence `n ≤ dagResDepth π` for all `n`).
   - `phpDelayedMatchingAdversary`: delayed-matching `DepthAdversary` with threshold `T = n / 2`
     and invariant `unmatchedUnassignedCount ρ ms i + ms.length ≥ T`, proving the sharp quadratic
     lower bound `n ^ 2 / 8 ≤ dagResDepth π` (linear `Ω(N)` in the variable count
     `N = (n + 1) * n`), paired with the matching `≤ (n + 1) * n` upper bound (`depth = Θ(N)`),
     contrasted with `2^{Ω(n)}` `TreeRes` size and `O(log(S + n))`-depth `NC¹`-Frege compilation.

3. **Urquhart (2011) Poly-Size & `O(1)`-Width vs. Large-Depth Separation (`Section 3`):**
   - Explicit Pyramid Pebbling 3-CNF `pebPyrCNF h` (`h ≥ 1`, `N = h * (h + 1) / 2` variables,
     `cnfWidth ≤ 3`).
   - Linear-size, constant-width `DAGRes` upper bound (`pebPyrCNF_linear_constWidth_dagRes_ub`:
     size `≤ 3 * N + 2`, width `≤ 3`).
   - Disjoint Rays Lemma (`pyramid_disjoint_rays_card_lb`) and Sub-Pyramid Potential Adversary
     (`pebPyrAdversary h`), proving unconditionally `h ≤ dagResDepth π` (`= Ω(√N)`) together
     with the matching `≤ 2 * h` top-down `SearchDT` upper bound (`depth = Θ(√N)`).
   - `dagRes_not_polylog_depth_compressible`: `DAGRes` proofs of linear size and width `≤ 3`
     cannot be depth-compressed to `O(polylog N)` depth (contrasting with Spira/Bonet–Buss
     `O(log S)`-depth Frege balancing).

4. **Modified Graph Ordering Principle `MGT(G)` Size–Depth–TreeRes Trade-Off (`Section 4`):**
   - `mgt_polysize_vs_depth_and_treeRes`: `mgtCNF (explicitMGTGraph n)` (`n ≥ 512`, `N = n^2`,
     `cnfWidth ≤ 22`) has `O(n^3) = O(N^{3/2})` `DAGRes` size yet `≥ n / 256 = Ω(√N)`
     `DAGRes` depth and `≥ 2 ^ (n / 256 - 22) = 2^{Ω(√N)}` `TreeRes` size.

## References

- Alasdair Urquhart (2011), *The Depth of Resolution Proofs*, Studia Logica 99(1–3), 349–364,
  `doi:10.1007/s11225-011-9356-9`.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*, Inform. and Comput.
  171(1), 84–97.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UrquhartTseitinAndPHPDepthLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.AlekhnovichRazborovExpanderPC
open PNP.AlgebraicProofCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.BussFregePHP (cnfSize)
open PNP.ResXorLinearAlgebraCore
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.UrquhartDepthAdversaryEngine

/-! ## Section 1: Tseitin Expander Linear `Ω(n)` Depth & `Res(⊕)` / `PC_{𝔽₂}` Contrast -/

/-- **Explicit Constant-Degree Expander Tseitin Linear Depth Lower Bound & `Res(⊕)` Contrast
(`explicit_mgt_tseitin_depth_lb`):**
For every `n ≥ 64` and odd total charge on `G := simpleGraphToTseitin (explicitMGTGraph n)`
(`maxDeg ≤ 22`, `N = G.numE ≤ 22 * n` variables):
1. Every `DAGResProof`, `TreeResProof`, and `SearchDT` of `tseitinCNF G charge` has depth/height
   at least `n / 93` (hence `N / 2046 ≤ dagResDepth π`, linear in variable count `N`), and
   `DAGRes` size `≥ 2 ^ ((n / 93 - 22) ^ 2 / (176 * n))`.
2. In stark contrast, `ParityExtendedResProof` refutes `tseitinCNF G charge` in `≤ 2 * n + 1`
   steps, and `DAGResXorProof` (`Res(⊕)`) refutes it in polynomial size. -/
theorem explicit_mgt_tseitin_depth_lb (n : Nat) (hn : 64 ≤ n)
    (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true) :
    let G := simpleGraphToTseitin (explicitMGTGraph n)
    G.numE ≤ 22 * n ∧
    (∀ π : DAGResProof (tseitinCNF G charge),
      n / 93 ≤ dagResDepth π ∧
      G.numE / 2046 ≤ dagResDepth π ∧
      2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof (tseitinCNF G charge), n / 93 ≤ treeResProofHeight t) ∧
    (∀ T : SearchDT (tseitinCNF G charge), n / 93 ≤ searchDTProofHeight T) ∧
    (∃ πP : ParityExtendedResProof (tseitinCNF G charge), πP.size ≤ 2 * n + 1) ∧
    (∃ δ : DAGResXorProof (tseitinCNF G charge),
      δ.size ≤ (10 * cnfSize (tseitinCNF G charge) + 4) * (2 * n + 1) + 1) := by
  intro G
  obtain ⟨_, hnumE, _, _, hdag⟩ := explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd
  have hw : ∀ π : DAGResProof (tseitinCNF G charge), n / 93 ≤ π.width := fun π => (hdag π).1
  have hdlb := (width_lb_implies_depth_lb hw).1
  have hlinE : G.numE / 2046 ≤ n / 93 := by
    have h1 : G.numE / 2046 ≤ (22 * n) / 2046 := Nat.div_le_div_right hnumE
    have h2 : (22 * n) / (22 * 93) = n / 93 := Nat.mul_div_mul_left n 93 (by decide)
    exact Nat.le_trans h1 (by simpa using Nat.le_of_eq h2)
  obtain ⟨πP, hπP⟩ := tseitin_parity_refutation_linear G charge hodd
  obtain ⟨δ, hδ⟩ := parityExtended_to_dagResXor πP
  have hδ_le : δ.size ≤ (10 * cnfSize (tseitinCNF G charge) + 4) * (2 * n + 1) + 1 := by
    have hmul : (10 * cnfSize (tseitinCNF G charge) + 4) * πP.size ≤
        (10 * cnfSize (tseitinCNF G charge) + 4) * (2 * n + 1) :=
      Nat.mul_le_mul_left _ hπP
    omega
  exact ⟨hnumE,
    fun π => ⟨hdlb.1 π, Nat.le_trans hlinE (hdlb.1 π), (hdag π).2⟩,
    hdlb.2.1, hdlb.2.2, ⟨πP, hπP⟩, ⟨δ, hδ_le⟩⟩

/-- **Boundary-Expander `𝔽₂` Linear System Linear Depth Lower Bound vs. `PC_{𝔽₂}` Polynomial
Upper Bound (`expanderMod2_depth_vs_pcF2`):**
On `expanderMod2CNF n` (`n ≥ 1208`, `n` variables, initial width `≤ 8`), every `DAGResProof`,
`TreeResProof`, and `SearchDT` requires linear depth `≥ 2 * ((n / 604) / 2 + 1) = Ω(n)` and
exponential `DAGRes` size `2^{Ω(n)}`, whereas `PC_{𝔽₂}` and `PCR_{𝔽₂}` admit polynomial-size
refutations for every `n`. -/
theorem expanderMod2_depth_vs_pcF2 :
    (∀ n : Nat, 1208 ≤ n →
      let W := 2 * ((n / 604) / 2 + 1)
      (∀ π : DAGResProof (expanderMod2CNF n),
        W ≤ dagResDepth π ∧ 2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ t : TreeResProof (expanderMod2CNF n), W ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT (expanderMod2CNF n), W ≤ searchDTProofHeight T)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : PCProof (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))),
        π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : PCRProof (ZMod 2) (expanderMod2CNF n), π.size ≤ C * (n + 2) ^ d) := by
  refine ⟨fun n hn => ?_, expanderMod2_Mod3_pcr_pc_poly_upper_bounds.2.1,
    expanderMod2_Mod3_pcr_pc_poly_upper_bounds.1⟩
  intro W
  obtain ⟨hw, hsz⟩ := expanderMod2CNF_dagRes_lower_bound hn
  have hdlb := (width_lb_implies_depth_lb hw).1
  exact ⟨fun π => ⟨hdlb.1 π, hsz π⟩, hdlb.2.1, hdlb.2.2⟩

/-- **4D-Grid Tseitin `Ω(m³) = Ω(N^{3/4})` Depth Lower Bound vs. Linear `O(N)` `Res(⊕)`:**
For every `m ≥ 2`, every `DAGResProof` of `gridTseitinCNF m hm` requires depth `≥ m ^ 3 / 9`
and size `≥ 2 ^ (m ^ 2 / 4096)`, while `ParityExtendedResProof` refutes it in `≤ 2 * m ^ 4 + 1`
steps. -/
theorem grid4_tseitin_depth_vs_resXor (m : Nat) (hm : 2 ≤ m) :
    (∀ π : DAGResProof (gridTseitinCNF m hm),
      m ^ 3 / 9 ≤ dagResDepth π ∧ 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∃ πP : ParityExtendedResProof (gridTseitinCNF m hm), πP.size ≤ 2 * m ^ 4 + 1) := by
  have hw : ∀ π : DAGResProof (gridTseitinCNF m hm), m ^ 3 / 9 ≤ π.width :=
    fun π => gridTseitin_dag_width_lower_bound m hm π
  have hdlb := (width_lb_implies_depth_lb hw).1.1
  exact ⟨fun π => ⟨hdlb π, gridTseitin_dag_resolution_lower_bound m hm π⟩,
    gridTseitin_parity_refutation_linear m hm⟩

/-! ## Section 2: Pigeonhole Principle `PHP_n` Exact Asymptotic Depth `Θ(n²) = Θ(N)` -/

/-- Greedy matching invariant for `phpCNF n`: partial bijection on `true` entries plus every
`false` entry witnessed by either its pigeon or its hole being matched. -/
def phpGreedyInv (n : Nat) (ρ : PartialAssign ((n + 1) * n)) : Prop :=
  (∀ i j₁ j₂, ρ (phpVar n i j₁) = some true → ρ (phpVar n i j₂) = some true → j₁ = j₂) ∧
  (∀ i₁ i₂ j, ρ (phpVar n i₁ j) = some true → ρ (phpVar n i₂ j) = some true → i₁ = i₂) ∧
  (∀ i j, ρ (phpVar n i j) = some false → pigeonMatched ρ i ∨ holeUsed ρ j)

private theorem phpVar_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpVar n i₁ j₁ = phpVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hi : i₁.val = i₂.val := by
    rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      have := j₁.isLt; omega
    · exact heq
    · have : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      have := j₂.isLt; omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private theorem phpGreedyInv_no_falsified_of_card_lt (n : Nat)
    (ρ : PartialAssign ((n + 1) * n)) (hinv : phpGreedyInv n ρ) (hlt : assignCard ρ < 2 * n) :
    CNF.hasFalsifiedClause ρ (phpCNF n) = false := by
  obtain ⟨hrow, hcol, hwit⟩ := hinv
  cases hhas : CNF.hasFalsifiedClause ρ (phpCNF n) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq] at hc_mem
      rcases hc_mem with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨h12, _⟩, j, _, rfl⟩
      · have htot : ∀ j : Fin n, ρ (phpVar n i j) = some false := fun j =>
          (Clause.falsifiedBy_iff ρ _).mp hc_fal ⟨phpVar n i j, true⟩
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        have hunm : ¬ pigeonMatched ρ i := by
          rintro ⟨j, hj⟩; rw [htot j] at hj; cases hj
        let findPigeon : Fin n → Fin (n + 1) := fun j =>
          ((List.finRange (n + 1)).find? (fun i' => ρ (phpVar n i' j) == some true)).getD
            ⟨0, Nat.succ_pos n⟩
        have hfind_true : ∀ j : Fin n, ρ (phpVar n (findPigeon j) j) = some true := by
          intro j
          rcases hwit i j (htot j) with hpm | ⟨i', hi'⟩
          · exact False.elim (hunm hpm)
          · dsimp only [findPigeon]
            cases hf : (List.finRange (n + 1)).find? (fun p => ρ (phpVar n p j) == some true) with
            | none =>
                exfalso
                have hno := List.find?_eq_none.mp hf i' (List.mem_finRange i')
                rw [hi'] at hno; exact hno rfl
            | some p =>
                dsimp only [Option.getD]
                exact eq_of_beq (List.find?_some (p := fun q => ρ (phpVar n q j) == some true) hf)
        let lFalse : List (Fin ((n + 1) * n)) := (List.finRange n).map (fun j => phpVar n i j)
        let lTrue : List (Fin ((n + 1) * n)) :=
          (List.finRange n).map (fun j => phpVar n (findPigeon j) j)
        have hndF : lFalse.Nodup :=
          (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mpr
            fun _ _ _ _ heq => (phpVar_inj heq).2
        have hndT : lTrue.Nodup :=
          (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mpr
            fun _ _ _ _ heq => (phpVar_inj heq).2
        have hdisj : ∀ x ∈ lFalse, ∀ y ∈ lTrue, x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hy
          have hf1 := htot j₁
          have ht2 := hfind_true j₂
          rw [h2] at ht2
          rw [hf1] at ht2; cases ht2
        have hndAll : (lFalse ++ lTrue).Nodup := List.nodup_append.mpr ⟨hndF, hndT, hdisj⟩
        have hsub : ∀ v ∈ lFalse ++ lTrue, v ∈ assignDom ρ := by
          intro v hv
          rw [mem_assignDom_iff]
          rcases List.mem_append.mp hv with hf | ht
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rw [htot j]; rfl
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; rw [hfind_true j]; rfl
        have hle := nodup_length_le_of_subset _ _ hndAll hsub
        have hlen : (lFalse ++ lTrue).length = 2 * n := by
          simp only [List.length_append, lFalse, lTrue, List.length_map, List.length_finRange]
          omega
        rw [hlen] at hle
        dsimp only [assignCard] at hlt
        omega
      · have hc := (Clause.falsifiedBy_iff ρ _).mp hc_fal
        have h1 := hc ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
        have h2 := hc ⟨phpVar n i₂ j, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Bool.not_false] at h1 h2
        have heq := hcol i₁ i₂ j h1 h2
        subst heq
        omega

/-- **Greedy Matching `DepthAdversary` for `phpCNF n` (`1 ≤ n`):**
Survives `2 * n - 1` adaptive queries without falsifying any clause of `phpCNF n`. -/
def phpGreedyAdversary (n : Nat) (hn : 1 ≤ n) : DepthAdversary (phpCNF n) (2 * n - 1) :=
  DepthAdversary.ofBoundedInvariant (phpCNF n) (2 * n - 1) (phpGreedyInv n)
    ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    (fun ρ hinv hle => phpGreedyInv_no_falsified_of_card_lt n ρ hinv (by omega))
    (fun ρ hinv _ v hv => by
      obtain ⟨hrow, hcol, hwit⟩ := hinv
      let ij := decodePhpVar n v
      let i := ij.1
      let j := ij.2
      have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
      have hpres : ∀ (b : Bool) a c, ρ (phpVar n a c) = some true →
          assignSet ρ v b (phpVar n a c) = some true := fun b a c hac => by
        have hne : phpVar n a c ≠ v := fun heq => by rw [heq, hv] at hac; cases hac
        rw [assignSet_ne ρ hne]; exact hac
      let pHit : Bool := (List.finRange n).any (fun j' => ρ (phpVar n i j') == some true)
      let hHit : Bool := (List.finRange (n + 1)).any (fun i' => ρ (phpVar n i' j) == some true)
      by_cases hblock : pHit = true ∨ hHit = true
      · refine ⟨false, ?_, ?_, ?_⟩
        · intro a b₁ b₂ hb₁ hb₂
          have hne₁ : phpVar n a b₁ ≠ v := fun heq => by rw [heq, assignSet_self] at hb₁; cases hb₁
          have hne₂ : phpVar n a b₂ ≠ v := fun heq => by rw [heq, assignSet_self] at hb₂; cases hb₂
          rw [assignSet_ne ρ hne₁] at hb₁; rw [assignSet_ne ρ hne₂] at hb₂
          exact hrow a b₁ b₂ hb₁ hb₂
        · intro a₁ a₂ b ha₁ ha₂
          have hne₁ : phpVar n a₁ b ≠ v := fun heq => by rw [heq, assignSet_self] at ha₁; cases ha₁
          have hne₂ : phpVar n a₂ b ≠ v := fun heq => by rw [heq, assignSet_self] at ha₂; cases ha₂
          rw [assignSet_ne ρ hne₁] at ha₁; rw [assignSet_ne ρ hne₂] at ha₂
          exact hcol a₁ a₂ b ha₁ ha₂
        · intro a b hab
          by_cases heq : phpVar n a b = v
          · obtain ⟨rfl, rfl⟩ := phpVar_inj (heq.trans hv_eq.symm)
            rcases hblock with hp | hh
            · obtain ⟨j', _, hj'⟩ := List.any_eq_true.mp hp
              exact Or.inl ⟨j', hpres false i j' (eq_of_beq hj')⟩
            · obtain ⟨i', _, hi'⟩ := List.any_eq_true.mp hh
              exact Or.inr ⟨i', hpres false i' j (eq_of_beq hi')⟩
          · rw [assignSet_ne ρ heq] at hab
            rcases hwit a b hab with ⟨j', hj'⟩ | ⟨i', hi'⟩
            · exact Or.inl ⟨j', hpres false a j' hj'⟩
            · exact Or.inr ⟨i', hpres false i' b hi'⟩
      · have hpF : ∀ j' : Fin n, ρ (phpVar n i j') ≠ some true := by
          intro j' hj'
          apply hblock; left
          exact List.any_eq_true.mpr ⟨j', List.mem_finRange j', beq_iff_eq.mpr hj'⟩
        have hhF : ∀ i' : Fin (n + 1), ρ (phpVar n i' j) ≠ some true := by
          intro i' hi'
          apply hblock; right
          exact List.any_eq_true.mpr ⟨i', List.mem_finRange i', beq_iff_eq.mpr hi'⟩
        refine ⟨true, ?_, ?_, ?_⟩
        · intro a b₁ b₂ hb₁ hb₂
          by_cases h1 : phpVar n a b₁ = v
          · obtain ⟨rfl, rfl⟩ := phpVar_inj (h1.trans hv_eq.symm)
            by_cases h2 : phpVar n i b₂ = v
            · exact (phpVar_inj (h2.trans hv_eq.symm)).2.symm
            · rw [assignSet_ne ρ h2] at hb₂; exact False.elim (hpF b₂ hb₂)
          · rw [assignSet_ne ρ h1] at hb₁
            by_cases h2 : phpVar n a b₂ = v
            · obtain ⟨rfl, rfl⟩ := phpVar_inj (h2.trans hv_eq.symm)
              exact False.elim (hpF b₁ hb₁)
            · rw [assignSet_ne ρ h2] at hb₂; exact hrow a b₁ b₂ hb₁ hb₂
        · intro a₁ a₂ b ha₁ ha₂
          by_cases h1 : phpVar n a₁ b = v
          · obtain ⟨rfl, rfl⟩ := phpVar_inj (h1.trans hv_eq.symm)
            by_cases h2 : phpVar n a₂ j = v
            · exact (phpVar_inj (h2.trans hv_eq.symm)).1.symm
            · rw [assignSet_ne ρ h2] at ha₂; exact False.elim (hhF a₂ ha₂)
          · rw [assignSet_ne ρ h1] at ha₁
            by_cases h2 : phpVar n a₂ b = v
            · obtain ⟨rfl, rfl⟩ := phpVar_inj (h2.trans hv_eq.symm)
              exact False.elim (hhF a₁ ha₁)
            · rw [assignSet_ne ρ h2] at ha₂; exact hcol a₁ a₂ b ha₁ ha₂
        · intro a b hab
          have hne : phpVar n a b ≠ v := fun heq => by rw [heq, assignSet_self] at hab; cases hab
          rw [assignSet_ne ρ hne] at hab
          rcases hwit a b hab with ⟨j', hj'⟩ | ⟨i', hi'⟩
          · exact Or.inl ⟨j', hpres true a j' hj'⟩
          · exact Or.inr ⟨i', hpres true i' b hi'⟩)

/-- **Linear `2 * n` Depth Lower Bound on `phpCNF n` (All `n : Nat`):**
Every `DAGResProof`, `TreeResProof`, and `SearchDT` of `phpCNF n` has depth/height `≥ 2 * n`. -/
theorem php_linear_depth_lb (n : Nat) :
    (∀ π : DAGResProof (phpCNF n), 2 * n ≤ dagResDepth π) ∧
      (∀ t : TreeResProof (phpCNF n), 2 * n ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT (phpCNF n), 2 * n ≤ searchDTProofHeight T) := by
  cases n with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ m =>
      have h := depth_lb_of_adversary (phpGreedyAdversary (m + 1) (Nat.succ_pos m))
      exact ⟨fun π => by have := h.2.2.1 π; omega,
        fun t => by have := h.2.1 t; omega,
        fun T => by have := h.1 T; omega⟩

/-- Number of unassigned, unmatched holes available to pigeon `i` under `(ρ, ms)`. -/
def phpAvailCount (n : Nat) (ρ : PartialAssign ((n + 1) * n))
    (ms : List (Fin (n + 1) × Fin n)) (i : Fin (n + 1)) : Nat :=
  ((List.finRange n).filter fun j =>
    (ρ (phpVar n i j)).isNone && !decide (j ∈ ms.map Prod.snd)).length

/-- Number of `false`-assigned holes in row `i` under `ρ`. -/
def phpRowFalseCount (n : Nat) (ρ : PartialAssign ((n + 1) * n)) (i : Fin (n + 1)) : Nat :=
  ((List.finRange n).filter fun j => ρ (phpVar n i j) == some false).length

/-- Number of assigned variables in row `i` under `ρ`. -/
def phpRowAssignedCount (n : Nat) (ρ : PartialAssign ((n + 1) * n)) (i : Fin (n + 1)) : Nat :=
  ((List.finRange n).filter fun j => (ρ (phpVar n i j)).isSome).length

/-- Quadratic budget sum `∑_{k = 0}^{m - 1} (n - T - k + 1)` for the delayed-matching adversary. -/
def phpQuadSum (n T : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => phpQuadSum n T m + (n - T - m + 1)

private theorem phpQuadSum_mono (n T : Nat) {a b : Nat} (h : a ≤ b) :
    phpQuadSum n T a ≤ phpQuadSum n T b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      dsimp only [Nat.add_succ, phpQuadSum]
      omega

private theorem phpQuadSum_ge_sq_div8 (n : Nat) :
    n ^ 2 / 8 ≤ phpQuadSum n (n / 2) (n / 2) := by
  by_cases hn : n < 2
  · have h0 : n ^ 2 / 8 = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    rw [h0]; exact Nat.zero_le _
  · set T := n / 2
    have hT1 : 1 ≤ T := by omega
    have hTn : T ≤ n - T := by omega
    have haux : ∀ m : Nat, m ≤ T →
        m * (2 * T + 3 - m) ≤ 2 * phpQuadSum n T m := by
      intro m
      induction m with
      | zero => intro _; simp [phpQuadSum]
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          dsimp only [phpQuadSum]
          have hterm : T - k + 1 ≤ n - T - k + 1 := by omega
          have halg : (k + 1) * (2 * T + 3 - (k + 1)) =
              k * (2 * T + 3 - k) + 2 * (T - k + 1) := by
            zify [show k ≤ 2 * T + 3 by omega,
                  show k + 1 ≤ 2 * T + 3 by omega,
                  show k ≤ T by omega]
            ring
          omega
    have h1 := haux T (Nat.le_refl T)
    have hsub : 2 * T + 3 - T = T + 3 := by omega
    rw [hsub] at h1
    have h2 : n ^ 2 ≤ 4 * (T * (T + 3)) := by
      have hq : n = 2 * T + n % 2 := by omega
      have hr : n % 2 ≤ 1 := by omega
      set r := n % 2
      have hpow : n ^ 2 = (2 * T + r) * (2 * T + r) := by rw [hq, Nat.pow_two]
      rw [hpow]
      nlinarith
    omega

/-- State for the delayed-matching quadratic `PHP_n` depth adversary. -/
structure PHPQuadState (n : Nat) where
  -- Current partial assignment.
  assign : PartialAssign ((n + 1) * n)
  -- Chronological list of matched `(pigeon, hole)` pairs.
  pairs : List (Fin (n + 1) × Fin n)

/-- Delayed-matching invariant with threshold `T = n / 2`. -/
def phpQuadInv (n : Nat) (s : PHPQuadState n) : Prop :=
  (s.pairs.map Prod.fst).Nodup ∧
  (s.pairs.map Prod.snd).Nodup ∧
  (∀ i j, s.assign (phpVar n i j) = some true ↔ (i, j) ∈ s.pairs) ∧
  (∀ (k : Nat) (hk : k < s.pairs.length),
    n - n / 2 - k ≤ phpRowFalseCount n s.assign (s.pairs[k]'hk).1) ∧
  (∀ i : Fin (n + 1), i ∉ s.pairs.map Prod.fst →
    n / 2 ≤ phpAvailCount n s.assign s.pairs i + s.pairs.length)

private theorem phpRowAssignedCount_ge_of_match (n : Nat) (s : PHPQuadState n)
    (hinv : phpQuadInv n s) {k : Nat} (hk : k < s.pairs.length) :
    n - n / 2 - k + 1 ≤ phpRowAssignedCount n s.assign (s.pairs[k]'hk).1 := by
  let p := (s.pairs[k]'hk).1
  let h := (s.pairs[k]'hk).2
  have hfalse_le := hinv.2.2.2.1 k hk
  have htrue : s.assign (phpVar n p h) = some true :=
    (hinv.2.2.1 p h).mpr (List.getElem_mem hk)
  let fL := (List.finRange n).filter fun j => s.assign (phpVar n p j) == some false
  let aL := (List.finRange n).filter fun j => (s.assign (phpVar n p j)).isSome
  have hh_not_f : h ∉ fL := by
    intro hm
    have hbeq := (List.mem_filter.mp hm).2
    rw [htrue] at hbeq; cases hbeq
  have hnd : (h :: fL).Nodup :=
    List.nodup_cons.mpr ⟨hh_not_f, (List.nodup_finRange n).filter _⟩
  have hsub : ∀ j ∈ h :: fL, j ∈ aL := by
    intro j hj
    rw [List.mem_filter]
    refine ⟨List.mem_finRange j, ?_⟩
    rcases List.mem_cons.mp hj with rfl | hfm
    · rw [htrue]; rfl
    · have hf := eq_of_beq (List.mem_filter.mp hfm).2
      rw [hf]; rfl
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons] at hle
  change fL.length + 1 ≤ aL.length at hle
  change n - n / 2 - k ≤ fL.length at hfalse_le
  change n - n / 2 - k + 1 ≤ aL.length
  omega

private theorem phpQuadInv_sum_le_assignCard (n : Nat) (s : PHPQuadState n)
    (hinv : phpQuadInv n s) :
    phpQuadSum n (n / 2) s.pairs.length ≤ assignCard s.assign := by
  let rows : List (Fin (n + 1)) := s.pairs.map Prod.fst
  let rowList : Fin (n + 1) → List (Fin ((n + 1) * n)) := fun i =>
    ((List.finRange n).filter fun j => (s.assign (phpVar n i j)).isSome).map (fun j => phpVar n i j)
  have hflat_nodup : ∀ (rs : List (Fin (n + 1))), rs.Nodup → (rs.flatMap rowList).Nodup := by
    intro rs
    induction rs with
    | nil => intro _; exact List.nodup_nil
    | cons r rs ih =>
        intro hnd
        obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨?_, ih hrs_nd, ?_⟩
        · exact (List.nodup_map_iff_inj_on ((List.nodup_finRange n).filter _)).mpr
            fun _ _ _ _ heq => (phpVar_inj heq).2
        · intro x hx y hy hxy
          subst hxy
          obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
          obtain ⟨j₂, _, heq⟩ := List.mem_map.mp hy'
          have hr_eq := (phpVar_inj heq).1
          exact hr_not (hr_eq ▸ hr')
  have hsub : ∀ v ∈ rows.flatMap rowList, v ∈ assignDom s.assign := by
    intro v hv
    obtain ⟨r, _, hrv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrv
    exact (mem_assignDom_iff s.assign _).mpr (List.mem_filter.mp hj).2
  have hcard_ge := nodup_length_le_of_subset _ _ (hflat_nodup rows hinv.1) hsub
  have hflat_len : ∀ (rs : List (Fin (n + 1))),
      (rs.flatMap rowList).length = (rs.map (phpRowAssignedCount n s.assign)).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
        simp [rowList, phpRowAssignedCount]
  rw [hflat_len] at hcard_ge
  have hsum_aux : ∀ (m : Nat), m ≤ s.pairs.length →
      phpQuadSum n (n / 2) m ≤
        ((s.pairs.take m).map (fun p => phpRowAssignedCount n s.assign p.1)).sum := by
    intro m
    induction m with
    | zero => intro _; simp [phpQuadSum]
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hklt : k < s.pairs.length := by omega
        have htake : s.pairs.take (k + 1) = s.pairs.take k ++ [s.pairs[k]'hklt] :=
          List.take_succ_eq_append_getElem hklt
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h2 := phpRowAssignedCount_ge_of_match n s hinv hklt
        dsimp only [phpQuadSum]
        omega
  have hfull := hsum_aux s.pairs.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  have hmap_eq : (rows.map (phpRowAssignedCount n s.assign)) =
      (s.pairs.map (fun p => phpRowAssignedCount n s.assign p.1)) := by
    dsimp only [rows]; rw [List.map_map]; rfl
  rw [hmap_eq] at hcard_ge
  exact Nat.le_trans hfull hcard_ge

private theorem phpQuadInv_no_falsified (n : Nat) (s : PHPQuadState n)
    (hinv : phpQuadInv n s) (hlt : s.pairs.length < n / 2) :
    CNF.hasFalsifiedClause s.assign (phpCNF n) = false := by
  cases hhas : CNF.hasFalsifiedClause s.assign (phpCNF n) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq] at hc_mem
      rcases hc_mem with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨h12, _⟩, j, _, rfl⟩
      · have htot : ∀ j : Fin n, s.assign (phpVar n i j) = some false := fun j =>
          (Clause.falsifiedBy_iff s.assign _).mp hc_fal ⟨phpVar n i j, true⟩
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        have hi_unm : i ∉ s.pairs.map Prod.fst := by
          intro hm
          obtain ⟨⟨p, q⟩, hpq, hp_eq⟩ := List.mem_map.mp hm
          dsimp only at hp_eq; subst hp_eq
          have ht := (hinv.2.2.1 p q).mpr hpq
          rw [htot q] at ht; cases ht
        have hav : phpAvailCount n s.assign s.pairs i = 0 := by
          dsimp only [phpAvailCount]
          have hemp : ((List.finRange n).filter fun j =>
              (s.assign (phpVar n i j)).isNone && !decide (j ∈ s.pairs.map Prod.snd)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro j _
            rw [htot j]; simp
          rw [hemp]; rfl
        have hge := hinv.2.2.2.2 i hi_unm
        omega
      · have hc := (Clause.falsifiedBy_iff s.assign _).mp hc_fal
        have h1 := hc ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
        have h2 := hc ⟨phpVar n i₂ j, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Bool.not_false] at h1 h2
        have hm1 : (i₁, j) ∈ s.pairs := (hinv.2.2.1 i₁ j).mp h1
        have hm2 : (i₂, j) ∈ s.pairs := (hinv.2.2.1 i₂ j).mp h2
        obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem hm1
        obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem hm2
        have hnd := hinv.2.1
        let cols := s.pairs.map Prod.snd
        have hidx : k₁ = k₂ := by
          have hk1' : k₁ < cols.length := by dsimp only [cols]; rw [List.length_map]; exact hk₁
          have hk2' : k₂ < cols.length := by dsimp only [cols]; rw [List.length_map]; exact hk₂
          have hget : cols[k₁]'hk1' = cols[k₂]'hk2' := by
            dsimp only [cols]; rw [List.getElem_map, List.getElem_map, heq₁, heq₂]
          exact congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k₁, hk1'⟩) (a₂ := ⟨k₂, hk2'⟩) hget)
        subst hidx
        rw [heq₁] at heq₂
        have hi_eq : i₁ = i₂ := congrArg Prod.fst heq₂
        subst hi_eq
        omega

private theorem filter_length_le_filter_length_of_imp {α : Type} (xs : List α)
    (p q : α → Bool) (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      cases hp : p x with
      | false =>
          cases hq : q x with
          | false => simp [hp, hq]; exact hrest
          | true => simp [hp, hq]; omega
      | true =>
          have hq : q x = true := h x List.mem_cons_self hp
          simp [hp, hq]
          omega

private theorem filter_length_drop_one {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (p q : α → Bool) (h : ∀ x ∈ xs, x ≠ a → p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length + 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        have hrest : (xs.filter p).length ≤ (xs.filter q).length :=
          filter_length_le_filter_length_of_imp xs p q
            fun y hy hpy => h y (List.mem_cons_of_mem x hy) (fun heq => hx_not (heq ▸ hy)) hpy
        cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega
      · have hrest := ih hxs_nd (fun y hy => h y (List.mem_cons_of_mem x hy))
        cases hp : p x with
        | false =>
            cases hq : q x with
            | false => simp [hp, hq]; omega
            | true => simp [hp, hq]; omega
        | true =>
            have hq : q x = true := h x List.mem_cons_self hxa hp
            simp [hp, hq]; omega

/-- **Delayed-Matching Quadratic `DepthAdversary` for `phpCNF n` (`2 ≤ n`):**
Survives `phpQuadSum n (n / 2) (n / 2) - 1` queries (hence `≥ n ^ 2 / 8 - 1`), proving
`depth(phpCNF n) = Ω(n²) = Ω(N)`. -/
def phpDelayedMatchingAdversary (n : Nat) (hn : 2 ≤ n) :
    DepthAdversary (phpCNF n) (phpQuadSum n (n / 2) (n / 2) - 1) where
  State := PHPQuadState n
  init := ⟨emptyAssign ((n + 1) * n), []⟩
  assignOf s := s.assign
  rem s := (phpQuadSum n (n / 2) (n / 2) - 1) - assignCard s.assign
  Inv s := phpQuadInv n s ∧ assignCard s.assign < phpQuadSum n (n / 2) (n / 2)
  init_inv := by
    have hsum_pos : 1 ≤ phpQuadSum n (n / 2) (n / 2) := by
      have h1 : 1 ≤ n / 2 := by omega
      have h2 := phpQuadSum_mono n (n / 2) h1
      dsimp only [phpQuadSum] at h2
      omega
    refine ⟨⟨List.nodup_nil, List.nodup_nil,
      (fun i j => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
      (fun k hk => by cases hk),
      (fun i _ => ?_)⟩, by simp; omega⟩
    have hfin : phpAvailCount n (emptyAssign ((n + 1) * n)) [] i = n := by
      dsimp only [phpAvailCount]
      have hfil : ((List.finRange n).filter fun j =>
          (emptyAssign ((n + 1) * n) (phpVar n i j)).isNone &&
          !decide (j ∈ ([] : List (Fin (n + 1) × Fin n)).map Prod.snd)) =
          List.finRange n :=
        List.filter_eq_self.mpr fun _ _ => rfl
      rw [hfil, List.length_finRange]
    rw [hfin]; simp; omega
  init_assign := rfl
  init_rem := by simp
  no_falsified s hs := by
    have hlt_m : s.pairs.length < n / 2 := by
      by_contra hge
      have h1 := phpQuadSum_mono n (n / 2) (Nat.le_of_not_lt hge)
      have h2 := phpQuadInv_sum_le_assignCard n s hs.1
      omega
    exact phpQuadInv_no_falsified n s hs.1 hlt_m
  respond s hs hpos v hv := by
    have hcard_lt : assignCard s.assign + 1 < phpQuadSum n (n / 2) (n / 2) := by omega
    obtain ⟨⟨hnd1, hnd2, htrue_iff, hrow_f, hav_ge⟩, _⟩ := hs
    let ij := decodePhpVar n v
    let i := ij.1
    let j := ij.2
    have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
    have hcard_set : ∀ b : Bool, assignCard (assignSet s.assign v b) = assignCard s.assign + 1 :=
      fun b => assignCard_assignSet_of_none hv b
    have hrow_f_mono : ∀ (b : Bool) (p : Fin (n + 1)),
        phpRowFalseCount n s.assign p ≤ phpRowFalseCount n (assignSet s.assign v b) p := by
      intro b p
      apply filter_length_le_filter_length_of_imp
      intro q _ hq
      have hqf := eq_of_beq hq
      have hne : phpVar n p q ≠ v := fun heq => by rw [heq, hv] at hqf; cases hqf
      rw [assignSet_ne _ hne, hqf]; rfl
    by_cases hblocked : i ∈ s.pairs.map Prod.fst ∨ j ∈ s.pairs.map Prod.snd ∨
        n / 2 < phpAvailCount n s.assign s.pairs i
    · let s' : PHPQuadState n := ⟨assignSet s.assign v false, s.pairs⟩
      refine ⟨false, s', ⟨⟨hnd1, hnd2, ?_, ?_, ?_⟩, by rw [hcard_set false]; exact hcard_lt⟩,
        rfl, by dsimp only [s']; rw [hcard_set false]; omega⟩
      · intro a b
        dsimp only [s']
        by_cases heq : phpVar n a b = v
        · rw [heq, assignSet_self]
          constructor
          · intro h; cases h
          · intro hm
            have h1 := (htrue_iff a b).mpr hm
            rw [heq, hv] at h1; cases h1
        · rw [assignSet_ne _ heq]; exact htrue_iff a b
      · intro k hk
        exact Nat.le_trans (hrow_f k hk) (hrow_f_mono false _)
      · intro p hp_unm
        dsimp only [s'] at hp_unm ⊢
        by_cases hpi : p = i
        · subst hpi
          rcases hblocked with hi_in | hj_in | hav_gt
          · exact False.elim (hp_unm hi_in)
          · have heq_av : phpAvailCount n (assignSet s.assign v false) s.pairs i =
                phpAvailCount n s.assign s.pairs i := by
              dsimp only [phpAvailCount]
              congr 1
              apply List.filter_congr
              intro q _
              by_cases hqj : q = j
              · subst hqj; simp [hj_in]
              · have hne : phpVar n i q ≠ v := fun heq =>
                  hqj (phpVar_inj (heq.trans hv_eq.symm)).2
                rw [assignSet_ne _ hne]
            rw [heq_av]; exact hav_ge i hp_unm
          · have hdrop := filter_length_drop_one (List.finRange n) (List.nodup_finRange n) j
              (fun q => (s.assign (phpVar n i q)).isNone && !decide (q ∈ s.pairs.map Prod.snd))
              (fun q => (assignSet s.assign v false (phpVar n i q)).isNone &&
                !decide (q ∈ s.pairs.map Prod.snd))
              (fun q _ hqj hq => by
                have hne : phpVar n i q ≠ v := fun heq =>
                  hqj (phpVar_inj (heq.trans hv_eq.symm)).2
                rwa [assignSet_ne _ hne])
            change phpAvailCount n s.assign s.pairs i ≤
              phpAvailCount n (assignSet s.assign v false) s.pairs i + 1 at hdrop
            omega
        · have heq_av : phpAvailCount n (assignSet s.assign v false) s.pairs p =
              phpAvailCount n s.assign s.pairs p := by
            dsimp only [phpAvailCount]
            congr 1
            apply List.filter_congr
            intro q _
            have hne : phpVar n p q ≠ v := fun heq =>
              hpi (phpVar_inj (heq.trans hv_eq.symm)).1
            rw [assignSet_ne _ hne]
          rw [heq_av]; exact hav_ge p hp_unm
    · have hbl : i ∉ s.pairs.map Prod.fst ∧ j ∉ s.pairs.map Prod.snd ∧
          phpAvailCount n s.assign s.pairs i ≤ n / 2 := by
        refine ⟨fun h => hblocked (Or.inl h), fun h => hblocked (Or.inr (Or.inl h)),
          Nat.le_of_not_lt fun h => hblocked (Or.inr (Or.inr h))⟩
      obtain ⟨hi_unm, hj_unm, hav_le⟩ := hbl
      let s' : PHPQuadState n := ⟨assignSet s.assign v true, s.pairs ++ [(i, j)]⟩
      have hnd1' : (s'.pairs.map Prod.fst).Nodup := by
        dsimp only [s']
        rw [List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnd1, List.nodup_singleton i, fun x hx y hy hxy => by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hi_unm hx⟩
      have hnd2' : (s'.pairs.map Prod.snd).Nodup := by
        dsimp only [s']
        rw [List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnd2, List.nodup_singleton j, fun x hx y hy hxy => by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hj_unm hx⟩
      have htrue_iff' : ∀ a b, s'.assign (phpVar n a b) = some true ↔ (a, b) ∈ s'.pairs := by
        intro a b
        dsimp only [s']
        rw [List.mem_append, List.mem_singleton]
        by_cases heq : phpVar n a b = v
        · obtain ⟨rfl, rfl⟩ := phpVar_inj (heq.trans hv_eq.symm)
          rw [hv_eq, assignSet_self]
          exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
        · rw [assignSet_ne _ heq]
          constructor
          · intro h; exact Or.inl ((htrue_iff a b).mp h)
          · rintro (h | hpair)
            · exact (htrue_iff a b).mpr h
            · injection hpair with ha hb; subst ha; subst hb; exact False.elim (heq hv_eq)
      have hnew_row_f : n - n / 2 - s.pairs.length ≤ phpRowFalseCount n s.assign i := by
        let matchedL := s.pairs.map Prod.snd
        let availL := (List.finRange n).filter fun q =>
          (s.assign (phpVar n i q)).isNone && !decide (q ∈ matchedL)
        let falseL := (List.finRange n).filter fun q => s.assign (phpVar n i q) == some false
        have hcov : ∀ q ∈ List.finRange n, q ∈ matchedL ++ availL ++ falseL := by
          intro q _
          by_cases hm : q ∈ matchedL
          · exact List.mem_append_left _ (List.mem_append_left _ hm)
          · cases hval : s.assign (phpVar n i q) with
            | none =>
                apply List.mem_append_left _
                apply List.mem_append_right _
                rw [List.mem_filter]
                exact ⟨List.mem_finRange q, by simp [hval, hm]⟩
            | some b =>
                cases b with
                | false =>
                    apply List.mem_append_right _
                    rw [List.mem_filter]
                    exact ⟨List.mem_finRange q, by simp [hval]⟩
                | true =>
                    exfalso
                    have hmem := (htrue_iff i q).mp hval
                    exact hi_unm (List.mem_map.mpr ⟨(i, q), hmem, rfl⟩)
        have hle := nodup_length_le_of_subset _ _ (List.nodup_finRange n) hcov
        simp only [List.length_finRange, List.length_append] at hle
        have hml : matchedL.length = s.pairs.length := List.length_map _
        change n ≤ matchedL.length + phpAvailCount n s.assign s.pairs i +
          phpRowFalseCount n s.assign i at hle
        omega
      refine ⟨true, s', ⟨⟨hnd1', hnd2', htrue_iff', ?_, ?_⟩,
        by dsimp only [s']; rw [hcard_set true]; exact hcard_lt⟩,
        rfl, by dsimp only [s']; rw [hcard_set true]; omega⟩
      · intro k hk
        dsimp only [s'] at hk ⊢
        let ps := s.pairs ++ [(i, j)]
        change n - n / 2 - k ≤ phpRowFalseCount n (assignSet s.assign v true) (ps[k]'hk).1
        have hlen_ps : ps.length = s.pairs.length + 1 := by
          dsimp only [ps]; rw [List.length_append, List.length_singleton]
        by_cases hkl : k < s.pairs.length
        · have hget : ps[k]'hk = s.pairs[k]'hkl := List.getElem_append_left hkl
          rw [hget]
          exact Nat.le_trans (hrow_f k hkl) (hrow_f_mono true _)
        · have hkeq : k = s.pairs.length := by
            rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hget : ps[s.pairs.length]'hk = (i, j) := by
            dsimp only [ps]; simp
          rw [hget]
          exact Nat.le_trans hnew_row_f (hrow_f_mono true i)
      · intro p hp_unm
        dsimp only [s'] at hp_unm ⊢
        rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at hp_unm
        have hdrop := filter_length_drop_one (List.finRange n) (List.nodup_finRange n) j
          (fun q => (s.assign (phpVar n p q)).isNone && !decide (q ∈ s.pairs.map Prod.snd))
          (fun q => (assignSet s.assign v true (phpVar n p q)).isNone &&
            !decide (q ∈ (s.pairs ++ [(i, j)]).map Prod.snd))
          (fun q _ hqj hq => by
            have hne : phpVar n p q ≠ v := fun heq =>
              hp_unm.2 (phpVar_inj (heq.trans hv_eq.symm)).1
            rw [assignSet_ne _ hne]
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at hq ⊢
            exact ⟨hq.1, hq.2, hqj⟩)
        change phpAvailCount n s.assign s.pairs p ≤
          phpAvailCount n (assignSet s.assign v true) (s.pairs ++ [(i, j)]) p + 1 at hdrop
        have hprev := hav_ge p hp_unm.1
        rw [List.length_append, List.length_singleton]
        omega

/-- **Exact Asymptotic Resolution Depth of `PHP_n` (`php_exact_asymptotic_depth`):**
For every `n : Nat` (`N = (n + 1) * n` variables):
1. **Linear & Quadratic Lower Bounds:** every `DAGResProof`, `TreeResProof`, and `SearchDT` of
   `phpCNF n` has depth/height `≥ max (2 * n) (n ^ 2 / 8) = Ω(n²) = Ω(N)`.
2. **Matching Upper Bound:** there exists a `DAGResProof (phpCNF n)` of depth `≤ (n + 1) * n = N`,
   pinning `depth(phpCNF n) = Θ(n²) = Θ(N)` (linear in variables, quadratic in holes).
3. **Tree-Res & `NC¹`-Frege Contrast:** every `TreeResProof (phpCNF n)` requires `≥ 2 ^ (n / 2)`
   leaves, while any `DAGFregeProof` of `phpCNF n` compiles to `O(log (S + n))`-depth `NC¹`-Frege. -/
theorem php_exact_asymptotic_depth (n : Nat) :
    (∀ π : DAGResProof (phpCNF n),
      n ≤ dagResDepth π ∧ 2 * n ≤ dagResDepth π ∧ n ^ 2 / 8 ≤ dagResDepth π) ∧
    (∀ t : TreeResProof (phpCNF n), n ^ 2 / 8 ≤ treeResProofHeight t) ∧
    (∀ T : SearchDT (phpCNF n), n ^ 2 / 8 ≤ searchDTProofHeight T) ∧
    (∃ π : DAGResProof (phpCNF n), dagResDepth π ≤ (n + 1) * n) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ (n / 2) ≤ t.tree.leaves) ∧
    (∀ πF : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
      ∃ π' : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
        π'.dagSize ≤ 2 * 10 ^ 11 * (πF.dagSize + 1) ^ 10 ∧
        π'.dagMaxDepth ≤ 13 * Nat.log2 (πF.dagSize + n + 2) + 195) := by
  have hlin := php_linear_depth_lb n
  have hquad : (∀ π : DAGResProof (phpCNF n), n ^ 2 / 8 ≤ dagResDepth π) ∧
      (∀ t : TreeResProof (phpCNF n), n ^ 2 / 8 ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT (phpCNF n), n ^ 2 / 8 ≤ searchDTProofHeight T) := by
    by_cases hn : 2 ≤ n
    · have h := depth_lb_of_adversary (phpDelayedMatchingAdversary n hn)
      have hsq := phpQuadSum_ge_sq_div8 n
      have hpos : 1 ≤ phpQuadSum n (n / 2) (n / 2) := by
        have h1 := phpQuadSum_mono n (n / 2) (show 1 ≤ n / 2 by omega)
        dsimp only [phpQuadSum] at h1; omega
      exact ⟨fun π => by have := h.2.2.1 π; omega,
        fun t => by have := h.2.1 t; omega,
        fun T => by have := h.1 T; omega⟩
    · have h0 : n ^ 2 / 8 = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> decide
      rw [h0]
      exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  exact ⟨fun π => ⟨by have := hlin.1 π; omega, hlin.1 π, hquad.1 π⟩,
    hquad.2.1, hquad.2.2,
    (unsat_iff_refutable_le_n (phpCNF n)).2.2.2 (phpCNF_unsat n),
    fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.1,
    fun πF => (php_frege_compiles_to_nc1_frege n πF).1⟩

/-! ## Section 3: Urquhart (2011) Poly-Size & `O(1)`-Width vs. Large-Depth Separation (`pebPyrCNF`) -/

/-- Triangular number `pyrTri r = r * (r + 1) / 2` (number of vertices in rows `0 .. r - 1`). -/
def pyrTri (r : Nat) : Nat := r * (r + 1) / 2

private theorem pyrTri_succ (r : Nat) : pyrTri (r + 1) = pyrTri r + (r + 1) := by
  dsimp only [pyrTri]
  have heven : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h1 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ Nat.two_pos]

private theorem pyrTri_mono {a b : Nat} (h : a ≤ b) : pyrTri a ≤ pyrTri b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [Nat.add_succ, pyrTri_succ]; omega

/-- Vertex index `(r, c)` (`r < h`, `c ≤ r`) inside the height-`h` pyramid (`pyrTri h` vertices). -/
def pyrVar (h r c : Nat) (hr : r < h) (hc : c ≤ r) : Fin (pyrTri h) :=
  ⟨pyrTri r + c, by
    have h1 := pyrTri_succ r
    have h2 : pyrTri (r + 1) ≤ pyrTri h := pyrTri_mono hr
    omega⟩

private theorem pyrVar_inj {h r₁ c₁ r₂ c₂ : Nat} {hr₁ : r₁ < h} {hc₁ : c₁ ≤ r₁}
    {hr₂ : r₂ < h} {hc₂ : c₂ ≤ r₂}
    (heq : pyrVar h r₁ c₁ hr₁ hc₁ = pyrVar h r₂ c₂ hr₂ hc₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : pyrTri r₁ + c₁ = pyrTri r₂ + c₂ := congrArg Fin.val heq
  rcases Nat.lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have h1 := pyrTri_succ r₁
    have h2 : pyrTri (r₁ + 1) ≤ pyrTri r₂ := pyrTri_mono hlt
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 := pyrTri_succ r₂
    have h2 : pyrTri (r₂ + 1) ≤ pyrTri r₁ := pyrTri_mono hgt
    omega

/-- Pyramid vertex coordinate pair `(r, c)` with proof `r < h ∧ c ≤ r`. -/
structure PyrVert (h : Nat) where
  -- Row index (`0` = apex, `h - 1` = base).
  r : Nat
  -- Column index within row `r`.
  c : Nat
  -- Row bound `r < h`.
  hr : r < h
  -- Column bound `c ≤ r`.
  hc : c ≤ r
  deriving DecidableEq

/-- Convert a `PyrVert h` to its variable index in `Fin (pyrTri h)`. -/
def PyrVert.toFin {h : Nat} (v : PyrVert h) : Fin (pyrTri h) :=
  pyrVar h v.r v.c v.hr v.hc

/-- `PyrVert.toFin` is injective. -/
theorem PyrVert.toFin_inj {h : Nat} {u v : PyrVert h} (heq : u.toFin = v.toFin) : u = v := by
  obtain ⟨r₁, c₁, hr₁, hc₁⟩ := u
  obtain ⟨r₂, c₂, hr₂, hc₂⟩ := v
  obtain ⟨rfl, rfl⟩ := pyrVar_inj heq
  rfl

/-- All vertices of the height-`h` pyramid as a duplicate-free list. -/
def allPyrVerts (h : Nat) : List (PyrVert h) :=
  (List.finRange h).flatMap fun r =>
    (List.finRange (r.val + 1)).map fun c =>
      ⟨r.val, c.val, r.isLt, Nat.lt_succ_iff.mp c.isLt⟩

private theorem mem_allPyrVerts {h : Nat} (v : PyrVert h) : v ∈ allPyrVerts h := by
  refine List.mem_flatMap.mpr ⟨⟨v.r, v.hr⟩, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨⟨v.c, Nat.lt_succ_of_le v.hc⟩, List.mem_finRange _, rfl⟩

private theorem allPyrVerts_nodup (h : Nat) : (allPyrVerts h).Nodup := by
  have haux : ∀ (rs : List (Fin h)), rs.Nodup →
      (rs.flatMap fun r => (List.finRange (r.val + 1)).map fun c =>
        (⟨r.val, c.val, r.isLt, Nat.lt_succ_iff.mp c.isLt⟩ : PyrVert h)).Nodup := by
    intro rs
    induction rs with
    | nil => intro _; exact List.nodup_nil
    | cons r rs ih =>
        intro hnd
        obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨?_, ih hrs_nd, ?_⟩
        · exact (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr fun a _ b _ heq => by
            exact Fin.ext (congrArg PyrVert.c heq)
        · intro x hx y hy hxy
          subst hxy
          obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
          obtain ⟨c₂, _, heq⟩ := List.mem_map.mp hy'
          have hreq : r = r' := Fin.ext (congrArg PyrVert.r heq).symm
          exact hr_not (hreq ▸ hr')
  exact haux (List.finRange h) (List.nodup_finRange h)

/-- Pyramid sink clause `[¬x_{0,0}]`. -/
def pebPyrSinkClause (h : Nat) (hh : 1 ≤ h) : Clause (pyrTri h) :=
  [⟨pyrVar h 0 0 hh (Nat.le_refl 0), false⟩]

/-- Pyramid base source clause `[x_{h-1, c}]`. -/
def pebPyrBaseClause (h c : Nat) (hh : 1 ≤ h) (hc : c < h) : Clause (pyrTri h) :=
  [⟨pyrVar h (h - 1) c (by omega) (by omega), true⟩]

/-- Pyramid internal propagation clause `[¬x_{r+1, c}, ¬x_{r+1, c+1}, x_{r, c}]`. -/
def pebPyrPropClause (h r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) : Clause (pyrTri h) :=
  [⟨pyrVar h (r + 1) c hr (by omega), false⟩,
   ⟨pyrVar h (r + 1) (c + 1) hr (by omega), false⟩,
   ⟨pyrVar h r c (by omega) hc, true⟩]

/-- **Pyramid Pebbling 3-CNF (`pebPyrCNF h hh`):**
Over `N = pyrTri h = h * (h + 1) / 2` variables, combines the sink clause `[¬x_{0,0}]`,
all base source clauses `[x_{h-1, c}]`, and all internal 3-clauses
`[¬x_{r+1, c}, ¬x_{r+1, c+1}, x_{r, c}]`. -/
def pebPyrCNF (h : Nat) (hh : 1 ≤ h) : CNF (pyrTri h) :=
  [pebPyrSinkClause h hh] ++
  (List.finRange h).map (fun c => pebPyrBaseClause h c.val hh c.isLt) ++
  (List.finRange (h - 1)).flatMap fun r =>
    (List.finRange (r.val + 1)).map fun c =>
      pebPyrPropClause h r.val c.val (by omega) (Nat.lt_succ_iff.mp c.isLt)

/-- `pebPyrCNF h hh` is a 3-CNF (`cnfWidth (pebPyrCNF h hh) ≤ 3`). -/
theorem pebPyrCNF_width_le_3 (h : Nat) (hh : 1 ≤ h) : cnfWidth (pebPyrCNF h hh) ≤ 3 := by
  apply cnfWidth_le_of_all
  intro c hc
  simp only [pebPyrCNF, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_flatMap] at hc
  rcases hc with (rfl | ⟨c', _, rfl⟩) | ⟨r, _, c', _, rfl⟩
  · exact Nat.le_trans (length_dedupLits_le _) (by simp [pebPyrSinkClause])
  · exact Nat.le_trans (length_dedupLits_le _) (by simp [pebPyrBaseClause])
  · exact Nat.le_trans (length_dedupLits_le _) (by simp [pebPyrPropClause])

private theorem pebPyrSink_mem (h : Nat) (hh : 1 ≤ h) :
    pebPyrSinkClause h hh ∈ pebPyrCNF h hh :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

private theorem pebPyrBase_mem (h c : Nat) (hh : 1 ≤ h) (hc : c < h) :
    pebPyrBaseClause h c hh hc ∈ pebPyrCNF h hh :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_finRange _, rfl⟩))

private theorem pebPyrProp_mem (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r) :
    pebPyrPropClause h r c hr hc ∈ pebPyrCNF h hh := by
  apply List.mem_append_right _
  refine List.mem_flatMap.mpr ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨⟨c, Nat.lt_succ_of_le hc⟩, List.mem_finRange _, rfl⟩

/-- Lookup the derived clause at step `idx` in a `DAGResStep` list. -/
private def stepClauseAt {N : Nat} (steps : List (DAGResStep N)) (idx : Nat) : Option (Clause N) :=
  let cs := steps.map DAGResStep.clause
  cs[idx]?

/-- **Linear-Size, Constant-Width (`≤ 3`) `DAGRes` Upper Bound on `pebPyrCNF h`:**
Bottom-up unit resolution derives `[x_{r,c}]` for every vertex of the pyramid in `≤ 3 * N + 2`
steps and clause width `≤ 3`, also certifying `CNF.Unsatisfiable (pebPyrCNF h hh)`. -/
theorem pebPyrCNF_linear_constWidth_dagRes_ub (h : Nat) (hh : 1 ≤ h) :
    (∃ π : DAGResProof (pebPyrCNF h hh), π.size ≤ 3 * pyrTri h + 2 ∧ π.width ≤ 3) ∧
      CNF.Unsatisfiable (pebPyrCNF h hh) := by
  let cnf := pebPyrCNF h hh
  have hrow_step : ∀ (r : Nat) (hr : r < h) (steps : List (DAGResStep (pyrTri h))),
      dagStepsValid cnf [] steps = true →
      (∀ s ∈ steps, clauseWidth s.clause ≤ 3) →
      (∀ (c : Nat) (hr1 : r + 1 < h) (hc : c ≤ r + 1),
        ∃ idx, stepClauseAt steps idx = some [⟨pyrVar h (r + 1) c hr1 hc, true⟩]) →
      ∃ steps' : List (DAGResStep (pyrTri h)),
        dagStepsValid cnf [] steps' = true ∧
        (∀ s ∈ steps', clauseWidth s.clause ≤ 3) ∧
        steps'.length ≤ steps.length + 3 * (r + 1) ∧
        (∀ (c : Nat) (hc : c ≤ r),
          ∃ idx, stepClauseAt steps' idx = some [⟨pyrVar h r c hr hc, true⟩]) := by
    intro r hr steps0 hv0 hw0 hbelow
    suffices hcol : ∀ (m : Nat) (hm : m ≤ r + 1),
        ∃ steps' : List (DAGResStep (pyrTri h)),
          dagStepsValid cnf [] steps' = true ∧
          (∀ s ∈ steps', clauseWidth s.clause ≤ 3) ∧
          steps'.length ≤ steps0.length + 3 * m ∧
          (∀ (i : Nat) (c : Clause (pyrTri h)),
            stepClauseAt steps0 i = some c →
            stepClauseAt steps' i = some c) ∧
          (∀ (c : Nat) (hc : c < m),
            ∃ idx, stepClauseAt steps' idx =
              some [⟨pyrVar h r c hr (by omega), true⟩]) by
      obtain ⟨st, hv, hw, hlen, _, hder⟩ := hcol (r + 1) (Nat.le_refl _)
      exact ⟨st, hv, hw, hlen, fun c hc => hder c (Nat.lt_succ_of_le hc)⟩
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨steps0, hv0, hw0, by omega, fun _ _ h => h, fun _ hc => by omega⟩
    | succ m ih =>
        intro hm
        obtain ⟨st, hv, hw, hlen, hpres, hder⟩ := ih (by omega)
        have hdag_app : ∀ (s₁ s₂ : List (DAGResStep (pyrTri h))) (prev : List (Clause (pyrTri h))),
            dagStepsValid cnf prev (s₁ ++ s₂) =
              (dagStepsValid cnf prev s₁ &&
                dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
          intro s₁
          induction s₁ with
          | nil => intro s₂ prev; simp [dagStepsValid]
          | cons s ss ihs =>
              intro s₂ prev
              simp only [List.cons_append, dagStepsValid, List.map_cons, ihs,
                List.append_assoc, List.singleton_append, Bool.and_assoc]
              rfl
        by_cases hbase : r + 1 < h
        · obtain ⟨iL, hiL0⟩ := hbelow m hbase (by omega)
          obtain ⟨iR, hiR0⟩ := hbelow (m + 1) hbase (by omega)
          have hiL : stepClauseAt st iL = some [⟨pyrVar h (r + 1) m hbase (by omega), true⟩] :=
            hpres iL _ hiL0
          have hiR : stepClauseAt st iR = some [⟨pyrVar h (r + 1) (m + 1) hbase (by omega), true⟩] :=
            hpres iR _ hiR0
          let pL := pyrVar h (r + 1) m hbase (by omega)
          let pR := pyrVar h (r + 1) (m + 1) hbase (by omega)
          let pv := pyrVar h r m hr (by omega)
          let cProp := pebPyrPropClause h r m hbase (by omega)
          let cMid : Clause (pyrTri h) := [⟨pR, false⟩, ⟨pv, true⟩]
          let cUnit : Clause (pyrTri h) := [⟨pv, true⟩]
          let k := st.length
          let extra : List (DAGResStep (pyrTri h)) :=
            [.axiomClause cProp,
             .resolve pL iL k cMid,
             .resolve pR iR (k + 1) cUnit]
          let st' := st ++ extra
          have hlen_p : (st.map DAGResStep.clause).length = k := List.length_map _
          have hiL_lt : iL < (st.map DAGResStep.clause).length :=
            (List.getElem?_eq_some_iff.mp hiL).1
          have hiR_lt : iR < (st.map DAGResStep.clause).length :=
            (List.getElem?_eq_some_iff.mp hiR).1
          have hv' : dagStepsValid cnf [] st' = true := by
            dsimp only [st']
            rw [hdag_app, List.nil_append, Bool.and_eq_true]
            refine ⟨hv, ?_⟩
            dsimp only [extra, dagStepsValid]
            have h1 : (DAGResStep.axiomClause cProp).isValid cnf (st.map DAGResStep.clause) = true :=
              decide_eq_true (pebPyrProp_mem h r m hh hbase (by omega))
            have h2 : (DAGResStep.resolve pL iL k cMid).isValid cnf
                (st.map DAGResStep.clause ++ [cProp]) = true := by
              dsimp only [DAGResStep.isValid]
              dsimp only [stepClauseAt] at hiL
              rw [List.getElem?_append_left hiL_lt, hiL,
                  List.getElem?_append_right (by omega), hlen_p, Nat.sub_self,
                  List.getElem?_cons_zero]
              simp [cProp, pebPyrPropClause, cMid, pL, pR, pv]
            have h3 : (DAGResStep.resolve pR iR (k + 1) cUnit).isValid cnf
                ((st.map DAGResStep.clause ++ [cProp]) ++ [cMid]) = true := by
              dsimp only [DAGResStep.isValid]
              dsimp only [stepClauseAt] at hiR
              have hlen2 : (st.map DAGResStep.clause ++ [cProp]).length = k + 1 := by
                rw [List.length_append, hlen_p, List.length_singleton]
              rw [List.getElem?_append_left (by rw [hlen2]; omega),
                  List.getElem?_append_left hiR_lt, hiR,
                  List.getElem?_append_right (by omega), hlen2, Nat.sub_self,
                  List.getElem?_cons_zero]
              simp [cMid, cUnit, pR, pv]
            have h3' : (DAGResStep.resolve pR iR (k + 1) cUnit).isValid cnf
                (st.map DAGResStep.clause ++ [cProp, cMid]) = true := by
              simpa [List.append_assoc] using h3
            simp [h1, h2, h3', DAGResStep.clause]
          refine ⟨st', hv', ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_append.mp hs with h1 | h2
            · exact hw s h1
            · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl
              · exact Nat.le_trans (length_dedupLits_le _)
                  (by simp [DAGResStep.clause, cProp, pebPyrPropClause])
              · exact Nat.le_trans (length_dedupLits_le _) (by simp [DAGResStep.clause, cMid])
              · exact Nat.le_trans (length_dedupLits_le _) (by simp [DAGResStep.clause, cUnit])
          · dsimp only [st', extra]; rw [List.length_append]; simp; omega
          · intro i c hi
            have h1 := hpres i c hi
            have hilt : i < (st.map DAGResStep.clause).length := (List.getElem?_eq_some_iff.mp h1).1
            dsimp only [stepClauseAt, st']
            rw [List.map_append, List.getElem?_append_left hilt]; exact h1
          · intro c hc
            by_cases hcm : c < m
            · obtain ⟨idx, hidx⟩ := hder c hcm
              have hilt : idx < (st.map DAGResStep.clause).length :=
                (List.getElem?_eq_some_iff.mp hidx).1
              refine ⟨idx, ?_⟩
              dsimp only [stepClauseAt, st']
              rw [List.map_append, List.getElem?_append_left hilt]; exact hidx
            · have hceq : c = m := by omega
              subst hceq
              refine ⟨k + 2, ?_⟩
              dsimp only [stepClauseAt, st', extra]
              rw [List.map_append, List.getElem?_append_right (by omega), hlen_p]
              simp [cUnit, pv, DAGResStep.clause]
        · have hreq : r = h - 1 := by omega
          let pv := pyrVar h r m hr (by omega)
          let cUnit : Clause (pyrTri h) := [⟨pv, true⟩]
          let st' := st ++ [.axiomClause cUnit]
          have hmem_ax : cUnit ∈ cnf := by
            have hv_eq : pv = pyrVar h (h - 1) m (by omega) (by omega) :=
              Fin.ext (by dsimp [pv, pyrVar]; simp [hreq])
            have heq_c : cUnit = pebPyrBaseClause h m hh (by omega) := by
              dsimp only [cUnit, pebPyrBaseClause]; rw [hv_eq]
            rw [heq_c]
            exact pebPyrBase_mem h m hh (by omega)
          have hv' : dagStepsValid cnf [] st' = true := by
            dsimp only [st']
            rw [hdag_app, List.nil_append, Bool.and_eq_true]
            refine ⟨hv, ?_⟩
            simp [dagStepsValid, DAGResStep.isValid, hmem_ax]
          refine ⟨st', hv', ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_append.mp hs with h1 | h2
            · exact hw s h1
            · rw [List.mem_singleton.mp h2]
              exact Nat.le_trans (length_dedupLits_le _) (by simp [DAGResStep.clause, cUnit])
          · dsimp only [st']; rw [List.length_append, List.length_singleton]; omega
          · intro i c hi
            have h1 := hpres i c hi
            have hilt : i < (st.map DAGResStep.clause).length := (List.getElem?_eq_some_iff.mp h1).1
            dsimp only [stepClauseAt, st']
            rw [List.map_append, List.getElem?_append_left hilt]; exact h1
          · intro c hc
            by_cases hcm : c < m
            · obtain ⟨idx, hidx⟩ := hder c hcm
              have hilt : idx < (st.map DAGResStep.clause).length :=
                (List.getElem?_eq_some_iff.mp hidx).1
              refine ⟨idx, ?_⟩
              dsimp only [stepClauseAt, st']
              rw [List.map_append, List.getElem?_append_left hilt]; exact hidx
            · have hceq : c = m := by omega
              subst hceq
              refine ⟨st.length, ?_⟩
              dsimp only [stepClauseAt, st']
              rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
                  List.length_map, Nat.sub_self]
              simp [cUnit, pv, DAGResStep.clause]
  -- Induction on `d = 0 .. h` covering rows `h - d .. h - 1` (tracking the current top row `h - d`).
  have hall_rows : ∀ (d : Nat) (hd : d ≤ h),
      ∃ steps : List (DAGResStep (pyrTri h)),
        dagStepsValid cnf [] steps = true ∧
        (∀ s ∈ steps, clauseWidth s.clause ≤ 3) ∧
        steps.length ≤ 3 * (pyrTri h - pyrTri (h - d)) ∧
        (∀ (hr : h - d < h) (c : Nat) (hc : c ≤ h - d),
          ∃ idx, stepClauseAt steps idx =
            some [⟨pyrVar h (h - d) c hr hc, true⟩]) := by
    intro d
    induction d with
    | zero =>
        intro _
        exact ⟨[], rfl, (fun _ h => nomatch h), (by simp), (fun hr => by omega)⟩
    | succ d ih =>
        intro hd
        obtain ⟨st, hv, hw, hlen, hder⟩ := ih (by omega)
        let r0 := h - (d + 1)
        have hr0 : r0 < h := by omega
        have hr_next : r0 + 1 = h - d := by omega
        obtain ⟨st', hv', hw', hlen', hder'⟩ :=
          hrow_step r0 hr0 st hv hw (fun c hr1 hc => by
            have h1 : h - d < h := by omega
            have h2 : c ≤ h - d := by omega
            obtain ⟨idx, hidx⟩ := hder h1 c h2
            refine ⟨idx, ?_⟩
            have hveq : pyrVar h (r0 + 1) c hr1 hc = pyrVar h (h - d) c h1 h2 := by
              dsimp only [pyrVar]; apply Fin.ext; simp [hr_next]
            rwa [hveq])
        have htri_step : pyrTri (h - d) = pyrTri r0 + (r0 + 1) := by
          rw [← hr_next, pyrTri_succ]
        have htri_le : pyrTri (h - d) ≤ pyrTri h := pyrTri_mono (by omega)
        have htri_le0 : pyrTri r0 ≤ pyrTri h := pyrTri_mono (by omega)
        have htri_eq : pyrTri r0 = pyrTri (h - (d + 1)) := rfl
        exact ⟨st', hv', hw', by omega, fun _ c hc => hder' c hc⟩
  obtain ⟨st, hv, hw, hlen, hder⟩ := hall_rows h (Nat.le_refl h)
  have hsub0 : h - h = 0 := Nat.sub_self h
  have htri0 : pyrTri (h - h) = 0 := by rw [hsub0]; rfl
  obtain ⟨idx0, hidx0⟩ := hder (by omega) 0 (by omega)
  let apex := pyrVar h 0 0 hh (Nat.le_refl 0)
  have hidx0' : stepClauseAt st idx0 = some [⟨apex, true⟩] := by
    have hveq : pyrVar h (h - h) 0 (by omega) (by omega) = apex := by
      dsimp only [apex, pyrVar]; apply Fin.ext; simp [hsub0]
    rwa [hveq] at hidx0
  let k := st.length
  let cSink := pebPyrSinkClause h hh
  let finalSteps : List (DAGResStep (pyrTri h)) :=
    st ++ [.axiomClause cSink, .resolve apex idx0 k []]
  have hdag_app : ∀ (s₁ s₂ : List (DAGResStep (pyrTri h))) (prev : List (Clause (pyrTri h))),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ &&
          dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
    intro s₁
    induction s₁ with
    | nil => intro s₂ prev; simp [dagStepsValid]
    | cons s ss ihs =>
        intro s₂ prev
        simp only [List.cons_append, dagStepsValid, List.map_cons, ihs,
          List.append_assoc, List.singleton_append, Bool.and_assoc]
        rfl
  have hlen_p : (st.map DAGResStep.clause).length = k := List.length_map _
  have hidx0_lt : idx0 < (st.map DAGResStep.clause).length :=
    (List.getElem?_eq_some_iff.mp hidx0').1
  have hv_final : dagStepsValid cnf [] finalSteps = true := by
    dsimp only [finalSteps]
    rw [hdag_app, List.nil_append, Bool.and_eq_true]
    refine ⟨hv, ?_⟩
    dsimp only [dagStepsValid]
    have h1 : (DAGResStep.axiomClause cSink).isValid cnf (st.map DAGResStep.clause) = true :=
      decide_eq_true (pebPyrSink_mem h hh)
    have h2 : (DAGResStep.resolve apex idx0 k []).isValid cnf
        (st.map DAGResStep.clause ++ [cSink]) = true := by
      dsimp only [DAGResStep.isValid]
      dsimp only [stepClauseAt] at hidx0'
      rw [List.getElem?_append_left hidx0_lt, hidx0',
          List.getElem?_append_right (by omega), hlen_p, Nat.sub_self,
          List.getElem?_cons_zero]
      simp [cSink, pebPyrSinkClause, apex]
    simp [h1, h2, DAGResStep.clause]
  have hne_final : finalSteps ≠ [] := by simp [finalSteps]
  have hlast_final : (finalSteps.getLast hne_final).clause = [] := by
    dsimp only [finalSteps]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  let π : DAGResProof (pebPyrCNF h hh) :=
    ⟨finalSteps, hv_final, hne_final, hlast_final⟩
  have hsz : π.size ≤ 3 * pyrTri h + 2 := by
    dsimp only [DAGResProof.size, π, finalSteps]
    rw [List.length_append, List.length_cons, List.length_singleton]
    rw [htri0, Nat.sub_zero] at hlen
    omega
  have hwid : π.width ≤ 3 := by
    apply dagStepsWidth_le_of_all
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hw s h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact Nat.le_trans (length_dedupLits_le _)
          (by simp [DAGResStep.clause, cSink, pebPyrSinkClause])
      · exact Nat.zero_le 3
  exact ⟨⟨π, hsz, hwid⟩, dagRes_sound π⟩

/-- Sub-pyramid containment: vertex `v` lies in the sub-pyramid rooted at `w` iff
`w.c ≤ v.c` and `w.r - w.c ≤ v.r - v.c` (equivalently both diagonal coordinates are non-decreasing). -/
def inSubPyr {h : Nat} (w v : PyrVert h) : Prop :=
  w.c ≤ v.c ∧ w.r - w.c ≤ v.r - v.c

/-- Computable Boolean check for `inSubPyr w v`. -/
def inSubPyrBool {h : Nat} (w v : PyrVert h) : Bool :=
  decide (w.c ≤ v.c) && decide (w.r - w.c ≤ v.r - v.c)

private theorem inSubPyrBool_iff {h : Nat} (w v : PyrVert h) :
    inSubPyrBool w v = true ↔ inSubPyr w v := by
  simp [inSubPyrBool, inSubPyr]

/-- Left child `(v.r + 1, v.c)` of an internal pyramid vertex `v`. -/
def PyrVert.leftChild {h : Nat} (v : PyrVert h) (hr : v.r + 1 < h) : PyrVert h :=
  ⟨v.r + 1, v.c, hr, by have := v.hc; omega⟩

/-- Right child `(v.r + 1, v.c + 1)` of an internal pyramid vertex `v`. -/
def PyrVert.rightChild {h : Nat} (v : PyrVert h) (hr : v.r + 1 < h) : PyrVert h :=
  ⟨v.r + 1, v.c + 1, hr, by have := v.hc; omega⟩

/-- Decidable reachability of the base row `h - 1` from `w` avoiding every vertex in predicate `T`. -/
def hasPathAvoiding {h : Nat} (T : PyrVert h → Bool) : Nat → PyrVert h → Bool
  | 0, w => !T w && decide (w.r + 1 = h)
  | fuel + 1, w =>
      if T w then false
      else if hr : w.r + 1 < h then
        hasPathAvoiding T fuel (w.leftChild hr) || hasPathAvoiding T fuel (w.rightChild hr)
      else true

/-- Standard reachability from `w` to the base row `h - 1` avoiding `T` (`fuel = h`). -/
def canReachBase {h : Nat} (T : PyrVert h → Bool) (w : PyrVert h) : Bool :=
  hasPathAvoiding T h w

private theorem hasPathAvoiding_fuel_mono {h : Nat} (T : PyrVert h → Bool) :
    ∀ (f : Nat) (w : PyrVert h), h - 1 - w.r ≤ f →
      hasPathAvoiding T f w = hasPathAvoiding T (h - 1 - w.r) w := by
  intro f
  induction f with
  | zero =>
      intro w hf
      have : h - 1 - w.r = 0 := by omega
      rw [this]
  | succ f ih =>
      intro w hf
      by_cases hbase : w.r + 1 < h
      · have hdiff : h - 1 - w.r = (h - 1 - (w.r + 1)) + 1 := by omega
        rw [hdiff]
        dsimp only [hasPathAvoiding]
        cases T w with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte]
            have hL := ih (w.leftChild hbase) (by dsimp [PyrVert.leftChild]; omega)
            have hR := ih (w.rightChild hbase) (by dsimp [PyrVert.rightChild]; omega)
            rw [hL, hR]; rfl
      · have hdiff : h - 1 - w.r = 0 := by have := w.hr; omega
        rw [hdiff]
        dsimp only [hasPathAvoiding]
        have heq : w.r + 1 = h := by have := w.hr; omega
        cases T w <;> simp [hbase, heq]

private theorem canReachBase_unfold {h : Nat} (T : PyrVert h → Bool) (w : PyrVert h) :
    canReachBase T w =
      if T w then false
      else if hr : w.r + 1 < h then
        canReachBase T (w.leftChild hr) || canReachBase T (w.rightChild hr)
      else true := by
  dsimp only [canReachBase]
  have h1 := hasPathAvoiding_fuel_mono T h w (by omega)
  by_cases hbase : w.r + 1 < h
  · have hdiff : h - 1 - w.r = (h - 1 - (w.r + 1)) + 1 := by omega
    rw [h1, hdiff]
    dsimp only [hasPathAvoiding]
    cases T w with
    | true => rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte]
        have hL := hasPathAvoiding_fuel_mono T h (w.leftChild hbase) (by omega)
        have hR := hasPathAvoiding_fuel_mono T h (w.rightChild hbase) (by omega)
        rw [hL, hR]; rfl
  · have hdiff : h - 1 - w.r = 0 := by have := w.hr; omega
    have heq : w.r + 1 = h := by have := w.hr; omega
    rw [h1, hdiff]
    dsimp only [hasPathAvoiding]
    cases T w <;> simp [hbase, heq]

private theorem canReachBase_false_of_T {h : Nat} (T : PyrVert h → Bool) {w : PyrVert h}
    (hw : T w = true) : canReachBase T w = false := by
  rw [canReachBase_unfold, hw]; rfl

private theorem canReachBase_mono {h : Nat} {T₁ T₂ : PyrVert h → Bool}
    (hsub : ∀ u, T₁ u = true → T₂ u = true) (w : PyrVert h)
    (h2 : canReachBase T₂ w = true) : canReachBase T₁ w = true := by
  suffices haux : ∀ (d : Nat) (w : PyrVert h), h - 1 - w.r = d →
      canReachBase T₂ w = true → canReachBase T₁ w = true from haux _ w rfl h2
  intro d
  induction d with
  | zero =>
      intro w hd hw2
      have hnb : ¬ (w.r + 1 < h) := by have := w.hr; omega
      rw [canReachBase_unfold] at hw2 ⊢
      cases h2w : T₂ w with
      | true => rw [h2w] at hw2; cases hw2
      | false =>
          have h1w : T₁ w = false := by
            cases h1 : T₁ w with
            | false => rfl
            | true => have := hsub w h1; rw [h2w] at this; cases this
          simp [h1w, hnb]
  | succ d ih =>
      intro w hd hw2
      have hbase : w.r + 1 < h := by have := w.hr; omega
      rw [canReachBase_unfold] at hw2 ⊢
      cases h2w : T₂ w with
      | true => rw [h2w] at hw2; cases hw2
      | false =>
          have h1w : T₁ w = false := by
            cases h1 : T₁ w with
            | false => rfl
            | true => have := hsub w h1; rw [h2w] at this; cases this
          simp only [h2w, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte, Bool.or_eq_true] at hw2
          simp only [h1w, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte, Bool.or_eq_true]
          rcases hw2 with hL | hR
          · exact Or.inl (ih (w.leftChild hbase) (by dsimp [PyrVert.leftChild]; omega) hL)
          · exact Or.inr (ih (w.rightChild hbase) (by dsimp [PyrVert.rightChild]; omega) hR)

/-- All-left ray from `q` down to row `h - 1` hits some `u` with `T u = true` whenever
`canReachBase T q = false`, keeping `u.c = q.c` and `q.r - q.c ≤ u.r - u.c`. -/
private theorem hit_on_leftRay {h : Nat} (T : PyrVert h → Bool) (q : PyrVert h)
    (hblocked : canReachBase T q = false) :
    ∃ u : PyrVert h, T u = true ∧ u.c = q.c ∧ q.r - q.c ≤ u.r - u.c := by
  suffices haux : ∀ (d : Nat) (q : PyrVert h), h - 1 - q.r = d →
      canReachBase T q = false →
      ∃ u : PyrVert h, T u = true ∧ u.c = q.c ∧ q.r - q.c ≤ u.r - u.c from haux _ q rfl hblocked
  intro d
  induction d with
  | zero =>
      intro q hd hbl
      have hnb : ¬ (q.r + 1 < h) := by have := q.hr; omega
      rw [canReachBase_unfold] at hbl
      cases hq : T q with
      | true => exact ⟨q, hq, rfl, Nat.le_refl _⟩
      | false => simp [hq, hnb] at hbl
  | succ d ih =>
      intro q hd hbl
      have hbase : q.r + 1 < h := by have := q.hr; omega
      rw [canReachBase_unfold] at hbl
      cases hq : T q with
      | true => exact ⟨q, hq, rfl, Nat.le_refl _⟩
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte,
            Bool.or_eq_false_iff] at hbl
          obtain ⟨u, huT, huc, hur⟩ := ih (q.leftChild hbase) (by dsimp [PyrVert.leftChild]; omega) hbl.1
          dsimp only [PyrVert.leftChild] at huc hur
          exact ⟨u, huT, huc, by have := q.hc; omega⟩

/-- All-right ray from `q` down to row `h - 1` hits some `u` with `T u = true` whenever
`canReachBase T q = false`, keeping `u.r - u.c = q.r - q.c` and `q.c ≤ u.c`. -/
private theorem hit_on_rightRay {h : Nat} (T : PyrVert h → Bool) (q : PyrVert h)
    (hblocked : canReachBase T q = false) :
    ∃ u : PyrVert h, T u = true ∧ u.r - u.c = q.r - q.c ∧ q.c ≤ u.c := by
  suffices haux : ∀ (d : Nat) (q : PyrVert h), h - 1 - q.r = d →
      canReachBase T q = false →
      ∃ u : PyrVert h, T u = true ∧ u.r - u.c = q.r - q.c ∧ q.c ≤ u.c from haux _ q rfl hblocked
  intro d
  induction d with
  | zero =>
      intro q hd hbl
      have hnb : ¬ (q.r + 1 < h) := by have := q.hr; omega
      rw [canReachBase_unfold] at hbl
      cases hq : T q with
      | true => exact ⟨q, hq, rfl, Nat.le_refl _⟩
      | false => simp [hq, hnb] at hbl
  | succ d ih =>
      intro q hd hbl
      have hbase : q.r + 1 < h := by have := q.hr; omega
      rw [canReachBase_unfold] at hbl
      cases hq : T q with
      | true => exact ⟨q, hq, rfl, Nat.le_refl _⟩
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte,
            Bool.or_eq_false_iff] at hbl
          obtain ⟨u, huT, hur, huc⟩ := ih (q.rightChild hbase) (by dsimp [PyrVert.rightChild]; omega) hbl.2
          dsimp only [PyrVert.rightChild] at hur huc
          exact ⟨u, huT, by have := q.hc; omega, by omega⟩

/-- Add vertex `v` to the blocked predicate `T`. -/
def addBlocked {h : Nat} (T : PyrVert h → Bool) (v : PyrVert h) : PyrVert h → Bool :=
  fun u => T u || decide (u = v)

/-- **Disjoint Rays Lemma (`pyramid_disjoint_rays_card_lb`):**
If `w` can reach the base row avoiding `T`, yet `T ∪ {v}` blocks all paths from `w` to the base
row, then:
1. `v` lies in the sub-pyramid rooted at `w` (`inSubPyr w v`) and can itself reach the base row
   avoiding `T` (`canReachBase T v = true`).
2. There exist at least `v.r - w.r` distinct vertices of `T` inside `Sub(w) \ Sub(v)`! -/
theorem pyramid_disjoint_rays_card_lb {h : Nat} (T : PyrVert h → Bool) (w v : PyrVert h)
    (hreach : canReachBase T w = true) (hcut : canReachBase (addBlocked T v) w = false) :
    inSubPyr w v ∧ canReachBase T v = true ∧
      ∃ hits : List (PyrVert h),
        hits.Nodup ∧
        hits.length = v.r - w.r ∧
        ∀ u ∈ hits, T u = true ∧ inSubPyr w u ∧ ¬ inSubPyr v u := by
  suffices haux : ∀ (d : Nat) (w : PyrVert h), h - 1 - w.r = d →
      canReachBase T w = true → canReachBase (addBlocked T v) w = false →
      inSubPyr w v ∧ canReachBase T v = true ∧
        ∃ hits : List (PyrVert h),
          hits.Nodup ∧
          hits.length = v.r - w.r ∧
          ∀ u ∈ hits, T u = true ∧ inSubPyr w u ∧ ¬ inSubPyr v u from
    haux _ w rfl hreach hcut
  intro d
  induction d with
  | zero =>
      intro w hd hr hc
      have hnb : ¬ (w.r + 1 < h) := by have := w.hr; omega
      rw [canReachBase_unfold] at hr hc
      cases hTw : T w with
      | true => rw [hTw] at hr; cases hr
      | false =>
          by_cases hwv : w = v
          · subst hwv
            refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ⟨[], List.nodup_nil, by simp, fun _ h => nomatch h⟩⟩
            rw [canReachBase_unfold]; simp [hTw, hnb]
          · exfalso
            have hab : addBlocked T v w = false := by simp [addBlocked, hTw, hwv]
            simp [hab, hnb] at hc
  | succ d ih =>
      intro w hd hr hc
      by_cases hwv : w = v
      · subst hwv
        exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hr,
          ⟨[], List.nodup_nil, by simp, fun _ h => nomatch h⟩⟩
      · have hbase : w.r + 1 < h := by have := w.hr; omega
        rw [canReachBase_unfold] at hr hc
        cases hTw : T w with
        | true => rw [hTw] at hr; cases hr
        | false =>
            have hab : addBlocked T v w = false := by simp [addBlocked, hTw, hwv]
            simp only [hTw, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte, Bool.or_eq_true] at hr
            simp only [hab, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte,
              Bool.or_eq_false_iff] at hc
            rcases hr with hL | hR
            · -- Path continues via `leftChild`; take an all-right ray from `rightChild`!
              obtain ⟨hsubL, hvReach, hits, hnd, hlen, hmem⟩ :=
                ih (w.leftChild hbase) (by dsimp [PyrVert.leftChild]; omega) hL hc.1
              have hwr_lt : w.r < v.r := by
                have h1 := hsubL.1; have h2 := hsubL.2
                dsimp only [PyrVert.leftChild] at h1 h2
                have := w.hc; have := v.hc; omega
              have hsubW : inSubPyr w v := by
                have h1 := hsubL.1; have h2 := hsubL.2
                dsimp only [PyrVert.leftChild] at h1 h2
                exact ⟨h1, by have := w.hc; omega⟩
              -- Hit `addBlocked T v` on all-right ray from `rightChild`: cannot be `v` since
              -- `u.r - u.c = w.r - w.c < (w.r + 1) - w.c ≤ v.r - v.c`!
              obtain ⟨u0, hu0A, hu0R, hu0C⟩ := hit_on_rightRay (addBlocked T v) (w.rightChild hbase) hc.2
              dsimp only [PyrVert.rightChild] at hu0R hu0C
              have hu0_ne_v : u0 ≠ v := by
                intro heq; subst heq
                have h2 := hsubL.2; dsimp only [PyrVert.leftChild] at h2
                have := w.hc; omega
              have hu0T : T u0 = true := by
                dsimp only [addBlocked] at hu0A
                simp [hu0_ne_v] at hu0A
                exact hu0A
              have hu0_inW : inSubPyr w u0 := ⟨by omega, by have := w.hc; omega⟩
              have hu0_notV : ¬ inSubPyr v u0 := by
                intro hin
                have h2 := hsubL.2; dsimp only [PyrVert.leftChild] at h2
                have := hin.2; have := w.hc; omega
              have hu0_not_hits : u0 ∉ hits := by
                intro hm
                have h2 := (hmem u0 hm).2.1.2
                dsimp only [PyrVert.leftChild] at h2
                have := w.hc; omega
              refine ⟨hsubW, hvReach, ⟨u0 :: hits, List.nodup_cons.mpr ⟨hu0_not_hits, hnd⟩,
                by simp [hlen, PyrVert.leftChild]; omega, fun u hu => ?_⟩⟩
              rcases List.mem_cons.mp hu with rfl | hrest
              · exact ⟨hu0T, hu0_inW, hu0_notV⟩
              · obtain ⟨huT, huL, huNV⟩ := hmem u hrest
                exact ⟨huT, ⟨huL.1, by dsimp [inSubPyr, PyrVert.leftChild] at huL; have := w.hc; omega⟩, huNV⟩
            · -- Path continues via `rightChild`; take an all-left ray from `leftChild`!
              obtain ⟨hsubR, hvReach, hits, hnd, hlen, hmem⟩ :=
                ih (w.rightChild hbase) (by dsimp [PyrVert.rightChild]; omega) hR hc.2
              have hwr_lt : w.r < v.r := by
                have h1 := hsubR.1; have h2 := hsubR.2
                dsimp only [PyrVert.rightChild] at h1 h2
                have := w.hc; have := v.hc; omega
              have hsubW : inSubPyr w v := by
                have h1 := hsubR.1; have h2 := hsubR.2
                dsimp only [PyrVert.rightChild] at h1 h2
                exact ⟨by omega, by have := w.hc; omega⟩
              obtain ⟨u0, hu0A, hu0C, hu0R⟩ := hit_on_leftRay (addBlocked T v) (w.leftChild hbase) hc.1
              dsimp only [PyrVert.leftChild] at hu0C hu0R
              have hu0_ne_v : u0 ≠ v := by
                intro heq; subst heq
                have h1 := hsubR.1; dsimp only [PyrVert.rightChild] at h1
                omega
              have hu0T : T u0 = true := by
                dsimp only [addBlocked] at hu0A
                simp [hu0_ne_v] at hu0A
                exact hu0A
              have hu0_inW : inSubPyr w u0 := ⟨by omega, by have := w.hc; omega⟩
              have hu0_notV : ¬ inSubPyr v u0 := by
                intro hin
                have h1 := hsubR.1; dsimp only [PyrVert.rightChild] at h1
                have := hin.1; omega
              have hu0_not_hits : u0 ∉ hits := by
                intro hm
                have h1 := (hmem u0 hm).2.1.1
                dsimp only [PyrVert.rightChild] at h1
                omega
              refine ⟨hsubW, hvReach, ⟨u0 :: hits, List.nodup_cons.mpr ⟨hu0_not_hits, hnd⟩,
                by simp [hlen, PyrVert.rightChild]; omega, fun u hu => ?_⟩⟩
              rcases List.mem_cons.mp hu with rfl | hrest
              · exact ⟨hu0T, hu0_inW, hu0_notV⟩
              · obtain ⟨huT, huR, huNV⟩ := hmem u hrest
                exact ⟨huT, ⟨by dsimp [inSubPyr, PyrVert.rightChild] at huR; omega,
                  by dsimp [inSubPyr, PyrVert.rightChild] at huR; have := w.hc; omega⟩, huNV⟩

/-- Predicate `truePred ρ u` testing whether `ρ u.toFin = some true`. -/
def pyrTruePred {h : Nat} (ρ : PartialAssign (pyrTri h)) (u : PyrVert h) : Bool :=
  ρ u.toFin == some true

/-- Number of `true`-assigned pyramid vertices lying outside `Sub(w)`. -/
def countTrueOutsideSub {h : Nat} (ρ : PartialAssign (pyrTri h)) (w : PyrVert h) : Nat :=
  ((allPyrVerts h).filter fun u => pyrTruePred ρ u && !inSubPyrBool w u).length

/-- Sub-Pyramid Potential Invariant for `pebPyrCNF h hh`: every active vertex (`apex` or any
`false`-assigned vertex) can reach the base row avoiding `true` vertices AND has row index
bounded by `countTrueOutsideSub ρ w`. -/
def pebPyrInv (h : Nat) (hh : 1 ≤ h) (ρ : PartialAssign (pyrTri h)) : Prop :=
  ∀ w : PyrVert h, (w = ⟨0, 0, hh, Nat.le_refl 0⟩ ∨ ρ w.toFin = some false) →
    canReachBase (pyrTruePred ρ) w = true ∧ w.r ≤ countTrueOutsideSub ρ w

private theorem pebPyrInv_no_falsified (h : Nat) (hh : 1 ≤ h)
    (ρ : PartialAssign (pyrTri h)) (hinv : pebPyrInv h hh ρ) (hcard : assignCard ρ < h) :
    CNF.hasFalsifiedClause ρ (pebPyrCNF h hh) = false := by
  cases hhas : CNF.hasFalsifiedClause ρ (pebPyrCNF h hh) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [pebPyrCNF, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_flatMap] at hc_mem
      rcases hc_mem with (rfl | ⟨c', _, rfl⟩) | ⟨r, _, c', _, rfl⟩
      · -- Sink clause `[¬x_{0,0}]` falsified ⇒ `ρ (0,0) = some true`, contradicting reachability!
        have hf := (Clause.falsifiedBy_iff ρ _).mp hc_fal _ List.mem_cons_self
        simp only [Bool.not_false] at hf
        let apex : PyrVert h := ⟨0, 0, hh, Nat.le_refl 0⟩
        have hreach := (hinv apex (Or.inl rfl)).1
        have hT : pyrTruePred ρ apex = true := beq_iff_eq.mpr hf
        rw [canReachBase_false_of_T _ hT] at hreach; cases hreach
      · -- Base source clause `[x_{h-1, c'}]` falsified ⇒ `ρ s = some false` with `s.r = h - 1`,
        -- giving `h - 1` true vertices outside `Sub(s)` plus `s` itself (`false`) ⇒ `h ≤ assignCard ρ`!
        have hf := (Clause.falsifiedBy_iff ρ _).mp hc_fal _ List.mem_cons_self
        simp only [Bool.not_true] at hf
        let s : PyrVert h := ⟨h - 1, c'.val, by omega, by omega⟩
        have hpot := (hinv s (Or.inr hf)).2
        let trueOut := (allPyrVerts h).filter fun u => pyrTruePred ρ u && !inSubPyrBool s u
        have hs_not : s ∉ trueOut := by
          intro hm
          have h1 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hm).2 |>.1
          have h2 : ρ s.toFin = some true := eq_of_beq h1
          dsimp only [s, PyrVert.toFin] at h2
          rw [hf] at h2; cases h2
        have hnd : ((s :: trueOut).map PyrVert.toFin).Nodup :=
          (List.nodup_map_iff_inj_on (List.nodup_cons.mpr ⟨hs_not, (allPyrVerts_nodup h).filter _⟩)).mpr
            fun _ _ _ _ heq => PyrVert.toFin_inj heq
        have hsub : ∀ v ∈ (s :: trueOut).map PyrVert.toFin, v ∈ assignDom ρ := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          rw [mem_assignDom_iff]
          rcases List.mem_cons.mp hu with rfl | hrest
          · dsimp only [s, PyrVert.toFin]; rw [hf]; rfl
          · have h1 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hrest).2 |>.1
            rw [eq_of_beq h1]; rfl
        have hle := nodup_length_le_of_subset _ _ hnd hsub
        simp only [List.length_map, List.length_cons] at hle
        change countTrueOutsideSub ρ s + 1 ≤ assignCard ρ at hle
        have hpot' : h - 1 ≤ countTrueOutsideSub ρ s := hpot
        omega
      · -- Internal clause `[¬x_{r+1, c'}, ¬x_{r+1, c'+1}, x_{r, c'}]` falsified:
        have hf := (Clause.falsifiedBy_iff ρ _).mp hc_fal
        have hfL := hf _ List.mem_cons_self
        have hfR := hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hfW := hf _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [Bool.not_false, Bool.not_true] at hfL hfR hfW
        let w : PyrVert h := ⟨r.val, c'.val, by omega, Nat.lt_succ_iff.mp c'.isLt⟩
        have hreach := (hinv w (Or.inr hfW)).1
        have hbase : w.r + 1 < h := by dsimp only [w]; omega
        rw [canReachBase_unfold] at hreach
        have hwF : pyrTruePred ρ w = false := by
          dsimp only [pyrTruePred, w, PyrVert.toFin]; rw [hfW]; rfl
        simp only [hwF, Bool.false_eq_true, ↓reduceIte, hbase, ↓reduceDIte, Bool.or_eq_true] at hreach
        have hTL : pyrTruePred ρ (w.leftChild hbase) = true := beq_iff_eq.mpr hfL
        have hTR : pyrTruePred ρ (w.rightChild hbase) = true := beq_iff_eq.mpr hfR
        rcases hreach with h1 | h2
        · rw [canReachBase_false_of_T _ hTL] at h1; cases h1
        · rw [canReachBase_false_of_T _ hTR] at h2; cases h2

/-- **Sub-Pyramid Potential `DepthAdversary` for `pebPyrCNF h hh` (Budget `h - 1`):**
Answers `true` whenever preserving base reachability for all active vertices, and `false`
otherwise, maintaining `w.r ≤ countTrueOutsideSub ρ w` via the Disjoint Rays Lemma. -/
def pebPyrAdversary (h : Nat) (hh : 1 ≤ h) : DepthAdversary (pebPyrCNF h hh) (h - 1) :=
  DepthAdversary.ofBoundedInvariant (pebPyrCNF h hh) (h - 1) (pebPyrInv h hh)
    (by
      intro w hw
      rcases hw with rfl | hfal
      · refine ⟨?_, Nat.zero_le _⟩
        have hall : ∀ (d : Nat) (u : PyrVert h), h - 1 - u.r = d →
            canReachBase (pyrTruePred (emptyAssign (pyrTri h))) u = true := by
          intro d
          induction d with
          | zero =>
              intro u hd
              have hnb : ¬ (u.r + 1 < h) := by have := u.hr; omega
              rw [canReachBase_unfold]; simp [pyrTruePred, emptyAssign, hnb]
          | succ d ih =>
              intro u hd
              have hbase : u.r + 1 < h := by have := u.hr; omega
              rw [canReachBase_unfold]
              simp only [pyrTruePred, emptyAssign, reduceCtorEq, beq_iff_eq, ↓reduceIte,
                hbase, ↓reduceDIte, Bool.or_eq_true]
              exact Or.inl (ih (u.leftChild hbase) (by dsimp [PyrVert.leftChild]; omega))
        exact hall _ _ rfl
      · cases hfal)
    (fun ρ hinv hle => pebPyrInv_no_falsified h hh ρ hinv (by omega))
    (fun ρ hinv _ v hv => by
      -- Locate the unique `PyrVert h` whose `.toFin = v`.
      have hv_ex : ∃ pv : PyrVert h, pv.toFin = v := by
        cases hf : (allPyrVerts h).find? (fun u => decide (u.toFin = v)) with
        | some pv =>
            exact ⟨pv, of_decide_eq_true (List.find?_some (p := fun u : PyrVert h => decide (u.toFin = v)) hf)⟩
        | none =>
            -- Every index `< pyrTri h` belongs to some row `r < h` and col `c ≤ r`.
            exfalso
            have hidx : ∀ (k : Nat) (hk : k < pyrTri h),
                ∃ (r c : Nat) (hr : r < h) (hc : c ≤ r), pyrTri r + c = k := by
              intro k
              have haux : ∀ (m : Nat), k < pyrTri m →
                  ∃ (r c : Nat) (hr : r < m) (hc : c ≤ r), pyrTri r + c = k := by
                intro m
                induction m with
                | zero => intro h0; dsimp [pyrTri] at h0; omega
                | succ m ih =>
                    intro hlt
                    rw [pyrTri_succ] at hlt
                    by_cases hprev : k < pyrTri m
                    · obtain ⟨r, c, hr, hc, heq⟩ := ih hprev
                      exact ⟨r, c, Nat.lt_succ_of_lt hr, hc, heq⟩
                    · exact ⟨m, k - pyrTri m, Nat.lt_succ_self m, by omega, by omega⟩
              exact haux h
            obtain ⟨r, c, hr, hc, heq⟩ := hidx v.val v.isLt
            let pv : PyrVert h := ⟨r, c, hr, hc⟩
            have hno := List.find?_eq_none.mp hf pv (mem_allPyrVerts pv)
            have hpveq : pv.toFin = v := Fin.ext heq
            rw [decide_eq_true hpveq] at hno; exact hno rfl
      obtain ⟨pv, hpv_eq⟩ := hv_ex
      have hT_true : pyrTruePred (assignSet ρ v true) = addBlocked (pyrTruePred ρ) pv := by
        funext u
        dsimp only [pyrTruePred, addBlocked]
        by_cases huv : u = pv
        · subst huv; rw [hpv_eq, assignSet_self]; simp
        · have hne : u.toFin ≠ v := fun heq => huv (PyrVert.toFin_inj (heq.trans hpv_eq.symm))
          rw [assignSet_ne _ hne]; simp [huv]
      have hT_false : pyrTruePred (assignSet ρ v false) = pyrTruePred ρ := by
        funext u
        dsimp only [pyrTruePred]
        by_cases huv : u = pv
        · subst huv; rw [hpv_eq, assignSet_self, hv]; rfl
        · have hne : u.toFin ≠ v := fun heq => huv (PyrVert.toFin_inj (heq.trans hpv_eq.symm))
          rw [assignSet_ne _ hne]
      let apex : PyrVert h := ⟨0, 0, hh, Nat.le_refl 0⟩
      let safe : Bool :=
        (allPyrVerts h).all fun w =>
          !(decide (w = apex) || (ρ w.toFin == some false)) ||
            canReachBase (addBlocked (pyrTruePred ρ) pv) w
      cases hsafe : safe with
      | true =>
          refine ⟨true, fun w hw => ?_⟩
          have hw_old : w = apex ∨ ρ w.toFin = some false := by
            rcases hw with rfl | hwf
            · exact Or.inl rfl
            · have hne : w.toFin ≠ v := fun heq => by rw [heq, assignSet_self] at hwf; cases hwf
              rw [assignSet_ne _ hne] at hwf; exact Or.inr hwf
          have hall := List.all_eq_true.mp hsafe w (mem_allPyrVerts w)
          have hreach' : canReachBase (addBlocked (pyrTruePred ρ) pv) w = true := by
            have hact : (decide (w = apex) || (ρ w.toFin == some false)) = true := by
              rcases hw_old with rfl | hwf
              · simp
              · simp [hwf]
            rw [hact] at hall; simpa using hall
          rw [hT_true]
          refine ⟨hreach', Nat.le_trans (hinv w hw_old).2 ?_⟩
          dsimp only [countTrueOutsideSub]
          apply filter_length_le_filter_length_of_imp
          intro u _ hu
          simp only [Bool.and_eq_true] at hu ⊢
          exact ⟨by rw [hT_true]; simp [addBlocked, hu.1], hu.2⟩
      | false =>
          obtain ⟨w₀, _, hw₀_fail⟩ := List.all_eq_false.mp hsafe
          have hw₀_act : w₀ = apex ∨ ρ w₀.toFin = some false := by
            cases hact : (decide (w₀ = apex) || (ρ w₀.toFin == some false)) with
            | false => simp [hact] at hw₀_fail
            | true =>
                rcases (Bool.or_eq_true _ _).mp hact with h1 | h2
                · exact Or.inl (of_decide_eq_true h1)
                · exact Or.inr (eq_of_beq h2)
          have hw₀_cut : canReachBase (addBlocked (pyrTruePred ρ) pv) w₀ = false := by
            have hact : (decide (w₀ = apex) || (ρ w₀.toFin == some false)) = true := by
              rcases hw₀_act with rfl | hwf
              · simp
              · simp [hwf]
            rw [hact] at hw₀_fail
            cases hc : canReachBase (addBlocked (pyrTruePred ρ) pv) w₀ with
            | false => rfl
            | true => simp [hc] at hw₀_fail
          obtain ⟨hw₀_reach, hw₀_pot⟩ := hinv w₀ hw₀_act
          obtain ⟨hsub_w₀_pv, hpv_reach, hits, hnd_hits, hlen_hits, hmem_hits⟩ :=
            pyramid_disjoint_rays_card_lb (pyrTruePred ρ) w₀ pv hw₀_reach hw₀_cut
          have hpv_pot : pv.r ≤ countTrueOutsideSub ρ pv := by
            let oldOut := (allPyrVerts h).filter fun u => pyrTruePred ρ u && !inSubPyrBool w₀ u
            let newOut := (allPyrVerts h).filter fun u => pyrTruePred ρ u && !inSubPyrBool pv u
            have hdisj : ∀ x ∈ oldOut, ∀ y ∈ hits, x ≠ y := by
              intro x hx y hy hxy
              subst hxy
              have hnot := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hx).2 |>.2
              have hin := (hmem_hits x hy).2.1
              rw [(inSubPyrBool_iff w₀ x).mpr hin] at hnot; cases hnot
            have hnd_all : (oldOut ++ hits).Nodup :=
              List.nodup_append.mpr ⟨(allPyrVerts_nodup h).filter _, hnd_hits, hdisj⟩
            have hsub_all : ∀ u ∈ oldOut ++ hits, u ∈ newOut := by
              intro u hu
              rw [List.mem_filter]
              refine ⟨mem_allPyrVerts u, ?_⟩
              rw [Bool.and_eq_true]
              rcases List.mem_append.mp hu with h1 | h2
              · have h1' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp h1).2
                refine ⟨h1'.1, ?_⟩
                cases hb : inSubPyrBool pv u with
                | false => rfl
                | true =>
                    exfalso
                    have hin_pv := (inSubPyrBool_iff pv u).mp hb
                    have hin_w0 : inSubPyr w₀ u :=
                      ⟨Nat.le_trans hsub_w₀_pv.1 hin_pv.1, Nat.le_trans hsub_w₀_pv.2 hin_pv.2⟩
                    rw [(inSubPyrBool_iff w₀ u).mpr hin_w0] at h1'
                    cases h1'.2
              · obtain ⟨huT, _, huNV⟩ := hmem_hits u h2
                refine ⟨huT, ?_⟩
                cases hb : inSubPyrBool pv u with
                | false => rfl
                | true => exact False.elim (huNV ((inSubPyrBool_iff pv u).mp hb))
            have hle := nodup_length_le_of_subset _ _ hnd_all hsub_all
            rw [List.length_append, hlen_hits] at hle
            have hwr_le : w₀.r ≤ pv.r := by
              have h1 := hsub_w₀_pv.1; have h2 := hsub_w₀_pv.2
              have := w₀.hc; have := pv.hc; omega
            change countTrueOutsideSub ρ w₀ + (pv.r - w₀.r) ≤ countTrueOutsideSub ρ pv at hle
            omega
          refine ⟨false, fun w hw => ?_⟩
          rw [hT_false]
          have hcnt_eq : countTrueOutsideSub (assignSet ρ v false) w = countTrueOutsideSub ρ w := by
            dsimp only [countTrueOutsideSub]; rw [hT_false]
          rw [hcnt_eq]
          by_cases hwpv : w = pv
          · subst hwpv; exact ⟨hpv_reach, hpv_pot⟩
          · have hw_old : w = apex ∨ ρ w.toFin = some false := by
              rcases hw with rfl | hwf
              · exact Or.inl rfl
              · have hne : w.toFin ≠ v := fun heq => hwpv (PyrVert.toFin_inj (heq.trans hpv_eq.symm))
                rw [assignSet_ne _ hne] at hwf; exact Or.inr hwf
            exact hinv w hw_old)

/-- Top-down `SearchDT` helper for `pebPyrCNF h hh`: given a `false`-assigned vertex `(r, c)`
with all variables strictly below row `r` unassigned, finds a falsified clause in `≤ 2 * (h - 1 - r)`
queries. -/
private def pebPyrTopDownDPLL (h : Nat) (hh : 1 ≤ h) :
    (rem : Nat) → (w : PyrVert h) → h - 1 - w.r = rem → DPLLTree (pyrTri h)
  | 0, w, _ => .falsified (pebPyrBaseClause h w.c hh (by have := w.hr; have := w.hc; omega))
  | rem + 1, w, hrem =>
      have hbase : w.r + 1 < h := by have := w.hr; omega
      let wL := w.leftChild hbase
      let wR := w.rightChild hbase
      .branch wL.toFin
        (pebPyrTopDownDPLL h hh rem wL (by dsimp [wL, PyrVert.leftChild]; omega))
        (.branch wR.toFin
          (pebPyrTopDownDPLL h hh rem wR (by dsimp [wR, PyrVert.rightChild]; omega))
          (.falsified (pebPyrPropClause h w.r w.c hbase w.hc)))

private theorem pebPyrTopDownDPLL_spec (h : Nat) (hh : 1 ≤ h) :
    ∀ (rem : Nat) (w : PyrVert h) (hrem : h - 1 - w.r = rem) (ρ : PartialAssign (pyrTri h)),
      ρ w.toFin = some false →
      (∀ u : PyrVert h, w.r < u.r → ρ u.toFin = none) →
      (pebPyrTopDownDPLL h hh rem w hrem).isValid (pebPyrCNF h hh) ρ = true ∧
        searchDTHeight (pebPyrTopDownDPLL h hh rem w hrem) ≤ 2 * rem
  | 0, w, hrem, ρ, hwF, _ => by
      dsimp only [pebPyrTopDownDPLL, DPLLTree.isValid, searchDTHeight]
      refine ⟨?_, Nat.le_refl 0⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨pebPyrBase_mem h w.c hh (by have := w.hr; have := w.hc; omega), ?_⟩
      rw [Clause.falsifiedBy_iff]
      intro lt hlt
      rw [pebPyrBaseClause, List.mem_singleton] at hlt
      subst hlt
      have hwhr := w.hr
      have hwhc := w.hc
      have heq : pyrVar h (h - 1) w.c (by omega) (by omega) = w.toFin := by
        dsimp only [PyrVert.toFin, pyrVar]; apply Fin.ext; have : h - 1 = w.r := by omega
        simp [this]
      rw [heq]; exact hwF
  | rem + 1, w, hrem, ρ, hwF, hbelow => by
      have hbase : w.r + 1 < h := by have := w.hr; omega
      let wL := w.leftChild hbase
      let wR := w.rightChild hbase
      have hwL_none : ρ wL.toFin = none := hbelow wL (by dsimp [wL, PyrVert.leftChild]; omega)
      have hne_LR : wR.toFin ≠ wL.toFin := by
        intro heq
        have := PyrVert.toFin_inj heq
        have hc := congrArg PyrVert.c this
        dsimp only [wL, wR, PyrVert.leftChild, PyrVert.rightChild] at hc; omega
      have hwR_none : assignSet ρ wL.toFin true wR.toFin = none := by
        rw [assignSet_ne _ hne_LR]
        exact hbelow wR (by dsimp [wR, PyrVert.rightChild]; omega)
      have hsubL := pebPyrTopDownDPLL_spec h hh rem wL (by dsimp [wL, PyrVert.leftChild]; omega)
        (assignSet ρ wL.toFin false) (assignSet_self _ _ _) (fun u hu => by
          have hne : u.toFin ≠ wL.toFin := fun heq => by
            have := congrArg PyrVert.r (PyrVert.toFin_inj heq)
            dsimp only [wL, PyrVert.leftChild] at this hu; omega
          rw [assignSet_ne _ hne]
          exact hbelow u (by dsimp [wL, PyrVert.leftChild] at hu; omega))
      have hsubR := pebPyrTopDownDPLL_spec h hh rem wR (by dsimp [wR, PyrVert.rightChild]; omega)
        (assignSet (assignSet ρ wL.toFin true) wR.toFin false) (assignSet_self _ _ _) (fun u hu => by
          have hne1 : u.toFin ≠ wR.toFin := fun heq => by
            have := congrArg PyrVert.r (PyrVert.toFin_inj heq)
            dsimp only [wR, PyrVert.rightChild] at this hu; omega
          have hne2 : u.toFin ≠ wL.toFin := fun heq => by
            have := congrArg PyrVert.r (PyrVert.toFin_inj heq)
            dsimp only [wL, wR, PyrVert.leftChild, PyrVert.rightChild] at this hu; omega
          rw [assignSet_ne _ hne1, assignSet_ne _ hne2]
          exact hbelow u (by dsimp [wR, PyrVert.rightChild] at hu; omega))
      have hprop_valid : (DPLLTree.falsified (pebPyrPropClause h w.r w.c hbase w.hc)).isValid
          (pebPyrCNF h hh) (assignSet (assignSet ρ wL.toFin true) wR.toFin true) = true := by
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨pebPyrProp_mem h w.r w.c hh hbase w.hc, ?_⟩
        rw [Clause.falsifiedBy_iff]
        intro lt hlt
        simp only [pebPyrPropClause, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · change assignSet (assignSet ρ wL.toFin true) wR.toFin true wL.toFin = some true
          rw [assignSet_ne _ (Ne.symm hne_LR), assignSet_self]
        · change assignSet (assignSet ρ wL.toFin true) wR.toFin true wR.toFin = some true
          rw [assignSet_self]
        · have hne1 : w.toFin ≠ wR.toFin := fun heq => by
            have := congrArg PyrVert.r (PyrVert.toFin_inj heq)
            dsimp only [wR, PyrVert.rightChild] at this; omega
          have hne2 : w.toFin ≠ wL.toFin := fun heq => by
            have := congrArg PyrVert.r (PyrVert.toFin_inj heq)
            dsimp only [wL, PyrVert.leftChild] at this; omega
          change assignSet (assignSet ρ wL.toFin true) wR.toFin true w.toFin = some false
          rw [assignSet_ne _ hne1, assignSet_ne _ hne2, hwF]
      dsimp only [pebPyrTopDownDPLL]
      refine ⟨?_, ?_⟩
      · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hprop_valid ⊢
        exact ⟨⟨hwL_none, hsubL.1⟩, ⟨⟨hwR_none, hsubR.1⟩, hprop_valid⟩⟩
      · dsimp only [searchDTHeight]
        dsimp only [wL, wR] at hsubL hsubR
        have := hsubL.2; have := hsubR.2; omega

/-- **Exact `Θ(h) = Θ(√N)` Depth vs. Linear `O(N)` Size & `O(1)` Width Separation (`Urquhart 2011`):**
For every `h ≥ 1`, `pebPyrCNF h hh` (over `N = pyrTri h = h * (h + 1) / 2` variables) satisfies:
1. Initial width `cnfWidth (pebPyrCNF h hh) ≤ 3`.
2. Linear-size, constant-width `DAGRes` refutation: `∃ π, π.size ≤ 3 * N + 2 ∧ π.width ≤ 3`.
3. Matching depth upper bound: `∃ π, dagResDepth π ≤ 2 * h`.
4. Unconditional depth lower bound: every `DAGResProof`, `TreeResProof`, and `SearchDT` of
   `pebPyrCNF h hh` has depth/height `≥ h` (`= Ω(√N)`). -/
theorem urquhart_pyramid_polysize_constWidth_depth_separation (h : Nat) (hh : 1 ≤ h) :
    cnfWidth (pebPyrCNF h hh) ≤ 3 ∧
    CNF.Unsatisfiable (pebPyrCNF h hh) ∧
    (∃ π : DAGResProof (pebPyrCNF h hh), π.size ≤ 3 * pyrTri h + 2 ∧ π.width ≤ 3) ∧
    (∃ π : DAGResProof (pebPyrCNF h hh), dagResDepth π ≤ 2 * h) ∧
    (∀ π : DAGResProof (pebPyrCNF h hh), h ≤ dagResDepth π) ∧
    (∀ t : TreeResProof (pebPyrCNF h hh), h ≤ treeResProofHeight t) ∧
    (∀ T : SearchDT (pebPyrCNF h hh), h ≤ searchDTProofHeight T) := by
  obtain ⟨hlin, hunsat⟩ := pebPyrCNF_linear_constWidth_dagRes_ub h hh
  have hadv := depth_lb_of_adversary (pebPyrAdversary h hh)
  let apex : PyrVert h := ⟨0, 0, hh, Nat.le_refl 0⟩
  have hsub := pebPyrTopDownDPLL_spec h hh (h - 1) apex rfl
    (assignSet (emptyAssign (pyrTri h)) apex.toFin false) (assignSet_self _ _ _)
    (fun u hu => by
      have hne : u.toFin ≠ apex.toFin := fun heq => by
        have := congrArg PyrVert.r (PyrVert.toFin_inj heq); dsimp [apex] at this hu; omega
      rw [assignSet_ne _ hne]; rfl)
  let dtTop : DPLLTree (pyrTri h) :=
    .branch apex.toFin
      (pebPyrTopDownDPLL h hh (h - 1) apex rfl)
      (.falsified (pebPyrSinkClause h hh))
  have hdt_valid : dtTop.isValid (pebPyrCNF h hh) (emptyAssign (pyrTri h)) = true := by
    simp only [dtTop, DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none,
      decide_eq_true_eq]
    refine ⟨⟨rfl, hsub.1⟩, pebPyrSink_mem h hh, ?_⟩
    rw [Clause.falsifiedBy_iff]
    intro lt hlt
    rw [pebPyrSinkClause, List.mem_singleton] at hlt
    subst hlt
    exact assignSet_self _ _ _
  let T : SearchDT (pebPyrCNF h hh) := ⟨dtTop, hdt_valid⟩
  have hTh : searchDTProofHeight T ≤ 2 * h := by
    dsimp only [searchDTProofHeight, T, dtTop, searchDTHeight]
    have := hsub.2; omega
  exact ⟨pebPyrCNF_width_le_3 h hh, hunsat, hlin,
    ⟨searchDTToDAGRes T, Nat.le_trans (searchDTToDAGRes_spec T).1 hTh⟩,
    fun π => by have := hadv.2.2.1 π; omega,
    fun t => by have := hadv.2.1 t; omega,
    fun T' => by have := hadv.1 T'; omega⟩

/-- **Non-Parallelizability / No Polylog-Depth Compression for `DAGRes` (`dagRes_not_polylog_depth_compressible`):**
For every constant `C` and exponent `k`, there exists an explicit unsatisfiable 3-CNF `cnf` over
`N` variables admitting a linear-size (`≤ 3 * N + 2`), constant-width (`≤ 3`) `DAGResProof`,
yet EVERY `DAGResProof cnf` has depth strictly exceeding `C * (Nat.log2 (N + 2)) ^ k` (contrasting
sharply with Spira / Bonet–Buss `O(log S)`-depth balancing for Frege!). -/
theorem dagRes_not_polylog_depth_compressible (C k : Nat) :
    ∃ (N : Nat) (cnf : CNF N),
      cnfWidth cnf ≤ 3 ∧
      CNF.Unsatisfiable cnf ∧
      (∃ π : DAGResProof cnf, π.size ≤ 3 * N + 2 ∧ π.width ≤ 3) ∧
      (∀ π : DAGResProof cnf, C * (Nat.log2 (N + 2)) ^ k < dagResDepth π) := by
  -- Choose `M = 2 ^ s` with `s = 2 * (C + k + 2) + 4` so `C * (2 * M + 2) ^ k < 2 ^ M`.
  have hpow_dom : ∀ (A d : Nat), ∃ M : Nat, 1 ≤ M ∧ A * (2 * M + 2) ^ d < 2 ^ M := by
    intro A d
    let u := A + d + 2
    let s := 2 * u + 4
    let M := 2 ^ s
    refine ⟨M, Nat.one_le_two_pow, ?_⟩
    have h2M : 2 * M + 2 ≤ 2 ^ (s + 2) := by
      have h1 : 2 ^ (s + 1) = 2 * M := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 2 ≤ 2 ^ (s + 1) := by
        have : 1 ≤ M := Nat.one_le_two_pow; omega
      omega
    have hpow_d : (2 * M + 2) ^ d ≤ 2 ^ ((s + 2) * d) := by
      calc (2 * M + 2) ^ d ≤ (2 ^ (s + 2)) ^ d := Nat.pow_le_pow_left h2M d
        _ = 2 ^ ((s + 2) * d) := (Nat.pow_mul 2 (s + 2) d).symm
    have hA_lt : A < 2 ^ A := Nat.lt_two_pow_self
    have hprod_lt : A * (2 * M + 2) ^ d < 2 ^ (A + (s + 2) * d) := by
      rw [Nat.pow_add]
      have hpos : 0 < 2 ^ ((s + 2) * d) := Nat.two_pow_pos _
      calc A * (2 * M + 2) ^ d ≤ A * 2 ^ ((s + 2) * d) := Nat.mul_le_mul_left A hpow_d
        _ < 2 ^ A * 2 ^ ((s + 2) * d) := Nat.mul_lt_mul_of_pos_right hA_lt hpos
    have hexp_le : A + (s + 2) * d ≤ M := by
      have hu : u + 1 ≤ 2 ^ u := Nat.lt_two_pow_self
      have hM_eq : M = 16 * (2 ^ u * 2 ^ u) := by
        dsimp only [M, s]
        rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
        have : (2 : Nat) ^ 4 = 16 := by decide
        rw [this, Nat.mul_comm]
      have hsq : (u + 1) * (u + 1) ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul hu hu
      have h1 : A ≤ u := by omega
      have h2 : d ≤ u := by omega
      have h3 : s + 2 = 2 * u + 6 := by omega
      rw [h3, hM_eq]
      nlinarith
    exact Nat.lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right Nat.two_pos hexp_le)
  obtain ⟨M, hM1, hMlt⟩ := hpow_dom C k
  let h := 2 ^ M
  have hh : 1 ≤ h := Nat.one_le_two_pow
  obtain ⟨hw, hunsat, hlin, _, hdlb, _, _⟩ :=
    urquhart_pyramid_polysize_constWidth_depth_separation h hh
  refine ⟨pyrTri h, pebPyrCNF h hh, hw, hunsat, hlin, fun π => ?_⟩
  have hN_lt : pyrTri h + 2 < 2 ^ (2 * M + 2) := by
    have htri : pyrTri h ≤ h * h := by
      dsimp only [pyrTri]
      have : h * (h + 1) ≤ 2 * (h * h) := by nlinarith
      omega
    have hpow : h * h = 2 ^ (2 * M) := by
      dsimp only [h]; rw [← Nat.pow_add, Nat.two_mul]
    have h2 : 2 ^ (2 * M) + 2 < 2 ^ (2 * M + 2) := by
      have hp : 1 ≤ 2 ^ (2 * M) := Nat.one_le_two_pow
      have heq : 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ring
      omega
    omega
  have hlog : Nat.log2 (pyrTri h + 2) ≤ 2 * M + 2 := by
    have h1 : Nat.log2 (pyrTri h + 2) ≤ 2 * M + 1 := by
      by_contra hgt
      have hge : 2 * M + 2 ≤ Nat.log2 (pyrTri h + 2) := by omega
      have hpow := Nat.pow_le_pow_right Nat.two_pos hge
      have hle := Nat.log2_self_le (by omega : pyrTri h + 2 ≠ 0)
      omega
    omega
  have hmul : C * (Nat.log2 (pyrTri h + 2)) ^ k ≤ C * (2 * M + 2) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog k)
  exact Nat.lt_of_le_of_lt hmul (Nat.lt_of_lt_of_le hMlt (hdlb π))

/-! ## Section 4: `MGT(G)` Poly-Size `DAGRes` vs. `Ω(√N)` Depth & `2^{Ω(√N)}` `TreeRes` Trade-Off -/

/-- **Modified Graph Ordering Principle `MGT(G)` Poly-Size `DAGRes` vs. `Ω(√N)` Depth &
Exponential `TreeRes` Trade-Off (`mgt_polysize_vs_depth_and_treeRes`):**
For every `n ≥ 512`, `mgtCNF (explicitMGTGraph n)` (over `N = n^2` variables, `cnfWidth ≤ 22`)
simultaneously admits:
1. A polynomial-size `DAGResProof` of size `≤ 3 * n ^ 3 + 3 * n = O(N^{3/2})`.
2. Unconditional `Ω(√N)` resolution depth `n / 256 ≤ dagResDepth π` (and identically for
   `TreeResProof` and `SearchDT`), certified via an explicit `DepthAdversary`.
3. Exponential `TreeRes` size `2 ^ (n / 256 - 22) ≤ t.tree.leaves` (`2^{Ω(depth)}` vs.
   `DAGRes` polynomial size). -/
theorem mgt_polysize_vs_depth_and_treeRes (n : Nat) (hn : 512 ≤ n) :
    let G := explicitMGTGraph n
    cnfWidth (mgtCNF G) ≤ 22 ∧
    CNF.Unsatisfiable (mgtCNF G) ∧
    (∃ π : DAGResProof (mgtCNF G), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∀ π : DAGResProof (mgtCNF G), n / 256 ≤ dagResDepth π) ∧
    (∀ t : TreeResProof (mgtCNF G),
      n / 256 ≤ treeResProofHeight t ∧ 2 ^ (n / 256 - 22) ≤ t.tree.leaves) ∧
    (∀ T : SearchDT (mgtCNF G), n / 256 ≤ searchDTProofHeight T) ∧
    Nonempty (DepthAdversary (mgtCNF G) (n / 256 - 1)) := by
  intro G
  have hpoly := mgtCNF_dagRes_poly_refutation G (by omega)
  have hw : ∀ π : DAGResProof (mgtCNF G), n / 256 ≤ π.width :=
    fun π => mgtCNF_explicit_dagRes_width_lb n hn π
  have hdlb := (width_lb_implies_depth_lb hw).1
  refine ⟨mgtCNF_explicit_width_le_22 n (by omega), mgtCNF_unsat G (by omega),
    ⟨hpoly.1, hpoly.2⟩, hdlb.1,
    fun t => ⟨hdlb.2.1 t, (mgtCNF_explicit_treeRes_exp_lb n hn t).1⟩,
    hdlb.2.2, ⟨adversary_of_no_depth_refutation ?_⟩⟩
  rintro ⟨π, hπ⟩
  have := hdlb.1 π
  omega

end PNP.UrquhartTseitinAndPHPDepthLB
