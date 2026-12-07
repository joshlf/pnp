/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFKMPLowDiscrepancyLiftingTheorem
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.CriticalBlockSensitivityAtlas

/-!
# Atlas: Query-to-Communication Lifting with the Inner-Product Gadget

This module collects the inner-product lifting development (after Chattopadhyay, Filmus, Koroth,
Meir, and Pitassi, *SIAM J. Comput.* 50(1):171–210, 2021) and connects it to the published
deterministic lifting, tree-resolution, and critical-block-sensitivity modules.

1. **Explicit block length.** With `m = n + 3` the lifting theorem applies at block length
   `b = 6n + 28` (`ip_lifting_explicit`), well below the `(256 n)^5`-bit arrays of the indexing
   gadget used by Göös, Pitassi, and Watson (`block_length_comparison`). The total input length is
   `n (6n + 28)`, quadratic in `n`; the paper's logarithmic block length would give `O(n log n)`.
2. **Tree-like resolution.** For an unsatisfiable CNF, the lifted falsified-clause search problem
   has communication complexity `Θ(b · depth)` in terms of tree-like resolution depth
   (`ip_lifted_cnf_treeRes_lifting`), through the query/tree-resolution dictionary.
3. **Critical block sensitivity.** `b · cbs(S) ≤ 8 · D^{cc}(S ∘ IP_b^n)`
   (`ip_lifting_cbs_lower_bound`), with a concrete Tseitin instance on the `5`-edge star
   (`tseitin_star_five_ip_lb`).
4. **Bundled atlas.** `InnerProductLiftingAtlas` records Lindsey's lemma, the discrepancy of
   `IP_b`, rate-`3/4` hitting at logarithmic block length, maximal-violation restoration, the
   good filter, the simulation upper bound, the lifting theorem, exact parity lifting, the
   critical-block-sensitivity corollary, and the published indexing-gadget lifting theorem side by
   side; `innerProduct_and_gpw_atlases` pairs it with the published deterministic lifting atlas.

## References

- Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (2021),
  *Query-to-communication lifting using low-discrepancy gadgets*, *SIAM J. Comput.*
  50(1):171–210, `doi:10.1137/19m1310153`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
- Mika Göös and Toniann Pitassi (2018), *Communication lower bounds via critical block
  sensitivity*, *SIAM J. Comput.* 47(5):1778–1806.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LowDiscrepancyLiftingCFKMPAtlas

open Finset
open PNP.LowDiscrepancyGadgetCore
open PNP.CFKMPTwoSidedDensityRestoreCore
open PNP.CFKMPLowDiscrepancyLiftingTheorem
open PNP.DeterministicQueryLiftingCore

/-! ## Section 1: An explicit linear block length -/

/-- `8n ≤ 2^{n+3}` for every `n`, so `m = n + 3` is always an admissible logarithmic parameter. -/
theorem eight_mul_le_two_pow (n : ℕ) : 8 * n ≤ 2 ^ (n + 3) := by
  have h := Nat.lt_two_pow_self (n := n)
  rw [pow_add]
  norm_num
  omega

/-- **Lifting at the explicit block length `b = 6n + 28`.** Every cost-`c` protocol for
`S ∘ IP_{6n+28}^n` yields a decision tree for `S` of depth `t` with `(6n + 28) t ≤ 8c`. -/
theorem ip_lifting_explicit {n : ℕ} {α : Type} (Rel : (Fin n → Bool) → α → Prop) (c : ℕ)
    (h : HasRelCCCost (liftedIPRel (b := 6 * n + 28) Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ (6 * n + 28) * dtDepth T ≤ 8 * c :=
  ip_lifting_linear_gadget Rel (n + 3) c (eight_mul_le_two_pow n) (by omega) h

/-- **Block-length comparison with the indexing gadget.** The inner-product block length
`6n + 28` used above is far below the `(256 n)^5` array length that the Göös–Pitassi–Watson
indexing gadget `Ind_m` with `m = M^5`, `M ≥ 256 n`, gives Bob in each block. -/
theorem block_length_comparison (n : ℕ) (hn : 1 ≤ n) : 6 * n + 28 < (256 * n) ^ 5 := by
  have h1 : 256 * n ≤ (256 * n) ^ 5 := Nat.le_self_pow (by norm_num) _
  omega

/-! ## Section 2: Tree-like resolution depth under inner-product lifting -/

/-- **Lifted falsified-clause search vs. tree-resolution depth (inner-product gadget).** For every
unsatisfiable CNF on `n` variables and block length `b ≥ 2n + 4m + 16` with `8n ≤ 2^m`:
a depth-`d` tree-like resolution refutation gives a protocol of cost `d (b + 1)` for the lifted
falsified-clause search problem, and a cost-`c` protocol gives a tree-like resolution
refutation of depth `d` with `b d ≤ 8c`. -/
theorem ip_lifted_cnf_treeRes_lifting {n b m : ℕ} (hm : 8 * n ≤ 2 ^ m)
    (hb : 2 * n + 4 * m + 16 ≤ b) (cnf : PNP.PigeonholeTreeResolution.CNF n)
    (hunsat : cnf.Unsatisfiable) :
    let R : (Fin n → Bool) → Fin cnf.length → Prop :=
      fun x s => (cnf[s.val]'s.isLt).eval x = false
    (∀ d : ℕ, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
        PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) →
      HasRelCCCost (liftedIPRel (b := b) R) (d * (b + 1))) ∧
    (∀ c : ℕ, HasRelCCCost (liftedIPRel (b := b) R) c →
      ∃ d : ℕ, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
          PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) ∧ b * d ≤ 8 * c) := by
  let S := PNP.QueryTFNPBridge.cnfSearchProblem cnf hunsat
  constructor
  · intro d htree
    have hsol : PNP.QueryTFNP.SolvesDT d S :=
      (PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT hunsat).mp htree
    have hrel : HasRelDTDepth (fun (x : Fin n → Bool) (s : Fin cnf.length) =>
        (cnf[s.val]'s.isLt).eval x = false) d :=
      (hasRelDTDepth_iff_solvesDT S rfl rfl d).mpr hsol
    exact liftedIPRel_cc_upper_bound _ d hrel
  · intro c hcc
    obtain ⟨T, hT, hd⟩ := ip_lifting_linear_gadget _ m c hm hb hcc
    have hdt : HasRelDTDepth (fun (x : Fin n → Bool) (s : Fin cnf.length) =>
        (cnf[s.val]'s.isLt).eval x = false) (dtDepth T) := ⟨T, le_rfl, hT⟩
    have hsol : PNP.QueryTFNP.SolvesDT (dtDepth T) S :=
      (hasRelDTDepth_iff_solvesDT S rfl rfl _).mp hdt
    exact ⟨dtDepth T, (PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT hunsat).mpr hsol, hd⟩

/-! ## Section 3: Critical block sensitivity lower bounds under inner-product lifting -/

/-- **Critical block sensitivity lifts through `IP_b`.** Since `cbs(S) ≤ D^{dt}(S)`, every
cost-`c` protocol for `S ∘ IP_b^n` (with `b ≥ 2n + 4m + 16`, `8n ≤ 2^m`) satisfies
`b · cbs(S) ≤ 8c`. -/
theorem ip_lifting_cbs_lower_bound {n b m c : ℕ} {α : Type} (Rel : (Fin n → Bool) → α → Prop)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedIPRel (b := b) Rel) c) :
    b * PNP.CriticalBlockSensitivityCore.cbs Rel ≤ 8 * c := by
  obtain ⟨T, hT, hd⟩ := ip_lifting_linear_gadget Rel m c hm hb h
  have hcbs := PNP.CriticalBlockSensitivityCore.cbs_le_of_hasRelDTDepth (R := Rel)
    (d := dtDepth T) ⟨T, le_rfl, hT⟩
  exact (Nat.mul_le_mul_left b hcbs).trans hd

/-- **A concrete Tseitin instance.** The Tseitin problem on the `5`-edge star has critical block
sensitivity `5`; lifted with `IP_b` for `b ≥ 50`, every deterministic protocol for it
communicates at least `5b / 8` bits. -/
theorem tseitin_star_five_ip_lb {b c : ℕ} (hb : 50 ≤ b)
    (h : HasRelCCCost (liftedIPRel (b := b)
      (PNP.CriticalBlockSensitivityCore.tseitinStar 5).tseitinSearch) c) :
    5 * b ≤ 8 * c := by
  have := ip_lifting_cbs_lower_bound _ (m := 6) (by norm_num) (by omega) h
  rw [PNP.CriticalBlockSensitivityCore.tseitinStar_cbs] at this
  omega

/-! ## Section 4: The bundled atlas -/

/-- The bundled statement of the inner-product lifting development. -/
structure InnerProductLiftingAtlas : Prop where
  -- Lindsey's lemma on `𝔽₂^b`.
  lindsey : ∀ (b : ℕ) (A B : Finset (Fin b → Bool)),
    (∑ x ∈ A, ∑ y ∈ B, chi x y) ^ 2 ≤ (2 : ℝ) ^ b * A.card * B.card
  -- Normalized squared discrepancy of `IP_b` is at most `2^{-b}`.
  ip_discrepancy : ∀ (b : ℕ) (A B : Finset (Fin b → Bool)),
    ((∑ x ∈ A, ∑ y ∈ B, chi x y) / ((2 : ℝ) ^ b * 2 ^ b)) ^ 2 ≤ 1 / (2 : ℝ) ^ b
  -- Full-range hitting at rate `3/4` and logarithmic block length.
  hitting_rate_three_quarters : ∀ {n b : ℕ} (I : Finset (Fin n)) (z : Fin n → Bool)
    (A B : Finset (Fin n → Fin b → Bool)) (d m : ℕ),
    DenseOn I d 1 A → DenseOn I d 1 B → 3 * b ≤ 4 * d → 4 * m ≤ b → 4 * I.card ≤ 2 ^ m →
    A.Nonempty → B.Nonempty → ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, ip (x i) (y i) = z i
  -- Maximal violations restore exact density on the remaining coordinates.
  max_violation : ∀ {n b : ℕ} (J : Finset (Fin n)) (d : ℕ) (A : Finset (Fin n → Fin b → Bool)),
    A.Nonempty → DenseOn J d 1 A ∨ ∃ I ⊆ J, I.Nonempty ∧ ∃ x₀ ∈ A,
      A.card < fibc I A x₀ * 2 ^ (d * I.card) ∧ DenseOn (J \ I) d 1 (fiberOn I A x₀)
  -- At least half of a dense set is good against an exactly dense partner.
  good_filter : ∀ {n b : ℕ} (J : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool))
    (d m cR : ℕ), DenseOn J d cR R → DenseOn J d 1 O → O.Nonempty →
    2 ^ b * (2 ^ m) ^ 2 * cR ≤ (2 ^ d) ^ 2 → 8 * J.card ≤ 2 ^ m →
    R.card ≤ 2 * (goodPart J O R).card
  -- Simulation upper bound `D^{cc}(S ∘ IP_b^n) ≤ D^{dt}(S) (b + 1)`.
  upper_bound : ∀ {n b : ℕ} {α : Type} (R : (Fin n → Bool) → α → Prop) (d : ℕ),
    HasRelDTDepth R d → HasRelCCCost (liftedIPRel (b := b) R) (d * (b + 1))
  -- Deterministic lifting at linear block length.
  lifting : ∀ {n b : ℕ} {α : Type} (R : (Fin n → Bool) → α → Prop) (m c : ℕ),
    8 * n ≤ 2 ^ m → 2 * n + 4 * m + 16 ≤ b → HasRelCCCost (liftedIPRel (b := b) R) c →
    ∃ T : QueryDT n α, dtSolvesRel T R ∧ b * dtDepth T ≤ 8 * c
  -- Exact parity lifting at every block length.
  parity : ∀ {n b : ℕ} (c : ℕ), HasCCCost (liftedIPFn (b := b) (parityFn (n := n))) c → b * n ≤ c
  -- Critical block sensitivity lower bound under lifting.
  cbs_lb : ∀ {n b m c : ℕ} {α : Type} (R : (Fin n → Bool) → α → Prop),
    8 * n ≤ 2 ^ m → 2 * n + 4 * m + 16 ≤ b → HasRelCCCost (liftedIPRel (b := b) R) c →
    b * PNP.CriticalBlockSensitivityCore.cbs R ≤ 8 * c
  -- The published indexing-gadget lifting theorem, for side-by-side comparison.
  gpw_indexing : ∀ {n M c : ℕ} {α : Type} {R : PNP.FiniteSearch.Assignment n → α → Prop},
    1 ≤ n → 256 * n ≤ M → HasRelCCCost (liftedRel R (M ^ 5)) c →
    ∃ d : ℕ, HasRelDTDepth R d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c

/-- **The inner-product lifting atlas.** All fields are proved in the preceding modules. -/
theorem innerProductLiftingAtlas : InnerProductLiftingAtlas where
  lindsey := fun b A B => by simpa using lindsey_sq (ι := Fin b) A B
  ip_discrepancy := ip_discrepancy_sq
  hitting_rate_three_quarters := fun I z A B d m hA hB hr hbm hm hAne hBne =>
    ip_rate_three_quarters_hits_all I z A B d m hA hB hr hbm hm hAne hBne
  max_violation := fun J d A hA => max_violation J d A hA
  good_filter := fun J O R d m cR hR hO hOne hpar hm => good_filter J O R d m cR hR hO hOne hpar hm
  upper_bound := fun R d h => liftedIPRel_cc_upper_bound R d h
  lifting := fun R m c hm hb h => ip_lifting_linear_gadget R m c hm hb h
  parity := fun c h => parity_ip_cc_lower_bound c h
  cbs_lb := fun R hm hb h => ip_lifting_cbs_lower_bound R hm hb h
  gpw_indexing := fun hn hM hcc => PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel hn hM hcc

/-- The inner-product atlas together with the published Göös–Pitassi–Watson deterministic lifting
atlas. -/
theorem innerProduct_and_gpw_atlases :
    InnerProductLiftingAtlas ∧
      PNP.DeterministicLiftingAndPartitionAtlas.GPWDeterministicLiftingAtlasPackage :=
  ⟨innerProductLiftingAtlas,
    PNP.DeterministicLiftingAndPartitionAtlas.gpw_deterministic_lifting_grand_atlas⟩

end PNP.LowDiscrepancyLiftingCFKMPAtlas
