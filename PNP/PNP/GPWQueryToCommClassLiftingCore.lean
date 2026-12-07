/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.BPSNOFDiscrepancyAndGIPBounds

/-!
# Query-to-Communication Class Lifting, Rank/Discrepancy Bounds, and Razborov Corruption

This module establishes the query-to-communication lifting machinery and unconditional
lower-bound engines underlying Göös, Pitassi, and Watson (*Computational Complexity*
27(2):245–304, 2018, `doi:10.1007/s00037-018-0166-6`) together with classical communication
lower bounds for Equality, Non-Equality, Inner Product, and Set Disjointness:

1. **Query Complexity Classes & Universal Upper-Bound Lifting (`Section 1`):**
   - Defines decision-tree and certificate measures `C¹` (`HasC1Query`), `C⁰` (`HasC0Query`),
     unambiguous query complexity `U¹^{dt}` / `U⁰^{dt}` (`HasU1Query`, `HasU0Query`), partial
     query complexity (`HasPartialDTDepth`, `HasPartialU1Query`), and randomized/interactive
     query classes (`ZPP`, `RP`, `coRP`, `BPP`, `MA`, `AM`, `Σ₂`, `Π₂`).
   - Proves exact upper-bound lifting along the indexing gadget `Ind_m^n` for every class via
     `liftQueryDT` and subcube-to-rectangle lifting (`lift_hasC1_to_hasN1`, `lift_hasC0_to_hasN0`,
     `lift_hasU1_to_hasU1`, `lift_partialU1_to_partialU1`, `lift_hasZPP`, `lift_hasRP`,
     `lift_hasCoRP`, `lift_hasBPP`, `lift_hasMA`, `lift_hasAM`, `lift_hasSigma2`,
     `lift_hasPi2`).
2. **Partial-Function Deterministic GPW Lifting (`Section 2`):**
   - Packages `GPWQueryToCommLiftingTheorem.gpw_lifting_rel` for partial (promise) Boolean
     functions `f : Assignment n → Option Bool` (`gpw_partial_lifting_lb`), showing
     `D^{dt}(f) · log₂(M^5) ≤ 12 · D^{cc}(f ∘ Ind_{M^5}^n)` whenever `1 ≤ n` and `256 * n ≤ M`.
3. **Fooling-Set & Rational Matrix-Rank Lower-Bound Engines (`Section 3`):**
   - Proves the general nondeterministic fooling-set lower bound (`foolingSet_cover_lb`,
     `foolingSet_n1_lb`, `foolingSet_n0_lb`) and deduces `N¹(EQ_n) ≥ n` and `N⁰(NEQ_n) ≥ n`.
   - Proves the `ℚ`-matrix left-invertibility lower bound for unambiguous `1`-rectangle
     partitions (`unambig_partition_card_ge_of_left_inv`) via finite-dimensional kernel rank
     (`LinearMap.ker_ne_bot_of_finrank_lt`), and constructs the explicit rational inverse of
     `J - I` to prove `U¹(NEQ_n) ≥ n` (`neq_u1_lb`) alongside `N¹(NEQ_n) ≤ ⌈log₂(2n)⌉`
     (`neq_n1_ub`).
4. **Lindsey's Lemma & Unconditional `MA` / `BPP` Lower Bound for `IP_n` (`Section 4`):**
   - Bridges 2-party rectangles to `BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound`
     (`m = 1`) to obtain Lindsey's lemma `|rectCorr (ipFn n) R|² ≤ 2^{3n}`
     (`ip_rect_corr_sq_le`).
   - Combines `hasMA_amplify`, witness pigeonhole, and Lindsey's lemma to prove
     `n ≤ 2 * m + 24 * (m + 4) * c + 8` for every `HasMACost (ipFn n) m c` (`ip_ma_lb`),
     yielding `MA(IP_n) = Ω(√n)` and `BPP(IP_n) = Ω(n)`.
5. **Razborov (1992) Corruption & Klauck (2003) `MA(DISJ_n) = Ω(√n)` (`Section 5`):**
   - Gives an elementary, purely natural-number proof of Razborov's corruption bound on
     `DISJ_{192r - 1}` (`razborov_disj_rect_corruption`: `μ₀(R) ≤ 128 · μ₁(R) + 16 · 2^{-r}`)
     using balanced triples `(W, i)`, swap involution symmetry, and a hypergeometric tail ratio.
   - Combines `razborov_disj_rect_corruption` with `hasMA_amplify` to prove
     `r ≤ 12 * (m + 10) * c + m + 6` for `HasMACost (disjFn (192 * r - 1)) m c` (`disj_ma_lb`),
     yielding `MA(DISJ_n) = Ω(√n)` and `BPP(DISJ_n) = Ω(n)`.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *The Landscape of Communication Complexity
  Classes*, Computational Complexity 27(2):245–304, `doi:10.1007/s00037-018-0166-6`.
- Alexander A. Razborov (1992), *On the distributional complexity of disjointness*, Theoretical
  Computer Science 106(2):385–390, `doi:10.1016/0304-3975(92)90260-M`.
- Hartmut Klauck (2003), *Rectangle size bounds and threshold covers in communication complexity*,
  18th IEEE CCC, pp. 118–134, `doi:10.1109/CCC.2003.1214415`.
- László Babai, Noam Nisan, and Márió Szegedy (1992), *Multiparty protocols, pseudorandom
  generators for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWQueryToCommClassLiftingCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn dtSolvesRel HasDTDepth
  HasRelDTDepth DetCommProtocol HasCCCost HasRelCCCost liftedFn liftedRel liftQueryDT
  liftQueryDT_eval liftQueryDT_ccCost_le Subcube)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn gpw_lifting_rel)
open PNP.CommunicationComplexityClassesCore
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain NOFView nofViewOf CylPred cylInterEval)
open PNP.BPSNOFDiscrepancyAndGIPBounds (sgn gip cylCorr gip_bns_discrepancy_bound natAbs_sum_le
  xorFinset sgn_xorFinset)

/-! ## Section 1: Query Complexity Measures & Upper-Bound Lifting along `Ind_m^n` -/

/-- A `b`-monochromatic subcube cover of `f⁻¹(b)` for `f : Assignment n → Bool`. -/
structure SubcubeCover {n : Nat} (f : Assignment n → Bool) (b : Bool) where
  -- Covering subcubes.
  cubes : List (Subcube n Bool)
  -- Every subcube in the cover is `b`-monochromatic for `f`.
  mono : ∀ c ∈ cubes, ∀ z : Assignment n, c.mem z = true → f z = b
  -- Every `b`-input of `f` is covered by some subcube in `cubes`.
  covers : ∀ z : Assignment n, f z = b → ∃ c ∈ cubes, c.mem z = true

/-- A pairwise-disjoint `b`-monochromatic subcube partition of `f⁻¹(b)`. -/
structure UnambigSubcubePartition {n : Nat} (f : Assignment n → Bool) (b : Bool) extends
    SubcubeCover f b where
  -- Distinct subcubes in `cubes` are pairwise disjoint.
  disjoint : ∀ (i j : Nat) (hi : i < cubes.length) (hj : j < cubes.length),
    i ≠ j → ∀ z : Assignment n, (cubes[i]'hi).mem z = true → (cubes[j]'hj).mem z = false

/-- Nondeterministic `1`-certificate complexity bound `C¹(f) ≤ d` with explicit cover size bound
`cubes.length ≤ s`. -/
def HasC1Query {n : Nat} (f : Assignment n → Bool) (s d : Nat) : Prop :=
  ∃ C : SubcubeCover f true, C.cubes.length ≤ s ∧ ∀ c ∈ C.cubes, c.fixed.length ≤ d

/-- Co-nondeterministic `0`-certificate complexity bound `C⁰(f) ≤ d` with cover size bound `s`. -/
def HasC0Query {n : Nat} (f : Assignment n → Bool) (s d : Nat) : Prop :=
  ∃ C : SubcubeCover f false, C.cubes.length ≤ s ∧ ∀ c ∈ C.cubes, c.fixed.length ≤ d

/-- Unambiguous `1`-subcube partition bound (`s` disjoint `1`-subcubes of codimension `≤ d`). -/
def HasU1Query {n : Nat} (f : Assignment n → Bool) (s d : Nat) : Prop :=
  ∃ P : UnambigSubcubePartition f true, P.cubes.length ≤ s ∧ ∀ c ∈ P.cubes, c.fixed.length ≤ d

/-- Unambiguous `0`-subcube partition bound (`s` disjoint `0`-subcubes of codimension `≤ d`). -/
def HasU0Query {n : Nat} (f : Assignment n → Bool) (s d : Nat) : Prop :=
  ∃ P : UnambigSubcubePartition f false, P.cubes.length ≤ s ∧ ∀ c ∈ P.cubes, c.fixed.length ≤ d

/-- Deterministic decision-tree depth bound for a partial Boolean function
`f : Assignment n → Option Bool`. -/
def HasPartialDTDepth {n : Nat} (f : Assignment n → Option Bool) (d : Nat) : Prop :=
  ∃ t : QueryDT n Bool, dtDepth t ≤ d ∧ ∀ z b, f z = some b → t.eval z = b

/-- Unambiguous `1`-subcube partition for a partial Boolean function `f : Assignment n → Option Bool`
(disjointness and monochromaticity required on the promise domain). -/
structure PartialSubcubePartition {n : Nat} (f : Assignment n → Option Bool) where
  -- Covering subcubes.
  cubes : List (Subcube n Bool)
  -- No subcube hits a promise `0`-input.
  mono : ∀ c ∈ cubes, ∀ z : Assignment n, c.mem z = true → f z ≠ some false
  -- Every promise `1`-input is covered by some subcube.
  covers : ∀ z : Assignment n, f z = some true → ∃ c ∈ cubes, c.mem z = true
  -- Distinct subcubes are pairwise disjoint on promise `1`-inputs.
  disjoint : ∀ (i j : Nat) (hi : i < cubes.length) (hj : j < cubes.length),
    i ≠ j → ∀ z : Assignment n, f z = some true →
      (cubes[i]'hi).mem z = true → (cubes[j]'hj).mem z = false

/-- Unambiguous partial query bound (`s` subcubes of codimension `≤ d`). -/
def HasPartialU1Query {n : Nat} (f : Assignment n → Option Bool) (s d : Nat) : Prop :=
  ∃ P : PartialSubcubePartition f, P.cubes.length ≤ s ∧ ∀ c ∈ P.cubes, c.fixed.length ≤ d

/-- Randomized decision tree over `R > 0` equally likely random strings with worst-case query
depth at most `depth`. -/
structure PubRandDT (n : Nat) (α : Type) where
  -- Number of random outcomes (`0 < R`).
  R : Nat
  -- Nonemptiness of the sample space.
  hR : 0 < R
  -- Deterministic decision tree for random outcome `r : Fin R`.
  tree : Fin R → QueryDT n α
  -- Worst-case query depth bound across all outcomes.
  depth : Nat
  -- Depth bound per branch.
  depth_le : ∀ r : Fin R, dtDepth (tree r) ≤ depth

/-- Zero-error randomized query complexity bound `ZPP^{dt}(f) ≤ d`. -/
def HasZPPQuery {n : Nat} (f : Assignment n → Bool) (d : Nat) : Prop :=
  ∃ T : PubRandDT n (Option Bool), T.depth ≤ d ∧
    (∀ r z b, (T.tree r).eval z = some b → b = f z) ∧
    (∀ z, 2 * countFin (fun r => ((T.tree r).eval z).isNone) ≤ T.R)

/-- One-sided error randomized query complexity bound `RP^{dt}(f) ≤ d`. -/
def HasRPQuery {n : Nat} (f : Assignment n → Bool) (d : Nat) : Prop :=
  ∃ T : PubRandDT n Bool, T.depth ≤ d ∧
    (∀ z, f z = false → ∀ r, (T.tree r).eval z = false) ∧
    (∀ z, f z = true → 2 * T.R ≤ 3 * countFin (fun r => (T.tree r).eval z))

/-- Co-one-sided error randomized query complexity bound `coRP^{dt}(f) ≤ d`. -/
def HasCoRPQuery {n : Nat} (f : Assignment n → Bool) (d : Nat) : Prop :=
  ∃ T : PubRandDT n Bool, T.depth ≤ d ∧
    (∀ z, f z = true → ∀ r, (T.tree r).eval z = true) ∧
    (∀ z, f z = false → 3 * countFin (fun r => (T.tree r).eval z) ≤ T.R)

/-- Bounded-error randomized query complexity bound `BPP^{dt}(f) ≤ d`. -/
def HasBPPQuery {n : Nat} (f : Assignment n → Bool) (d : Nat) : Prop :=
  ∃ T : PubRandDT n Bool, T.depth ≤ d ∧
    ∀ z, 3 * countFin (fun r => (T.tree r).eval z != f z) ≤ T.R

/-- Merlin–Arthur query complexity bound `MA^{dt}(f)` with `m`-bit proof and `d` queries. -/
def HasMAQuery {n : Nat} (f : Assignment n → Bool) (m d : Nat) : Prop :=
  ∃ (R : Nat) (_ : 0 < R) (tree : Fin (2 ^ m) → Fin R → QueryDT n Bool),
    (∀ w r, dtDepth (tree w r) ≤ d) ∧
    (∀ z, f z = true → ∃ w, 2 * R ≤ 3 * countFin (fun r => (tree w r).eval z)) ∧
    (∀ z, f z = false → ∀ w, 3 * countFin (fun r => (tree w r).eval z) ≤ R)

/-- Arthur–Merlin query complexity bound `AM^{dt}(f)` with `m`-bit proof and `d` queries. -/
def HasAMQuery {n : Nat} (f : Assignment n → Bool) (m d : Nat) : Prop :=
  ∃ (R : Nat) (_ : 0 < R) (tree : Fin R → Fin (2 ^ m) → QueryDT n Bool),
    (∀ r w, dtDepth (tree r w) ≤ d) ∧
    (∀ z, f z = true → 2 * R ≤ 3 * countFin (fun r => decide (∃ w, (tree r w).eval z = true))) ∧
    (∀ z, f z = false → 3 * countFin (fun r => decide (∃ w, (tree r w).eval z = true)) ≤ R)

/-- Second-level existential-universal query complexity bound `Σ₂^{dt}(f)`. -/
def HasSigma2Query {n : Nat} (f : Assignment n → Bool) (a b d : Nat) : Prop :=
  ∃ tree : Fin (2 ^ a) → Fin (2 ^ b) → QueryDT n Bool,
    (∀ u v, dtDepth (tree u v) ≤ d) ∧
    (∀ z, f z = true ↔ ∃ u, ∀ v, (tree u v).eval z = true)

/-- Second-level universal-existential query complexity bound `Π₂^{dt}(f)`. -/
def HasPi2Query {n : Nat} (f : Assignment n → Bool) (a b d : Nat) : Prop :=
  ∃ tree : Fin (2 ^ a) → Fin (2 ^ b) → QueryDT n Bool,
    (∀ u v, dtDepth (tree u v) ≤ d) ∧
    (∀ z, f z = true ↔ ∀ u, ∃ v, (tree u v).eval z = true)

/-- Enumerate all partial pointer assignments `I → Fin m` (defaulting to `0` outside `I`). -/
private def allPtrAssigns {n m : Nat} (hm : 0 < m) : List (Fin n) → List (XDom n m)
  | [] => [fun _ => ⟨0, hm⟩]
  | v :: vs =>
      (List.finRange m).flatMap fun a =>
        (allPtrAssigns hm vs).map fun α => fun w => if w = v then a else α w

private theorem allPtrAssigns_length {n m : Nat} (hm : 0 < m) :
    ∀ I : List (Fin n), (allPtrAssigns hm I).length = m ^ I.length
  | [] => rfl
  | v :: vs => by
      dsimp only [allPtrAssigns]
      rw [List.length_flatMap, List.length_cons, Nat.pow_succ]
      have hmap : (List.finRange m).map (fun a => ((allPtrAssigns hm vs).map
          (fun α => fun w => if w = v then a else α w)).length) =
          List.replicate m (m ^ vs.length) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp [allPtrAssigns_length hm vs]
      rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private theorem allPtrAssigns_complete {n m : Nat} (hm : 0 < m) (x : XDom n m) :
    ∀ I : List (Fin n), I.Nodup →
      ∃ α ∈ allPtrAssigns hm I, ∀ v ∈ I, x v = α v
  | [], _ => ⟨fun _ => ⟨0, hm⟩, List.mem_cons_self, fun _ h => False.elim (List.not_mem_nil h)⟩
  | v :: vs, hnd => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨α, hαmem, hαeq⟩ := allPtrAssigns_complete hm x vs hvs_nd
      refine ⟨fun w => if w = v then x v else α w, ?_, fun u hu => ?_⟩
      · exact List.mem_flatMap.mpr ⟨x v, List.mem_finRange _,
          List.mem_map.mpr ⟨α, hαmem, rfl⟩⟩
      · rcases List.mem_cons.mp hu with rfl | hus
        · simp
        · have hne : u ≠ v := fun h => hv_not (h ▸ hus)
          simp [hne, hαeq u hus]

private theorem allPtrAssigns_unique {n m : Nat} (hm : 0 < m) :
    ∀ (I : List (Fin n)), I.Nodup →
      ∀ (i j : Nat) (hi : i < (allPtrAssigns hm I).length)
        (hj : j < (allPtrAssigns hm I).length),
        (∀ v ∈ I, ((allPtrAssigns hm I).get ⟨i, hi⟩) v =
          ((allPtrAssigns hm I).get ⟨j, hj⟩) v) → i = j
  | [], _, i, j, hi, hj, _ => by
      dsimp only [allPtrAssigns] at hi hj
      simp only [List.length_singleton] at hi hj
      omega
  | v :: vs, hnd, i, j, hi, hj, heq => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hsub_len : ∀ a : Fin m,
          ((allPtrAssigns hm vs).map fun α => fun w => if w = v then a else α w).length =
          m ^ vs.length := fun _ => by rw [List.length_map, allPtrAssigns_length hm vs]
      have hpos : 0 < m ^ vs.length := Nat.pow_pos hm
      have hget : ∀ (k : Nat) (hk : k < (allPtrAssigns hm (v :: vs)).length),
          ∃ (a : Fin m) (q : Nat) (hq : q < (allPtrAssigns hm vs).length),
            k = a.val * m ^ vs.length + q ∧
            (allPtrAssigns hm (v :: vs)).get ⟨k, hk⟩ =
              (fun w => if w = v then a else ((allPtrAssigns hm vs).get ⟨q, hq⟩) w) := by
        intro k hk
        have hlen := allPtrAssigns_length hm (v :: vs)
        rw [List.length_cons, Nat.pow_succ] at hlen
        have hklt : k < m ^ vs.length * m := hlen ▸ hk
        let aVal := k / m ^ vs.length
        let q := k % m ^ vs.length
        have haLt : aVal < m := Nat.div_lt_of_lt_mul hklt
        have hqLt : q < (allPtrAssigns hm vs).length := by
          rw [allPtrAssigns_length hm vs]; exact Nat.mod_lt k hpos
        refine ⟨⟨aVal, haLt⟩, q, hqLt, ?_, ?_⟩
        · dsimp only [aVal, q]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k (m ^ vs.length)).symm
        · have hflat : ∀ (as : List (Fin m)) (k' : Nat)
              (hk' : k' < (as.flatMap fun a =>
                (allPtrAssigns hm vs).map fun α => fun w => if w = v then a else α w).length),
              ∃ (p : Nat) (hp : p < as.length) (r : Nat) (hr : r < (allPtrAssigns hm vs).length),
                k' = p * m ^ vs.length + r ∧
                (as.flatMap fun a =>
                  (allPtrAssigns hm vs).map fun α =>
                    fun w => if w = v then a else α w).get ⟨k', hk'⟩ =
                  (fun w => if w = v then as.get ⟨p, hp⟩
                    else ((allPtrAssigns hm vs).get ⟨r, hr⟩) w) := by
            intro as
            induction as with
            | nil => intro k' hk'; simp at hk'
            | cons a0 rest ih =>
                intro k' hk'
                have hk'0 : k' < ((allPtrAssigns hm vs).map
                    (fun α w => if w = v then a0 else α w) ++
                    rest.flatMap fun a => (allPtrAssigns hm vs).map
                      fun α w => if w = v then a else α w).length := by
                  simpa only [List.flatMap_cons] using hk'
                by_cases hlt0 : k' < m ^ vs.length
                · have hlt_head : k' < ((allPtrAssigns hm vs).map
                      fun α => fun w => if w = v then a0 else α w).length := by
                    rw [hsub_len]; exact hlt0
                  refine ⟨0, Nat.zero_lt_succ _, k', by rw [allPtrAssigns_length hm vs]; exact hlt0,
                    by simp, ?_⟩
                  simp only [List.get_eq_getElem, List.flatMap_cons,
                    List.getElem_append_left hlt_head, List.getElem_map, List.getElem_cons_zero]
                · have hge_head : ((allPtrAssigns hm vs).map
                      fun α => fun w => if w = v then a0 else α w).length ≤ k' := by
                    rw [hsub_len]; omega
                  have hk_rest : k' - m ^ vs.length < (rest.flatMap fun a =>
                      (allPtrAssigns hm vs).map fun α =>
                        fun w => if w = v then a else α w).length := by
                    rw [List.length_append, hsub_len] at hk'0; omega
                  obtain ⟨p, hp, r, hr, hkr, hval⟩ := ih (k' - m ^ vs.length) hk_rest
                  refine ⟨p + 1, Nat.succ_lt_succ hp, r, hr, ?_, ?_⟩
                  · rw [Nat.succ_mul]; omega
                  · simp only [List.get_eq_getElem] at hval ⊢
                    simp only [List.flatMap_cons, List.getElem_append_right hge_head,
                      List.getElem_cons_succ]
                    have hsub_eq : k' - ((allPtrAssigns hm vs).map
                        fun α => fun w => if w = v then a0 else α w).length =
                        k' - m ^ vs.length := by rw [hsub_len]
                    simpa only [hsub_eq] using hval
          obtain ⟨p, hp, r, hr, hkr, hval⟩ := hflat (List.finRange m) k hk
          have hr_lt : r < m ^ vs.length := by rwa [allPtrAssigns_length hm vs] at hr
          have hp_eq : p = aVal := by
            dsimp only [aVal]; rw [hkr, Nat.mul_comm p, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hr_eq : r = q := by
            dsimp only [q]; rw [hkr, Nat.mul_comm p, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hfin : (List.finRange m).get ⟨p, hp⟩ = ⟨aVal, haLt⟩ := by
            apply Fin.ext; simp [hp_eq]
          subst hr_eq
          rw [hfin] at hval
          exact hval
      obtain ⟨ai, qi, hqi, hi_eq, hi_val⟩ := hget i hi
      obtain ⟨aj, qj, hqj, hj_eq, hj_val⟩ := hget j hj
      have hv_eq : ai = aj := by
        have h := heq v List.mem_cons_self
        rw [hi_val, hj_val] at h
        simpa using h
      have hvs_eq : ∀ u ∈ vs, ((allPtrAssigns hm vs).get ⟨qi, hqi⟩) u =
          ((allPtrAssigns hm vs).get ⟨qj, hqj⟩) u := by
        intro u hu
        have h := heq u (List.mem_cons_of_mem v hu)
        rw [hi_val, hj_val] at h
        have huv : u ≠ v := fun hEq => hv_not (hEq ▸ hu)
        simpa [huv] using h
      have hq_eq := allPtrAssigns_unique hm vs hvs_nd qi qj hqi hqj hvs_eq
      rw [hi_eq, hj_eq, hv_eq, hq_eq]

/-- Lift a single subcube `c : Subcube n Bool` along `Ind_m^n` to a list of `m ^ c.fixed.length`
pairwise-disjoint `BoolRect (XDom n m) (YDom n m)` rectangles. -/
def liftSubcubeToBoolRects {n m : Nat} (hm : 0 < m) (c : Subcube n Bool) :
    List (BoolRect (XDom n m) (YDom n m)) :=
  (allPtrAssigns hm c.fixed).map fun αx =>
    { A := fun x => c.fixed.all fun v => x v == αx v
      B := fun y => c.fixed.all fun v => y v (αx v) == c.assign v }

/-- Length of `liftSubcubeToBoolRects hm c` is exactly `m ^ c.fixed.length`. -/
theorem liftSubcubeToBoolRects_length {n m : Nat} (hm : 0 < m) (c : Subcube n Bool) :
    (liftSubcubeToBoolRects hm c).length = m ^ c.fixed.length := by
  rw [liftSubcubeToBoolRects, List.length_map, allPtrAssigns_length hm c.fixed]

/-- A pair `(x, y)` lies in some rectangle of `liftSubcubeToBoolRects hm c` iff
`c.mem (indAssign x y) = true`. -/
theorem liftSubcubeToBoolRects_mem_iff {n m : Nat} (hm : 0 < m) (c : Subcube n Bool)
    (x : XDom n m) (y : YDom n m) :
    (∃ r ∈ liftSubcubeToBoolRects hm c, r.mem x y = true) ↔ c.mem (indAssign x y) = true := by
  constructor
  · rintro ⟨r, hr, hmem⟩
    obtain ⟨αx, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hmem
    rw [List.all_eq_true] at hA hB
    dsimp only [Subcube.mem]
    rw [List.all_eq_true]
    intro v hv
    have hx := beq_iff_eq.mp (hA v hv)
    have hy := beq_iff_eq.mp (hB v hv)
    simp only [indAssign, PNP.GGKSResolutionLifting.indexGadget, hx, hy, beq_self_eq_true]
  · intro hcm
    obtain ⟨αx, hαmem, hαeq⟩ := allPtrAssigns_complete hm x c.fixed c.fixed_nodup
    refine ⟨{ A := fun x' => c.fixed.all fun v => x' v == αx v
              B := fun y' => c.fixed.all fun v => y' v (αx v) == c.assign v },
      List.mem_map.mpr ⟨αx, hαmem, rfl⟩, ?_⟩
    dsimp only [BoolRect.mem]
    rw [Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true]
    dsimp only [Subcube.mem] at hcm
    rw [List.all_eq_true] at hcm
    refine ⟨fun v hv => beq_iff_eq.mpr (hαeq v hv), fun v hv => ?_⟩
    have hz := beq_iff_eq.mp (hcm v hv)
    have hx := hαeq v hv
    simp only [indAssign, PNP.GGKSResolutionLifting.indexGadget, hx] at hz
    exact beq_iff_eq.mpr hz

private theorem liftSubcubeToBoolRects_disjoint {n m : Nat} (hm : 0 < m) (c : Subcube n Bool)
    (i j : Nat) (hi : i < (liftSubcubeToBoolRects hm c).length)
    (hj : j < (liftSubcubeToBoolRects hm c).length) (hne : i ≠ j)
    (x : XDom n m) (y : YDom n m) :
    ((liftSubcubeToBoolRects hm c).get ⟨i, hi⟩).mem x y = true →
    ((liftSubcubeToBoolRects hm c).get ⟨j, hj⟩).mem x y = false := by
  intro hi_mem
  by_contra hj_t
  have hj_mem : ((liftSubcubeToBoolRects hm c).get ⟨j, hj⟩).mem x y = true :=
    Bool.eq_true_of_not_eq_false hj_t
  have hi' : i < (allPtrAssigns hm c.fixed).length := by
    simpa [liftSubcubeToBoolRects] using hi
  have hj' : j < (allPtrAssigns hm c.fixed).length := by
    simpa [liftSubcubeToBoolRects] using hj
  simp only [liftSubcubeToBoolRects, List.get_eq_getElem, List.getElem_map, BoolRect.mem,
    Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq] at hi_mem hj_mem
  have heq : i = j := allPtrAssigns_unique hm c.fixed c.fixed_nodup i j hi' hj' fun v hv => by
    simp only [List.get_eq_getElem]
    rw [← hi_mem.1 v hv, hj_mem.1 v hv]
  exact hne heq

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (g : α → List β) (B : Nat)
    (hb : ∀ a ∈ l, (g a).length ≤ B) : (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hb a List.mem_cons_self
      have h2 := ih fun x hx => hb x (List.mem_cons_of_mem a hx)
      omega

private theorem flatMap_disjoint_of_blocks {α β : Type} (l : List α) (g : α → List β)
    (P : β → Prop)
    (hblock : ∀ (p q : Nat) (hp : p < l.length) (hq : q < l.length),
      p ≠ q → ∀ b₁ ∈ g (l.get ⟨p, hp⟩), ∀ b₂ ∈ g (l.get ⟨q, hq⟩), P b₁ → ¬ P b₂)
    (hinner : ∀ a ∈ l, ∀ (i j : Nat) (hi : i < (g a).length) (hj : j < (g a).length),
      i ≠ j → P ((g a).get ⟨i, hi⟩) → ¬ P ((g a).get ⟨j, hj⟩)) :
    ∀ (i j : Nat) (hi : i < (l.flatMap g).length) (hj : j < (l.flatMap g).length),
      i ≠ j → P ((l.flatMap g).get ⟨i, hi⟩) → ¬ P ((l.flatMap g).get ⟨j, hj⟩) := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a as ih =>
      intro i j hi hj hne hPi hPj
      simp only [List.flatMap_cons, List.get_eq_getElem] at hi hj hPi hPj
      by_cases hiA : i < (g a).length <;> by_cases hjA : j < (g a).length
      · rw [List.getElem_append_left hiA] at hPi
        rw [List.getElem_append_left hjA] at hPj
        exact hinner a List.mem_cons_self i j hiA hjA hne hPi hPj
      · rw [List.getElem_append_left hiA] at hPi
        rw [List.getElem_append_right (Nat.le_of_not_lt hjA)] at hPj
        have hjB : j - (g a).length < (as.flatMap g).length := by
          rw [List.length_append] at hj; omega
        have hmem_j : (as.flatMap g).get ⟨j - (g a).length, hjB⟩ ∈ as.flatMap g := List.get_mem _ _
        obtain ⟨a', ha', hbj⟩ := List.mem_flatMap.mp hmem_j
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha'
        exact hblock 0 (q + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hq) (Nat.zero_ne_add_one q)
          ((g a).get ⟨i, hiA⟩) (List.get_mem _ _) _ hbj hPi hPj
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiA)] at hPi
        rw [List.getElem_append_left hjA] at hPj
        have hiB : i - (g a).length < (as.flatMap g).length := by
          rw [List.length_append] at hi; omega
        have hmem_i : (as.flatMap g).get ⟨i - (g a).length, hiB⟩ ∈ as.flatMap g := List.get_mem _ _
        obtain ⟨a', ha', hbi⟩ := List.mem_flatMap.mp hmem_i
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha'
        exact hblock (p + 1) 0 (Nat.succ_lt_succ hp) (Nat.zero_lt_succ _) (Nat.succ_ne_zero p)
          _ hbi ((g a).get ⟨j, hjA⟩) (List.get_mem _ _) hPi hPj
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiA)] at hPi
        rw [List.getElem_append_right (Nat.le_of_not_lt hjA)] at hPj
        have hiB : i - (g a).length < (as.flatMap g).length := by
          rw [List.length_append] at hi; omega
        have hjB : j - (g a).length < (as.flatMap g).length := by
          rw [List.length_append] at hj; omega
        have hne' : i - (g a).length ≠ j - (g a).length := by omega
        exact ih
          (fun p q hp hq hpq b₁ hb₁ b₂ hb₂ =>
            hblock (p + 1) (q + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq)
              (by omega) b₁ hb₁ b₂ hb₂)
          (fun x hx => hinner x (List.mem_cons_of_mem a hx))
          (i - (g a).length) (j - (g a).length) hiB hjB hne' hPi hPj

/-- **Nondeterministic `1`-Cover Upper-Bound Lifting (`lift_hasC1_to_hasN1`):**
Lifting a `1`-subcube cover of size `≤ s` and codimension `≤ d` along `Ind_m^n` produces a
`1`-rectangle cover of size `≤ s * m ^ d`, hence `HasN1Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d))`. -/
theorem lift_hasC1_to_hasN1 {n m s d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasC1Query f s d) :
    HasN1Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d)) := by
  obtain ⟨C, hs, hd⟩ := h
  refine ⟨{
    rects := C.cubes.flatMap (liftSubcubeToBoolRects hm)
    mono := fun r hr x y hmem => by
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hr
      have hcm := (liftSubcubeToBoolRects_mem_iff hm c x y).mp ⟨r, hrc, hmem⟩
      exact C.mono c hc (indAssign x y) hcm
    covers := fun x y hf => by
      obtain ⟨c, hc, hcm⟩ := C.covers (indAssign x y) hf
      obtain ⟨r, hrc, hmem⟩ := (liftSubcubeToBoolRects_mem_iff hm c x y).mpr hcm
      exact ⟨r, List.mem_flatMap.mpr ⟨c, hc, hrc⟩, hmem⟩
  }, ?_⟩
  dsimp only [MonoRectCover.size]
  have hlen : (C.cubes.flatMap (liftSubcubeToBoolRects hm)).length ≤ C.cubes.length * m ^ d :=
    flatMap_length_le_mul C.cubes (liftSubcubeToBoolRects hm) (m ^ d) fun c hc => by
      rw [liftSubcubeToBoolRects_length]; exact Nat.pow_le_pow_right hm (hd c hc)
  exact Nat.le_trans hlen (Nat.le_trans (Nat.mul_le_mul_right _ hs)
    (Nat.le_pow_clog (by decide : 1 < 2) (s * m ^ d)))

/-- **Co-Nondeterministic `0`-Cover Upper-Bound Lifting (`lift_hasC0_to_hasN0`):** -/
theorem lift_hasC0_to_hasN0 {n m s d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasC0Query f s d) :
    HasN0Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d)) := by
  obtain ⟨C, hs, hd⟩ := h
  refine ⟨{
    rects := C.cubes.flatMap (liftSubcubeToBoolRects hm)
    mono := fun r hr x y hmem => by
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hr
      have hcm := (liftSubcubeToBoolRects_mem_iff hm c x y).mp ⟨r, hrc, hmem⟩
      exact C.mono c hc (indAssign x y) hcm
    covers := fun x y hf => by
      obtain ⟨c, hc, hcm⟩ := C.covers (indAssign x y) hf
      obtain ⟨r, hrc, hmem⟩ := (liftSubcubeToBoolRects_mem_iff hm c x y).mpr hcm
      exact ⟨r, List.mem_flatMap.mpr ⟨c, hc, hrc⟩, hmem⟩
  }, ?_⟩
  dsimp only [MonoRectCover.size]
  have hlen : (C.cubes.flatMap (liftSubcubeToBoolRects hm)).length ≤ C.cubes.length * m ^ d :=
    flatMap_length_le_mul C.cubes (liftSubcubeToBoolRects hm) (m ^ d) fun c hc => by
      rw [liftSubcubeToBoolRects_length]; exact Nat.pow_le_pow_right hm (hd c hc)
  exact Nat.le_trans hlen (Nat.le_trans (Nat.mul_le_mul_right _ hs)
    (Nat.le_pow_clog (by decide : 1 < 2) (s * m ^ d)))

/-- **Unambiguous `1`-Partition Upper-Bound Lifting (`lift_hasU1_to_hasU1`):** -/
theorem lift_hasU1_to_hasU1 {n m s d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasU1Query f s d) :
    HasU1Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d)) := by
  obtain ⟨P, hs, hd⟩ := h
  refine ⟨{
    rects := P.cubes.flatMap (liftSubcubeToBoolRects hm)
    mono := fun r hr x y hmem => by
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hr
      exact P.mono c hc (indAssign x y)
        ((liftSubcubeToBoolRects_mem_iff hm c x y).mp ⟨r, hrc, hmem⟩)
    covers := fun x y hf => by
      obtain ⟨c, hc, hcm⟩ := P.covers (indAssign x y) hf
      obtain ⟨r, hrc, hmem⟩ := (liftSubcubeToBoolRects_mem_iff hm c x y).mpr hcm
      exact ⟨r, List.mem_flatMap.mpr ⟨c, hc, hrc⟩, hmem⟩
    disjoint := fun i j hi hj hne x y hi_mem => by
      by_contra hj_t
      have hj_mem : ((P.cubes.flatMap (liftSubcubeToBoolRects hm)).get ⟨j, hj⟩).mem x y = true :=
        Bool.eq_true_of_not_eq_false hj_t
      exact flatMap_disjoint_of_blocks P.cubes (liftSubcubeToBoolRects hm)
        (fun r => r.mem x y = true)
        (fun p q hp hq hpq r₁ hr₁ r₂ hr₂ h1 h2 => by
          have hc1 := (liftSubcubeToBoolRects_mem_iff hm (P.cubes.get ⟨p, hp⟩) x y).mp ⟨r₁, hr₁, h1⟩
          have hc2 := (liftSubcubeToBoolRects_mem_iff hm (P.cubes.get ⟨q, hq⟩) x y).mp ⟨r₂, hr₂, h2⟩
          simp only [List.get_eq_getElem] at hc1 hc2
          have hf := P.disjoint p q hp hq hpq (indAssign x y) hc1
          rw [hc2] at hf; cases hf)
        (fun c _ i' j' hi' hj' hne' h1 h2 => by
          have hf := liftSubcubeToBoolRects_disjoint hm c i' j' hi' hj' hne' x y h1
          rw [h2] at hf; cases hf)
        i j hi hj hne hi_mem hj_mem
  }, ?_⟩
  dsimp only [MonoRectCover.size]
  have hlen : (P.cubes.flatMap (liftSubcubeToBoolRects hm)).length ≤ P.cubes.length * m ^ d :=
    flatMap_length_le_mul P.cubes (liftSubcubeToBoolRects hm) (m ^ d) fun c hc => by
      rw [liftSubcubeToBoolRects_length]; exact Nat.pow_le_pow_right hm (hd c hc)
  exact Nat.le_trans hlen (Nat.le_trans (Nat.mul_le_mul_right _ hs)
    (Nat.le_pow_clog (by decide : 1 < 2) (s * m ^ d)))

/-- Lift a partial Boolean function `f : Assignment n → Option Bool` along `Ind_m^n`. -/
def liftedPartialFn {n : Nat} (f : Assignment n → Option Bool) (m : Nat) :
    XDom n m → YDom n m → Option Bool :=
  fun x y => f (indAssign x y)

/-- **Partial Unambiguous `1`-Partition Upper-Bound Lifting (`lift_partialU1_to_partialU1`):** -/
theorem lift_partialU1_to_partialU1 {n m s d : Nat} (hm : 0 < m)
    {f : Assignment n → Option Bool} (h : HasPartialU1Query f s d) :
    HasPartialU1Cost (liftedPartialFn f m) (Nat.clog 2 (s * m ^ d)) := by
  obtain ⟨P, hs, hd⟩ := h
  refine ⟨{
    rects := P.cubes.flatMap (liftSubcubeToBoolRects hm)
    mono := fun r hr x y hmem => by
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hr
      exact P.mono c hc (indAssign x y)
        ((liftSubcubeToBoolRects_mem_iff hm c x y).mp ⟨r, hrc, hmem⟩)
    covers := fun x y hf => by
      obtain ⟨c, hc, hcm⟩ := P.covers (indAssign x y) hf
      obtain ⟨r, hrc, hmem⟩ := (liftSubcubeToBoolRects_mem_iff hm c x y).mpr hcm
      exact ⟨r, List.mem_flatMap.mpr ⟨c, hc, hrc⟩, hmem⟩
    disjoint := fun i j hi hj hne x y hf hi_mem => by
      by_contra hj_t
      have hj_mem : ((P.cubes.flatMap (liftSubcubeToBoolRects hm)).get ⟨j, hj⟩).mem x y = true :=
        Bool.eq_true_of_not_eq_false hj_t
      exact flatMap_disjoint_of_blocks P.cubes (liftSubcubeToBoolRects hm)
        (fun r => r.mem x y = true)
        (fun p q hp hq hpq r₁ hr₁ r₂ hr₂ h1 h2 => by
          have hc1 := (liftSubcubeToBoolRects_mem_iff hm (P.cubes.get ⟨p, hp⟩) x y).mp ⟨r₁, hr₁, h1⟩
          have hc2 := (liftSubcubeToBoolRects_mem_iff hm (P.cubes.get ⟨q, hq⟩) x y).mp ⟨r₂, hr₂, h2⟩
          simp only [List.get_eq_getElem] at hc1 hc2
          have hdisj := P.disjoint p q hp hq hpq (indAssign x y) hf hc1
          rw [hc2] at hdisj; cases hdisj)
        (fun c _ i' j' hi' hj' hne' h1 h2 => by
          have hdisj := liftSubcubeToBoolRects_disjoint hm c i' j' hi' hj' hne' x y h1
          rw [h2] at hdisj; cases hdisj)
        i j hi hj hne hi_mem hj_mem
  }, ?_⟩
  have hlen : (P.cubes.flatMap (liftSubcubeToBoolRects hm)).length ≤ P.cubes.length * m ^ d :=
    flatMap_length_le_mul P.cubes (liftSubcubeToBoolRects hm) (m ^ d) fun c hc => by
      rw [liftSubcubeToBoolRects_length]; exact Nat.pow_le_pow_right hm (hd c hc)
  exact Nat.le_trans hlen (Nat.le_trans (Nat.mul_le_mul_right _ hs)
    (Nat.le_pow_clog (by decide : 1 < 2) (s * m ^ d)))

/-- **Query-to-Communication Upper-Bound Lifting for `ZPP` (`lift_hasZPP`):** -/
theorem lift_hasZPP {n m d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasZPPQuery f d) :
    HasZPPCost (liftedFn f m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨T, hdep, hzero, habort⟩ := h
  refine ⟨{
    R := T.R
    hR := T.hR
    prot := fun r => liftQueryDT m hm (T.tree r)
    cost := d * (Nat.log 2 m + 2)
    cost_le := fun r => Nat.le_trans (liftQueryDT_ccCost_le m hm (T.tree r))
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.depth_le r) hdep))
  }, Nat.le_refl _, fun r x y b hb => ?_, fun x y => ?_⟩
  · rw [liftQueryDT_eval] at hb
    exact hzero r (indAssign x y) b hb
  · simpa only [liftQueryDT_eval] using habort (indAssign x y)

/-- **Query-to-Communication Upper-Bound Lifting for `RP` (`lift_hasRP`):** -/
theorem lift_hasRP {n m d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasRPQuery f d) :
    HasRPCost (liftedFn f m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨T, hdep, hzero, hone⟩ := h
  refine ⟨{
    R := T.R
    hR := T.hR
    prot := fun r => liftQueryDT m hm (T.tree r)
    cost := d * (Nat.log 2 m + 2)
    cost_le := fun r => Nat.le_trans (liftQueryDT_ccCost_le m hm (T.tree r))
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.depth_le r) hdep))
  }, Nat.le_refl _, fun x y hf r => ?_, fun x y ht => ?_⟩
  · rw [liftQueryDT_eval]; exact hzero (indAssign x y) hf r
  · simpa only [liftQueryDT_eval] using hone (indAssign x y) ht

/-- **Query-to-Communication Upper-Bound Lifting for `coRP` (`lift_hasCoRP`):** -/
theorem lift_hasCoRP {n m d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasCoRPQuery f d) :
    HasCoRPCost (liftedFn f m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨T, hdep, hone, hzero⟩ := h
  refine ⟨{
    R := T.R
    hR := T.hR
    prot := fun r => liftQueryDT m hm (T.tree r)
    cost := d * (Nat.log 2 m + 2)
    cost_le := fun r => Nat.le_trans (liftQueryDT_ccCost_le m hm (T.tree r))
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.depth_le r) hdep))
  }, Nat.le_refl _, fun x y ht r => ?_, fun x y hf => ?_⟩
  · rw [liftQueryDT_eval]; exact hone (indAssign x y) ht r
  · simpa only [liftQueryDT_eval] using hzero (indAssign x y) hf

/-- **Query-to-Communication Upper-Bound Lifting for `BPP` (`lift_hasBPP`):** -/
theorem lift_hasBPP {n m d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasBPPQuery f d) :
    HasBPPCost (liftedFn f m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨T, hdep, hacc⟩ := h
  refine ⟨{
    R := T.R
    hR := T.hR
    prot := fun r => liftQueryDT m hm (T.tree r)
    cost := d * (Nat.log 2 m + 2)
    cost_le := fun r => Nat.le_trans (liftQueryDT_ccCost_le m hm (T.tree r))
      (Nat.mul_le_mul_right _ (Nat.le_trans (T.depth_le r) hdep))
  }, Nat.le_refl _, fun x y => ?_⟩
  simpa only [liftQueryDT_eval, liftedFn] using hacc (indAssign x y)

/-- **Query-to-Communication Upper-Bound Lifting for `MA` (`lift_hasMA`):** -/
theorem lift_hasMA {n m d mw : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasMAQuery f mw d) :
    HasMACost (liftedFn f m) mw (d * (Nat.log 2 m + 2)) := by
  obtain ⟨R, hR, tree, hdep, htrue, hfalse⟩ := h
  refine ⟨R, hR, fun w r => liftQueryDT m hm (tree w r),
    fun w r => Nat.le_trans (liftQueryDT_ccCost_le m hm (tree w r))
      (Nat.mul_le_mul_right _ (hdep w r)),
    fun x y ht => ?_, fun x y hf w => ?_⟩
  · obtain ⟨w, hw⟩ := htrue (indAssign x y) ht
    exact ⟨w, by simpa only [liftQueryDT_eval] using hw⟩
  · simpa only [liftQueryDT_eval] using hfalse (indAssign x y) hf w

/-- **Query-to-Communication Upper-Bound Lifting for `AM` (`lift_hasAM`):** -/
theorem lift_hasAM {n m d mw : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasAMQuery f mw d) :
    HasAMCost (liftedFn f m) mw (d * (Nat.log 2 m + 2)) := by
  obtain ⟨R, hR, tree, hdep, htrue, hfalse⟩ := h
  refine ⟨R, hR, fun r w => liftQueryDT m hm (tree r w),
    fun r w => Nat.le_trans (liftQueryDT_ccCost_le m hm (tree r w))
      (Nat.mul_le_mul_right _ (hdep r w)),
    fun x y ht => by simpa only [liftQueryDT_eval] using htrue (indAssign x y) ht,
    fun x y hf => by simpa only [liftQueryDT_eval] using hfalse (indAssign x y) hf⟩

/-- **Query-to-Communication Upper-Bound Lifting for `Σ₂` (`lift_hasSigma2`):** -/
theorem lift_hasSigma2 {n m a b d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasSigma2Query f a b d) :
    HasSigma2Cost (liftedFn f m) a b (d * (Nat.log 2 m + 2)) := by
  obtain ⟨tree, hdep, hiff⟩ := h
  refine ⟨fun u v => liftQueryDT m hm (tree u v),
    fun u v => Nat.le_trans (liftQueryDT_ccCost_le m hm (tree u v))
      (Nat.mul_le_mul_right _ (hdep u v)),
    fun x y => by simpa only [liftQueryDT_eval, liftedFn] using hiff (indAssign x y)⟩

/-- **Query-to-Communication Upper-Bound Lifting for `Π₂` (`lift_hasPi2`):** -/
theorem lift_hasPi2 {n m a b d : Nat} (hm : 0 < m) {f : Assignment n → Bool}
    (h : HasPi2Query f a b d) :
    HasPi2Cost (liftedFn f m) a b (d * (Nat.log 2 m + 2)) := by
  obtain ⟨tree, hdep, hiff⟩ := h
  refine ⟨fun u v => liftQueryDT m hm (tree u v),
    fun u v => Nat.le_trans (liftQueryDT_ccCost_le m hm (tree u v))
      (Nat.mul_le_mul_right _ (hdep u v)),
    fun x y => by simpa only [liftQueryDT_eval, liftedFn] using hiff (indAssign x y)⟩

/-! ## Section 2: Partial-Function Deterministic GPW Lifting (`gpw_partial_lifting_lb`) -/

/-- Total search relation corresponding to a partial Boolean function
`f : Assignment n → Option Bool`: on promise inputs `f z = some b`, only `b` is valid; outside
the promise, any Boolean output is valid. -/
def partialToRel {n : Nat} (f : Assignment n → Option Bool) : Assignment n → Bool → Prop :=
  fun z out => ∀ b, f z = some b → out = b

/-- **Partial-Function Deterministic GPW Lifting Theorem (`gpw_partial_lifting_lb`):**
For any partial Boolean function `f : Assignment n → Option Bool` (`1 ≤ n`, `256 * n ≤ M`),
every `c`-bit deterministic communication protocol computing `liftedPartialFn f (M ^ 5)` on its
promise domain yields a partial decision tree computing `f` of depth `d` with
`d * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem gpw_partial_lifting_lb {n M c : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {f : Assignment n → Option Bool} (hcc : HasPartialCCCost (liftedPartialFn f (M ^ 5)) c) :
    ∃ d : Nat, HasPartialDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨π, hcost, hsol⟩ := hcc
  have hrel : HasRelCCCost (liftedRel (partialToRel f) (M ^ 5)) c :=
    ⟨π, hcost, fun x y b hb => hsol x y b hb⟩
  obtain ⟨d, ⟨t, hdep, htsol⟩, _, hmul5⟩ := gpw_lifting_rel hn hM hrel
  exact ⟨d, ⟨t, hdep, fun z b hb => htsol z b hb⟩, hmul5⟩

/-! ## Section 3: Fooling-Set & Rational Matrix-Rank Lower-Bound Engines -/

/-- A `b`-fooling set `S` for `f : X → Y → Bool`: a duplicate-free list of `b`-inputs such that no
two distinct pairs `(x₁, y₁)` and `(x₂, y₂)` in `S` can coexist in a single `b`-monochromatic
rectangle. -/
structure IsFoolingSet {X Y : Type} (f : X → Y → Bool) (b : Bool) (S : List (X × Y)) : Prop where
  -- Pairs in `S` are pairwise distinct.
  nodup : S.Nodup
  -- Every pair in `S` evaluates `f` to `b`.
  val : ∀ p ∈ S, f p.1 p.2 = b
  -- Distinct pairs cannot both cross-evaluate to `b`.
  fool : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p.1 q.2 ≠ b ∨ f q.1 p.2 ≠ b

/-- **Fooling-Set Lower Bound on Monochromatic Cover Size (`foolingSet_cover_lb`):**
Every `b`-monochromatic rectangle cover of `f` has at least `S.length` rectangles whenever `S` is a
`b`-fooling set for `f`. -/
theorem foolingSet_cover_lb {X Y : Type} {f : X → Y → Bool} {b : Bool} {S : List (X × Y)}
    (hS : IsFoolingSet f b S) (C : MonoRectCover f b) : S.length ≤ C.size := by
  classical
  have hpick : ∀ p : {q // q ∈ S}, ∃ i : Fin C.rects.length,
      (C.rects[i.val]'i.isLt).mem p.1.1 p.1.2 = true := by
    intro ⟨p, hp⟩
    obtain ⟨r, hr, hmem⟩ := C.covers p.1 p.2 (hS.val p hp)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨i, hi⟩, hmem⟩
  let φ : {q // q ∈ S} → Fin C.rects.length := fun p => Classical.choose (hpick p)
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    by_contra hne
    have hp_ne : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    have hmp : (C.rects[(φ p).val]'(φ p).isLt).mem p.1.1 p.1.2 = true :=
      Classical.choose_spec (hpick p)
    have hmq : (C.rects[(φ q).val]'(φ q).isLt).mem q.1.1 q.1.2 = true :=
      Classical.choose_spec (hpick q)
    rw [← hpq] at hmq
    have hr_mono := C.mono _ (List.getElem_mem (φ p).isLt)
    have hpA : (C.rects[(φ p).val]'(φ p).isLt).A p.1.1 = true := (Bool.and_eq_true_iff.mp hmp).1
    have hpB : (C.rects[(φ p).val]'(φ p).isLt).B p.1.2 = true := (Bool.and_eq_true_iff.mp hmp).2
    have hqA : (C.rects[(φ p).val]'(φ p).isLt).A q.1.1 = true := (Bool.and_eq_true_iff.mp hmq).1
    have hqB : (C.rects[(φ p).val]'(φ p).isLt).B q.1.2 = true := (Bool.and_eq_true_iff.mp hmq).2
    have h1 := hr_mono p.1.1 q.1.2 (by simp [BoolRect.mem, hpA, hqB])
    have h2 := hr_mono q.1.1 p.1.2 (by simp [BoolRect.mem, hqA, hpB])
    rcases hS.fool p.1 p.2 q.1 q.2 hp_ne with hbad | hbad
    · exact hbad h1
    · exact hbad h2
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  have hS_card : Fintype.card {q // q ∈ S} = S.length := by
    rw [Fintype.card_of_subtype S.toFinset (fun x => by simp), List.toFinset_card_of_nodup hS.nodup]
  simpa only [hS_card, Fintype.card_fin, MonoRectCover.size] using hcard

/-- Fooling-set lower bound for `N¹(f)`: a `1`-fooling set of size `2 ^ k` forces `k ≤ c`. -/
theorem foolingSet_n1_lb {X Y : Type} {f : X → Y → Bool} {S : List (X × Y)} {k c : Nat}
    (hS : IsFoolingSet f true S) (hsz : 2 ^ k ≤ S.length) (h : HasN1Cost f c) : k ≤ c := by
  obtain ⟨C, hC⟩ := h
  have hle : 2 ^ k ≤ 2 ^ c := Nat.le_trans hsz (Nat.le_trans (foolingSet_cover_lb hS C) hC)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

/-- Fooling-set lower bound for `N⁰(f)`: a `0`-fooling set of size `2 ^ k` forces `k ≤ c`. -/
theorem foolingSet_n0_lb {X Y : Type} {f : X → Y → Bool} {S : List (X × Y)} {k c : Nat}
    (hS : IsFoolingSet f false S) (hsz : 2 ^ k ≤ S.length) (h : HasN0Cost f c) : k ≤ c := by
  obtain ⟨C, hC⟩ := h
  have hle : 2 ^ k ≤ 2 ^ c := Nat.le_trans hsz (Nat.le_trans (foolingSet_cover_lb hS C) hC)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

/-- Rational `{0, 1}` communication matrix `M_f ∈ ℚ^{X × Y}` of a two-party Boolean function `f`. -/
def commMatrixQ {X Y : Type} (f : X → Y → Bool) : Matrix X Y ℚ :=
  fun x y => if f x y then 1 else 0

/-- **Unambiguous Partition Rational-Rank Lower Bound (`unambig_partition_card_ge_of_left_inv`):**
If `commMatrixQ f` admits a left inverse `N : Matrix Y X ℚ` (`N * commMatrixQ f = 1`), then every
disjoint `1`-monochromatic rectangle partition `P : UnambigRectPartition f true` has at least
`Fintype.card Y` rectangles (`Fintype.card Y ≤ P.size`). -/
theorem unambig_partition_card_ge_of_left_inv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq Y] {f : X → Y → Bool}
    (N : Matrix Y X ℚ) (hinv : N * commMatrixQ f = 1) (P : UnambigRectPartition f true) :
    Fintype.card Y ≤ P.size := by
  let A : Matrix X (Fin P.rects.length) ℚ := fun x i =>
    if (P.rects[i.val]'i.isLt).A x then 1 else 0
  let B : Matrix (Fin P.rects.length) Y ℚ := fun i y =>
    if (P.rects[i.val]'i.isLt).B y then 1 else 0
  have hfac : A * B = commMatrixQ f := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp only [A, B, commMatrixQ]
    cases hf : f x y with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hA : (P.rects[i.val]'i.isLt).A x = true
        · by_cases hB : (P.rects[i.val]'i.isLt).B y = true
          · have h1 := P.mono _ (List.getElem_mem i.isLt) x y (by simp [BoolRect.mem, hA, hB])
            rw [hf] at h1; cases h1
          · simp [hB]
        · simp [hA]
    | true =>
        simp only [↓reduceIte]
        obtain ⟨r, hr, hmem⟩ := P.covers x y hf
        obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hr
        have huniq : ∀ i : Fin P.rects.length, i ≠ ⟨i0, hi0⟩ →
            (if (P.rects[i.val]'i.isLt).A x = true then (1 : ℚ) else 0) *
            (if (P.rects[i.val]'i.isLt).B y = true then (1 : ℚ) else 0) = 0 := by
          intro i hne
          have hval_ne : i0 ≠ i.val := fun h => hne (Fin.ext h.symm)
          have hfalse := P.disjoint i0 i.val hi0 i.isLt hval_ne x y hmem
          dsimp only [BoolRect.mem] at hfalse
          rcases Bool.and_eq_false_iff.mp hfalse with hAf | hBf
          · simp [hAf]
          · simp [hBf]
        rw [Finset.sum_eq_single ⟨i0, hi0⟩ (fun i _ hne => huniq i hne)
          (fun h => absurd (Finset.mem_univ _) h)]
        obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hmem
        simp [hA, hB]
  by_contra hlt
  have hfin : Module.finrank ℚ (Fin P.rects.length → ℚ) < Module.finrank ℚ (Y → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    dsimp only [MonoRectCover.size] at hlt
    omega
  have hker : LinearMap.ker (Matrix.mulVecLin B) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
  have hv_zero : v = 0 := by
    calc v = (1 : Matrix Y Y ℚ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (N * commMatrixQ f).mulVec v := by rw [hinv]
      _ = (N * (A * B)).mulVec v := by rw [hfac]
      _ = N.mulVec (A.mulVec (B.mulVec v)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv_ker, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact hv_ne hv_zero

/-- Two-party Equality function `EQ_n(x, y) := (x == y)` on `{0, 1}^n × {0, 1}^n`. -/
def eqFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- Two-party Non-Equality function `NEQ_n(x, y) := (x != y)` on `{0, 1}^n × {0, 1}^n`. -/
def neqFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (x ≠ y)

/-- Negating `EQ_n` yields `NEQ_n`. -/
theorem negFn_eqFn (n : Nat) : negFn (eqFn n) = neqFn n := by
  funext x y; by_cases h : x = y <;> simp [negFn, eqFn, neqFn, h]

/-- Negating `NEQ_n` yields `EQ_n`. -/
theorem negFn_neqFn (n : Nat) : negFn (neqFn n) = eqFn n := by
  funext x y; by_cases h : x = y <;> simp [negFn, eqFn, neqFn, h]

/-- **Nondeterministic Lower Bound `N¹(EQ_n) ≥ n` (`eq_n1_lb`):** -/
theorem eq_n1_lb (n c : Nat) (h : HasN1Cost (eqFn n) c) : n ≤ c := by
  let S : List ((Fin n → Bool) × (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).toList.map fun x => (x, x)
  have hS : IsFoolingSet (eqFn n) true S := {
    nodup := (Finset.nodup_toList _).map fun _ _ hEq => (Prod.mk.inj hEq).1
    val := fun p hp => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      simp [eqFn]
    fool := fun p hp q hq hne => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
      have hxy : x ≠ y := fun hEq => hne (by rw [hEq])
      left; simp [eqFn, hxy]
  }
  have hsz : 2 ^ n ≤ S.length := by
    simp [S, Finset.length_toList]
  exact foolingSet_n1_lb hS hsz h

/-- **Co-Nondeterministic Lower Bound `N⁰(NEQ_n) ≥ n` (`neq_n0_lb`):** -/
theorem neq_n0_lb (n c : Nat) (h : HasN0Cost (neqFn n) c) : n ≤ c := by
  rw [hasN0Cost_iff_hasN1Cost_neg, negFn_neqFn] at h
  exact eq_n1_lb n c h

/-- **Unambiguous Matrix-Rank Lower Bound `U¹(NEQ_n) ≥ n` (`neq_u1_lb`):**
For every `n ≥ 1`, `commMatrixQ (neqFn n) = J - I` is invertible over `ℚ` with explicit inverse
`(1 / (2^n - 1)) J - I`, so every unambiguous `1`-rectangle partition of `NEQ_n` has size
at least `2 ^ n`, forcing `n ≤ c` whenever `HasU1Cost (neqFn n) c`. -/
theorem neq_u1_lb {n c : Nat} (hn : 1 ≤ n) (h : HasU1Cost (neqFn n) c) : n ≤ c := by
  obtain ⟨P, hP⟩ := h
  have h2n_ge2 : (2 : Nat) ≤ 2 ^ n := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hden_ne : ((2 ^ n : ℚ) - 1) ≠ 0 := by
    have hq : (2 : ℚ) ≤ (2 ^ n : ℚ) := by exact_mod_cast h2n_ge2
    linarith
  let α : ℚ := 1 / ((2 ^ n : ℚ) - 1)
  let N : Matrix (Fin n → Bool) (Fin n → Bool) ℚ := fun x y => α - if x = y then 1 else 0
  have hinv : N * commMatrixQ (neqFn n) = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp only [N, commMatrixQ, neqFn]
    simp only [decide_eq_true_eq, Matrix.one_apply]
    have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 ^ n : ℚ) := by
      simp
    have hsum1 : ∑ z : Fin n → Bool, (if z ≠ y then (1 : ℚ) else 0) = (2 ^ n : ℚ) - 1 := by
      have hsplit : (∑ z : Fin n → Bool, (if z ≠ y then (1 : ℚ) else 0)) +
          (∑ z : Fin n → Bool, (if z = y then (1 : ℚ) else 0)) =
          ∑ _z : Fin n → Bool, (1 : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzy : z = y <;> simp [hzy]
      have hdiag : (∑ z : Fin n → Bool, (if z = y then (1 : ℚ) else 0)) = 1 := by simp
      have hall : (∑ _z : Fin n → Bool, (1 : ℚ)) = (2 ^ n : ℚ) := by
        simp [hcard]
      linarith
    have hterm : ∑ z : Fin n → Bool,
        (α - if x = z then 1 else 0) * (if z ≠ y then (1 : ℚ) else 0) =
        α * (∑ z : Fin n → Bool, (if z ≠ y then (1 : ℚ) else 0)) -
        (if x ≠ y then (1 : ℚ) else 0) := by
      have h1 : ∑ z : Fin n → Bool,
          (α - if x = z then 1 else 0) * (if z ≠ y then (1 : ℚ) else 0) =
          (∑ z : Fin n → Bool, α * (if z ≠ y then (1 : ℚ) else 0)) -
          (∑ z : Fin n → Bool, (if x = z then (1 : ℚ) else 0) * (if z ≠ y then (1 : ℚ) else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => sub_mul _ _ _
      rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hterm, hsum1]
    have hα : α * ((2 ^ n : ℚ) - 1) = 1 := by
      dsimp only [α]; exact one_div_mul_cancel hden_ne
    rw [hα]
    by_cases hxy : x = y <;> simp [hxy]
  have hcard_le := unambig_partition_card_ge_of_left_inv N hinv P
  have h2pow : 2 ^ n ≤ 2 ^ c := by
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow

/-- **Nondeterministic Upper Bound `N¹(NEQ_n) ≤ ⌈log₂(2n)⌉` (`neq_n1_ub`):** -/
theorem neq_n1_ub (n : Nat) : HasN1Cost (neqFn n) (Nat.clog 2 (2 * n)) := by
  let rects0 : List (BoolRect (Fin n → Bool) (Fin n → Bool)) :=
    (List.finRange n).map fun i => { A := fun x => !x i, B := fun y => y i }
  let rects1 : List (BoolRect (Fin n → Bool) (Fin n → Bool)) :=
    (List.finRange n).map fun i => { A := fun x => x i, B := fun y => !y i }
  refine ⟨{
    rects := rects0 ++ rects1
    mono := fun r hr x y hmem => by
      simp only [neqFn, decide_eq_true_eq]
      intro hxy; subst hxy
      rcases List.mem_append.mp hr with h0 | h1
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h0
        simp [BoolRect.mem] at hmem
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        simp [BoolRect.mem] at hmem
    covers := fun x y hf => by
      have hne : x ≠ y := decide_eq_true_eq.mp hf
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      cases hxi : x i <;> cases hyi : y i
      · exact absurd (hxi.trans hyi.symm) hi
      · exact ⟨{ A := fun x' => !x' i, B := fun y' => y' i },
          List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩),
          by simp [BoolRect.mem, hxi, hyi]⟩
      · exact ⟨{ A := fun x' => x' i, B := fun y' => !y' i },
          List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩),
          by simp [BoolRect.mem, hxi, hyi]⟩
      · exact absurd (hxi.trans hyi.symm) hi
  }, ?_⟩
  have hlen : (rects0 ++ rects1).length = 2 * n := by
    simp [rects0, rects1]; omega
  dsimp only [MonoRectCover.size]
  rw [hlen]
  exact Nat.le_pow_clog (by decide : 1 < 2) (2 * n)

/-- **Co-Nondeterministic Upper Bound `N⁰(EQ_n) ≤ ⌈log₂(2n)⌉` (`eq_n0_ub`):** -/
theorem eq_n0_ub (n : Nat) : HasN0Cost (eqFn n) (Nat.clog 2 (2 * n)) := by
  rw [hasN0Cost_iff_hasN1Cost_neg, negFn_eqFn]
  exact neq_n1_ub n

/-! ## Section 4: Lindsey's Lemma & Unconditional `MA` / `BPP` Lower Bound for `IP_n` -/

/-- Two-party Inner Product mod 2 (`IP_n(x, y) := ⨁_i (x_i ∧ y_i)`), defined directly as the
2-party instance of `BPSNOFDiscrepancyAndGIPBounds.gip 2 n`. -/
def ipFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  gip 2 n (fun j => if j = 0 then x else y)

/-- Integer rectangle correlation `∑_{x, y} [R.mem x y] · sgn(f x y)`. -/
def rectCorr {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (R : BoolRect X Y) : Int :=
  ∑ x : X, ∑ y : Y, if R.mem x y = true then sgn (f x y) else 0

/-- **2-Party Lindsey's Lemma (`ip_rect_corr_sq_le`):**
For every `n : Nat` and every rectangle `R` on `{0, 1}^n × {0, 1}^n`,
`|rectCorr (ipFn n) R| ^ 2 ≤ 2 ^ (3 * n)`. Derived directly from
`BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound 1 n`. -/
theorem ip_rect_corr_sq_le (n : Nat) (R : BoolRect (Fin n → Bool) (Fin n → Bool)) :
    (rectCorr (ipFn n) R).natAbs ^ 2 ≤ 2 ^ (3 * n) := by
  let C : CylPred 2 (fun _ => Fin n → Bool) := fun j v =>
    if h0 : j = 0 then R.B (v 1 (by simp [h0]))
    else R.A (v 0 (by intro hEq; exact h0 hEq.symm))
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ NOFDomain 2 (fun _ => Fin n → Bool) := {
    toFun := fun p j => if j = 0 then p.1 else p.2
    invFun := fun t => (t 0, t 1)
    left_inv := fun ⟨x, y⟩ => rfl
    right_inv := fun t => by
      funext j
      fin_cases j <;> rfl
  }
  have hcorr : rectCorr (ipFn n) R = cylCorr (gip 2 n) C := by
    dsimp only [rectCorr, cylCorr]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
    have hmem : cylInterEval C (e (x, y)) = R.mem x y := by
      dsimp only [cylInterEval, C, e, nofViewOf, BoolRect.mem]
      simp [List.finRange_succ, Bool.and_comm]
    rw [hmem]
    rfl
  rw [hcorr]
  have hbns := gip_bns_discrepancy_bound 1 n C
  have hsimp : (2 ^ 1 : Nat) = 2 := by decide
  have hsub : (2 - 1 : Nat) = 1 := by decide
  rw [hsimp, hsub, Nat.one_pow, Nat.mul_one] at hbns
  have hrhs : (2 ^ ((1 + 1) * n)) ^ 2 = 2 ^ (3 * n) * 2 ^ n := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  rw [hrhs] at hbns
  exact Nat.le_of_mul_le_mul_right hbns (Nat.pow_pos (by decide : 0 < 2))

/-- Exact `1`-input count lower bound for `IP_n`: for `n ≥ 1`, at least `2 ^ (2 * n - 2)` pairs
`(x, y)` satisfy `ipFn n x y = true`. -/
theorem card_ip_true_ge {n : Nat} (hn : 1 ≤ n) :
    2 ^ (2 * n - 2) ≤
      (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        ipFn n p.1 p.2 = true).card := by
  have hfib : ∀ x : Fin n → Bool, x ≠ (fun _ => false) →
      2 * (Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true).card = 2 ^ n := by
    intro x hx
    have hex : ∃ i0 : Fin n, x i0 = true := by
      by_contra hall
      push Not at hall
      exact hx (funext fun i => Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i0, hi0⟩ := hex
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun y i => if i = i0 then !y i else y i
    have hinv : ∀ y, flip (flip y) = y := fun y => by
      funext i; dsimp only [flip]; split_ifs <;> simp
    have hflip_ip : ∀ y, ipFn n x (flip y) = !ipFn n x y := by
      intro y
      have hsgn : sgn (ipFn n x (flip y)) = -sgn (ipFn n x y) := by
        dsimp only [ipFn, gip]
        rw [sgn_xorFinset, sgn_xorFinset]
        have hterm : ∀ r : Fin n,
            sgn ((List.finRange 2).all fun j => (fun k : Fin 2 => if k = 0 then x else flip y) j r) =
            (if r = i0 then (-1 : Int) else 1) *
              sgn ((List.finRange 2).all fun j => (fun k : Fin 2 => if k = 0 then x else y) j r) := by
          intro r
          simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
            List.all_cons, List.all_nil, Bool.and_true]
          by_cases hr : r = i0
          · subst hr
            simp only [↓reduceIte, flip, hi0, Bool.true_and, Fin.succ_ne_zero]
            cases y r <;> decide
          · simp [hr, flip]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib]
        have hneg1 : (∏ r : Fin n, if r = i0 then (-1 : Int) else 1) = -1 := by
          rw [Finset.prod_eq_single i0]
          · simp only [↓reduceIte]
          · intro r _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hneg1, neg_one_mul]
      cases h1 : ipFn n x y <;> cases h2 : ipFn n x (flip y) <;> simp [sgn, h1, h2] at hsgn ⊢
    let S1 := Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true
    let S0 := Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = false
    have hsum : S1.card + S0.card = 2 ^ n := by
      have hdisj : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun y _ h1 h0 => by
        rw [h1] at h0; cases h0
      have hunion : S1 ∪ S0 = Finset.univ := by
        ext y; simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ipFn n x y <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hbij : S1.card = S0.card := by
      refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
      · intro y hy
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hflip_ip y, hy]; rfl
      · intro y₁ _ y₂ _ hEq
        have := congrArg flip hEq; rwa [hinv, hinv] at this
      · intro y hy
        refine ⟨flip y, ?_, hinv y⟩
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hflip_ip y, hy]; rfl
    dsimp only [S1] at hsum hbij
    omega
  have hsplit : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ipFn n p.1 p.2 = true).card =
      ∑ x : Fin n → Bool, (Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true).card := by
    have h1 : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        ipFn n p.1 p.2 = true).card =
        ∑ p : (Fin n → Bool) × (Fin n → Bool), if ipFn n p.1 p.2 = true then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_boole]
  rw [hsplit]
  have h2sum : 2 * (∑ x : Fin n → Bool,
      (Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true).card) ≥
      (2 ^ n - 1) * 2 ^ n := by
    rw [Finset.mul_sum]
    let NZ := Finset.univ.filter fun x : Fin n → Bool => x ≠ (fun _ => false)
    have hle : ∑ x ∈ NZ, 2 ^ n ≤
        ∑ x : Fin n → Bool,
          2 * (Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true).card := by
      calc ∑ x ∈ NZ, 2 ^ n
          = ∑ x ∈ NZ, 2 * (Finset.univ.filter fun y : Fin n → Bool => ipFn n x y = true).card :=
            Finset.sum_congr rfl fun x hx => (hfib x (Finset.mem_filter.mp hx).2).symm
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hNZ : NZ.card = 2 ^ n - 1 := by
      have h1 : NZ = Finset.univ.erase (fun _ => false) := by
        ext x; simp [NZ]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simpa [Finset.sum_const, smul_eq_mul, hNZ] using hle
  have hpow_ge : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    have hsplit_n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  have hmul : 2 * 2 ^ (2 * n - 2) ≤ (2 ^ n - 1) * 2 ^ n := by
    have h2eq : 2 * 2 ^ (2 * n - 2) = 2 ^ (n - 1) * 2 ^ n := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    rw [h2eq]
    exact Nat.mul_le_mul_right _ hpow_ge
  omega

/-- **Unconditional `MA` Lower Bound for Inner Product (`ip_ma_lb`):**
For every `n ≥ 1`, any Merlin–Arthur protocol computing `IP_n` with `m`-bit proof and `c`-bit
communication satisfies `n ≤ 2 * m + 24 * (m + 4) * c + 8` (in particular, `MA(IP_n) = Ω(√n)`). -/
theorem ip_ma_lb {n m c : Nat} (hn : 1 ≤ n) (h : HasMACost (ipFn n) m c) :
    n ≤ 2 * m + 24 * (m + 4) * c + 8 := by
  classical
  obtain ⟨R, hR, prot, hcost, htrue, hfalse⟩ := hasMA_amplify (m + 4) (by omega) h
  let c' : Nat := 12 * (m + 4) * c
  let S1 : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter fun p => ipFn n p.1 p.2 = true
  have hS1_ge : 2 ^ (2 * n - 2) ≤ S1.card := card_ip_true_ge hn
  have hpick : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      p ∈ S1 → ∃ w : Fin (2 ^ m),
        2 ^ (m + 4) * countFin (fun r => !(prot w r).eval p.1 p.2) ≤ R :=
    fun p hp => htrue p.1 p.2 (Finset.mem_filter.mp hp).2
  let gw : (Fin n → Bool) × (Fin n → Bool) → Fin (2 ^ m) := fun p =>
    if hp : p ∈ S1 then Classical.choose (hpick p hp) else ⟨0, Nat.one_le_two_pow⟩
  let fiber : Fin (2 ^ m) → Finset ((Fin n → Bool) × (Fin n → Bool)) := fun w =>
    S1.filter fun p => gw p = w
  have hsum_fib : ∑ w : Fin (2 ^ m), (fiber w).card = S1.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ m))) fiber :=
      fun w₁ _ w₂ _ hne =>
        Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨gw p, hp, rfl⟩⟩
  have hex_w : ∃ w : Fin (2 ^ m), S1.card ≤ 2 ^ m * (fiber w).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ w : Fin (2 ^ m), 2 ^ m * (fiber w).card < ∑ _w : Fin (2 ^ m), S1.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun w _ => hno w)
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨wStar, hwStar⟩ := hex_w
  let G := fiber wStar
  have hG_ge : 2 ^ (2 * n - 2) ≤ 2 ^ m * G.card := Nat.le_trans hS1_ge hwStar
  let acc1 : Fin R → Nat := fun r =>
    (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ipFn n p.1 p.2 = true ∧ (prot wStar r).eval p.1 p.2 = true).card
  let acc0 : Fin R → Nat := fun r =>
    (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ipFn n p.1 p.2 = false ∧ (prot wStar r).eval p.1 p.2 = true).card
  have hsum1 : (2 ^ (m + 4) - 1) * R * G.card ≤ 2 ^ (m + 4) * ∑ r : Fin R, acc1 r := by
    have hswap : ∑ r : Fin R, acc1 r =
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          if ipFn n p.1 p.2 = true then countFin (fun r => (prot wStar r).eval p.1 p.2) else 0 := by
      simp only [acc1, countFin, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ipFn n p.1 p.2 = true <;> simp [hp]
    rw [hswap, Finset.mul_sum]
    calc (2 ^ (m + 4) - 1) * R * G.card
        = ∑ _p ∈ G, (2 ^ (m + 4) - 1) * R := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ p ∈ G, 2 ^ (m + 4) * countFin (fun r => (prot wStar r).eval p.1 p.2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS1 : p ∈ S1 := (Finset.mem_filter.mp hp).1
            have hgw : gw p = wStar := (Finset.mem_filter.mp hp).2
            have hspec := Classical.choose_spec (hpick p hpS1)
            have hch : Classical.choose (hpick p hpS1) = wStar := by
              simpa only [gw, hpS1, ↓reduceDIte] using hgw
            rw [hch] at hspec
            have hcomp := countFin_add_countFin_not (fun r => (prot wStar r).eval p.1 p.2)
            have hmul_comp : 2 ^ (m + 4) * countFin (fun r => (prot wStar r).eval p.1 p.2) +
                2 ^ (m + 4) * countFin (fun r => !(prot wStar r).eval p.1 p.2) =
                2 ^ (m + 4) * R := by
              rw [← Nat.mul_add, hcomp]
            have hsub : (2 ^ (m + 4) - 1) * R + R = 2 ^ (m + 4) * R := by
              have h1 : 1 ≤ 2 ^ (m + 4) := Nat.one_le_two_pow
              have := Nat.sub_add_cancel h1
              calc (2 ^ (m + 4) - 1) * R + R = (2 ^ (m + 4) - 1 + 1) * R := by ring
                _ = 2 ^ (m + 4) * R := by rw [this]
            omega
      _ = ∑ p ∈ G, 2 ^ (m + 4) *
            (if ipFn n p.1 p.2 = true then countFin (fun r => (prot wStar r).eval p.1 p.2) else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpS1 : ipFn n p.1 p.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            simp [hpS1]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum0 : 2 ^ (m + 4) * ∑ r : Fin R, acc0 r ≤ R * 2 ^ (2 * n) := by
    have hswap : ∑ r : Fin R, acc0 r =
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          if ipFn n p.1 p.2 = false then countFin (fun r => (prot wStar r).eval p.1 p.2) else 0 := by
      simp only [acc0, countFin, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ipFn n p.1 p.2 = false <;> simp [hp]
    rw [hswap, Finset.mul_sum]
    calc ∑ p : (Fin n → Bool) × (Fin n → Bool),
          2 ^ (m + 4) *
            (if ipFn n p.1 p.2 = false then countFin (fun r => (prot wStar r).eval p.1 p.2) else 0)
        ≤ ∑ _p : (Fin n → Bool) × (Fin n → Bool), R := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hp
            · exact hfalse p.1 p.2 hp wStar
            · simp
      _ = R * 2 ^ (2 * n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, smul_eq_mul, ← Nat.pow_add, Nat.mul_comm]
            congr 2; omega
  have hge_diff : R * 2 ^ (2 * n) + 2 ^ (m + 4) * ∑ r : Fin R, acc0 r ≤
      2 ^ (m + 4) * ∑ r : Fin R, acc1 r := by
    have h16 : 2 ^ (m + 4) = 16 * 2 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    have h2_ge : 2 * 2 ^ (2 * n) ≤ (2 ^ (m + 4) - 1) * G.card := by
      have hpow_eq : 4 * 2 ^ (2 * n - 2) = 2 ^ (2 * n) := by
        have : 2 * n = (2 * n - 2) + 2 := by omega
        conv_rhs => rw [this, Nat.pow_add, Nat.mul_comm]
      have h15 : 8 * 2 ^ m ≤ 2 ^ (m + 4) - 1 := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      calc 2 * 2 ^ (2 * n) = 8 * 2 ^ (2 * n - 2) := by omega
        _ ≤ 8 * (2 ^ m * G.card) := Nat.mul_le_mul_left 8 hG_ge
        _ = (8 * 2 ^ m) * G.card := by ring
        _ ≤ (2 ^ (m + 4) - 1) * G.card := Nat.mul_le_mul_right _ h15
    have hmulR : 2 * (R * 2 ^ (2 * n)) ≤ (2 ^ (m + 4) - 1) * R * G.card := by
      calc 2 * (R * 2 ^ (2 * n)) = R * (2 * 2 ^ (2 * n)) := by ring
        _ ≤ R * ((2 ^ (m + 4) - 1) * G.card) := Nat.mul_le_mul_left R h2_ge
        _ = (2 ^ (m + 4) - 1) * R * G.card := by ring
    omega
  have hex_r : ∃ r : Fin R, 2 ^ (2 * n) + 2 ^ (m + 4) * acc0 r ≤ 2 ^ (m + 4) * acc1 r := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    have hlt : ∑ r : Fin R, 2 ^ (m + 4) * acc1 r <
        ∑ r : Fin R, (2 ^ (2 * n) + 2 ^ (m + 4) * acc0 r) :=
      Finset.sum_lt_sum_of_nonempty hne fun r _ => hno r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  obtain ⟨rStar, hrStar⟩ := hex_r
  let π := prot wStar rStar
  have hπ_cost : π.ccCost ≤ c' := hcost wStar rStar
  obtain ⟨P, hP_sz⟩ := detComm_to_unambigRectPartition true (f := π.eval)
    ⟨π, hπ_cost, fun _ _ => rfl⟩
  have hdiff_eq : ((acc1 rStar : Int) - (acc0 rStar : Int)) =
      ∑ i : Fin P.rects.length, -rectCorr (ipFn n) (P.rects[i.val]'i.isLt) := by
    have hlhs : ((acc1 rStar : Int) - (acc0 rStar : Int)) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if π.eval x y = true then -sgn (ipFn n x y) else 0 := by
      have h1 : (acc1 rStar : Int) = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if ipFn n x y = true ∧ π.eval x y = true then (1 : Int) else 0 := by
        dsimp only [acc1, π]
        rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      have h0 : (acc0 rStar : Int) = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if ipFn n x y = false ∧ π.eval x y = true then (1 : Int) else 0 := by
        dsimp only [acc0, π]
        rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [h1, h0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases ipFn n x y <;> cases π.eval x y <;> decide
    rw [hlhs]
    have hpt : ∀ x y : Fin n → Bool,
        (if π.eval x y = true then -sgn (ipFn n x y) else 0) =
        ∑ i : Fin P.rects.length, if (P.rects[i.val]'i.isLt).mem x y = true
          then -sgn (ipFn n x y) else 0 := by
      intro x y
      cases hpe : π.eval x y with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hm : (P.rects[i.val]'i.isLt).mem x y = true
          · have h1 := P.mono _ (List.getElem_mem i.isLt) x y hm
            rw [hpe] at h1; cases h1
          · simp [hm]
      | true =>
          simp only [↓reduceIte]
          obtain ⟨r, hr, hmem⟩ := P.covers x y hpe
          obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hr
          symm
          rw [Finset.sum_eq_single ⟨i0, hi0⟩]
          · simp only [hmem, ↓reduceIte]
          · intro i _ hne
            have hval_ne : i0 ≠ i.val := fun hEq => hne (Fin.ext hEq.symm)
            have hf := P.disjoint i0 i.val hi0 i.isLt hval_ne x y hmem
            simp [hf]
          · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [rectCorr]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hge0 : acc0 rStar ≤ acc1 rStar :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) hrStar)
      (Nat.pow_pos (by decide : 0 < 2))
  have habs_le : (acc1 rStar - acc0 rStar) ≤
      ∑ i : Fin P.rects.length, (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs := by
    have hcast : (((acc1 rStar - acc0 rStar : Nat) : Int)) =
        (acc1 rStar : Int) - (acc0 rStar : Int) := by omega
    have htri := natAbs_sum_le (Finset.univ : Finset (Fin P.rects.length))
      (fun i => -rectCorr (ipFn n) (P.rects[i.val]'i.isLt))
    rw [← hdiff_eq, ← hcast, Int.natAbs_natCast] at htri
    simpa only [Int.natAbs_neg] using htri
  have hsq_sum : (∑ i : Fin P.rects.length, (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs) ^ 2 ≤
      P.size ^ 2 * 2 ^ (3 * n) := by
    have hterm_sq : ∀ i : Fin P.rects.length,
        (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs ^ 2 ≤ 2 ^ (3 * n) := fun i =>
      ip_rect_corr_sq_le n (P.rects[i.val]'i.isLt)
    have hcs : (∑ i : Fin P.rects.length, (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs) ^ 2 ≤
        P.rects.length * ∑ i : Fin P.rects.length,
          (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs ^ 2 := by
      have hsq_z : ∀ (s : Finset (Fin P.rects.length)) (g : Fin P.rects.length → Nat),
          (∑ i ∈ s, g i) ^ 2 ≤ s.card * ∑ i ∈ s, (g i) ^ 2 := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
            have hcross : 2 * g a * (∑ i ∈ s, g i) ≤
                s.card * (g a) ^ 2 + ∑ i ∈ s, (g i) ^ 2 := by
              have h1 : ∀ i ∈ s, 2 * g a * g i ≤ (g a) ^ 2 + (g i) ^ 2 := fun i _ => by
                have hz : (0 : Int) ≤ ((g a : Int) - (g i : Int)) ^ 2 := sq_nonneg _
                have h2 : (2 : Int) * g a * g i ≤ (g a : Int) ^ 2 + (g i : Int) ^ 2 := by linarith
                exact_mod_cast h2
              calc 2 * g a * (∑ i ∈ s, g i) = ∑ i ∈ s, 2 * g a * g i := Finset.mul_sum _ _ _
                _ ≤ ∑ i ∈ s, ((g a) ^ 2 + (g i) ^ 2) := Finset.sum_le_sum h1
                _ = s.card * (g a) ^ 2 + ∑ i ∈ s, (g i) ^ 2 := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
            nlinarith
      simpa only [Finset.card_univ, Fintype.card_fin] using hsq_z Finset.univ
        (fun i => (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs)
    have hsum_sq : ∑ i : Fin P.rects.length,
        (rectCorr (ipFn n) (P.rects[i.val]'i.isLt)).natAbs ^ 2 ≤
        P.rects.length * 2 ^ (3 * n) := by
      calc _ ≤ ∑ _i : Fin P.rects.length, 2 ^ (3 * n) := Finset.sum_le_sum fun i _ => hterm_sq i
        _ = P.rects.length * 2 ^ (3 * n) := by simp
    dsimp only [MonoRectCover.size]
    calc _ ≤ P.rects.length * (P.rects.length * 2 ^ (3 * n)) :=
            Nat.le_trans hcs (Nat.mul_le_mul_left _ hsum_sq)
      _ = P.rects.length ^ 2 * 2 ^ (3 * n) := by ring
  have hdiff_ge : 2 ^ (2 * n) ≤ 2 ^ (m + 4) * (acc1 rStar - acc0 rStar) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hpow4 : 2 ^ (4 * n) ≤ 2 ^ (2 * m + 8 + 2 * c' + 3 * n) := by
    calc 2 ^ (4 * n) = (2 ^ (2 * n)) ^ 2 := by rw [← Nat.pow_mul]; congr 1; omega
      _ ≤ (2 ^ (m + 4) * (acc1 rStar - acc0 rStar)) ^ 2 := Nat.pow_le_pow_left hdiff_ge 2
      _ = (2 ^ (m + 4)) ^ 2 * (acc1 rStar - acc0 rStar) ^ 2 := by rw [Nat.mul_pow]
      _ ≤ (2 ^ (m + 4)) ^ 2 * (P.size ^ 2 * 2 ^ (3 * n)) :=
            Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left habs_le 2) hsq_sum)
      _ ≤ (2 ^ (m + 4)) ^ 2 * ((2 ^ c') ^ 2 * 2 ^ (3 * n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP_sz 2))
      _ = 2 ^ (2 * m + 8 + 2 * c' + 3 * n) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
  have hle_exp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow4
  have h2c : 2 * c' = 24 * (m + 4) * c := by dsimp only [c']; ring
  omega

/-- **Unconditional `BPP` Linear Lower Bound for `IP_n` (`ip_bpp_lb`):** -/
theorem ip_bpp_lb {n c : Nat} (hn : 1 ≤ n) (h : HasBPPCost (ipFn n) c) :
    n ≤ 96 * c + 8 := by
  have hma := ip_ma_lb hn (hasBPP_to_hasMA h)
  omega

/-- **Unconditional `N¹` Linear Lower Bound for `IP_n` (`ip_n1_lb`):** -/
theorem ip_n1_lb {n c : Nat} (hn : 1 ≤ n) (h : HasN1Cost (ipFn n) c) :
    n ≤ 50 * c + 200 := by
  have hma := ip_ma_lb hn (hasN1_to_hasMA h)
  omega

/-! ## Section 5: Razborov (1992) Corruption & Klauck (2003) `MA(DISJ_n) = Ω(√n)` Engine -/

/-- Two-party Set Disjointness `DISJ_n(x, y) := ∀ i, ¬(x i ∧ y i)` on `{0, 1}^n × {0, 1}^n`. -/
def disjFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => !(x i && y i)

/-- Two-party Set Intersection `INTERSECT_n := ¬DISJ_n`. -/
def intersectFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  !disjFn n x y

/-- Negating `DISJ_n` gives `INTERSECT_n`. -/
theorem negFn_disjFn (n : Nat) : negFn (disjFn n) = intersectFn n := rfl

/-- Negating `INTERSECT_n` gives `DISJ_n`. -/
theorem negFn_intersectFn (n : Nat) : negFn (intersectFn n) = disjFn n := by
  funext x y; simp [negFn, intersectFn]

/-- **Co-Nondeterministic Upper Bound `N⁰(DISJ_n) ≤ ⌈log₂ n⌉` (`disj_n0_ub`):** -/
theorem disj_n0_ub (n : Nat) : HasN0Cost (disjFn n) (Nat.clog 2 n) := by
  refine ⟨{
    rects := (List.finRange n).map fun i => { A := fun x => x i, B := fun y => y i }
    mono := fun r hr x y hmem => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      dsimp only [BoolRect.mem] at hmem
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hmem
      dsimp only [disjFn]
      rw [List.all_eq_false]
      exact ⟨i, List.mem_finRange i, by simp [hx, hy]⟩
    covers := fun x y hf => by
      dsimp only [disjFn] at hf
      obtain ⟨i, _, hi⟩ := List.all_eq_false.mp hf
      have hboth : x i = true ∧ y i = true := by
        cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hi ⊢
      exact ⟨{ A := fun x' => x' i, B := fun y' => y' i },
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        by simp [BoolRect.mem, hboth.1, hboth.2]⟩
  }, ?_⟩
  dsimp only [MonoRectCover.size]
  rw [List.length_map, List.length_finRange]
  exact Nat.le_pow_clog (by decide : 1 < 2) n

/-- **Nondeterministic Upper Bound `N¹(INTERSECT_n) ≤ ⌈log₂ n⌉` (`intersect_n1_ub`):** -/
theorem intersect_n1_ub (n : Nat) : HasN1Cost (intersectFn n) (Nat.clog 2 n) :=
  (hasN0Cost_iff_hasN1Cost_neg (disjFn n) _).mp (disj_n0_ub n)

/-- **Nondeterministic Lower Bound `N¹(DISJ_n) ≥ n` (`disj_n1_lb`):**
The `2 ^ n` complementary pairs `(x, !x)` form a `1`-fooling set for `DISJ_n`. -/
theorem disj_n1_lb (n c : Nat) (h : HasN1Cost (disjFn n) c) : n ≤ c := by
  let S : List ((Fin n → Bool) × (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).toList.map fun x => (x, fun i => !x i)
  have hS : IsFoolingSet (disjFn n) true S := {
    nodup := (Finset.nodup_toList _).map fun _ _ hEq => (Prod.mk.inj hEq).1
    val := fun p hp => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      dsimp only [disjFn]
      rw [List.all_eq_true]
      intro i _; cases x i <;> rfl
    fool := fun p hp q hq hne => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
      have hxy : x ≠ y := fun hEq => hne (by rw [hEq])
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hex
      cases hxi : x i <;> cases hyi : y i
      · exact absurd (hxi.trans hyi.symm) hi
      · right
        intro htrue
        have := List.all_eq_true.mp htrue i (List.mem_finRange i)
        simp [hxi, hyi] at this
      · left
        intro htrue
        have := List.all_eq_true.mp htrue i (List.mem_finRange i)
        simp [hxi, hyi] at this
      · exact absurd (hxi.trans hyi.symm) hi
  }
  have hsz : 2 ^ n ≤ S.length := by simp [S, Finset.length_toList]
  exact foolingSet_n1_lb hS hsz h

section RazborovDisjCorruption

/-- Exact hypergeometric doubling step: for `m = 12 * r` (`r ≥ 1`) and `j + 1 ≤ 4 * r`,
`2 * C(m, j) * C(7m, 4m - j) ≤ C(m, j + 1) * C(7m, 4m - (j + 1))`. -/
private theorem hypergeom_step_double {r j : Nat} (hj : j + 1 ≤ 4 * r) :
    let m := 12 * r
    2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) ≤
      Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)) := by
  intro m
  have h1 : (j + 1) * Nat.choose m (j + 1) = (m - j) * Nat.choose m j := by
    have h := Nat.add_one_mul_choose_eq m j
    have hsub : m - j + 1 - 1 = m - j := by omega
    rw [Nat.mul_comm] at h
    have h2 : Nat.choose m (j + 1) * (j + 1) = Nat.choose m j * (m - j) := by
      have h3 := Nat.choose_succ_right_eq m j
      omega
    linarith
  have h2 : (4 * m - j) * Nat.choose (7 * m) (4 * m - j) =
      (3 * m + j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)) := by
    have heq : 4 * m - j = (4 * m - (j + 1)) + 1 := by omega
    have hsub : 7 * m - (4 * m - (j + 1)) = 3 * m + j + 1 := by omega
    have h3 := Nat.choose_succ_right_eq (7 * m) (4 * m - (j + 1))
    rw [← heq, hsub] at h3
    linarith
  have hcoef : 2 * ((j + 1) * (3 * m + j + 1)) ≤ (m - j) * (4 * m - j) := by
    have hmj : 8 * r ≤ m - j := by omega
    have h4mj : 44 * r ≤ 4 * m - j := by omega
    have h3mj : 3 * m + j + 1 ≤ 40 * r := by omega
    nlinarith
  have hpos : 0 < (j + 1) * (3 * m + j + 1) := by positivity
  have hprod : ((j + 1) * (3 * m + j + 1)) *
      (2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j))) ≤
      ((j + 1) * (3 * m + j + 1)) *
      (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) := by
    have hlhs : ((j + 1) * (3 * m + j + 1)) *
        (2 * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j))) =
        (2 * ((j + 1) * (3 * m + j + 1))) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
      ring
    have hrhs : ((j + 1) * (3 * m + j + 1)) *
        (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) =
        ((m - j) * (4 * m - j)) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
      calc ((j + 1) * (3 * m + j + 1)) *
            (Nat.choose m (j + 1) * Nat.choose (7 * m) (4 * m - (j + 1)))
          = ((j + 1) * Nat.choose m (j + 1)) *
            ((3 * m + j + 1) * Nat.choose (7 * m) (4 * m - (j + 1))) := by ring
        _ = ((m - j) * Nat.choose m j) * ((4 * m - j) * Nat.choose (7 * m) (4 * m - j)) := by
            rw [h1, h2]
        _ = ((m - j) * (4 * m - j)) * (Nat.choose m j * Nat.choose (7 * m) (4 * m - j)) := by
            ring
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right _ hcoef
  exact Nat.le_of_mul_le_mul_left hprod hpos

/-- Iterated `r`-step hypergeometric ratio: for `j < 3 * r`,
`2 ^ r * C(12r, j) * C(84r, 48r - j) ≤ C(12r, j + r) * C(84r, 48r - (j + r))`. -/
private theorem hypergeom_shift_r {r : Nat} (j : Nat) (hj : j < 3 * r) :
    ∀ t : Nat, t ≤ r →
      2 ^ t * (Nat.choose (12 * r) j * Nat.choose (7 * (12 * r)) (4 * (12 * r) - j)) ≤
        Nat.choose (12 * r) (j + t) * Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t))
  | 0, _ => by simp
  | t + 1, ht => by
      have ih := hypergeom_shift_r j hj t (by omega)
      have hstep := hypergeom_step_double (r := r) (j := j + t) (by omega)
      calc 2 ^ (t + 1) * (Nat.choose (12 * r) j * Nat.choose (7 * (12 * r)) (4 * (12 * r) - j))
          = 2 * (2 ^ t * (Nat.choose (12 * r) j *
              Nat.choose (7 * (12 * r)) (4 * (12 * r) - j))) := by
              rw [Nat.pow_succ]; ring
        _ ≤ 2 * (Nat.choose (12 * r) (j + t) *
              Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t))) := Nat.mul_le_mul_left 2 ih
        _ ≤ Nat.choose (12 * r) (j + t + 1) *
              Nat.choose (7 * (12 * r)) (4 * (12 * r) - (j + t + 1)) := hstep

/-- Exact count of `k`-subsets of `W` intersecting a fixed subset `M ⊆ W` in exactly `j`
elements. -/
private theorem card_inter_eq_choose {α : Type} [DecidableEq α] (W M : Finset α)
    (hMW : M ⊆ W) (k j : Nat) (hjk : j ≤ k) :
    ((W.powersetCard k).filter fun A => (A ∩ M).card = j).card =
      Nat.choose M.card j * Nat.choose (W \ M).card (k - j) := by
  let L := (M.powersetCard j) ×ˢ ((W \ M).powersetCard (k - j))
  have hcard : L.card = Nat.choose M.card j * Nat.choose (W \ M).card (k - j) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  rw [← hcard]
  refine Finset.card_bij (fun A _ => (A ∩ M, A \ M)) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAp, hjEq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAW, hAk⟩ := Finset.mem_powersetCard.mp hAp
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hjEq⟩,
      Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      obtain ⟨hxA, hxM⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hAW hxA, hxM⟩
    · have hsum := Finset.card_inter_add_card_sdiff A M
      dsimp only
      omega
  · intro A₁ _ A₂ _ hEq
    have h1 : A₁ ∩ M = A₂ ∩ M := congrArg Prod.fst hEq
    have h2 : A₁ \ M = A₂ \ M := congrArg Prod.snd hEq
    ext x
    by_cases hxM : x ∈ M
    · have : x ∈ A₁ ∩ M ↔ x ∈ A₂ ∩ M := by rw [h1]
      simpa [hxM] using this
    · have : x ∈ A₁ \ M ↔ x ∈ A₂ \ M := by rw [h2]
      simpa [hxM] using this
  · rintro ⟨S, T⟩ hST
    obtain ⟨hS, hT⟩ := Finset.mem_product.mp hST
    obtain ⟨hSM, hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hTWM, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hTWM hxT)).2 (hSM hxS)
    refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Finset.union_subset (hSM.trans hMW) (hTWM.trans Finset.sdiff_subset)
    · rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard]; omega
    · have hST_M : (S ∪ T) ∩ M = S := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxT, hxM⟩
          · exact hxS
          · exact absurd hxM (Finset.mem_sdiff.mp (hTWM hxT)).2
        · intro hxS; exact ⟨Or.inl hxS, hSM hxS⟩
      rw [hST_M, hScard]
    · ext x <;> simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      · constructor
        · rintro ⟨hxS | hxT, hxM⟩
          · exact hxS
          · exact absurd hxM (Finset.mem_sdiff.mp (hTWM hxT)).2
        · intro hxS; exact ⟨Or.inl hxS, hSM hxS⟩
      · constructor
        · rintro ⟨hxS | hxT, hxM⟩
          · exact absurd (hSM hxS) hxM
          · exact hxT
        · intro hxT; exact ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hTWM hxT)).2⟩

/-- **Hypergeometric Small-Intersection Tail Bound (`card_small_inter_le`):**
For `W` of size `8 * m` (`m = 12 * r`, `k = 4 * m`) and any `M ⊆ W` of size `m`,
`2 ^ r * |{A ⊆ W | |A| = k ∧ |A ∩ M| < 3r}| ≤ 2 * C(2k - 1, k)`. -/
private theorem card_small_inter_le {α : Type} [DecidableEq α] {r : Nat} (hr : 1 ≤ r)
    (W M : Finset α) (hMW : M ⊆ W) (hW : W.card = 8 * (12 * r)) (hM : M.card = 12 * r) :
    let k := 4 * (12 * r)
    2 ^ r * ((W.powersetCard k).filter fun A => (A ∩ M).card < 3 * r).card ≤
      2 * Nat.choose (2 * k - 1) k := by
  intro k
  have hWM : (W \ M).card = 7 * (12 * r) := by
    rw [Finset.card_sdiff_of_subset hMW, hW, hM]; omega
  let bucket : Nat → Finset (Finset α) := fun j =>
    (W.powersetCard k).filter fun A => (A ∩ M).card = j
  have hsmall_eq : ((W.powersetCard k).filter fun A => (A ∩ M).card < 3 * r).card =
      ∑ j ∈ Finset.range (3 * r), (bucket j).card := by
    have hdisj : (Finset.range (3 * r) : Set Nat).PairwiseDisjoint bucket := fun j₁ _ j₂ _ hne =>
      Finset.disjoint_filter.mpr fun A _ h1 h2 => hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, bucket]
    exact ⟨fun ⟨hA, hlt⟩ => ⟨(A ∩ M).card, hlt, hA, rfl⟩,
      fun ⟨j, hj, hA, heq⟩ => ⟨hA, heq ▸ hj⟩⟩
  have hshift_sum : ∑ j ∈ Finset.range (3 * r), (bucket (j + r)).card ≤
      Nat.choose (2 * k) k := by
    have hdisj : (Finset.range (3 * r) : Set Nat).PairwiseDisjoint (fun j => bucket (j + r)) :=
      fun j₁ _ j₂ _ hne =>
        Finset.disjoint_filter.mpr fun A _ h1 h2 => hne (by omega)
    rw [← Finset.card_biUnion hdisj]
    have hsub : (Finset.range (3 * r)).biUnion (fun j => bucket (j + r)) ⊆ W.powersetCard k :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hW] at hcard_le
    simpa only [show 8 * (12 * r) = 2 * k by dsimp only [k]; omega] using hcard_le
  have h2k : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) k := by
    have h1 : (2 * k - 1).succ = 2 * k := by dsimp only [k]; omega
    have h2 : (k - 1).succ = k := by dsimp only [k]; omega
    have hsym : Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
      have hch := Nat.choose_symm (show k - 1 ≤ 2 * k - 1 by dsimp only [k]; omega)
      have hsub : 2 * k - 1 - (k - 1) = k := by dsimp only [k]; omega
      rw [hsub] at hch
      exact hch.symm
    have hchoose := Nat.choose_succ_succ (2 * k - 1) (k - 1)
    rw [h1, h2, hsym] at hchoose
    omega
  rw [hsmall_eq, Finset.mul_sum, ← h2k]
  calc ∑ j ∈ Finset.range (3 * r), 2 ^ r * (bucket j).card
      ≤ ∑ j ∈ Finset.range (3 * r), (bucket (j + r)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        dsimp only [bucket]
        rw [card_inter_eq_choose W M hMW k j (by dsimp only [k]; omega),
          card_inter_eq_choose W M hMW k (j + r) (by dsimp only [k]; omega), hM, hWM]
        exact hypergeom_shift_r j hjlt r (Nat.le_refl r)
    _ ≤ Nat.choose (2 * k) k := hshift_sum

/-- Universe size `192 * r - 1` for Razborov's hard distribution on `DISJ`. -/
abbrev razU (r : Nat) : Nat := 192 * r - 1

/-- Subset size `k = 48 * r` for Razborov's hard distribution on `DISJ`. -/
abbrev razK (r : Nat) : Nat := 48 * r

/-- Set of all `(W, i)` pairs with `|W| = 2k` and `i ∈ W` in `Fin (192r - 1)`. -/
private def razTSet (r : Nat) : Finset (Finset (Fin (razU r)) × Fin (razU r)) :=
  (Finset.univ : Finset (Finset (Fin (razU r)) × Fin (razU r))).filter fun p =>
    p.1.card = 2 * razK r ∧ p.2 ∈ p.1

/-- Swap involution `(W, i) ↦ (insert i Wᶜ, i)` on `razTSet r`. -/
private def razSwap (r : Nat) (p : Finset (Fin (razU r)) × Fin (razU r)) :
    Finset (Fin (razU r)) × Fin (razU r) :=
  (insert p.2 p.1ᶜ, p.2)

private theorem razSwap_mem {r : Nat} (hr : 1 ≤ r) {p : Finset (Fin (razU r)) × Fin (razU r)}
    (hp : p ∈ razTSet r) : razSwap r p ∈ razTSet r := by
  obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _⟩
  have hnot : p.2 ∉ p.1ᶜ := by simpa using hi
  dsimp only [razSwap]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_compl, Fintype.card_fin, hW]
  dsimp only [razU, razK]; omega

private theorem razSwap_invol {r : Nat} {p : Finset (Fin (razU r)) × Fin (razU r)}
    (hp : p ∈ razTSet r) : razSwap r (razSwap r p) = p := by
  obtain ⟨_, hi⟩ := (Finset.mem_filter.mp hp).2
  ext1
  · dsimp only [razSwap]
    ext x
    simp only [Finset.mem_insert, Finset.mem_compl]
    by_cases hx : x = p.2
    · subst hx; simp [hi]
    · simp [hx]
  · rfl

private theorem razSwap_compl_eq_erase {r : Nat} {p : Finset (Fin (razU r)) × Fin (razU r)}
    (_hp : p ∈ razTSet r) : (razSwap r p).1ᶜ = p.1.erase p.2 := by
  ext x
  simp only [razSwap, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or, not_not]

private theorem razSwap_erase_eq_compl {r : Nat} {p : Finset (Fin (razU r)) × Fin (razU r)}
    (hp : p ∈ razTSet r) : (razSwap r p).1.erase (razSwap r p).2 = p.1ᶜ := by
  obtain ⟨_, hi⟩ := (Finset.mem_filter.mp hp).2
  have hnot : p.2 ∉ p.1ᶜ := by simpa using hi
  exact Finset.erase_insert hnot

/-- Indicator count of `k`-subsets of `W` accepted by predicate `PA`. -/
private def cntW (r : Nat) (PA : Finset (Fin (razU r)) → Bool) (W : Finset (Fin (razU r))) : Nat :=
  ((W.powersetCard (razK r)).filter fun A => PA A = true).card

/-- Indicator count of `k`-subsets of `W.erase i` accepted by `PA`. -/
private def cnt0 (r : Nat) (PA : Finset (Fin (razU r)) → Bool)
    (W : Finset (Fin (razU r))) (i : Fin (razU r)) : Nat :=
  (((W.erase i).powersetCard (razK r)).filter fun A => PA A = true).card

/-- Indicator count of `k`-subsets of `W` containing `i` accepted by `PA`. -/
private def cnt1 (r : Nat) (PA : Finset (Fin (razU r)) → Bool)
    (W : Finset (Fin (razU r))) (i : Fin (razU r)) : Nat :=
  ((W.powersetCard (razK r)).filter fun A => i ∈ A ∧ PA A = true).card

private theorem cnt0_add_cnt1 (r : Nat) (PA : Finset (Fin (razU r)) → Bool)
    (W : Finset (Fin (razU r))) (i : Fin (razU r)) :
    cnt0 r PA W i + cnt1 r PA W i = cntW r PA W := by
  dsimp only [cnt0, cnt1, cntW]
  have h0eq : ((W.erase i).powersetCard (razK r)).filter (fun A => PA A = true) =
      (W.powersetCard (razK r)).filter (fun A => i ∉ A ∧ PA A = true) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [h0eq]
  have hdisj : Disjoint
      ((W.powersetCard (razK r)).filter fun A => i ∉ A ∧ PA A = true)
      ((W.powersetCard (razK r)).filter fun A => i ∈ A ∧ PA A = true) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext A
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private theorem sum_cnt0_over_W {r : Nat} (PA : Finset (Fin (razU r)) → Bool)
    (W : Finset (Fin (razU r))) (hW : W.card = 2 * razK r) :
    ∑ i ∈ W, cnt0 r PA W i = razK r * cntW r PA W := by
  have h0eq : ∀ i ∈ W, cnt0 r PA W i =
      ((W.powersetCard (razK r)).filter fun A => PA A = true ∧ i ∉ A).card := by
    intro i _
    dsimp only [cnt0]
    congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h0eq]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  dsimp only [cntW]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hAW, hAk⟩ := Finset.mem_powersetCard.mp hA
  by_cases hPA : PA A = true
  · simp only [hPA, true_and, ↓reduceIte, Nat.mul_one]
    have hfilt : (∑ i ∈ W, if i ∉ A then (1 : Nat) else 0) = (W \ A).card := by
      rw [← Finset.card_filter]
      congr 1; ext i; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff_of_subset hAW, hW, hAk]
    omega
  · simp [hPA]

/-- Key hypergeometric sparsity lemma for Razborov corruption: if `W` has `|W| = 2k` and
`2 ^ r * cntW r PA W > 4 * C(2k - 1, k)`, then fewer than `12 * r` elements `i ∈ W` satisfy
`8 * cnt1 r PA W i < cntW r PA W`. -/
private theorem bad_elements_lt_m {r : Nat} (hr : 1 ≤ r) (PA : Finset (Fin (razU r)) → Bool)
    (W : Finset (Fin (razU r))) (hW : W.card = 2 * razK r)
    (hnonsparse : 4 * Nat.choose (2 * razK r - 1) (razK r) < 2 ^ r * cntW r PA W) :
    (W.filter fun i => 8 * cnt1 r PA W i < cntW r PA W).card < 12 * r := by
  by_contra hge
  have hle : 12 * r ≤ (W.filter fun i => 8 * cnt1 r PA W i < cntW r PA W).card := by omega
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hle
  have hMW : M ⊆ W := hMsub.trans (Finset.filter_subset _ _)
  have hMpos : 0 < M.card := by omega
  have hsum_lt : 8 * ∑ i ∈ M, cnt1 r PA W i < 12 * r * cntW r PA W := by
    rw [Finset.mul_sum]
    have hne : M.Nonempty := Finset.card_pos.mp hMpos
    calc ∑ i ∈ M, 8 * cnt1 r PA W i
        < ∑ _i ∈ M, cntW r PA W := Finset.sum_lt_sum_of_nonempty hne fun i hi =>
            (Finset.mem_filter.mp (hMsub hi)).2
      _ = 12 * r * cntW r PA W := by rw [Finset.sum_const, hMcard, smul_eq_mul]
  have hswap : ∑ i ∈ M, cnt1 r PA W i =
      ∑ A ∈ (W.powersetCard (razK r)).filter (fun A => PA A = true), (A ∩ M).card := by
    dsimp only [cnt1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hPA : PA A = true
    · simp only [hPA, and_true, ↓reduceIte]
      rw [← Finset.card_filter]
      congr 1; ext i; simp [Finset.mem_inter, and_comm]
    · simp [hPA]
  let Acc := (W.powersetCard (razK r)).filter fun A => PA A = true
  let Big := Acc.filter fun A => 3 * r ≤ (A ∩ M).card
  let Small := (W.powersetCard (razK r)).filter fun A => (A ∩ M).card < 3 * r
  have hbig_le : 2 * (12 * r) * Big.card ≤ 8 * ∑ i ∈ M, cnt1 r PA W i := by
    rw [hswap]
    calc 2 * (12 * r) * Big.card = ∑ _A ∈ Big, 8 * (3 * r) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ A ∈ Big, 8 * (A ∩ M).card :=
            Finset.sum_le_sum fun A hA => Nat.mul_le_mul_left 8 (Finset.mem_filter.mp hA).2
      _ = 8 * ∑ A ∈ Big, (A ∩ M).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * ∑ A ∈ Acc, (A ∩ M).card :=
            Nat.mul_le_mul_left 8 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have h2big_lt : 2 * Big.card < cntW r PA W := by
    have : 12 * r * (2 * Big.card) < 12 * r * cntW r PA W := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hcov : cntW r PA W ≤ Big.card + Small.card := by
    have hsub : Acc ⊆ Big ∪ Small := fun A hA => by
      by_cases h3 : 3 * r ≤ (A ∩ M).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h3⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, by omega⟩)
    exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hlt2small : cntW r PA W < 2 * Small.card := by omega
  have htail : 2 ^ r * Small.card ≤ 2 * Nat.choose (2 * razK r - 1) (razK r) := by
    have h0 := card_small_inter_le hr W M hMW (by rw [hW]; dsimp only [razK]; omega) hMcard
    have hk : 4 * (12 * r) = razK r := by dsimp only [razK]; omega
    simpa only [hk] using h0
  have hmul_lt : 2 ^ r * cntW r PA W < 2 ^ r * (2 * Small.card) :=
    Nat.mul_lt_mul_of_pos_left hlt2small (Nat.pow_pos (by decide : 0 < 2))
  have h2small_le : 2 ^ r * (2 * Small.card) ≤ 4 * Nat.choose (2 * razK r - 1) (razK r) := by
    have heq : 2 ^ r * (2 * Small.card) = 2 * (2 ^ r * Small.card) := by ring
    rw [heq]
    have h4 : 4 * Nat.choose (2 * razK r - 1) (razK r) =
        2 * (2 * Nat.choose (2 * razK r - 1) (razK r)) := by ring
    rw [h4]
    exact Nat.mul_le_mul_left 2 htail
  omega

/-- Balanced-triple weighted count `W₀(R) = ∑_{(W, i) ∈ TSet} a₀(W, i) · b₀(W)` of disjoint pairs
in rectangle `R = (PA, PB)`. -/
private def razW0 (r : Nat) (PA PB : Finset (Fin (razU r)) → Bool) : Nat :=
  ∑ p ∈ razTSet r, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ

/-- Wait: on `Wᶜ` (`|Wᶜ| = 2k - 1`), `cntW r PB p.1ᶜ` is literally `|{B ⊆ Wᶜ | |B| = k ∧ PB B}|`!
Symmetrically define `razW1(R) = ∑_{(W, i) ∈ TSet} a₁(W, i) · b₁(W, i)`. -/
private def razW1 (r : Nat) (PA PB : Finset (Fin (razU r)) → Bool) : Nat :=
  ∑ p ∈ razTSet r, cnt1 r PA p.1 p.2 * cnt1 r PB (razSwap r p).1 (razSwap r p).2

/-- Total normalization weight `|razTSet r| * C(2k - 1, k) ^ 2`. -/
private def razTotalW (r : Nat) : Nat :=
  (razTSet r).card * (Nat.choose (2 * razK r - 1) (razK r)) ^ 2

/-- **Core Pure-`Nat` Razborov (1992) Corruption Inequality (`razborov_tset_corruption`):**
For every `r ≥ 1` and every combinatorial rectangle `(PA, PB)` on `k`-subsets of `Fin (192r - 1)`:
`2 ^ r * razW0 r PA PB ≤ 128 * 2 ^ r * razW1 r PA PB + 16 * razTotalW r`. -/
private theorem razborov_tset_corruption {r : Nat} (hr : 1 ≤ r)
    (PA PB : Finset (Fin (razU r)) → Bool) :
    2 ^ r * razW0 r PA PB ≤ 128 * 2 ^ r * razW1 r PA PB + 16 * razTotalW r := by
  let C := Nat.choose (2 * razK r - 1) (razK r)
  let T := razTSet r
  have hcnt0_le : ∀ p ∈ T, cnt0 r PA p.1 p.2 ≤ C := by
    intro p hp
    have hW := (Finset.mem_filter.mp hp).2.1
    have hi := (Finset.mem_filter.mp hp).2.2
    have hle := Finset.card_filter_le ((p.1.erase p.2).powersetCard (razK r)) (fun A => PA A = true)
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW] at hle
    exact hle
  have hcntB0_le : ∀ p ∈ T, cntW r PB p.1ᶜ ≤ C := by
    intro p hp
    have hW := (Finset.mem_filter.mp hp).2.1
    have hle := Finset.card_filter_le (p.1ᶜ.powersetCard (razK r)) (fun B => PB B = true)
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW] at hle
    have heq : razU r - 2 * razK r = 2 * razK r - 1 := by dsimp only [razU, razK]; omega
    rwa [heq] at hle
  -- Bound the A-bad contribution to `razW0` by `(1 / 4) * razW0`.
  let isAbad : Finset (Fin (razU r)) × Fin (razU r) → Prop := fun p =>
    4 * C < 2 ^ r * cntW r PA p.1 ∧ 8 * cnt1 r PA p.1 p.2 < cntW r PA p.1
  have hAbad_bound : 4 * ∑ p ∈ T.filter isAbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ ≤
      razW0 r PA PB := by
    let Wset := (Finset.univ : Finset (Finset (Fin (razU r)))).filter fun W =>
      W.card = 2 * razK r
    have hT_eq : ∀ f : Finset (Fin (razU r)) × Fin (razU r) → Nat,
        ∑ p ∈ T, f p = ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) := by
      intro f
      have hsig : ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) =
          ∑ x ∈ Wset.sigma (fun W => W), f (x.1, x.2) :=
        Finset.sum_sigma' Wset (fun W => W) (fun W i => f (W, i))
      rw [hsig]
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, hi⟩
      · intro p₁ _ p₂ _ hEq
        cases p₁; cases p₂; simp at hEq; exact Prod.ext hEq.1 hEq.2
      · rintro ⟨W, i⟩ hWi
        obtain ⟨hW, hi⟩ := Finset.mem_sigma.mp hWi
        exact ⟨(W, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2, hi⟩,
          rfl⟩
      · intro _ _; rfl
    have hfilt_eq : ∑ p ∈ T.filter isAbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ =
        ∑ p ∈ T, if isAbad p then cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ else 0 :=
      Finset.sum_filter _ _
    rw [hfilt_eq, hT_eq, razW0, hT_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hWcard : W.card = 2 * razK r := (Finset.mem_filter.mp hW).2
    have hsum_all : ∑ i ∈ W, cnt0 r PA W i * cntW r PB Wᶜ =
        razK r * cntW r PA W * cntW r PB Wᶜ := by
      rw [← Finset.sum_mul, sum_cnt0_over_W PA W hWcard]
    rw [hsum_all]
    by_cases hns : 4 * C < 2 ^ r * cntW r PA W
    · have hbad_lt := bad_elements_lt_m hr PA W hWcard hns
      calc 4 * ∑ i ∈ W, (if isAbad (W, i) then cnt0 r PA W i * cntW r PB Wᶜ else 0)
          ≤ 4 * ∑ i ∈ W.filter (fun i => 8 * cnt1 r PA W i < cntW r PA W),
              cntW r PA W * cntW r PB Wᶜ := by
            rw [← Finset.sum_filter]
            refine Nat.mul_le_mul_left 4 ?_
            have hsub : W.filter (fun i => isAbad (W, i)) ⊆
                W.filter (fun i => 8 * cnt1 r PA W i < cntW r PA W) := fun i hi => by
              obtain ⟨hiW, _, hlt⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr ⟨hiW, hlt⟩
            calc ∑ i ∈ W.filter (fun i => isAbad (W, i)), cnt0 r PA W i * cntW r PB Wᶜ
                ≤ ∑ i ∈ W.filter (fun i => isAbad (W, i)), cntW r PA W * cntW r PB Wᶜ :=
                  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
                    (by have := cnt0_add_cnt1 r PA W i; omega)
              _ ≤ _ := Finset.sum_le_sum_of_subset hsub
        _ = 4 * ((W.filter fun i => 8 * cnt1 r PA W i < cntW r PA W).card *
              (cntW r PA W * cntW r PB Wᶜ)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * ((12 * r) * (cntW r PA W * cntW r PB Wᶜ)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_of_lt hbad_lt))
        _ = razK r * cntW r PA W * cntW r PB Wᶜ := by dsimp only [razK]; ring
    · have hzero : ∑ i ∈ W, (if isAbad (W, i) then cnt0 r PA W i * cntW r PB Wᶜ else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : ¬ isAbad (W, i) := fun h => hns h.1
          simp [this]
      rw [hzero, Nat.mul_zero]; exact Nat.zero_le _
  -- Symmetrically bound the B-bad contribution via the `razSwap` involution!
  let isBbad : Finset (Fin (razU r)) × Fin (razU r) → Prop := fun p =>
    4 * C < 2 ^ r * cntW r PB (razSwap r p).1 ∧
    8 * cnt1 r PB (razSwap r p).1 (razSwap r p).2 < cntW r PB (razSwap r p).1
  have hswap_w0 : razW0 r PB PA = razW0 r PA PB := by
    dsimp only [razW0]
    refine Finset.sum_bij (fun p _ => razSwap r p) ?_ ?_ ?_ ?_
    · intro p hp; exact razSwap_mem hr hp
    · intro p₁ hp₁ p₂ hp₂ hEq
      have := congrArg (razSwap r) hEq
      rwa [razSwap_invol hp₁, razSwap_invol hp₂] at this
    · intro q hq; exact ⟨razSwap r q, razSwap_mem hr hq, razSwap_invol hq⟩
    · intro p hp
      have h1 : cnt0 r PA (razSwap r p).1 (razSwap r p).2 = cntW r PA p.1ᶜ := by
        dsimp only [cnt0, cntW]; rw [razSwap_erase_eq_compl hp]
      have h2 : cntW r PB (razSwap r p).1ᶜ = cnt0 r PB p.1 p.2 := by
        dsimp only [cnt0, cntW]; rw [razSwap_compl_eq_erase hp]
      rw [h1, h2, Nat.mul_comm]
  have hBbad_bound : 4 * ∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ ≤
      razW0 r PA PB := by
    have hBA : 4 * ∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ ≤
        razW0 r PB PA := by
      -- Apply the exact same `hAbad_bound` argument with `(PB, PA)` swapped.
      let isAbadB : Finset (Fin (razU r)) × Fin (razU r) → Prop := fun q =>
        4 * C < 2 ^ r * cntW r PB q.1 ∧ 8 * cnt1 r PB q.1 q.2 < cntW r PB q.1
      have hbij : ∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ =
          ∑ q ∈ T.filter isAbadB, cnt0 r PB q.1 q.2 * cntW r PA q.1ᶜ := by
        refine Finset.sum_bij (fun p _ => razSwap r p) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpT, hbad⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨razSwap_mem hr hpT, hbad⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          have := congrArg (razSwap r) hEq
          rwa [razSwap_invol (Finset.mem_filter.mp hp₁).1,
            razSwap_invol (Finset.mem_filter.mp hp₂).1] at this
        · intro q hq
          obtain ⟨hqT, hqbad⟩ := Finset.mem_filter.mp hq
          refine ⟨razSwap r q, Finset.mem_filter.mpr ⟨razSwap_mem hr hqT, ?_⟩, razSwap_invol hqT⟩
          dsimp only [isBbad]
          rwa [razSwap_invol hqT]
        · intro p hp
          have hpT := (Finset.mem_filter.mp hp).1
          have h1 : cnt0 r PB (razSwap r p).1 (razSwap r p).2 = cntW r PB p.1ᶜ := by
            dsimp only [cnt0, cntW]; rw [razSwap_erase_eq_compl hpT]
          have h2 : cntW r PA (razSwap r p).1ᶜ = cnt0 r PA p.1 p.2 := by
            dsimp only [cnt0, cntW]; rw [razSwap_compl_eq_erase hpT]
          rw [h1, h2, Nat.mul_comm]
      have hboundB : 4 * ∑ q ∈ T.filter isAbadB, cnt0 r PB q.1 q.2 * cntW r PA q.1ᶜ ≤
          razW0 r PB PA := by
        let Wset := (Finset.univ : Finset (Finset (Fin (razU r)))).filter fun W =>
          W.card = 2 * razK r
        have hT_eq : ∀ f : Finset (Fin (razU r)) × Fin (razU r) → Nat,
            ∑ q ∈ T, f q = ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) := by
          intro f
          have hsig : ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) =
              ∑ x ∈ Wset.sigma (fun W => W), f (x.1, x.2) :=
            Finset.sum_sigma' Wset (fun W => W) (fun W i => f (W, i))
          rw [hsig]
          refine Finset.sum_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hq).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, hi⟩
          · intro q₁ _ q₂ _ hEq
            cases q₁; cases q₂; simp at hEq; exact Prod.ext hEq.1 hEq.2
          · rintro ⟨W, i⟩ hWi
            obtain ⟨hW, hi⟩ := Finset.mem_sigma.mp hWi
            exact ⟨(W, i), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2, hi⟩, rfl⟩
          · intro _ _; rfl
        rw [Finset.sum_filter, hT_eq, razW0, hT_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun W hW => ?_
        have hWcard : W.card = 2 * razK r := (Finset.mem_filter.mp hW).2
        have hsum_all : ∑ i ∈ W, cnt0 r PB W i * cntW r PA Wᶜ =
            razK r * cntW r PB W * cntW r PA Wᶜ := by
          rw [← Finset.sum_mul, sum_cnt0_over_W PB W hWcard]
        rw [hsum_all]
        by_cases hns : 4 * C < 2 ^ r * cntW r PB W
        · have hbad_lt := bad_elements_lt_m hr PB W hWcard hns
          calc 4 * ∑ i ∈ W, (if isAbadB (W, i) then cnt0 r PB W i * cntW r PA Wᶜ else 0)
              ≤ 4 * ∑ i ∈ W.filter (fun i => 8 * cnt1 r PB W i < cntW r PB W),
                  cntW r PB W * cntW r PA Wᶜ := by
                rw [← Finset.sum_filter]
                refine Nat.mul_le_mul_left 4 ?_
                have hsub : W.filter (fun i => isAbadB (W, i)) ⊆
                    W.filter (fun i => 8 * cnt1 r PB W i < cntW r PB W) := fun i hi => by
                  obtain ⟨hiW, _, hlt⟩ := Finset.mem_filter.mp hi
                  exact Finset.mem_filter.mpr ⟨hiW, hlt⟩
                calc ∑ i ∈ W.filter (fun i => isAbadB (W, i)), cnt0 r PB W i * cntW r PA Wᶜ
                    ≤ ∑ i ∈ W.filter (fun i => isAbadB (W, i)), cntW r PB W * cntW r PA Wᶜ :=
                      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
                        (by have := cnt0_add_cnt1 r PB W i; omega)
                  _ ≤ _ := Finset.sum_le_sum_of_subset hsub
            _ = 4 * ((W.filter fun i => 8 * cnt1 r PB W i < cntW r PB W).card *
                  (cntW r PB W * cntW r PA Wᶜ)) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 4 * ((12 * r) * (cntW r PB W * cntW r PA Wᶜ)) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_of_lt hbad_lt))
            _ = razK r * cntW r PB W * cntW r PA Wᶜ := by dsimp only [razK]; ring
        · have hzero : ∑ i ∈ W, (if isAbadB (W, i) then cnt0 r PB W i * cntW r PA Wᶜ else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have : ¬ isAbadB (W, i) := fun h => hns h.1
              simp [this]
          rw [hzero, Nat.mul_zero]; exact Nat.zero_le _
      rw [hbij]; exact hboundB
    rwa [hswap_w0] at hBA
  -- Pointwise split for every `p ∈ T`: A-bad, B-bad, A-sparse, B-sparse, or Good.
  have hpoint : ∀ p ∈ T,
      2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) ≤
        (if isAbad p then 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) else 0) +
        (if isBbad p then 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) else 0) +
        64 * (2 ^ r * (cnt1 r PA p.1 p.2 * cnt1 r PB (razSwap r p).1 (razSwap r p).2)) +
        8 * C ^ 2 := by
    intro p hp
    by_cases hA : isAbad p
    · simp only [hA, ↓reduceIte]; omega
    · by_cases hB : isBbad p
      · simp only [hB, ↓reduceIte]; omega
      · by_cases hAs : 2 ^ r * cntW r PA p.1 ≤ 4 * C
        · have h0le : cnt0 r PA p.1 p.2 ≤ cntW r PA p.1 := by
            have := cnt0_add_cnt1 r PA p.1 p.2; omega
          have hble : cntW r PB p.1ᶜ ≤ C := hcntB0_le p hp
          have hbound : 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) ≤ 4 * C ^ 2 := by
            calc 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ)
                = (2 ^ r * cnt0 r PA p.1 p.2) * cntW r PB p.1ᶜ := by ring
              _ ≤ (2 ^ r * cntW r PA p.1) * C :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ h0le) hble
              _ ≤ (4 * C) * C := Nat.mul_le_mul_right C hAs
              _ = 4 * C ^ 2 := by ring
          omega
        · by_cases hBs : 2 ^ r * cntW r PB (razSwap r p).1 ≤ 4 * C
          · have hble : cntW r PB p.1ᶜ ≤ cntW r PB (razSwap r p).1 := by
              have h1 : cnt0 r PB (razSwap r p).1 (razSwap r p).2 = cntW r PB p.1ᶜ := by
                dsimp only [cnt0, cntW]; rw [razSwap_erase_eq_compl hp]
              have h2 := cnt0_add_cnt1 r PB (razSwap r p).1 (razSwap r p).2
              omega
            have hale : cnt0 r PA p.1 p.2 ≤ C := hcnt0_le p hp
            have hbound : 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) ≤ 4 * C ^ 2 := by
              calc 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ)
                  = cnt0 r PA p.1 p.2 * (2 ^ r * cntW r PB p.1ᶜ) := by ring
                _ ≤ C * (2 ^ r * cntW r PB (razSwap r p).1) :=
                    Nat.mul_le_mul hale (Nat.mul_le_mul_left _ hble)
                _ ≤ C * (4 * C) := Nat.mul_le_mul_left C hBs
                _ = 4 * C ^ 2 := by ring
            omega
          · -- Good pair: both `aW ≤ 8 * a1` and `bW ≤ 8 * b1`.
            have haGood : cntW r PA p.1 ≤ 8 * cnt1 r PA p.1 p.2 := by
              by_contra hlt; exact hA ⟨by omega, by omega⟩
            have hbGood : cntW r PB (razSwap r p).1 ≤
                8 * cnt1 r PB (razSwap r p).1 (razSwap r p).2 := by
              by_contra hlt; exact hB ⟨by omega, by omega⟩
            have h0a : cnt0 r PA p.1 p.2 ≤ 8 * cnt1 r PA p.1 p.2 := by
              have := cnt0_add_cnt1 r PA p.1 p.2; omega
            have h0b : cntW r PB p.1ᶜ ≤ 8 * cnt1 r PB (razSwap r p).1 (razSwap r p).2 := by
              have h1 : cnt0 r PB (razSwap r p).1 (razSwap r p).2 = cntW r PB p.1ᶜ := by
                dsimp only [cnt0, cntW]; rw [razSwap_erase_eq_compl hp]
              have h2 := cnt0_add_cnt1 r PB (razSwap r p).1 (razSwap r p).2
              omega
            have hmul := Nat.mul_le_mul h0a h0b
            have hmul64 : cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ ≤
                64 * (cnt1 r PA p.1 p.2 * cnt1 r PB (razSwap r p).1 (razSwap r p).2) := by
              calc _ ≤ (8 * cnt1 r PA p.1 p.2) *
                    (8 * cnt1 r PB (razSwap r p).1 (razSwap r p).2) := hmul
                _ = 64 * (cnt1 r PA p.1 p.2 *
                    cnt1 r PB (razSwap r p).1 (razSwap r p).2) := by ring
            have hmul2 := Nat.mul_le_mul_left (2 ^ r) hmul64
            have heq : 2 ^ r * (64 * (cnt1 r PA p.1 p.2 *
                cnt1 r PB (razSwap r p).1 (razSwap r p).2)) =
                64 * (2 ^ r * (cnt1 r PA p.1 p.2 *
                cnt1 r PB (razSwap r p).1 (razSwap r p).2)) := by ring
            omega
  have hsum_all : 2 ^ r * razW0 r PA PB ≤
      2 ^ r * (∑ p ∈ T.filter isAbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) +
      2 ^ r * (∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) +
      64 * (2 ^ r * razW1 r PA PB) + 8 * razTotalW r := by
    dsimp only [razW0, razW1, razTotalW]
    rw [Finset.mul_sum]
    calc ∑ p ∈ T, 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ)
        ≤ ∑ p ∈ T,
            ((if isAbad p then 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) else 0) +
             (if isBbad p then 2 ^ r * (cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) else 0) +
             64 * (2 ^ r * (cnt1 r PA p.1 p.2 * cnt1 r PB (razSwap r p).1 (razSwap r p).2)) +
             8 * C ^ 2) := Finset.sum_le_sum hpoint
      _ = 2 ^ r * (∑ p ∈ T.filter isAbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) +
          2 ^ r * (∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) +
          64 * (2 ^ r * ∑ p ∈ T, cnt1 r PA p.1 p.2 * cnt1 r PB (razSwap r p).1 (razSwap r p).2) +
          8 * (T.card * C ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.sum_const, smul_eq_mul]
  have h4A : 4 * (2 ^ r * ∑ p ∈ T.filter isAbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) ≤
      2 ^ r * razW0 r PA PB := by
    have := Nat.mul_le_mul_left (2 ^ r) hAbad_bound; linarith
  have h4B : 4 * (2 ^ r * ∑ p ∈ T.filter isBbad, cnt0 r PA p.1 p.2 * cntW r PB p.1ᶜ) ≤
      2 ^ r * razW0 r PA PB := by
    have := Nat.mul_le_mul_left (2 ^ r) hBbad_bound; linarith
  have h128 : 128 * 2 ^ r * razW1 r PA PB = 2 * (64 * (2 ^ r * razW1 r PA PB)) := by ring
  omega

/-- Disjoint `k`-subset pairs `D₀` on `Fin (192r - 1)`. -/
private def razD0 (r : Nat) : Finset (Finset (Fin (razU r)) × Finset (Fin (razU r))) :=
  ((Finset.univ.powersetCard (razK r)) ×ˢ (Finset.univ.powersetCard (razK r))).filter fun p =>
    Disjoint p.1 p.2

/-- 1-intersecting `k`-subset pairs `D₁` on `Fin (192r - 1)`. -/
private def razD1 (r : Nat) : Finset (Finset (Fin (razU r)) × Finset (Fin (razU r))) :=
  ((Finset.univ.powersetCard (razK r)) ×ˢ (Finset.univ.powersetCard (razK r))).filter fun p =>
    (p.1 ∩ p.2).card = 1

/-- Convert a `Finset (Fin n)` to its indicator vector `Fin n → Bool`. -/
def finsetToVec {n : Nat} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

private theorem disjFn_finsetToVec_eq_true_iff {n : Nat} (A B : Finset (Fin n)) :
    disjFn n (finsetToVec A) (finsetToVec B) = true ↔ Disjoint A B := by
  dsimp only [disjFn, finsetToVec]
  rw [List.all_eq_true, Finset.disjoint_left]
  constructor
  · intro h i hiA hiB
    have := h i (List.mem_finRange i)
    simp [hiA, hiB] at this
  · intro h i _
    by_cases hiA : i ∈ A
    · have hiB : i ∉ B := h hiA
      simp [hiA, hiB]
    · simp [hiA]

private theorem razD0_double_count {r : Nat} (hr : 1 ≤ r)
    (P : Finset (Fin (razU r)) → Finset (Fin (razU r)) → Bool) :
    ∑ q ∈ razTSet r,
        ∑ A ∈ (q.1.erase q.2).powersetCard (razK r),
          ∑ B ∈ q.1ᶜ.powersetCard (razK r), (if P A B = true then (1 : Nat) else 0) =
      (razK r * Nat.choose (2 * razK r - 1) (razK r)) *
        ((razD0 r).filter fun ab => P ab.1 ab.2 = true).card := by
  -- Express both sides as the cardinality of the incidence set `{((W, i), (A, B)) | ...}`.
  let Inc := ((razTSet r) ×ˢ (razD0 r)).filter fun x =>
    P x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1.erase x.1.2 ∧ x.2.2 ⊆ x.1.1ᶜ
  have hlhs : ∑ q ∈ razTSet r,
      ∑ A ∈ (q.1.erase q.2).powersetCard (razK r),
        ∑ B ∈ q.1ᶜ.powersetCard (razK r), (if P A B = true then (1 : Nat) else 0) = Inc.card := by
    have hfib : ∀ q ∈ razTSet r,
        ∑ A ∈ (q.1.erase q.2).powersetCard (razK r),
          ∑ B ∈ q.1ᶜ.powersetCard (razK r), (if P A B = true then (1 : Nat) else 0) =
        ((razD0 r).filter fun ab => P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1.erase q.2 ∧ ab.2 ⊆ q.1ᶜ).card := by
      intro q hq
      rw [← Finset.sum_product']
      rw [← Finset.card_filter]
      congr 1; ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, razD0,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩, hP⟩
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB => by
          have hxW : x ∈ q.1 := (Finset.mem_erase.mp (hAsub hxA)).2
          exact (Finset.mem_compl.mp (hBsub hxB)) hxW
        exact ⟨⟨⟨hAcard, hBcard⟩, hdisj⟩, hP, hAsub, hBsub⟩
      · rintro ⟨⟨⟨hAcard, hBcard⟩, _⟩, hP, hAsub, hBsub⟩
        exact ⟨⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩, hP⟩
    rw [Finset.sum_congr rfl hfib]
    dsimp only [Inc]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
  have hrhs : Inc.card =
      (razK r * Nat.choose (2 * razK r - 1) (razK r)) *
        ((razD0 r).filter fun ab => P ab.1 ab.2 = true).card := by
    dsimp only [Inc]
    rw [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ ab ∈ razD0 r,
        (∑ q ∈ razTSet r,
          if P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1.erase q.2 ∧ ab.2 ⊆ q.1ᶜ then (1 : Nat) else 0) =
        if P ab.1 ab.2 = true then razK r * Nat.choose (2 * razK r - 1) (razK r) else 0 := by
      intro ⟨A, B⟩ hab
      obtain ⟨hAB, hdisj⟩ := Finset.mem_filter.mp hab
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      have hAc : A.card = razK r := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = razK r := (Finset.mem_powersetCard.mp hB).2
      by_cases hP : P A B = true
      · simp only [hP, true_and, ↓reduceIte]
        rw [← Finset.card_filter]
        let R := (A ∪ B)ᶜ
        have hRc : R.card = 2 * razK r - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hAc, hBc]
          dsimp only [razU, razK]; omega
        let Dom := (R.powersetCard (razK r)).sigma fun S => S
        have hDom : Dom.card = razK r * Nat.choose (2 * razK r - 1) (razK r) := by
          rw [Finset.card_sigma]
          have hconst : ∀ S ∈ R.powersetCard (razK r), S.card = razK r := fun S hS =>
            (Finset.mem_powersetCard.mp hS).2
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
            Finset.card_powersetCard, hRc, Nat.mul_comm]
        rw [← hDom]
        refine Finset.card_bij (fun q _ => ⟨q.1 \ A, q.2⟩) ?_ ?_ ?_
        · intro ⟨W, i⟩ hq
          obtain ⟨hqT, hAe, hBc'⟩ := Finset.mem_filter.mp hq
          obtain ⟨hW, hiW⟩ := (Finset.mem_filter.mp hqT).2
          obtain ⟨hAW, hiA⟩ := Finset.subset_erase.mp hAe
          have hdisjWB : Disjoint W B := Finset.disjoint_left.mpr fun x hxW hxB =>
            (Finset.mem_compl.mp (hBc' hxB)) hxW
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_sdiff.mpr ⟨hiW, hiA⟩⟩
          · intro x hx
            obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_compl.mpr fun hAB => by
              rcases Finset.mem_union.mp hAB with hxA' | hxB
              · exact hxA hxA'
              · exact Finset.disjoint_left.mp hdisjWB hxW hxB
          · rw [Finset.card_sdiff_of_subset hAW, hW, hAc]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          have hA1 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₁).2.1).1
          have hA2 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₂).2.1).1
          have h1 : q₁.1 \ A = q₂.1 \ A := congrArg Sigma.fst hEq
          have h2 : q₁.2 = q₂.2 := by
            have := eq_of_heq (Sigma.mk.inj hEq).2
            exact this
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [h1]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW h2
        · rintro ⟨S, i⟩ hSi
          obtain ⟨hSp, hiS⟩ := Finset.mem_sigma.mp hSi
          obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdisjSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_left _ hxA)
          have hdisjSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_right _ hxB)
          refine ⟨(S ∪ A, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.mem_union_left _ hiS⟩, ?_, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjSA, hSc, hAc]; omega
          · exact Finset.subset_erase.mpr ⟨Finset.subset_union_right,
              fun hiA => Finset.disjoint_left.mp hdisjSA hiS hiA⟩
          · intro x hxB
            exact Finset.mem_compl.mpr fun hxSA => by
              rcases Finset.mem_union.mp hxSA with hxS | hxA
              · exact Finset.disjoint_left.mp hdisjSB hxS hxB
              · exact Finset.disjoint_left.mp hdisj hxA hxB
          · ext1
            · exact Finset.union_sdiff_cancel_right hdisjSA
            · exact HEq.rfl
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  rw [hlhs, hrhs]

private theorem razD1_double_count {r : Nat} (hr : 1 ≤ r)
    (P : Finset (Fin (razU r)) → Finset (Fin (razU r)) → Bool) :
    ∑ q ∈ razTSet r,
        ∑ A ∈ (q.1.powersetCard (razK r)).filter (fun A => q.2 ∈ A),
          ∑ B ∈ ((razSwap r q).1.powersetCard (razK r)).filter (fun B => q.2 ∈ B),
            (if P A B = true then (1 : Nat) else 0) =
      (2 * Nat.choose (2 * razK r - 1) (razK r)) *
        ((razD1 r).filter fun ab => P ab.1 ab.2 = true).card := by
  let Inc := ((razTSet r) ×ˢ (razD1 r)).filter fun x =>
    P x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1 ∧ x.2.2 ⊆ (razSwap r x.1).1 ∧
    x.1.2 ∈ x.2.1 ∧ x.1.2 ∈ x.2.2
  have hlhs : ∑ q ∈ razTSet r,
      ∑ A ∈ (q.1.powersetCard (razK r)).filter (fun A => q.2 ∈ A),
        ∑ B ∈ ((razSwap r q).1.powersetCard (razK r)).filter (fun B => q.2 ∈ B),
          (if P A B = true then (1 : Nat) else 0) = Inc.card := by
    have hfib : ∀ q ∈ razTSet r,
        ∑ A ∈ (q.1.powersetCard (razK r)).filter (fun A => q.2 ∈ A),
          ∑ B ∈ ((razSwap r q).1.powersetCard (razK r)).filter (fun B => q.2 ∈ B),
            (if P A B = true then (1 : Nat) else 0) =
        ((razD1 r).filter fun ab => P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1 ∧ ab.2 ⊆ (razSwap r q).1 ∧
          q.2 ∈ ab.1 ∧ q.2 ∈ ab.2).card := by
      intro q hq
      rw [← Finset.sum_product', ← Finset.card_filter]
      congr 1; ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, razD1,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨hAW, hAc⟩, hiA⟩, ⟨⟨hBW, hBc⟩, hiB⟩⟩, hP⟩
        have hinter : A ∩ B = {q.2} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, hxB⟩
            have hxW : x ∈ q.1 := hAW hxA
            have hxS : x ∈ insert q.2 q.1ᶜ := hBW hxB
            rcases Finset.mem_insert.mp hxS with rfl | hxC
            · rfl
            · exact absurd hxW (Finset.mem_compl.mp hxC)
          · rintro rfl; exact ⟨hiA, hiB⟩
        exact ⟨⟨⟨hAc, hBc⟩, by rw [hinter, Finset.card_singleton]⟩, hP, hAW, hBW, hiA, hiB⟩
      · rintro ⟨⟨⟨hAc, hBc⟩, _⟩, hP, hAW, hBW, hiA, hiB⟩
        exact ⟨⟨⟨⟨hAW, hAc⟩, hiA⟩, ⟨⟨hBW, hBc⟩, hiB⟩⟩, hP⟩
    rw [Finset.sum_congr rfl hfib]
    dsimp only [Inc]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
  have hrhs : Inc.card =
      (2 * Nat.choose (2 * razK r - 1) (razK r)) *
        ((razD1 r).filter fun ab => P ab.1 ab.2 = true).card := by
    dsimp only [Inc]
    rw [Finset.card_filter, Finset.sum_product_right]
    have h2k : Nat.choose (2 * razK r) (razK r) = 2 * Nat.choose (2 * razK r - 1) (razK r) := by
      have h1 : (2 * razK r - 1).succ = 2 * razK r := by dsimp only [razK]; omega
      have h2 : (razK r - 1).succ = razK r := by dsimp only [razK]; omega
      have hsym : Nat.choose (2 * razK r - 1) (razK r - 1) =
          Nat.choose (2 * razK r - 1) (razK r) := by
        have hch := Nat.choose_symm (show razK r - 1 ≤ 2 * razK r - 1 by dsimp only [razK]; omega)
        have hsub : 2 * razK r - 1 - (razK r - 1) = razK r := by dsimp only [razK]; omega
        rw [hsub] at hch
        exact hch.symm
      have hchoose := Nat.choose_succ_succ (2 * razK r - 1) (razK r - 1)
      rw [h1, h2, hsym] at hchoose
      omega
    have hfib : ∀ ab ∈ razD1 r,
        (∑ q ∈ razTSet r,
          if P ab.1 ab.2 = true ∧ ab.1 ⊆ q.1 ∧ ab.2 ⊆ (razSwap r q).1 ∧
            q.2 ∈ ab.1 ∧ q.2 ∈ ab.2 then (1 : Nat) else 0) =
        if P ab.1 ab.2 = true then 2 * Nat.choose (2 * razK r - 1) (razK r) else 0 := by
      intro ⟨A, B⟩ hab
      obtain ⟨hAB, hcard1⟩ := Finset.mem_filter.mp hab
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      have hAc : A.card = razK r := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = razK r := (Finset.mem_powersetCard.mp hB).2
      obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi0A : i0 ∈ A := (Finset.mem_inter.mp (by rw [hi0_eq]; exact Finset.mem_singleton_self i0)).1
      have hi0B : i0 ∈ B := (Finset.mem_inter.mp (by rw [hi0_eq]; exact Finset.mem_singleton_self i0)).2
      by_cases hP : P A B = true
      · simp only [hP, true_and, ↓reduceIte]
        rw [← Finset.card_filter, ← h2k]
        let R := (A ∪ B)ᶜ
        have hRc : R.card = 2 * razK r := by
          have hAB : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
            Finset.card_union_add_card_inter A B
          have hAB_le : (A ∪ B).card ≤ razU r := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
          dsimp only [R]
          rw [Finset.card_compl, Fintype.card_fin]
          dsimp only [razU, razK] at hAc hBc hAB_le hcard1 ⊢
          omega
        rw [← hRc, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun q _ => q.1 \ A) ?_ ?_ ?_
        · intro ⟨W, i⟩ hq
          obtain ⟨hqT, hAW, hBS, hiA, hiB⟩ := Finset.mem_filter.mp hq
          obtain ⟨hW, _⟩ := (Finset.mem_filter.mp hqT).2
          have hi_eq : i = i0 := by
            have : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨hiA, hiB⟩
            rw [hi0_eq] at this; exact Finset.mem_singleton.mp this
          subst hi_eq
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_compl.mpr fun hAB => by
              rcases Finset.mem_union.mp hAB with hxA' | hxB
              · exact hxA hxA'
              · have hxS := hBS hxB
                rcases Finset.mem_insert.mp hxS with rfl | hxC
                · exact hxA hi0A
                · exact (Finset.mem_compl.mp hxC) hxW
          · rw [Finset.card_sdiff_of_subset hAW, hW, hAc]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          obtain ⟨_, hA1, _, hi1A, hi1B⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨_, hA2, _, hi2A, hi2B⟩ := Finset.mem_filter.mp hq₂
          have hq1_i : q₁.2 = i0 := by
            have : q₁.2 ∈ A ∩ B := Finset.mem_inter.mpr ⟨hi1A, hi1B⟩
            rw [hi0_eq] at this; exact Finset.mem_singleton.mp this
          have hq2_i : q₂.2 = i0 := by
            have : q₂.2 ∈ A ∩ B := Finset.mem_inter.mpr ⟨hi2A, hi2B⟩
            rw [hi0_eq] at this; exact Finset.mem_singleton.mp this
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [hEq]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW (hq1_i.trans hq2_i.symm)
        · intro S hSp
          obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdisjSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_left _ hxA)
          have hdisjSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_compl.mp (hSR hxS)) (Finset.mem_union_right _ hxB)
          refine ⟨(S ∪ A, i0), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.mem_union_right _ hi0A⟩, Finset.subset_union_right, ?_, hi0A, hi0B⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjSA, hSc, hAc]; omega
          · intro x hxB
            by_cases hxi : x = i0
            · subst hxi; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_compl.mpr fun hxSA => ?_)
              rcases Finset.mem_union.mp hxSA with hxS | hxA
              · exact Finset.disjoint_left.mp hdisjSB hxS hxB
              · have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                rw [hi0_eq] at hxAB; exact hxi (Finset.mem_singleton.mp hxAB)
          · exact Finset.union_sdiff_cancel_right hdisjSA
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  rw [hlhs, hrhs]

/-- **Razborov (1992) Rectangle Corruption Bound on `DISJ_{192r - 1}` (`razborov_disj_rect_corruption`):**
For every `r ≥ 1` and every rectangle `R` on `{0, 1}^{192r - 1} × {0, 1}^{192r - 1}`,
`2 ^ r * (k · C · |R ∩ D₀|) ≤ 128 · 2 ^ r * (2 · C · |R ∩ D₁|) + 16 · |TSet| · C²`,
where `k · C · |D₀| = 2 · C · |D₁| = |TSet| · C²`. -/
theorem razborov_disj_rect_corruption {r : Nat} (hr : 1 ≤ r)
    (R : BoolRect (Fin (razU r) → Bool) (Fin (razU r) → Bool)) :
    let C := Nat.choose (2 * razK r - 1) (razK r)
    2 ^ r * ((razK r * C) *
        ((razD0 r).filter fun ab => R.mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card) ≤
      128 * 2 ^ r * ((2 * C) *
        ((razD1 r).filter fun ab => R.mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card) +
      16 * ((razTSet r).card * C ^ 2) := by
  intro C
  let PA : Finset (Fin (razU r)) → Bool := fun A => R.A (finsetToVec A)
  let PB : Finset (Fin (razU r)) → Bool := fun B => R.B (finsetToVec B)
  have h0 : razW0 r PA PB = (razK r * C) *
      ((razD0 r).filter fun ab => R.mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card := by
    rw [← razD0_double_count hr (fun A B => R.mem (finsetToVec A) (finsetToVec B))]
    dsimp only [razW0, cnt0, cntW]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [PA, PB, BoolRect.mem]
    by_cases hA : R.A (finsetToVec A) = true <;> by_cases hB : R.B (finsetToVec B) = true <;>
      simp [hA, hB]
  have h1 : razW1 r PA PB = (2 * C) *
      ((razD1 r).filter fun ab => R.mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card := by
    rw [← razD1_double_count hr (fun A B => R.mem (finsetToVec A) (finsetToVec B))]
    dsimp only [razW1, cnt1]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hAeq : ((q.1.powersetCard (razK r)).filter fun A => q.2 ∈ A ∧ PA A = true).card =
        ∑ A ∈ (q.1.powersetCard (razK r)).filter (fun A => q.2 ∈ A),
          if PA A = true then (1 : Nat) else 0 := by
      rw [← Finset.card_filter]; congr 1; ext A; simp [and_assoc]
    have hBeq : (((razSwap r q).1.powersetCard (razK r)).filter
          fun B => (razSwap r q).2 ∈ B ∧ PB B = true).card =
        ∑ B ∈ ((razSwap r q).1.powersetCard (razK r)).filter (fun B => q.2 ∈ B),
          if PB B = true then (1 : Nat) else 0 := by
      rw [← Finset.card_filter]; congr 1; ext B
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      dsimp only [razSwap]
      tauto
    rw [hAeq, hBeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [PA, PB, BoolRect.mem]
    by_cases hA : R.A (finsetToVec A) = true <;> by_cases hB : R.B (finsetToVec B) = true <;>
      simp [hA, hB]
  have hcor := razborov_tset_corruption hr PA PB
  rwa [h0, h1] at hcor

/-- **Klauck (2003) / Razborov (1992) Unconditional `MA` Lower Bound for `DISJ` (`disj_ma_lb`):**
For every `r ≥ 1`, any Merlin–Arthur protocol computing `DISJ_{192r - 1}` with `m`-bit proof and
`c`-bit communication satisfies `r ≤ 12 * (m + 10) * c + m + 6` (yielding `MA(DISJ_n) = Ω(√n)`). -/
theorem disj_ma_lb {r m c : Nat} (hr : 1 ≤ r)
    (h : HasMACost (disjFn (192 * r - 1)) m c) :
    r ≤ 12 * (m + 10) * c + m + 6 := by
  classical
  let C := Nat.choose (2 * razK r - 1) (razK r)
  let TW := (razTSet r).card * C ^ 2
  -- Compute exact normalization identities `k · C · |D₀| = TW` and `2 · C · |D₁| = TW`.
  have hD0_tot : (razK r * C) * (razD0 r).card = TW := by
    have h := razD0_double_count hr (fun _ _ => true)
    simp only [↓reduceIte, Finset.filter_true] at h
    rw [← h]
    dsimp only [TW]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hq).2
    have hA : ((q.1.erase q.2).powersetCard (razK r)).card = C := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW]
    have hB : (q.1ᶜ.powersetCard (razK r)).card = C := by
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hW]
      have : razU r - 2 * razK r = 2 * razK r - 1 := by dsimp only [razU, razK]; omega
      rw [this]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, hA, hB, sq]
  have hD1_tot : (2 * C) * (razD1 r).card = TW := by
    have h := razD1_double_count hr (fun _ _ => true)
    simp only [↓reduceIte, Finset.filter_true] at h
    rw [← h]
    dsimp only [TW]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hW, hi⟩ := (Finset.mem_filter.mp hq).2
    have h2C : Nat.choose (2 * razK r) (razK r) = 2 * C := by
      have h1 : (2 * razK r - 1).succ = 2 * razK r := by dsimp only [razK]; omega
      have h2 : (razK r - 1).succ = razK r := by dsimp only [razK]; omega
      have hsym : Nat.choose (2 * razK r - 1) (razK r - 1) = C := by
        have hch := Nat.choose_symm (show razK r - 1 ≤ 2 * razK r - 1 by dsimp only [razK]; omega)
        have hsub : 2 * razK r - 1 - (razK r - 1) = razK r := by dsimp only [razK]; omega
        rw [hsub] at hch
        exact hch.symm
      have hchoose := Nat.choose_succ_succ (2 * razK r - 1) (razK r - 1)
      rw [h1, h2, hsym] at hchoose
      omega
    have hA : ((q.1.powersetCard (razK r)).filter fun A => q.2 ∈ A).card = C := by
      have hsum := cnt0_add_cnt1 r (fun _ => true) q.1 q.2
      have h0 : cnt0 r (fun _ => true) q.1 q.2 = C := by
        dsimp only [cnt0]
        simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW]
        rfl
      have hW' : cntW r (fun _ => true) q.1 = 2 * C := by
        dsimp only [cntW]
        simp only [Finset.filter_true, Finset.card_powersetCard, hW, h2C]
      have h1eq : cnt1 r (fun _ => true) q.1 q.2 =
          ((q.1.powersetCard (razK r)).filter fun A => q.2 ∈ A).card := by
        dsimp only [cnt1]; congr 1; ext A; simp
      omega
    have hB : (((razSwap r q).1.powersetCard (razK r)).filter fun B => q.2 ∈ B).card = C := by
      have hq' := razSwap_mem hr hq
      obtain ⟨hW', hi'⟩ := (Finset.mem_filter.mp hq').2
      have hi'' : q.2 ∈ (razSwap r q).1 := hi'
      have hsum := cnt0_add_cnt1 r (fun _ => true) (razSwap r q).1 q.2
      have h0 : cnt0 r (fun _ => true) (razSwap r q).1 q.2 = C := by
        dsimp only [cnt0]
        simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_erase_of_mem hi'', hW']
        rfl
      have hW'' : cntW r (fun _ => true) (razSwap r q).1 = 2 * C := by
        dsimp only [cntW]
        simp only [Finset.filter_true, Finset.card_powersetCard, hW', h2C]
      have h1eq : cnt1 r (fun _ => true) (razSwap r q).1 q.2 =
          (((razSwap r q).1.powersetCard (razK r)).filter fun B => q.2 ∈ B).card := by
        dsimp only [cnt1]; congr 1; ext B; simp
      omega
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, hA, hB, sq]
  have hTW_pos : 0 < TW := by
    have hCpos : 0 < C := Nat.choose_pos (by dsimp only [razK]; omega)
    have hTpos : 0 < (razTSet r).card := by
      have hle : 2 * razK r ≤ (Finset.univ : Finset (Fin (razU r))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; dsimp only [razU, razK]; omega
      obtain ⟨W, _, hWc⟩ := Finset.exists_subset_card_eq hle
      have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hWc]; dsimp only [razK]; omega)
      obtain ⟨i, hi⟩ := hWne
      exact Finset.card_pos.mpr ⟨(W, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWc, hi⟩⟩
    exact Nat.mul_pos hTpos (Nat.pow_pos hCpos)
  -- Amplify `HasMACost` to error `≤ 2 ^ -(m + 10)`.
  obtain ⟨R, hR, prot, hcost, htrue, hfalse⟩ := hasMA_amplify (m + 10) (by omega) h
  let c' : Nat := 12 * (m + 10) * c
  have hpick : ∀ ab ∈ razD0 r, ∃ w : Fin (2 ^ m),
      2 ^ (m + 10) * countFin (fun rIdx =>
        !(prot w rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) ≤ R := by
    intro ab hab
    have hdisj : Disjoint ab.1 ab.2 := (Finset.mem_filter.mp hab).2
    exact htrue (finsetToVec ab.1) (finsetToVec ab.2)
      ((disjFn_finsetToVec_eq_true_iff ab.1 ab.2).mpr hdisj)
  let gw : Finset (Fin (razU r)) × Finset (Fin (razU r)) → Fin (2 ^ m) := fun ab =>
    if hab : ab ∈ razD0 r then Classical.choose (hpick ab hab) else ⟨0, Nat.one_le_two_pow⟩
  let fiber : Fin (2 ^ m) → Finset (Finset (Fin (razU r)) × Finset (Fin (razU r))) := fun w =>
    (razD0 r).filter fun ab => gw ab = w
  have hsum_fib : ∑ w : Fin (2 ^ m), (fiber w).card = (razD0 r).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ m))) fiber :=
      fun w₁ _ w₂ _ hne =>
        Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨gw p, hp, rfl⟩⟩
  have hex_w : ∃ w : Fin (2 ^ m), (razD0 r).card ≤ 2 ^ m * (fiber w).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ w : Fin (2 ^ m), 2 ^ m * (fiber w).card < ∑ _w : Fin (2 ^ m), (razD0 r).card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hno w
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨wStar, hwStar⟩ := hex_w
  let G := fiber wStar
  let acc0 : Fin R → Nat := fun rIdx =>
    ((razD0 r).filter fun ab => (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2) = true).card
  let acc1 : Fin R → Nat := fun rIdx =>
    ((razD1 r).filter fun ab => (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2) = true).card
  let W0 : Fin R → Nat := fun rIdx => (razK r * C) * acc0 rIdx
  let W1 : Fin R → Nat := fun rIdx => (2 * C) * acc1 rIdx
  have hsum0 : (2 ^ (m + 10) - 1) * R * TW ≤ 2 ^ (2 * m + 10) * ∑ rIdx : Fin R, W0 rIdx := by
    have hG_acc : (2 ^ (m + 10) - 1) * R * G.card ≤ 2 ^ (m + 10) * ∑ rIdx : Fin R, acc0 rIdx := by
      have hswap : ∑ rIdx : Fin R, acc0 rIdx =
          ∑ ab ∈ razD0 r, countFin (fun rIdx =>
            (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) := by
        simp only [acc0, countFin, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      calc (2 ^ (m + 10) - 1) * R * G.card
          = ∑ _ab ∈ G, (2 ^ (m + 10) - 1) * R := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ ab ∈ G, 2 ^ (m + 10) * countFin (fun rIdx =>
              (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) := by
              refine Finset.sum_le_sum fun ab hab => ?_
              have hab0 : ab ∈ razD0 r := (Finset.mem_filter.mp hab).1
              have hgw : gw ab = wStar := (Finset.mem_filter.mp hab).2
              have hspec := Classical.choose_spec (hpick ab hab0)
              have hch : Classical.choose (hpick ab hab0) = wStar := by
                simpa only [gw, hab0, ↓reduceDIte] using hgw
              rw [hch] at hspec
              have hcomp := countFin_add_countFin_not (fun rIdx =>
                (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2))
              have hmul_comp : 2 ^ (m + 10) * countFin (fun rIdx =>
                    (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) +
                  2 ^ (m + 10) * countFin (fun rIdx =>
                    !(prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) =
                  2 ^ (m + 10) * R := by
                rw [← Nat.mul_add, hcomp]
              have hsub : (2 ^ (m + 10) - 1) * R + R = 2 ^ (m + 10) * R := by
                have h1 : 1 ≤ 2 ^ (m + 10) := Nat.one_le_two_pow
                have := Nat.sub_add_cancel h1
                calc (2 ^ (m + 10) - 1) * R + R = (2 ^ (m + 10) - 1 + 1) * R := by ring
                  _ = 2 ^ (m + 10) * R := by rw [this]
              omega
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc (2 ^ (m + 10) - 1) * R * TW
        = (2 ^ (m + 10) - 1) * R * ((razK r * C) * (razD0 r).card) := by rw [hD0_tot]
      _ ≤ (2 ^ (m + 10) - 1) * R * ((razK r * C) * (2 ^ m * G.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwStar)
      _ = 2 ^ m * (razK r * C) * ((2 ^ (m + 10) - 1) * R * G.card) := by ring
      _ ≤ 2 ^ m * (razK r * C) * (2 ^ (m + 10) * ∑ rIdx : Fin R, acc0 rIdx) :=
            Nat.mul_le_mul_left _ hG_acc
      _ = 2 ^ (2 * m + 10) * ∑ rIdx : Fin R, W0 rIdx := by
            dsimp only [W0]
            rw [← Finset.mul_sum, show 2 * m + 10 = m + (m + 10) by omega, Nat.pow_add]
            ring
  have hsum1 : 2 ^ (m + 10) * ∑ rIdx : Fin R, W1 rIdx ≤ R * TW := by
    have hacc1_le : 2 ^ (m + 10) * ∑ rIdx : Fin R, acc1 rIdx ≤ R * (razD1 r).card := by
      have hswap : ∑ rIdx : Fin R, acc1 rIdx =
          ∑ ab ∈ razD1 r, countFin (fun rIdx =>
            (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2)) := by
        simp only [acc1, countFin, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      calc ∑ ab ∈ razD1 r, 2 ^ (m + 10) * countFin (fun rIdx =>
              (prot wStar rIdx).eval (finsetToVec ab.1) (finsetToVec ab.2))
          ≤ ∑ _ab ∈ razD1 r, R := by
              refine Finset.sum_le_sum fun ab hab => ?_
              have hcard1 : (ab.1 ∩ ab.2).card = 1 := (Finset.mem_filter.mp hab).2
              have hnotd : ¬ Disjoint ab.1 ab.2 := fun hd => by
                rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hcard1; simp at hcard1
              have hdisj_f : disjFn (razU r) (finsetToVec ab.1) (finsetToVec ab.2) = false :=
                Bool.eq_false_iff.mpr fun ht =>
                  hnotd ((disjFn_finsetToVec_eq_true_iff ab.1 ab.2).mp ht)
              exact hfalse (finsetToVec ab.1) (finsetToVec ab.2) hdisj_f wStar
        _ = R * (razD1 r).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    dsimp only [W1]
    rw [← Finset.mul_sum, ← hD1_tot]
    calc 2 ^ (m + 10) * ((2 * C) * ∑ rIdx : Fin R, acc1 rIdx)
        = (2 * C) * (2 ^ (m + 10) * ∑ rIdx : Fin R, acc1 rIdx) := by ring
      _ ≤ (2 * C) * (R * (razD1 r).card) := Nat.mul_le_mul_left _ hacc1_le
      _ = R * ((2 * C) * (razD1 r).card) := by ring
  have hdiff_sum : R * TW + 2 ^ (m + 2) * (128 * ∑ rIdx : Fin R, W1 rIdx) ≤
      2 ^ (m + 2) * ∑ rIdx : Fin R, W0 rIdx := by
    have hmul1 : 2 ^ (2 * m + 10) * (128 * ∑ rIdx : Fin R, W1 rIdx) ≤
        128 * 2 ^ m * (R * TW) := by
      have heq : 2 ^ (2 * m + 10) * (128 * ∑ rIdx : Fin R, W1 rIdx) =
          128 * 2 ^ m * (2 ^ (m + 10) * ∑ rIdx : Fin R, W1 rIdx) := by
        rw [show 2 * m + 10 = m + (m + 10) by omega, Nat.pow_add]; ring
      rw [heq]; exact Nat.mul_le_mul_left _ hsum1
    have hcoef : 2 ^ (m + 8) + 128 * 2 ^ m ≤ 2 ^ (m + 10) - 1 := by
      have h8 : 2 ^ (m + 8) = 256 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
      have h10 : 2 ^ (m + 10) = 1024 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hmul_comb : 2 ^ (m + 8) * (R * TW + 2 ^ (m + 2) * (128 * ∑ rIdx : Fin R, W1 rIdx)) ≤
        2 ^ (m + 8) * (2 ^ (m + 2) * ∑ rIdx : Fin R, W0 rIdx) := by
      have h1 : 2 ^ (m + 8) * 2 ^ (m + 2) = 2 ^ (2 * m + 10) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc 2 ^ (m + 8) * (R * TW + 2 ^ (m + 2) * (128 * ∑ rIdx : Fin R, W1 rIdx))
          = 2 ^ (m + 8) * (R * TW) + 2 ^ (2 * m + 10) * (128 * ∑ rIdx : Fin R, W1 rIdx) := by
              rw [Nat.mul_add]
              congr 1
              rw [← Nat.mul_assoc, h1]
        _ ≤ 2 ^ (m + 8) * (R * TW) + 128 * 2 ^ m * (R * TW) := Nat.add_le_add_left hmul1 _
        _ = (2 ^ (m + 8) + 128 * 2 ^ m) * (R * TW) := by ring
        _ ≤ (2 ^ (m + 10) - 1) * (R * TW) := Nat.mul_le_mul_right _ hcoef
        _ = (2 ^ (m + 10) - 1) * R * TW := by ring
        _ ≤ 2 ^ (2 * m + 10) * ∑ rIdx : Fin R, W0 rIdx := hsum0
        _ = 2 ^ (m + 8) * (2 ^ (m + 2) * ∑ rIdx : Fin R, W0 rIdx) := by
              rw [← Nat.mul_assoc, h1]
    exact Nat.le_of_mul_le_mul_left hmul_comb (Nat.pow_pos (by decide : 0 < 2))
  have hex_r : ∃ rIdx : Fin R,
      TW + 2 ^ (m + 2) * (128 * W1 rIdx) ≤ 2 ^ (m + 2) * W0 rIdx := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    have hlt : ∑ rIdx : Fin R, 2 ^ (m + 2) * W0 rIdx <
        ∑ rIdx : Fin R, (TW + 2 ^ (m + 2) * (128 * W1 rIdx)) :=
      Finset.sum_lt_sum_of_nonempty hne fun rIdx _ => hno rIdx
    have hlhs : ∑ rIdx : Fin R, 2 ^ (m + 2) * W0 rIdx =
        2 ^ (m + 2) * ∑ rIdx : Fin R, W0 rIdx := (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ rIdx : Fin R, (TW + 2 ^ (m + 2) * (128 * W1 rIdx)) =
        R * TW + 2 ^ (m + 2) * (128 * ∑ rIdx : Fin R, W1 rIdx) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hlt
    omega
  obtain ⟨rStar, hrStar⟩ := hex_r
  let π := prot wStar rStar
  obtain ⟨P, hP_sz⟩ := detComm_to_unambigRectPartition true (f := π.eval)
    ⟨π, hcost wStar rStar, fun _ _ => rfl⟩
  -- Decompose `acc0 rStar` and `acc1 rStar` as disjoint sums over `P.rects`.
  have hpart_count : ∀ S : Finset (Finset (Fin (razU r)) × Finset (Fin (razU r))),
      (S.filter fun ab => π.eval (finsetToVec ab.1) (finsetToVec ab.2) = true).card =
      ∑ i : Fin P.rects.length,
        (S.filter fun ab =>
          (P.rects[i.val]'i.isLt).mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card := by
    intro S
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.rects.length))
        (fun (i : Fin P.rects.length) =>
          S.filter fun ab =>
            (P.rects[i.val]'i.isLt).mem (finsetToVec ab.1) (finsetToVec ab.2) = true) :=
      fun i _ j _ hne => Finset.disjoint_filter.mpr fun ab _ h1 h2 => by
        have hf := P.disjoint i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h))
          (finsetToVec ab.1) (finsetToVec ab.2) h1
        rw [h2] at hf; cases hf
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext ab
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨habS, hπ⟩
      obtain ⟨rect, hrect, hmem⟩ := P.covers (finsetToVec ab.1) (finsetToVec ab.2) hπ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrect
      exact ⟨⟨i, hi⟩, habS, hmem⟩
    · rintro ⟨i, habS, hmem⟩
      exact ⟨habS, P.mono _ (List.getElem_mem i.isLt) _ _ hmem⟩
  have hcor_sum : 2 ^ r * W0 rStar ≤ 128 * 2 ^ r * W1 rStar + 16 * P.size * TW := by
    dsimp only [W0, W1, acc0, acc1, MonoRectCover.size]
    rw [hpart_count (razD0 r), hpart_count (razD1 r), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    calc ∑ i : Fin P.rects.length, 2 ^ r * ((razK r * C) *
            ((razD0 r).filter fun ab =>
              (P.rects[i.val]'i.isLt).mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card)
        ≤ ∑ i : Fin P.rects.length, (128 * 2 ^ r * ((2 * C) *
            ((razD1 r).filter fun ab =>
              (P.rects[i.val]'i.isLt).mem (finsetToVec ab.1) (finsetToVec ab.2) = true).card) +
            16 * TW) :=
            Finset.sum_le_sum fun i _ => razborov_disj_rect_corruption hr (P.rects[i.val]'i.isLt)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hpow_le : 2 ^ r * TW ≤ 2 ^ (c' + m + 6) * TW := by
    have h1 : 2 ^ r * TW + 2 ^ r * (2 ^ (m + 2) * (128 * W1 rStar)) ≤
        2 ^ (m + 2) * (2 ^ r * W0 rStar) := by
      have := Nat.mul_le_mul_left (2 ^ r) hrStar
      linarith
    have h2 : 2 ^ (m + 2) * (2 ^ r * W0 rStar) ≤
        2 ^ (m + 2) * (128 * 2 ^ r * W1 rStar) + 2 ^ (m + 2) * (16 * P.size * TW) := by
      have := Nat.mul_le_mul_left (2 ^ (m + 2)) hcor_sum
      linarith
    have hcancel : 2 ^ r * (2 ^ (m + 2) * (128 * W1 rStar)) =
        2 ^ (m + 2) * (128 * 2 ^ r * W1 rStar) := by ring
    have h3 : 2 ^ r * TW ≤ 2 ^ (m + 2) * (16 * P.size * TW) := by omega
    calc 2 ^ r * TW ≤ 2 ^ (m + 2) * (16 * P.size * TW) := h3
      _ ≤ 2 ^ (m + 2) * (16 * 2 ^ c' * TW) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hP_sz))
      _ = 2 ^ (c' + m + 6) * TW := by
            have h16 : (16 : Nat) = 2 ^ 4 := by decide
            have hpow_eq : 2 ^ c' * 2 ^ (m + 2) * 2 ^ 4 = 2 ^ (c' + m + 6) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
              congr 1
            rw [h16]
            calc 2 ^ (m + 2) * (2 ^ 4 * 2 ^ c' * TW)
                = (2 ^ c' * 2 ^ (m + 2) * 2 ^ 4) * TW := by ring
              _ = 2 ^ (c' + m + 6) * TW := by rw [hpow_eq]
  have h2le : 2 ^ r ≤ 2 ^ (c' + m + 6) := Nat.le_of_mul_le_mul_right hpow_le hTW_pos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le

/-- **Razborov (1992) Unconditional `BPP` Linear Lower Bound for `DISJ` (`disj_bpp_lb`):** -/
theorem disj_bpp_lb {r c : Nat} (hr : 1 ≤ r) (h : HasBPPCost (disjFn (192 * r - 1)) c) :
    r ≤ 120 * c + 6 := by
  have hma := disj_ma_lb hr (hasBPP_to_hasMA h)
  omega

end RazborovDisjCorruption

end PNP.GPWQueryToCommClassLiftingCore
