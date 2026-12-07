/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PopulationProtocolSemilinearForwardCore
import PNP.KM69OmegaMarkingAndVASCore
import PNP.GS66SemilinearAndPresburgerCore
import PNP.GS66PresburgerSemilinearTheorem
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Population Protocols: Semilinearity Converse, Dickson WQO, and Pumping Impossibility (`AAER 2007`)

This module formalizes the core structural and impossibility machinery of Dana Angluin, James
Aspnes, David Eisenstat, and Eric Ruppert, *The computational power of population protocols*,
*Distributed Computing* 20(4):279–304 (2007), `doi:10.1007/s00446-007-0040-2`, bridging live
`PNP.PopulationProtocolSemilinearForwardCore`, Dickson's Lemma
(`PNP.KM69OmegaMarkingAndVASCore.natVec_wqo`), and Ginsburg–Spanier semilinearity
(`PNP.GS66SemilinearAndPresburgerCore.isSemilinear_of_isUpperSet`,
`PNP.GS66PresburgerSemilinearTheorem`).

## Main definitions and results

1. **Vectorized configuration semantics (`stateVec`, `ofStateVec`, `initVecHom`):**
   - For any finite state set `Q` indexed by `e : Q ≃ Fin m`, `stateVec e` and `ofStateVec e` form
     an order- and addition-preserving bijection between `Multiset Q` and `Fin m → ℕ`, so the
     initial-configuration map `initVecHom P e : (Fin k → ℕ) →+ (Fin m → ℕ)` is an additive monoid
     homomorphism.
2. **Downward-closed `b`-stable sets and Dickson box decomposition (`outputStableSet`,
   `outputStableSet_isLowerSet`, `outputStableSet_isSemilinear`,
   `outputStableSet_eq_finite_union_boxes`):**
   - By additivity of reachability, the set `U_b` of `b`-output-stable configurations is downward
     closed, so its complement `U_bᶜ` is upward closed (`IsUpperSet`).
   - Invoking live `PNP.KM69OmegaMarkingAndVASCore.natVec_wqo` (Dickson's Lemma) and live
     `PNP.GS66SemilinearAndPresburgerCore.isSemilinear_of_isUpperSet` yields that `U_bᶜ` and `U_b`
     are semilinear and decomposes `U_b` as a finite union of coordinate-bounded boxes
     `Box(v, F) = { c : Fin m → ℕ | ∀ q ∉ F, c q = v q }` (`v q = 0` for `q ∈ F`).
3. **Definable-extension pumping submonoids and chain pumping surgery (`pumpSubmonoid`,
   `extendable_linear_subset_output`, `aaer07_chain_pumping_surgery`):**
   - For any `c ∈ Box(v, F) ⊆ U_b`, the set of input increments `Δ` such that `c + I(Δ) ⟶* c + e`
     with `supp(e) ⊆ F` forms an additive submonoid `pumpSubmonoid P e c F` of `ℕ^k`; every
     linear set generated from periods in `pumpSubmonoid P e c F` stays stably inside output `b`.
   - Along any infinite nondecreasing chain `x₀ ≤ x₁ ≤ …` of nonempty inputs with constant output
     `b`, sequential stabilization + pigeonhole over the finite box cover + Dickson's Lemma
     (`natVec_wqo`) produces indices `i < j` such that `x_j - x_i ∈ pumpSubmonoid P e c_i F`,
     hence `∀ t : ℕ, x_i + t • (x_j - x_i)` has output `b`.
4. **Definable-extension semilinearity bridges (`aaer07_semilinear_of_finite_extension_cover`,
   `stablyComputable_isSemilinear_of_isUpperSet`, `stablyComputable_isSemilinear_of_isLowerSet`,
   `subtractive_submonoid_isSemilinear`):**
   - Every subset covered by finitely many definable-extension linear sets is semilinear; every
     upward- or downward-closed stably computable set and every subtractive submonoid of `ℕ^k` is
     unconditionally semilinear via Dickson's Lemma.
5. **Unconditional non-semilinear impossibility corollaries (`parabola_not_stablyComputable`,
   `mulGraph_not_stablyComputable`, `expGraph_not_stablyComputable`,
   `squares1D_not_stablyComputable`, `irrationalSlope_not_stablyComputable`):**
   - Pairing `aaer07_chain_pumping_surgery` with the live `GS66PresburgerSemilinearTheorem`
     separations (`parabola_not_semilinear`, `mulGraph_not_semilinear`, `expGraph_not_semilinear`,
     `squares1D_not_semilinear`) and an elementary Pell-equation witness for `2 a² ≤ b²`
     (`b ≥ √2 · a`) proves unconditionally that no finite-state population protocol can stably
     compute `y = x²`, `z = x · y`, `y = 2^x`, `{n²}`, or `2 a² ≤ b²`.

## Scope notes

* The downward-closedness, Dickson/WQO semilinearity, and finite box decomposition of `b`-stable
  sets, the definable-extension pumping submonoid, the chain-pumping surgery theorem, and all five
  non-semilinear impossibility corollaries are proved unconditionally.
* The full general-dimension extraction of a finite definable-extension cover for an arbitrary
  stably computable predicate (the multi-page extended-configuration cover theorem of Angluin,
  Aspnes, Eisenstat, and Ruppert 2007) is factored cleanly as the explicit finite-cover hypothesis
  in `aaer07_semilinear_of_finite_extension_cover`.

## Prior-Art Credit

Extends beyond
`https://github.com/google-deepmind/formal-papers/blob/91adefe64612/PaperLib/Computability/PopulationProtocol.lean`,
which contains definitions, fairness convergence, and 2-state protocols without the semilinearity
converse, Dickson box decomposition, or pumping impossibility theorems.
-/

set_option autoImplicit false

namespace PNP.PopulationProtocolSemilinearConverseTheorem

open PNP.PopulationProtocolSemilinearForwardCore
open PNP.GS66SemilinearAndPresburgerCore
open PNP.GS66PresburgerSemilinearTheorem
open PNP.KM69OmegaMarkingAndVASCore

/-! ## Section 1: Vectorized configuration space `Multiset Q ≃ (Fin m → ℕ)` -/

/-- Convert a multiset of states `c : Multiset Q` to a count vector `Fin m → ℕ` via an indexing
equivalence `e : Q ≃ Fin m`. -/
def stateVec {Q : Type*} {m : ℕ} [DecidableEq Q] (e : Q ≃ Fin m) (c : Multiset Q) : Fin m → ℕ :=
  fun i => c.count (e.symm i)

/-- Reconstruct a multiset of states `Multiset Q` from a count vector `v : Fin m → ℕ`. -/
def ofStateVec {Q : Type*} {m : ℕ} (e : Q ≃ Fin m) (v : Fin m → ℕ) : Multiset Q :=
  ∑ i : Fin m, Multiset.replicate (v i) (e.symm i)

/-- `stateVec e` is a left inverse to `ofStateVec e`. -/
@[simp] theorem stateVec_ofStateVec {Q : Type*} {m : ℕ} [DecidableEq Q] (e : Q ≃ Fin m)
    (v : Fin m → ℕ) : stateVec e (ofStateVec e v) = v := by
  ext i
  simp [stateVec, ofStateVec, Multiset.count_sum', Multiset.count_replicate]

/-- `ofStateVec e` is a left inverse to `stateVec e`. -/
@[simp] theorem ofStateVec_stateVec {Q : Type*} {m : ℕ} [DecidableEq Q] (e : Q ≃ Fin m)
    (c : Multiset Q) : ofStateVec e (stateVec e c) = c := by
  ext q
  simp only [ofStateVec, stateVec, Multiset.count_sum', Multiset.count_replicate]
  have hmem : e q ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [Finset.sum_eq_single (e q)]
  · simp
  · intro i _ hi
    have hne : e.symm i ≠ q := fun h => hi (by rw [← h, e.apply_symm_apply])
    simp [hne]
  · intro h; exact absurd hmem h

/-- `ofStateVec e` maps `0` to `0`. -/
@[simp] theorem ofStateVec_zero {Q : Type*} {m : ℕ} (e : Q ≃ Fin m) :
    ofStateVec e 0 = 0 := by
  simp [ofStateVec]

/-- `ofStateVec e` preserves vector addition. -/
theorem ofStateVec_add {Q : Type*} {m : ℕ} (e : Q ≃ Fin m) (u v : Fin m → ℕ) :
    ofStateVec e (u + v) = ofStateVec e u + ofStateVec e v := by
  simp [ofStateVec, Pi.add_apply, Multiset.replicate_add, Finset.sum_add_distrib]

/-- `ofStateVec e` preserves natural scalar multiplication. -/
theorem ofStateVec_nsmul {Q : Type*} {m : ℕ} (e : Q ≃ Fin m) (t : ℕ) (v : Fin m → ℕ) :
    ofStateVec e (t • v) = t • ofStateVec e v := by
  induction t with
  | zero => simp [ofStateVec]
  | succ t ih =>
    rw [succ_nsmul, succ_nsmul, ofStateVec_add, ih]

/-- Componentwise inequality `u ≤ v` on `Fin m → ℕ` matches multiset inclusion on `ofStateVec`. -/
theorem ofStateVec_le_iff {Q : Type*} {m : ℕ} [DecidableEq Q] (e : Q ≃ Fin m) (u v : Fin m → ℕ) :
    ofStateVec e u ≤ ofStateVec e v ↔ u ≤ v := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h i
    have hi : stateVec e (ofStateVec e u) i ≤ stateVec e (ofStateVec e v) i := h (e.symm i)
    simpa using hi
  · intro h q
    have := h (e q)
    have h1 : (ofStateVec e u).count q = u (e q) := by
      have := congrFun (stateVec_ofStateVec e u) (e q)
      simpa [stateVec] using this
    have h2 : (ofStateVec e v).count q = v (e q) := by
      have := congrFun (stateVec_ofStateVec e v) (e q)
      simpa [stateVec] using this
    rw [h1, h2]
    exact this

/-- `ofStateVec e v = 0` iff `v = 0`. -/
theorem ofStateVec_eq_zero_iff {Q : Type*} {m : ℕ} [DecidableEq Q] (e : Q ≃ Fin m)
    (v : Fin m → ℕ) : ofStateVec e v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun (congrArg (stateVec e) h) i
    rw [stateVec_ofStateVec] at hi
    simpa [stateVec] using hi
  · rintro rfl; exact ofStateVec_zero e

/-- `ofCountVec` preserves addition on `Fin k → ℕ`. -/
theorem ofCountVec_add {k : ℕ} (x y : Fin k → ℕ) :
    ofCountVec (x + y) = ofCountVec x + ofCountVec y := by
  simp [ofCountVec, Pi.add_apply, Multiset.replicate_add, Finset.sum_add_distrib]

/-- `ofCountVec` preserves `0`. -/
@[simp] theorem ofCountVec_zero {k : ℕ} : ofCountVec (0 : Fin k → ℕ) = 0 := by
  simp [ofCountVec]

/-- `ofCountVec` preserves natural scalar multiplication. -/
theorem ofCountVec_nsmul {k : ℕ} (t : ℕ) (x : Fin k → ℕ) :
    ofCountVec (t • x) = t • ofCountVec x := by
  induction t with
  | zero => simp [ofCountVec]
  | succ t ih => rw [succ_nsmul, succ_nsmul, ofCountVec_add, ih]

/-- `ofCountVec x = 0` iff `x = 0`. -/
theorem ofCountVec_eq_zero_iff {k : ℕ} (x : Fin k → ℕ) : ofCountVec x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun (congrArg countVec h) i
    rw [countVec_ofCountVec] at hi
    simpa [countVec] using hi
  · rintro rfl; exact ofCountVec_zero

/-- Vectorized reachability `VecReach P e u v` between count vectors `u, v : Fin m → ℕ`. -/
def VecReach {Q : Type*} {k m : ℕ} (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m)
    (u v : Fin m → ℕ) : Prop :=
  P.Reach (ofStateVec e u) (ofStateVec e v)

/-- Vectorized initial-configuration map `initVec P e : Fin k → ℕ → (Fin m → ℕ)`. -/
def initVec {Q : Type*} {k m : ℕ} [DecidableEq Q] (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m)
    (x : Fin k → ℕ) : Fin m → ℕ :=
  stateVec e ((ofCountVec x).map P.ι)

/-- `ofStateVec e (initVec P e x)` is the multiset initial configuration `(ofCountVec x).map P.ι`. -/
@[simp] theorem ofStateVec_initVec {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (x : Fin k → ℕ) :
    ofStateVec e (initVec P e x) = (ofCountVec x).map P.ι :=
  ofStateVec_stateVec e _

/-- `initVec P e` as an additive monoid homomorphism `(Fin k → ℕ) →+ (Fin m → ℕ)`. -/
def initVecHom {Q : Type*} {k m : ℕ} [DecidableEq Q] (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) :
    (Fin k → ℕ) →+ (Fin m → ℕ) where
  toFun := initVec P e
  map_zero' := by ext i; simp [initVec, stateVec]
  map_add' x y := by
    ext i
    simp [initVec, stateVec, ofCountVec_add, Multiset.map_add, Multiset.count_add]

/-- `initVec P e 0 = 0`. -/
@[simp] theorem initVec_zero {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) : initVec P e 0 = 0 :=
  (initVecHom P e).map_zero

/-- `initVec P e` distributes over addition. -/
theorem initVec_add {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (x y : Fin k → ℕ) :
    initVec P e (x + y) = initVec P e x + initVec P e y :=
  (initVecHom P e).map_add x y

/-- Vectorized reachability is reflexive. -/
theorem VecReach.refl {Q : Type*} {k m : ℕ} (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m)
    (u : Fin m → ℕ) : VecReach P e u u := PopProtocol.Reach.refl P _

/-- Vectorized reachability is transitive. -/
theorem VecReach.trans {Q : Type*} {k m : ℕ} {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m}
    {u v w : Fin m → ℕ} (h₁ : VecReach P e u v) (h₂ : VecReach P e v w) : VecReach P e u w :=
  PopProtocol.Reach.trans h₁ h₂

/-- Additivity of vectorized reachability on the right. -/
theorem VecReach.add_right {Q : Type*} {k m : ℕ} {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m}
    {u v : Fin m → ℕ} (h : VecReach P e u v) (w : Fin m → ℕ) : VecReach P e (u + w) (v + w) := by
  unfold VecReach
  rw [ofStateVec_add, ofStateVec_add]
  exact PopProtocol.Reach.add_right h (ofStateVec e w)

/-- Additivity of vectorized reachability on the left. -/
theorem VecReach.add_left {Q : Type*} {k m : ℕ} {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m}
    {u v : Fin m → ℕ} (h : VecReach P e u v) (w : Fin m → ℕ) : VecReach P e (w + u) (w + v) := by
  rw [add_comm w u, add_comm w v]
  exact h.add_right w

/-- Nonempty configurations cannot be output-stable for both `true` and `false`. -/
theorem not_outputStable_both_of_ne_zero {Q X : Type*} {P : PopProtocol Q X} {c : Multiset Q}
    (hc : c ≠ 0) (ht : P.OutputStable true c) (hf : P.OutputStable false c) : False := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hc
  have h1 := ht.output q hq
  have h2 := hf.output q hq
  rw [h1] at h2
  cases h2

/-- If `P` stably computes `ψ` and a nonempty input `x` can reach a `b`-output-stable
configuration, then `ψ (ofCountVec x) = b`. -/
theorem stablyComputes_eq_of_reach_outputStable {Q : Type*} {k m : ℕ} [DecidableEq Q]
    {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m} {ψ : Multiset (Fin k) → Bool}
    (hP : P.StablyComputes ψ) {x : Fin k → ℕ} (hx : x ≠ 0) {b : Bool} {c : Fin m → ℕ}
    (hr : VecReach P e (initVec P e x) c) (hst : P.OutputStable b (ofStateVec e c)) :
    ψ (ofCountVec x) = b := by
  have hr' : P.Reach ((ofCountVec x).map P.ι) (ofStateVec e c) := by
    simpa [VecReach] using hr
  obtain ⟨d, hcd, hd_stab⟩ := hP (ofCountVec x) (ofStateVec e c) hr'
  have hd_b : P.OutputStable b d := hst.of_reach hcd
  have hcard : Multiset.card d = Multiset.card (ofCountVec x) := by
    have h1 := (hr'.trans hcd).card_eq
    simpa using h1
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    have hx0 : ofCountVec x = 0 := Multiset.card_eq_zero.1 hcard.symm
    exact hx ((ofCountVec_eq_zero_iff x).1 hx0)
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hd_ne
  rw [← hd_stab.output q hq, hd_b.output q hq]

/-! ## Section 2: Downward-closed `b`-stable sets and Dickson box decomposition -/

/-- The vectorized set `U_b ⊆ ℕ^m` of `b`-output-stable configurations of `P`. -/
def outputStableSet {Q : Type*} {k m : ℕ} (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m)
    (b : Bool) : Set (Fin m → ℕ) :=
  { c | P.OutputStable b (ofStateVec e c) }

/-- **`AAER 2007` Lemma (Downward closure of `b`-stable configurations):**
removing agents from a `b`-output-stable configuration leaves it `b`-output-stable. -/
theorem outputStableSet_isLowerSet {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (b : Bool) :
    IsLowerSet (outputStableSet P e b) := by
  intro c₁ c₂ hle hc₁
  exact hc₁.of_le ((ofStateVec_le_iff e c₂ c₁).2 hle)

/-- The complement `(outputStableSet P e b)ᶜ` is upward-closed (`IsUpperSet`). -/
theorem not_outputStableSet_isUpperSet {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (b : Bool) :
    IsUpperSet (outputStableSet P e b)ᶜ := by
  intro c₁ c₂ hle hc₁ hc₂
  exact hc₁ (outputStableSet_isLowerSet P e b hle hc₂)

/-- **Dickson WQO bridge (`natVec_wqo`):** any infinite sequence of `b`-stable (or arbitrary)
configuration vectors contains indices `i < j` with `f i ≤ f j`. -/
theorem config_seq_exists_le_pair {m : ℕ} (f : ℕ → (Fin m → ℕ)) :
    ∃ i j : ℕ, i < j ∧ f i ≤ f j :=
  natVec_wqo m f

/-- **`AAER 2007` Semilinearity of `b`-stable sets:** for every finite-state protocol `P` and
output `b`, both `(outputStableSet P e b)ᶜ` and `outputStableSet P e b` are semilinear subsets of
`ℕ^m` (via live `isSemilinear_of_isUpperSet` and `isSemilinear_compl`). -/
theorem outputStableSet_isSemilinear {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (b : Bool) :
    IsSemilinear (outputStableSet P e b)ᶜ ∧ IsSemilinear (outputStableSet P e b) := by
  have hup : IsSemilinear (outputStableSet P e b)ᶜ :=
    isSemilinear_of_isUpperSet (not_outputStableSet_isUpperSet P e b)
  have hst : IsSemilinear (outputStableSet P e b) := by
    have hcc := isSemilinear_compl hup
    simpa [compl_compl] using hcc
  exact ⟨hup, hst⟩

/-- A **coordinate box** `Box(v, F) ⊆ ℕ^m`: configurations agreeing with `v` on all constrained
coordinates `q ∉ F`, and unconstrained (`∈ ℕ`) on all free coordinates `q ∈ F`. -/
def CoordBox {m : ℕ} (v : Fin m → ℕ) (F : Finset (Fin m)) : Set (Fin m → ℕ) :=
  { c | ∀ q, q ∉ F → c q = v q }

/-- A coordinate box is closed under adding any vector supported on `F`. -/
theorem CoordBox.add_mem {m : ℕ} {v c Δ : Fin m → ℕ} {F : Finset (Fin m)}
    (hc : c ∈ CoordBox v F) (hΔ : ∀ q, q ∉ F → Δ q = 0) : c + Δ ∈ CoordBox v F := by
  intro q hq
  simp [hc q hq, hΔ q hq]

/-- Two vectors `c₁ ≤ c₂` in the same `CoordBox v F` have difference `c₂ - c₁` supported on `F`. -/
theorem CoordBox.sub_supp {m : ℕ} {v c₁ c₂ : Fin m → ℕ} {F : Finset (Fin m)}
    (h₁ : c₁ ∈ CoordBox v F) (h₂ : c₂ ∈ CoordBox v F) : ∀ q, q ∉ F → (c₂ - c₁) q = 0 := by
  intro q hq
  simp [h₁ q hq, h₂ q hq]

/-- Every coordinate box `CoordBox v F` is a single linear set (`IsLinear`) with base `v` masked to
`Fᶜ` and unit period vectors `Pi.single q 1` for `q ∈ F`. -/
theorem coordBox_isLinear {m : ℕ} (v : Fin m → ℕ) (F : Finset (Fin m)) :
    IsLinear (CoordBox v F) := by
  let base : Fin m → ℕ := fun q => if q ∈ F then 0 else v q
  let periods : List (Fin m → ℕ) := F.toList.map fun q => Pi.single q 1
  refine ⟨⟨base, periods⟩, Set.ext fun c => ?_⟩
  simp only [GSLinearSet.mem_toSet_iff_closure, CoordBox, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ q hq
    have hy0 : y q = 0 := by
      induction hy using AddSubmonoid.closure_induction with
      | mem p hp =>
        simp only [Set.mem_ofPred_eq, periods, List.mem_map, Finset.mem_toList] at hp
        obtain ⟨r, hr, rfl⟩ := hp
        have hqr : q ≠ r := fun h => hq (h ▸ hr)
        simp [Pi.single_eq_of_ne hqr]
      | zero => simp
      | add a b _ _ iha ihb => simp [iha, ihb]
    simp [base, hq, hy0]
  · intro hc
    let y : Fin m → ℕ := fun q => if q ∈ F then c q else 0
    refine ⟨y, ?_, ?_⟩
    · have hy_eq : y = ∑ q ∈ F, c q • (Pi.single q (1 : ℕ) : Fin m → ℕ) := by
        ext r
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hr : r ∈ F
        · simp only [hr, ↓reduceIte]; rw [Finset.sum_eq_single r]
          · simp
          · intro q _ hqr; simp [Pi.single_eq_of_ne hqr.symm]
          · intro h; exact absurd hr h
        · simp only [hr, ↓reduceIte]; rw [Finset.sum_eq_zero]
          intro q hq
          have hne : r ≠ q := fun h => hr (h ▸ hq)
          simp [Pi.single_eq_of_ne hne]
      rw [hy_eq]
      refine sum_mem fun q hq => nsmul_mem (AddSubmonoid.subset_closure ?_) (c q)
      simp only [Set.mem_ofPred_eq, periods, List.mem_map, Finset.mem_toList]
      exact ⟨q, hq, rfl⟩
    · ext r
      by_cases hr : r ∈ F
      · simp [base, y, hr]
      · simp [base, y, hr, hc r hr]

/-- Every downward-closed subset `D ⊆ ℕ^m` is a **finite union of coordinate boxes** `CoordBox v F`,
proved directly from Dickson's Lemma (`minimalElements_finite` / `natVec_wqo`). -/
theorem isLowerSet_eq_finite_union_boxes {m : ℕ} {D : Set (Fin m → ℕ)} (hD : IsLowerSet D) :
    ∃ B : Finset ((Fin m → ℕ) × Finset (Fin m)),
      (∀ p ∈ B, CoordBox p.1 p.2 ⊆ D) ∧ D = ⋃ p ∈ B, CoordBox p.1 p.2 := by
  classical
  have hup : IsUpperSet Dᶜ := fun a b hab ha hb => ha (hD hab hb)
  obtain ⟨hfin, hEq⟩ := upperSet_eq_finite_union_cones hup
  let M : Finset (Fin m → ℕ) := hfin.toFinset
  -- `c ∈ D ↔ ∀ u ∈ M, ∃ q, c q < u q`.
  have hmemD : ∀ c : Fin m → ℕ, c ∈ D ↔ ∀ u ∈ M, ∃ q : Fin m, c q < u q := by
    intro c
    have hc : c ∈ D ↔ c ∉ Dᶜ := by simp
    rw [hc, hEq]
    simp only [Set.mem_ofPred_eq, not_exists, not_and, M, Set.Finite.mem_toFinset]
    constructor
    · intro h u hu
      have hnot : ¬ (u ≤ c) := h u hu
      rw [Pi.le_def] at hnot
      push Not at hnot
      exact hnot
    · intro h u hu hle
      obtain ⟨q, hq⟩ := h u hu
      exact absurd (hle q) (not_le_of_gt hq)
  -- For any upper bound `K` on all coordinates of elements of `M`, every constrained coordinate
  -- takes values in `0..K`, so there are finitely many candidate boxes `(v, F)` with `v q ≤ K`.
  let K : ℕ := M.sup fun u => Finset.univ.sup fun q => u q
  -- Finite family of all candidate pairs `(v, F)` with `∀ q, v q ≤ K` whose `CoordBox v F ⊆ D`.
  let candV : Finset (Fin m → ℕ) :=
    (Finset.univ : Finset (Fin m → Fin (K + 1))).image fun f q => (f q).val
  let allBoxes : Finset ((Fin m → ℕ) × Finset (Fin m)) := candV ×ˢ (Finset.univ : Finset (Finset (Fin m)))
  let B : Finset ((Fin m → ℕ) × Finset (Fin m)) := allBoxes.filter fun p => CoordBox p.1 p.2 ⊆ D
  refine ⟨B, fun p hp => (Finset.mem_filter.1 hp).2, Set.ext fun c => ?_⟩
  constructor
  · intro hc
    -- Let `F := { q | K < c q }` be the coordinates exceeding every minimal forbidden element.
    let F : Finset (Fin m) := Finset.univ.filter fun q => K < c q
    let v : Fin m → ℕ := fun q => if q ∈ F then 0 else c q
    have hv_le : ∀ q, v q ≤ K := fun q => by
      dsimp only [v, F]
      split_ifs with hq
      · exact Nat.zero_le K
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
        exact hq
    have hv_mem : v ∈ candV := by
      simp only [candV, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun q => ⟨v q, Nat.lt_succ_of_le (hv_le q)⟩, by ext q; rfl⟩
    have hbox_sub : CoordBox v F ⊆ D := by
      intro d hd
      rw [hmemD]
      intro u hu
      obtain ⟨q, hq⟩ := (hmemD c).1 hc u hu
      have huq : u q ≤ K :=
        le_trans (Finset.le_sup (f := fun r : Fin m => u r) (Finset.mem_univ q))
          (Finset.le_sup (f := fun w : Fin m → ℕ => Finset.univ.sup fun r => w r) hu)
      have hqF : q ∉ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
      have hdq : d q = c q := by
        rw [hd q hqF]
        simp [v, hqF]
      exact ⟨q, hdq ▸ hq⟩
    have hpB : (v, F) ∈ B := by
      simp only [B, Finset.mem_filter, allBoxes, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hv_mem, hbox_sub⟩
    refine Set.mem_iUnion.2 ⟨(v, F), Set.mem_iUnion.2 ⟨hpB, ?_⟩⟩
    intro q hq
    simp [v, hq]
  · intro h
    rcases Set.mem_iUnion.1 h with ⟨p, hp⟩
    rcases Set.mem_iUnion.1 hp with ⟨hpB, hcp⟩
    exact (Finset.mem_filter.1 hpB).2 hcp

/-- **Finite box decomposition of `b`-stable configurations (`AAER 2007`):**
every `b`-stable configuration set `outputStableSet P e b` is a finite union of coordinate boxes
`CoordBox v F ⊆ outputStableSet P e b`. -/
theorem outputStableSet_eq_finite_union_boxes {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (b : Bool) :
    ∃ B : Finset ((Fin m → ℕ) × Finset (Fin m)),
      (∀ p ∈ B, CoordBox p.1 p.2 ⊆ outputStableSet P e b) ∧
        outputStableSet P e b = ⋃ p ∈ B, CoordBox p.1 p.2 :=
  isLowerSet_eq_finite_union_boxes (outputStableSet_isLowerSet P e b)

/-! ## Section 3: Definable-extension pumping submonoids and chain pumping surgery -/

/-- The **definable-extension pumping submonoid** `pumpSubmonoid P e c F ⊆ ℕ^k` associated with a
configuration `c : Fin m → ℕ` and free state set `F : Finset (Fin m)`: input increments `Δ` such
that `c + initVec P e Δ` can reach `c + δ` for some `δ` supported exclusively on `F`. -/
def pumpSubmonoid {Q : Type*} {k m : ℕ} [DecidableEq Q] (P : PopProtocol Q (Fin k))
    (e : Q ≃ Fin m) (c : Fin m → ℕ) (F : Finset (Fin m)) : AddSubmonoid (Fin k → ℕ) where
  carrier := { Δ | ∃ δ : Fin m → ℕ, (∀ q, q ∉ F → δ q = 0) ∧
    VecReach P e (c + initVec P e Δ) (c + δ) }
  zero_mem' := by
    refine ⟨0, fun _ _ => rfl, ?_⟩
    have h0 : initVec P e 0 = 0 := (initVecHom P e).map_zero
    rw [h0]
    exact VecReach.refl P e _
  add_mem' := by
    rintro Δ₁ Δ₂ ⟨δ₁, hδ₁, hr₁⟩ ⟨δ₂, hδ₂, hr₂⟩
    refine ⟨δ₁ + δ₂, fun q hq => by simp [hδ₁ q hq, hδ₂ q hq], ?_⟩
    have hadd : initVec P e (Δ₁ + Δ₂) = initVec P e Δ₁ + initVec P e Δ₂ :=
      (initVecHom P e).map_add Δ₁ Δ₂
    rw [hadd, ← add_assoc]
    have h1 : VecReach P e (c + initVec P e Δ₁ + initVec P e Δ₂)
        (c + δ₁ + initVec P e Δ₂) := hr₁.add_right (initVec P e Δ₂)
    have h2 : VecReach P e (c + δ₁ + initVec P e Δ₂) (c + δ₂ + δ₁) := by
      have hcomm : c + δ₁ + initVec P e Δ₂ = (c + initVec P e Δ₂) + δ₁ := by abel
      rw [hcomm]
      exact hr₂.add_right δ₁
    have h3 : c + δ₂ + δ₁ = c + (δ₁ + δ₂) := by abel
    exact h1.trans (h3 ▸ h2)

/-- Iterating a pumping increment `t` times from `c ∈ CoordBox v F` reaches `c + t • δ` inside the
same box `CoordBox v F`. -/
theorem pumpSubmonoid_reach_box {Q : Type*} {k m : ℕ} [DecidableEq Q]
    {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m} {v c : Fin m → ℕ} {F : Finset (Fin m)}
    (hc : c ∈ CoordBox v F) {Δ : Fin k → ℕ} (hΔ : Δ ∈ pumpSubmonoid P e c F) :
    ∃ d ∈ CoordBox v F, VecReach P e (c + initVec P e Δ) d := by
  obtain ⟨δ, hδ, hr⟩ := hΔ
  exact ⟨c + δ, CoordBox.add_mem hc hδ, hr⟩

/-- **Definable-extension linear-set soundness:** if `base ≠ 0`, `initVec P e base` reaches
`c ∈ CoordBox v F ⊆ outputStableSet P e b`, and every period in `L.periods` belongs to
`pumpSubmonoid P e c F`, then every vector `x ∈ L.toSet` is stably classified as `b` by `P`. -/
theorem extendable_linear_subset_output {Q : Type*} {k m : ℕ} [DecidableEq Q]
    {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m} {ψ : Multiset (Fin k) → Bool}
    (hP : P.StablyComputes ψ) {b : Bool} {v c : Fin m → ℕ} {F : Finset (Fin m)}
    (hbox : CoordBox v F ⊆ outputStableSet P e b) (hc : c ∈ CoordBox v F)
    (L : GSLinearSet k) (hbase : L.base ≠ 0)
    (hr_base : VecReach P e (initVec P e L.base) c)
    (hp : ∀ p ∈ L.periods, p ∈ pumpSubmonoid P e c F) :
    ∀ x ∈ L.toSet, ψ (ofCountVec x) = b := by
  intro x hx
  rw [GSLinearSet.mem_toSet_iff_closure] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy_pump : y ∈ pumpSubmonoid P e c F := by
    have hsub : AddSubmonoid.closure {p | p ∈ L.periods} ≤ pumpSubmonoid P e c F :=
      AddSubmonoid.closure_le.2 fun p hpm => hp p hpm
    exact hsub hy
  obtain ⟨d, hd_box, hd_reach⟩ := pumpSubmonoid_reach_box hc hy_pump
  have hinit_add : initVec P e (L.base + y) = initVec P e L.base + initVec P e y :=
    (initVecHom P e).map_add L.base y
  have hr_all : VecReach P e (initVec P e (L.base + y)) d := by
    rw [hinit_add]
    exact (hr_base.add_right (initVec P e y)).trans hd_reach
  have hne0 : L.base + y ≠ 0 := by
    intro h0
    apply hbase
    ext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    change L.base i = 0
    omega
  exact stablyComputes_eq_of_reach_outputStable hP hne0 hr_all (hbox hd_box)

/-- **`AAER 2007` Chain Pumping Surgery Theorem (`aaer07_chain_pumping_surgery`):**
let `P` be a finite-state population protocol stably computing `ψ`, and let `x : ℕ → (Fin k → ℕ)`
be any nondecreasing chain of nonempty inputs with constant output `b`. Then using the finite
Dickson box cover of `outputStableSet P e b` and `KM69OmegaMarkingAndVASCore.natVec_wqo`, there
exist indices `i < j` such that `x i + t • (x j - x i)` has output `b` for every `t : ℕ`. -/
theorem aaer07_chain_pumping_surgery {Q : Type*} {k m : ℕ} [DecidableEq Q]
    {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m} {ψ : Multiset (Fin k) → Bool}
    (hP : P.StablyComputes ψ) (b : Bool) (x : ℕ → (Fin k → ℕ))
    (hmono : ∀ n, x n ≤ x (n + 1)) (hpos : x 0 ≠ 0)
    (hout : ∀ n, ψ (ofCountVec (x n)) = b) :
    ∃ i j : ℕ, i < j ∧ ∀ t : ℕ, ψ (ofCountVec (x i + t • (x j - x i))) = b := by
  classical
  have hmono_le : ∀ {a c}, a ≤ c → x a ≤ x c := by
    intro a c hac
    induction hac with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hmono _)
  -- Step 1: Build a sequential stabilizing execution `c : ℕ → (Fin m → ℕ)` with
  -- `VecReach P e (initVec P e (x n)) (c n)`, `c n ∈ outputStableSet P e b`, and
  -- `VecReach P e (c n + initVec P e (x (n+1) - x n)) (c (n+1))`.
  have hbase_ex : ∃ c₀ : Fin m → ℕ, VecReach P e (initVec P e (x 0)) c₀ ∧
      c₀ ∈ outputStableSet P e b := by
    obtain ⟨d, hr, hst⟩ := hP (ofCountVec (x 0)) ((ofCountVec (x 0)).map P.ι) (PopProtocol.Reach.refl P _)
    refine ⟨stateVec e d, ?_, ?_⟩
    · unfold VecReach; simpa using hr
    · change P.OutputStable b (ofStateVec e (stateVec e d)); rw [ofStateVec_stateVec, ← hout 0]; exact hst
  have hstep_ex : ∀ n (c : Fin m → ℕ), VecReach P e (initVec P e (x n)) c →
      ∃ c' : Fin m → ℕ, VecReach P e (c + initVec P e (x (n + 1) - x n)) c' ∧
        VecReach P e (initVec P e (x (n + 1))) c' ∧ c' ∈ outputStableSet P e b := by
    intro n c hrc
    have hsplit : x n + (x (n + 1) - x n) = x (n + 1) := by
      ext q; exact Nat.add_sub_of_le (hmono n q)
    have hinit_split :
        initVec P e (x (n + 1)) = initVec P e (x n) + initVec P e (x (n + 1) - x n) := by
      rw [← initVec_add, hsplit]
    have hr1 : VecReach P e (initVec P e (x (n + 1))) (c + initVec P e (x (n + 1) - x n)) := by
      rw [hinit_split]
      exact hrc.add_right _
    have hr1' : P.Reach ((ofCountVec (x (n + 1))).map P.ι)
        (ofStateVec e (c + initVec P e (x (n + 1) - x n))) := by
      simpa [VecReach] using hr1
    obtain ⟨d, hd, hst⟩ := hP (ofCountVec (x (n + 1))) _ hr1'
    refine ⟨stateVec e d, ?_, ?_, ?_⟩
    · unfold VecReach; simpa using hd
    · exact hr1.trans (by unfold VecReach; simpa using hd)
    · change P.OutputStable b (ofStateVec e (stateVec e d)); rw [ofStateVec_stateVec, ← hout (n + 1)]; exact hst
  -- Construct the sequence of reachable `b`-stable configurations `seq n` along the chain `x n`.
  let seq : (n : ℕ) → { c : Fin m → ℕ // VecReach P e (initVec P e (x n)) c ∧
      c ∈ outputStableSet P e b } :=
    Nat.rec ⟨Classical.choose hbase_ex, Classical.choose_spec hbase_ex⟩
      fun n prev =>
        let h := hstep_ex n prev.1 prev.2.1
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hseq_step : ∀ n, VecReach P e ((seq n).1 + initVec P e (x (n + 1) - x n)) (seq (n + 1)).1 := by
    intro n
    exact (Classical.choose_spec (hstep_ex n (seq n).1 (seq n).2.1)).1
  have hseq_trans : ∀ {i j}, i ≤ j →
      VecReach P e ((seq i).1 + initVec P e (x j - x i)) (seq j).1 := by
    intro i j hij
    induction hij with
    | refl =>
      have h0 : x i - x i = 0 := by ext q; simp
      rw [h0, initVec_zero, add_zero]
      exact VecReach.refl P e _
    | @step j hij ih =>
      have hdiff : x (j + 1) - x i = (x j - x i) + (x (j + 1) - x j) := by
        ext q
        have h1 : x i q ≤ x j q := hmono_le hij q
        have h2 : x j q ≤ x (j + 1) q := hmono j q
        simp only [Pi.sub_apply, Pi.add_apply]; omega
      rw [hdiff, initVec_add, ← add_assoc]
      exact (ih.add_right _).trans (hseq_step j)
  -- Step 2: Finite box cover of `outputStableSet P e b` + pigeonhole + Dickson's Lemma `natVec_wqo`.
  obtain ⟨B, hB_sub, hB_eq⟩ := outputStableSet_eq_finite_union_boxes P e b
  have hbox_of : ∀ n, ∃ p ∈ B, (seq n).1 ∈ CoordBox p.1 p.2 := by
    intro n
    have hmem : (seq n).1 ∈ ⋃ p ∈ B, CoordBox p.1 p.2 := hB_eq ▸ (seq n).2.2
    rcases Set.mem_iUnion.1 hmem with ⟨p, hp⟩
    rcases Set.mem_iUnion.1 hp with ⟨hpB, hbox⟩
    exact ⟨p, hpB, hbox⟩
  let tag : ℕ → { p // p ∈ B } := fun n => ⟨Classical.choose (hbox_of n), (Classical.choose_spec (hbox_of n)).1⟩
  have htag_box : ∀ n, (seq n).1 ∈ CoordBox (tag n).1.1 (tag n).1.2 := fun n =>
    (Classical.choose_spec (hbox_of n)).2
  -- Pigeonhole over finite `B`: some box `p₀ ∈ B` is hit infinitely often.
  have hinf_box : ∃ p₀ : { p // p ∈ B }, Set.Infinite { n : ℕ | tag n = p₀ } := by
    by_contra hall
    push Not at hall
    have hunion : (Set.univ : Set ℕ) = ⋃ p₀ : { p // p ∈ B }, { n : ℕ | tag n = p₀ } := by
      ext n; simp
    have hfin_univ : (Set.univ : Set ℕ).Finite := by
      rw [hunion]
      exact Set.finite_iUnion hall
    exact Set.infinite_univ hfin_univ
  obtain ⟨p₀, hp₀_inf⟩ := hinf_box
  let sub : ℕ ↪ ℕ := (hp₀_inf.natEmbedding _).trans (Function.Embedding.subtype _)
  -- Extract a strictly increasing subsequence `idx : ℕ → ℕ` inside `{ n | tag n = p₀ }`.
  let idx : ℕ → ℕ := Nat.rec (sub 0) fun n prev =>
    Classical.choose (hp₀_inf.exists_gt prev)
  have hidx_tag : ∀ n, tag (idx n) = p₀ := by
    intro n
    cases n with
    | zero => exact (hp₀_inf.natEmbedding _ 0).2
    | succ n => exact (Classical.choose_spec (hp₀_inf.exists_gt (idx n))).1
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n =>
    (Classical.choose_spec (hp₀_inf.exists_gt (idx n))).2
  -- Apply live `KM69OmegaMarkingAndVASCore.natVec_wqo m` to `n ↦ (seq (idx n)).1`.
  obtain ⟨a, c, hac, hle⟩ := natVec_wqo m (fun n => (seq (idx n)).1)
  let i := idx a
  let j := idx c
  have hij : i < j := hidx_strict hac
  have hci_box : (seq i).1 ∈ CoordBox p₀.1.1 p₀.1.2 := hidx_tag a ▸ htag_box i
  have hcj_box : (seq j).1 ∈ CoordBox p₀.1.1 p₀.1.2 := hidx_tag c ▸ htag_box j
  -- Show `x j - x i ∈ pumpSubmonoid P e (seq i).1 p₀.1.2`.
  have hpump : x j - x i ∈ pumpSubmonoid P e (seq i).1 p₀.1.2 := by
    refine ⟨(seq j).1 - (seq i).1, CoordBox.sub_supp hci_box hcj_box, ?_⟩
    have hadd_eq : (seq i).1 + ((seq j).1 - (seq i).1) = (seq j).1 := by
      ext q; exact Nat.add_sub_of_le (hle q)
    rw [hadd_eq]
    exact hseq_trans hij.le
  -- Conclude via `extendable_linear_subset_output` on `L = ⟨x i, [x j - x i]⟩`.
  have hxi_ne : x i ≠ 0 := by
    intro h0
    apply hpos
    ext q
    have hle0 : x 0 q ≤ x i q := hmono_le (Nat.zero_le i) q
    have hi0 : x i q = 0 := congrFun h0 q
    change x 0 q = 0
    omega
  let L : GSLinearSet k := ⟨x i, [x j - x i]⟩
  have hL := extendable_linear_subset_output hP (hB_sub p₀.1 p₀.2) hci_box L hxi_ne (seq i).2.1
    (fun p hp => by simp only [L, List.mem_singleton] at hp; rw [hp]; exact hpump)
  refine ⟨i, j, hij, fun t => hL _ ?_⟩
  rw [GSLinearSet.mem_toSet]
  refine ⟨fun _ => t, ?_⟩
  simp [L]

/-! ## Section 4: Definable-extension semilinearity bridges -/

/-- A **definable-extension linear witness** for `(P, e, b)` is a concrete linear set `L` with
nonempty base `L.base ≠ 0` anchored at a box `CoordBox v F ⊆ outputStableSet P e b` whose periods
all belong to `pumpSubmonoid P e c F`. -/
structure DefinableExtensionWitness {Q : Type*} {k m : ℕ} [DecidableEq Q]
    (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m) (b : Bool) where
  -- Concrete linear set in input space `ℕ^k`.
  lin : GSLinearSet k
  -- Nonempty base input vector.
  base_ne_zero : lin.base ≠ 0
  -- Target box base vector in `ℕ^m`.
  boxBase : Fin m → ℕ
  -- Free coordinate set of the target box.
  boxFree : Finset (Fin m)
  -- The target box is contained in the `b`-stable set.
  box_subset : CoordBox boxBase boxFree ⊆ outputStableSet P e b
  -- Stabilizing target configuration reached from `lin.base`.
  target : Fin m → ℕ
  -- Membership of `target` in the target box.
  target_mem : target ∈ CoordBox boxBase boxFree
  -- Reachability from `initVec P e lin.base` to `target`.
  base_reach : VecReach P e (initVec P e lin.base) target
  -- Every period vector belongs to the definable-extension pumping submonoid at `(target, boxFree)`.
  periods_pump : ∀ p ∈ lin.periods, p ∈ pumpSubmonoid P e target boxFree

/-- **Definable-extension finite-cover semilinearity theorem:**
if `S \ {0}` is covered by a finite list of `DefinableExtensionWitness P e true` records for a
protocol `P` stably computing `S`, then `S` is semilinear (`IsSemilinear S`). -/
theorem aaer07_semilinear_of_finite_extension_cover {Q : Type*} {k m : ℕ} [DecidableEq Q]
    {P : PopProtocol Q (Fin k)} {e : Q ≃ Fin m} {ψ : Multiset (Fin k) → Bool}
    (hP : P.StablyComputes ψ) {S : Set (Fin k → ℕ)}
    (hS : ∀ x, ψ (ofCountVec x) = true ↔ x ∈ S)
    (W : List (DefinableExtensionWitness P e true))
    (hcov : ∀ x ∈ S, x ≠ 0 → ∃ w ∈ W, x ∈ w.lin.toSet) :
    IsSemilinear S := by
  let T : GSSemilinearSet k := ⟨W.map DefinableExtensionWitness.lin⟩
  have hT_eq : T.toSet = S \ {(0 : Fin k → ℕ)} := by
    ext x
    simp only [T, GSSemilinearSet.mem_toSet, List.mem_map, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨w, hwW, rfl⟩, hxw⟩
      have hψ := extendable_linear_subset_output hP w.box_subset w.target_mem w.lin
        w.base_ne_zero w.base_reach w.periods_pump x hxw
      refine ⟨(hS x).1 hψ, ?_⟩
      rw [GSLinearSet.mem_toSet] at hxw
      obtain ⟨n, rfl⟩ := hxw
      intro h0
      apply w.base_ne_zero
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      change w.lin.base i = 0
      omega
    · rintro ⟨hxS, hx0⟩
      obtain ⟨w, hwW, hxw⟩ := hcov x hxS hx0
      exact ⟨w.lin, ⟨w, hwW, rfl⟩, hxw⟩
  have hT_sl : IsSemilinear (S \ {(0 : Fin k → ℕ)}) := hT_eq ▸ T.isSemilinear
  by_cases h0 : (0 : Fin k → ℕ) ∈ S
  · have hEq : S = (S \ {0}) ∪ {0} := by
      ext x; by_cases hx : x = 0 <;> simp [hx, h0]
    rw [hEq]
    exact hT_sl.union (isSemilinear_singleton 0)
  · have hEq : S = S \ {0} := by
      ext x; by_cases hx : x = 0 <;> simp [hx, h0]
    rw [hEq]
    exact hT_sl

/-- Every subtractive additive submonoid `M ⊆ ℕ^k` (`x, y ∈ M ∧ x ≤ y → y - x ∈ M`) is finitely
generated by its `≤`-minimal nonzero elements (via Dickson's Lemma `minimalElements_finite`), and
is therefore a single linear (hence semilinear) set. -/
theorem subtractive_submonoid_isSemilinear {k : ℕ} (M : AddSubmonoid (Fin k → ℕ))
    (hsub : ∀ x ∈ M, ∀ y ∈ M, x ≤ y → y - x ∈ M) :
    IsSemilinear (M : Set (Fin k → ℕ)) := by
  classical
  let B : Set (Fin k → ℕ) := minimalElements ((M : Set (Fin k → ℕ)) \ {0})
  have hB_fin : B.Finite := minimalElements_finite _
  let L : GSLinearSet k := ⟨0, hB_fin.toFinset.toList⟩
  refine ⟨GSSemilinearSet.ofLinear L, Set.ext fun x => ?_⟩
  simp only [GSSemilinearSet.ofLinear, GSSemilinearSet.mem_toSet, List.mem_singleton, exists_eq_left,
    GSLinearSet.mem_toSet_iff_closure, L, zero_add, Finset.mem_toList,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hle : AddSubmonoid.closure B ≤ M := AddSubmonoid.closure_le.2 fun b hb => hb.1.1
    exact hle hy
  · intro hx
    refine ⟨x, ?_, rfl⟩
    -- Strong induction on the `ℓ₁` norm `∑ i, x i`.
    induction hn : (∑ i : Fin k, x i) using Nat.strong_induction_on generalizing x with
    | _ N ih =>
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem _
      · obtain ⟨b, hbB, hbx⟩ := exists_minimalElement_le (S := (M : Set (Fin k → ℕ)) \ {0}) ⟨hx, hx0⟩
        have hb0 : b ≠ 0 := hbB.1.2
        have hb_pos : 0 < ∑ i : Fin k, b i := by
          have : ∃ i, b i ≠ 0 := by
            by_contra h
            push Not at h
            exact hb0 (funext h)
          obtain ⟨i, hi⟩ := this
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
        have hrem_mem : x - b ∈ M := hsub b hbB.1.1 x hx hbx
        have hrem_sum : ∑ i : Fin k, (x - b) i < N := by
          have hadd : ∑ i : Fin k, ((x - b) i + b i) = ∑ i : Fin k, x i :=
            Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hbx i)
          rw [Finset.sum_add_distrib] at hadd
          omega
        have hrem_cl : x - b ∈ AddSubmonoid.closure B := ih _ hrem_sum (x - b) hrem_mem rfl
        have hEq : x = b + (x - b) := by
          ext i; exact (Nat.add_sub_of_le (hbx i)).symm
        rw [hEq]
        exact add_mem (AddSubmonoid.subset_closure hbB) hrem_cl

/-- Any upward-closed set `S ⊆ ℕ^k` (in particular, any upward-closed stably computable predicate)
is unconditionally semilinear via live `isSemilinear_of_isUpperSet`. -/
theorem stablyComputable_isSemilinear_of_isUpperSet {k : ℕ} {S : Set (Fin k → ℕ)}
    (_hS : SetStablyComputable S) (hup : IsUpperSet S) : IsSemilinear S :=
  isSemilinear_of_isUpperSet hup

/-- Any downward-closed set `S ⊆ ℕ^k` (in particular, any downward-closed stably computable
predicate) is unconditionally semilinear via `isSemilinear_of_isUpperSet` and
`isSemilinear_compl`. -/
theorem stablyComputable_isSemilinear_of_isLowerSet {k : ℕ} {S : Set (Fin k → ℕ)}
    (_hS : SetStablyComputable S) (hlo : IsLowerSet S) : IsSemilinear S := by
  have hup : IsUpperSet Sᶜ := fun a b hab ha hb => ha (hlo hab hb)
  have hcc := isSemilinear_compl (isSemilinear_of_isUpperSet hup)
  simpa [compl_compl] using hcc

/-! ## Section 5: Unconditional non-semilinear impossibility corollaries -/

/-- Helper: extract chain pumping directly from `SetStablyComputable S`. -/
theorem setStablyComputable_chain_pumping {k : ℕ} {S : Set (Fin k → ℕ)}
    (hS : SetStablyComputable S) (x : ℕ → (Fin k → ℕ))
    (hmono : ∀ n, x n ≤ x (n + 1)) (hpos : x 0 ≠ 0) (hmem : ∀ n, x n ∈ S) :
    ∃ i j : ℕ, i < j ∧ ∀ t : ℕ, x i + t • (x j - x i) ∈ S := by
  classical
  obtain ⟨ψ, ⟨Q, hQ, P, hP⟩, hψ⟩ := hS
  have : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have hout : ∀ n, ψ (ofCountVec (x n)) = true := fun n => by
    rw [hψ (ofCountVec (x n)), countVec_ofCountVec]
    exact hmem n
  obtain ⟨i, j, hij, hpump⟩ := aaer07_chain_pumping_surgery (e := e) hP true x hmono hpos hout
  refine ⟨i, j, hij, fun t => ?_⟩
  have ht := hpump t
  rw [hψ, countVec_ofCountVec] at ht
  exact ht

/-- **Impossibility Corollary 1 (`parabola_not_stablyComputable`):**
the parabola `{(n, n²)}` (`GS66PresburgerSemilinearTheorem.parabolaSet`, already proved
non-semilinear by `parabola_not_semilinear`) is NOT stably computable by any finite-state
population protocol. -/
theorem parabola_not_stablyComputable : ¬ SetStablyComputable parabolaSet := by
  intro hS
  let x : ℕ → (Fin 2 → ℕ) := fun n => ![n + 1, (n + 1) * (n + 1)]
  have hmono : ∀ n, x n ≤ x (n + 1) := fun n i => by
    fin_cases i
    · simp [x]
    · simp [x]; nlinarith
  have hpos : x 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [x] at this
  have hmem : ∀ n, x n ∈ parabolaSet := fun n => by
    simp [parabolaSet, x]
  obtain ⟨i, j, hij, hpump⟩ := setStablyComputable_chain_pumping hS x hmono hpos hmem
  have h2 := hpump 2
  simp only [parabolaSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
  have hle0 : i + 1 ≤ j + 1 := by omega
  have hle1 : (i + 1) * (i + 1) ≤ (j + 1) * (j + 1) := by nlinarith
  zify [hle0, hle1] at h2
  nlinarith

/-- **Impossibility Corollary 2 (`mulGraph_not_stablyComputable`):**
the multiplication graph `{(a, b, a · b)}` (`GS66PresburgerSemilinearTheorem.mulGraphSet`, already
proved non-semilinear by `mulGraph_not_semilinear`) is NOT stably computable by any finite-state
population protocol. -/
theorem mulGraph_not_stablyComputable : ¬ SetStablyComputable mulGraphSet := by
  intro hS
  let x : ℕ → (Fin 3 → ℕ) := fun n => ![n + 1, n + 1, (n + 1) * (n + 1)]
  have hmono : ∀ n, x n ≤ x (n + 1) := fun n i => by
    fin_cases i
    · simp [x]
    · simp [x]
    · simp [x]; nlinarith
  have hpos : x 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [x] at this
  have hmem : ∀ n, x n ∈ mulGraphSet := fun n => by
    simp [mulGraphSet, x]
  obtain ⟨i, j, hij, hpump⟩ := setStablyComputable_chain_pumping hS x hmono hpos hmem
  have h2 := hpump 2
  simp [mulGraphSet, x] at h2
  have hij_le : i ≤ j := hij.le
  have hle1 : (i + 1) * (i + 1) ≤ (j + 1) * (j + 1) := by nlinarith
  zify [hij_le, hle1] at h2
  nlinarith

/-- **Impossibility Corollary 3 (`expGraph_not_stablyComputable`):**
the exponential graph `{(n, 2^n)}` (`GS66PresburgerSemilinearTheorem.expGraphSet`) is NOT stably
computable by any finite-state population protocol. -/
theorem expGraph_not_stablyComputable : ¬ SetStablyComputable expGraphSet := by
  intro hS
  let x : ℕ → (Fin 2 → ℕ) := fun n => ![n + 1, 2 ^ (n + 1)]
  have hmono : ∀ n, x n ≤ x (n + 1) := fun n i => by
    fin_cases i
    · simp [x]
    · simp [x]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : x 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [x] at this
  have hmem : ∀ n, x n ∈ expGraphSet := fun n => by
    simp [expGraphSet, x]
  obtain ⟨i, j, hij, hpump⟩ := setStablyComputable_chain_pumping hS x hmono hpos hmem
  have h2 := hpump 2
  simp only [expGraphSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
  have hpow_le : 2 ^ (i + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp_ge : j + 2 ≤ i + 1 + 2 * (j + 1 - (i + 1)) := by omega
  have hpow_big : 2 ^ (j + 2) ≤ 2 ^ (i + 1 + 2 * (j + 1 - (i + 1))) :=
    Nat.pow_le_pow_right (by omega) hexp_ge
  have hpow_pos : 0 < 2 ^ (i + 1) := Nat.pow_pos (by omega)
  have hlhs : 2 ^ (i + 1) + 2 * (2 ^ (j + 1) - 2 ^ (i + 1)) < 2 ^ (j + 2) := by
    have hsq : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    omega
  omega

/-- **Impossibility Corollary 4 (`squares1D_not_stablyComputable`):**
the 1D set of perfect squares `{n²}` (`lift1D squares1D`) is NOT stably computable by any
finite-state population protocol. -/
theorem squares1D_not_stablyComputable : ¬ SetStablyComputable (lift1D squares1D) := by
  intro hS
  let x : ℕ → (Fin 1 → ℕ) := fun n => ![(n + 1) * (n + 1)]
  have hmono : ∀ n, x n ≤ x (n + 1) := fun n i => by
    fin_cases i
    simp [x]; nlinarith
  have hpos : x 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [x] at this
  have hmem : ∀ n, x n ∈ lift1D squares1D := fun n => ⟨n + 1, by simp [x]⟩
  obtain ⟨i, j, hij, hpump⟩ := setStablyComputable_chain_pumping hS x hmono hpos hmem
  set a : ℕ := (i + 1) * (i + 1)
  set d : ℕ := (j + 1) * (j + 1) - a
  have hd_pos : 0 < d := by
    have hlt : (i + 1) * (i + 1) < (j + 1) * (j + 1) := by nlinarith
    dsimp only [a, d]; omega
  have ht1 := hpump d
  have ht2 := hpump (d + 1)
  simp only [lift1D, squares1D, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, x, Matrix.cons_val_zero] at ht1 ht2
  obtain ⟨m₁, hm₁⟩ := ht1
  obtain ⟨m₂, hm₂⟩ := ht2
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hm₁_ge : d < m₁ := by nlinarith
  have hm₂_gt : m₁ < m₂ := by nlinarith
  have hm₂_ge : m₁ + 1 ≤ m₂ := hm₂_gt
  nlinarith

/-- The irrational-slope cone `{(a, b) ∈ ℕ² | 2 a² ≤ b²}` (i.e., `b ≥ √2 · a`), which is an
additive submonoid of `ℕ²` that is not semilinear. -/
def irrationalSlopeSet : Set (Fin 2 → ℕ) :=
  { x | 2 * x 0 * x 0 ≤ x 1 * x 1 }

/-- Pell sequence `(p_n, q_n)` solving `p_n² - 2 q_n² = 1` with `q_0 = 2, p_0 = 3`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | n + 1 =>
    let (p, q) := pellPair n
    (3 * p + 4 * q, 2 * p + 3 * q)

/-- Every Pell pair `(p_n, q_n)` satisfies `p_n² = 2 q_n² + 1` and `2 ≤ q_n`. -/
theorem pellPair_spec (n : ℕ) :
    (pellPair n).1 * (pellPair n).1 = 2 * (pellPair n).2 * (pellPair n).2 + 1 ∧
      2 ≤ (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    rcases ih with ⟨heq, hq⟩
    simp only [pellPair]
    constructor
    · nlinarith
    · omega

/-- The Pell sequence is strictly increasing in both coordinates. -/
theorem pellPair_strictMono_fst : StrictMono (fun n => (pellPair n).1) :=
  strictMono_nat_of_lt_succ fun n => by
    have hq := (pellPair_spec n).2
    simp only [pellPair]; omega

/-- The second coordinate `q_n` of the Pell sequence is strictly increasing. -/
theorem pellPair_strictMono_snd : StrictMono (fun n => (pellPair n).2) :=
  strictMono_nat_of_lt_succ fun n => by
    have ⟨heq, hq⟩ := pellPair_spec n
    simp only [pellPair]; nlinarith

/-- **Impossibility Corollary 5 (`irrationalSlope_not_stablyComputable`):**
even though `{(a, b) ∈ ℕ² | 2 a² ≤ b²}` is an additive submonoid (a convex cone), it is NOT stably
computable by any finite-state population protocol (proved via Pell convergents and
`setStablyComputable_chain_pumping`). -/
theorem irrationalSlope_not_stablyComputable : ¬ SetStablyComputable irrationalSlopeSet := by
  intro hS
  let x : ℕ → (Fin 2 → ℕ) := fun n => ![(pellPair n).2, (pellPair n).1]
  have hmono : ∀ n, x n ≤ x (n + 1) := fun n i => by
    fin_cases i
    · exact (pellPair_strictMono_snd (Nat.lt_succ_self n)).le
    · exact (pellPair_strictMono_fst (Nat.lt_succ_self n)).le
  have hpos : x 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [x, pellPair] at this
  have hmem : ∀ n, x n ∈ irrationalSlopeSet := fun n => by
    have h1 := (pellPair_spec n).1
    simp only [irrationalSlopeSet, Set.mem_ofPred_eq, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  obtain ⟨i, j, hij, hpump⟩ := setStablyComputable_chain_pumping hS x hmono hpos hmem
  set qi : ℕ := (pellPair i).2
  set pi : ℕ := (pellPair i).1
  set qj : ℕ := (pellPair j).2
  set pj : ℕ := (pellPair j).1
  have hqi_lt : qi < qj := pellPair_strictMono_snd hij
  have hpi_lt : pi < pj := pellPair_strictMono_fst hij
  have hpi_eq : pi * pi = 2 * qi * qi + 1 := (pellPair_spec i).1
  have hpj_eq : pj * pj = 2 * qj * qj + 1 := (pellPair_spec j).1
  -- Show `(pj - pi)² + 2 ≤ 2 * (qj - qi)²` via `(pi * pj)² - (2 * qi * qj + 1)² = 2 * (qj - qi)² > 0`.
  have hcross : 2 * qi * qj + 2 ≤ pi * pj := by
    have hsq : (2 * qi * qj + 1) * (2 * qi * qj + 1) < (pi * pj) * (pi * pj) := by
      have h1 : (pi * pj) * (pi * pj) = (2 * qi * qi + 1) * (2 * qj * qj + 1) := by
        calc (pi * pj) * (pi * pj) = (pi * pi) * (pj * pj) := by ring
          _ = (2 * qi * qi + 1) * (2 * qj * qj + 1) := by rw [hpi_eq, hpj_eq]
      nlinarith
    by_contra hle
    have hle1 : pi * pj ≤ 2 * qi * qj + 1 := by omega
    have := Nat.mul_le_mul hle1 hle1
    omega
  set dq : ℕ := qj - qi
  set dp : ℕ := pj - pi
  have hslope : (dp : ℤ) * dp + 2 ≤ 2 * (dq : ℤ) * dq := by
    have hdq : (dq : ℤ) = (qj : ℤ) - (qi : ℤ) := Nat.cast_sub hqi_lt.le
    have hdp : (dp : ℤ) = (pj : ℤ) - (pi : ℤ) := Nat.cast_sub hpi_lt.le
    have hpiZ : (pi : ℤ) * pi = 2 * qi * qi + 1 := by exact_mod_cast hpi_eq
    have hpjZ : (pj : ℤ) * pj = 2 * qj * qj + 1 := by exact_mod_cast hpj_eq
    have hcrZ : 2 * (qi : ℤ) * qj + 2 ≤ (pi : ℤ) * pj := by exact_mod_cast hcross
    nlinarith
  -- Choose `t = pi * dp + 1`; then `(pi + t * dp)² < 2 * (qi + t * dq)²`.
  let t : ℕ := pi * dp + 1
  have ht := hpump t
  simp only [irrationalSlopeSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
  have htZ : 2 * ((qi : ℤ) + t * dq) * ((qi : ℤ) + t * dq) ≤
      ((pi : ℤ) + t * dp) * ((pi : ℤ) + t * dp) := by exact_mod_cast ht
  have hpiZ : (pi : ℤ) * pi = 2 * qi * qi + 1 := by exact_mod_cast hpi_eq
  have ht_def : (t : ℤ) = (pi : ℤ) * dp + 1 := by exact_mod_cast rfl
  have ht_pos : (1 : ℤ) ≤ (t : ℤ) := by omega
  have hquad : 2 * (t : ℤ) * (t : ℤ) ≤ (t : ℤ) * (t : ℤ) * (2 * (dq : ℤ) * dq - (dp : ℤ) * dp) := by
    have : (2 : ℤ) ≤ 2 * (dq : ℤ) * dq - (dp : ℤ) * dp := by linarith
    nlinarith
  have hlin : (t : ℤ) * ((pi : ℤ) * dp) ≤ (t : ℤ) * (t : ℤ) - (t : ℤ) := by nlinarith
  have hneg_cross : (0 : ℤ) ≤ 4 * (t : ℤ) * (qi : ℤ) * dq := by positivity
  nlinarith

/-- **Master `AAER 2007` Converse & Impossibility Bundle:**
packages the downward-closed semilinearity and finite Dickson box decomposition of `b`-stable sets,
chain-pumping surgery, and the simultaneous non-semilinearity (`GS66`) and population-protocol
impossibility (`AAER 2007`) of `y = x²` (`parabolaSet`), `z = x · y` (`mulGraphSet`),
`y = 2^x` (`expGraphSet`), `{n²}` (`squares1D`), and `2 a² ≤ b²` (`irrationalSlopeSet`). -/
theorem aaer07_converse_and_impossibility_master :
    (¬ IsSemilinear parabolaSet ∧ ¬ SetStablyComputable parabolaSet) ∧
    (¬ IsSemilinear mulGraphSet ∧ ¬ SetStablyComputable mulGraphSet) ∧
    (¬ IsSemilinear expGraphSet ∧ ¬ SetStablyComputable expGraphSet) ∧
    (¬ IsSemilinear (lift1D squares1D) ∧ ¬ SetStablyComputable (lift1D squares1D)) ∧
    ¬ SetStablyComputable irrationalSlopeSet :=
  ⟨⟨parabola_not_semilinear, parabola_not_stablyComputable⟩,
    ⟨mulGraph_not_semilinear, mulGraph_not_stablyComputable⟩,
    ⟨expGraph_not_semilinear, expGraph_not_stablyComputable⟩,
    ⟨squares1D_not_semilinear, squares1D_not_stablyComputable⟩,
    irrationalSlope_not_stablyComputable⟩

/-- Concrete `decide` witnesses for the Pell convergents `(3, 2), (17, 12), (99, 70)` and the
`t = 2` parabola pumping discrepancy `(2j - i + 1)² > 2(j+1)² - (i+1)²` across `0 ≤ i < j < 5`. -/
theorem aaer07_concrete_witnesses :
    pellPair 0 = (3, 2) ∧
    pellPair 1 = (17, 12) ∧
    pellPair 2 = (99, 70) ∧
    ((List.range 5).all fun i => (List.range 5).all fun j =>
      !(i < j) || ((2 * j - i + 1) ^ 2 > 2 * (j + 1) ^ 2 - (i + 1) ^ 2)) = true := by
  decide

end PNP.PopulationProtocolSemilinearConverseTheorem
