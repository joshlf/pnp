/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import PNP.CriticalBlockSensitivityCore
import PNP.GPWQueryToCommLiftingTheorem

/-!
# Lifting Critical Block Sensitivity to Communication Complexity

This module develops the communication side of Mika Göös and Toniann Pitassi,
*"Communication Lower Bounds via Critical Block Sensitivity"*, *SIAM Journal on Computing*
47(5):1778–1806 (2018), `doi:10.1137/16m1082007` (*STOC 2014*, `doi:10.1145/2591796.2591838`),
on top of the measure `cbs` from `PNP.CriticalBlockSensitivityCore`.

## Main results

1. **Deterministic lifting with the index gadget (`gp_det_cbs_lifting`).** If `cbs(R) ≥ k`,
   then every deterministic protocol for the lifted problem `R ∘ Ind_m^n` (`m = M⁵`,
   `M ≥ 256 n`) sends at least `k · log₂ M / 2` bits. The proof combines
   `cbsGe_le_dtDepth` with the deterministic query-to-communication lifting theorem
   `PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel` of Göös, Pitassi, and Watson. The matching
   upper bound `D(R ∘ Ind_m^n) ≤ D^{dt}(R) · (log₂ m + 2)` is restated as `gp_det_upper`.
2. **The versatile gadget `VER` (Section 2 of the paper).** `ver : ZMod 4 → ZMod 4 → Bool` with
   `ver x y = 1 ↔ x + y ∈ {2, 3}` embeds `AND` (`ver_bitZ`), is flippable (`ver_add_two`), and is
   random-self-reducible: for every input `(u, v)`, the eight seeds `s : Bool × ZMod 4` map
   bijectively onto the eight inputs with the same gadget value (`ver_rsr`, `rsr_exists`,
   `rsr_injective`).
3. **The Göös–Pitassi reduction (`gp_cbs_reduction`, Section 3.2 of the paper).** For every total
   search problem `R` with `cbs(R) ≥ k` and every public-coin randomized protocol `P` that solves
   `R ∘ VER^n` with error `ε < 1/2`, there is a public-coin protocol `Q` on `k`-bit inputs with
   cost at most that of `P` that accepts every disjoint pair `(a, b)` with probability at least
   `1 - ε` and rejects every uniquely intersecting pair with probability at least `1/2`. This is
   the paper's Lemma 15 together with the three-step reduction (the `AND` embedding, the
   flipping of blocks where the critical input is `1`, and the random self-reduction). The
   function `f ⊆ S` of the paper is `mlf`, the most likely feasible output.
4. **An unconditional randomized lower bound (`ip_rand_lower_bound`).** Lindsey's lemma
   (`lindsey_sq`) and the discrepancy method (`corr_le`) show that every public-coin protocol
   computing inner product mod `2` on `k` bits with error `ε ≤ 1/2` satisfies
   `(1 - 2ε)² · 2^k ≤ 4^{cost}`; deterministic protocols need `k ≤ 2 · cost`.
5. **Simulation upper bound (`ver_cc_upper`).** A depth-`d` decision tree for `R` yields a
   `3d`-bit deterministic protocol for `R ∘ VER^n`.

## Scope

The numeric randomized bound `R_ε(S ∘ VER^n) = Ω(cbs(S))` of the paper (Theorem 1) also needs
the randomized lower bound `Ω(k)` for unique disjointness (Kalyanasundaram–Schnitger,
Razborov). That lower bound is not proved here. The corollary `gp_rand_cbs_lifting_of_udisj`
derives the numeric bound from the named hypothesis `UDisjHard`; everything else in this module
is unconditional. The companion module `PNP.GoosPitassiTseitinAndTreeCPLB` gives an
unconditional randomized `Ω(k)` bound for a lifted Tseitin problem whose lifted solution is the
inner-product function.
-/

namespace PNP.GoosPitassiCBSLiftingEngine

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtSolvesRel HasRelDTDepth DetCommProtocol
  HasRelCCCost liftedRel gpw_trivial_cc_upper_bound_rel)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_rel)
open PNP.CriticalBlockSensitivityCore

/-! ## Section 1: Deterministic lifting with the index gadget -/

/-- **Deterministic critical-block-sensitivity lifting.** If `cbs(R) ≥ k` and the lifted
problem `R ∘ Ind_{M⁵}^n` has a deterministic protocol of cost `c` (with `1 ≤ n` and
`256 n ≤ M`), then `k · log₂ M ≤ 2c` and `k · log₂ M⁵ ≤ 12c`. -/
theorem gp_det_cbs_lifting {n M c k : ℕ} {O : Type} {R : Assignment n → O → Prop}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M) (hk : CbsGe R k)
    (hcc : HasRelCCCost (liftedRel R (M ^ 5)) c) :
    k * Nat.log 2 M ≤ 2 * c ∧ k * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨d, ⟨t, htd, hts⟩, h1, h2⟩ := gpw_lifting_rel hn hM hcc
  have hkd : k ≤ d := (cbsGe_le_dtDepth hk t hts).trans htd
  exact ⟨(Nat.mul_le_mul_right _ hkd).trans h1, (Nat.mul_le_mul_right _ hkd).trans h2⟩

/-- The numeric form of `gp_det_cbs_lifting`: `cbs(R) · log₂ M ≤ 2 · D(R ∘ Ind_{M⁵}^n)`. -/
theorem gp_det_cbs_lifting_cbs {n M c : ℕ} {O : Type} {R : Assignment n → O → Prop}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M) (hcc : HasRelCCCost (liftedRel R (M ^ 5)) c) :
    cbs R * Nat.log 2 M ≤ 2 * c := by
  rcases cbs_spec R with h0 | hc
  · simp [h0]
  · exact (gp_det_cbs_lifting hn hM hc hcc).1

/-- The trivial simulation upper bound for the index gadget:
`D(R ∘ Ind_m^n) ≤ D^{dt}(R) · (log₂ m + 2)`. -/
theorem gp_det_upper {n m d : ℕ} {O : Type} {R : Assignment n → O → Prop} (hm : 0 < m)
    (hdt : HasRelDTDepth R d) : HasRelCCCost (liftedRel R m) (d * (Nat.log 2 m + 2)) :=
  gpw_trivial_cc_upper_bound_rel hm hdt

/-! ## Section 2: The versatile gadget `VER` -/

/-- The gadget `VER : ℤ₄ × ℤ₄ → {0, 1}` of Göös–Pitassi: `ver x y = 1` iff `x + y ∈ {2, 3}`. -/
def ver (a b : ZMod 4) : Bool := decide (2 ≤ (a + b).val)

/-- A Boolean as an element of `ZMod 4`. -/
def bitZ (b : Bool) : ZMod 4 := if b then 1 else 0

/-- `AND ≤ VER`: on inputs in `{0, 1}`, `VER` is the `AND` function. -/
theorem ver_bitZ : ∀ a b : Bool, ver (bitZ a) (bitZ b) = (a && b) := by
  decide

/-- `VER` is flippable: `¬VER(x, y) = VER(x + 2, y)`. -/
theorem ver_add_two : ∀ a b : ZMod 4, ver (a + 2) b = !ver a b := by
  decide

/-- Alice's half of the random self-reduction of `VER` with seed `s`. -/
def rsrA (s : Bool × ZMod 4) (u : ZMod 4) : ZMod 4 := (if s.1 then 1 - u else u) + s.2

/-- Bob's half of the random self-reduction of `VER` with seed `s`. -/
def rsrB (s : Bool × ZMod 4) (v : ZMod 4) : ZMod 4 := (if s.1 then -v else v) - s.2

/-- The random self-reduction preserves the value of `VER`. -/
theorem ver_rsr : ∀ (s : Bool × ZMod 4) (u v : ZMod 4), ver (rsrA s u) (rsrB s v) = ver u v := by
  decide

/-- The random self-reduction reaches every input with the same `VER` value. -/
theorem rsr_exists : ∀ u v u' v' : ZMod 4, ver u' v' = ver u v →
    ∃ s : Bool × ZMod 4, rsrA s u = u' ∧ rsrB s v = v' := by
  decide

/-- Distinct seeds give distinct outputs, so the random self-reduction is a bijection from the
eight seeds onto the eight inputs with the same `VER` value. -/
theorem rsr_injective : ∀ (u v : ZMod 4) (s s' : Bool × ZMod 4),
    rsrA s u = rsrA s' u → rsrB s v = rsrB s' v → s = s' := by
  decide

/-- The `VER`-lifted input: `verAssign x y j = ver (x j) (y j)`. -/
def verAssign {n : ℕ} (x y : Fin n → ZMod 4) : Assignment n := fun j => ver (x j) (y j)

/-- The lifted search problem `R ∘ VER^n`. -/
def liftVer {n : ℕ} {O : Type} (R : Assignment n → O → Prop) :
    (Fin n → ZMod 4) → (Fin n → ZMod 4) → O → Prop :=
  fun x y o => R (verAssign x y) o

/-! ## Section 3: Protocol combinators and public-coin randomized protocols -/

section Combinators

variable {X Y X' Y' O O' : Type}

/-- Precompose a protocol with input maps for Alice and Bob (no communication is needed). -/
def protoComap (fa : X' → X) (fb : Y' → Y) : DetCommProtocol X Y O → DetCommProtocol X' Y' O
  | .leaf o => .leaf o
  | .alice f l r => .alice (fun x => f (fa x)) (protoComap fa fb l) (protoComap fa fb r)
  | .bob g l r => .bob (fun y => g (fb y)) (protoComap fa fb l) (protoComap fa fb r)

/-- Postcompose a protocol with an output map. -/
def protoMap (h : O → O') : DetCommProtocol X Y O → DetCommProtocol X Y O'
  | .leaf o => .leaf (h o)
  | .alice f l r => .alice f (protoMap h l) (protoMap h r)
  | .bob g l r => .bob g (protoMap h l) (protoMap h r)

/-- Evaluation of `protoComap`. -/
theorem protoComap_eval (fa : X' → X) (fb : Y' → Y) :
    ∀ (P : DetCommProtocol X Y O) (x : X') (y : Y'),
      (protoComap fa fb P).eval x y = P.eval (fa x) (fb y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      simp only [protoComap, DetCommProtocol.eval, protoComap_eval fa fb l,
        protoComap_eval fa fb r]
  | .bob g l r, x, y => by
      simp only [protoComap, DetCommProtocol.eval, protoComap_eval fa fb l,
        protoComap_eval fa fb r]

/-- `protoComap` does not change the cost. -/
theorem protoComap_ccCost (fa : X' → X) (fb : Y' → Y) :
    ∀ P : DetCommProtocol X Y O, (protoComap fa fb P).ccCost = P.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp only [protoComap, DetCommProtocol.ccCost, protoComap_ccCost fa fb l,
        protoComap_ccCost fa fb r]
  | .bob _ l r => by
      simp only [protoComap, DetCommProtocol.ccCost, protoComap_ccCost fa fb l,
        protoComap_ccCost fa fb r]

/-- Evaluation of `protoMap`. -/
theorem protoMap_eval (h : O → O') :
    ∀ (P : DetCommProtocol X Y O) (x : X) (y : Y), (protoMap h P).eval x y = h (P.eval x y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      simp only [protoMap, DetCommProtocol.eval, protoMap_eval h l, protoMap_eval h r]
      split <;> rfl
  | .bob g l r, x, y => by
      simp only [protoMap, DetCommProtocol.eval, protoMap_eval h l, protoMap_eval h r]
      split <;> rfl

/-- `protoMap` does not change the cost. -/
theorem protoMap_ccCost (h : O → O') :
    ∀ P : DetCommProtocol X Y O, (protoMap h P).ccCost = P.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp only [protoMap, DetCommProtocol.ccCost, protoMap_ccCost h l, protoMap_ccCost h r]
  | .bob _ l r => by
      simp only [protoMap, DetCommProtocol.ccCost, protoMap_ccCost h l, protoMap_ccCost h r]

end Combinators

/-- A public-coin randomized protocol: a finite nonempty seed space, sampled uniformly, and a
deterministic protocol for each seed. -/
structure RandProtocol (X Y O : Type) where
  -- The public random seeds.
  Seed : Type
  -- The seed space is finite.
  [seedFintype : Fintype Seed]
  -- The seed space is nonempty.
  [seedNonempty : Nonempty Seed]
  -- The deterministic protocol run on each seed.
  run : Seed → DetCommProtocol X Y O

attribute [instance] RandProtocol.seedFintype RandProtocol.seedNonempty

namespace RandProtocol

variable {X Y O : Type}

/-- The worst-case cost over all seeds. -/
def cost (P : RandProtocol X Y O) : ℕ := Finset.univ.sup (fun r => (P.run r).ccCost)

/-- The number of seeds on which the output on `(x, y)` satisfies `E`. -/
noncomputable def count (P : RandProtocol X Y O) (E : O → Prop) (x : X) (y : Y) : ℕ := by
  classical
  exact ∑ r, if E ((P.run r).eval x y) then 1 else 0

/-- `P` solves the two-party search problem `Rel` with error at most `ε`: on every input, at
most an `ε` fraction of the seeds produce an infeasible output. -/
def ErrLe (P : RandProtocol X Y O) (Rel : X → Y → O → Prop) (ε : ℝ) : Prop :=
  ∀ x y, (P.count (fun o => ¬ Rel x y o) x y : ℝ) ≤ ε * Fintype.card P.Seed

/-- Each seed's protocol costs at most `P.cost`. -/
theorem ccCost_le_cost (P : RandProtocol X Y O) (r : P.Seed) : (P.run r).ccCost ≤ P.cost :=
  Finset.le_sup (f := fun r => (P.run r).ccCost) (Finset.mem_univ r)

/-- A deterministic protocol viewed as a randomized protocol with a single seed. -/
def ofDet (P : DetCommProtocol X Y O) : RandProtocol X Y O where
  Seed := Unit
  run := fun _ => P

/-- The cost of `ofDet P` is the cost of `P`. -/
theorem ofDet_cost (P : DetCommProtocol X Y O) : (ofDet P).cost = P.ccCost := by
  show Finset.univ.sup (fun _ : Unit => P.ccCost) = P.ccCost
  exact Finset.sup_const Finset.univ_nonempty _

/-- A correct deterministic protocol has error `0`. -/
theorem ofDet_errLe (P : DetCommProtocol X Y O) (Rel : X → Y → O → Prop)
    (hP : P.SolvesRel Rel) : (ofDet P).ErrLe Rel 0 := by
  intro x y
  have : (ofDet P).count (fun o => ¬ Rel x y o) x y = 0 := by
    classical
    simp only [count, ofDet]
    rw [Finset.sum_eq_zero]
    intro r _
    simp [hP x y]
  simp [this]

/-- Counts of complementary events add up to the number of seeds. -/
theorem count_add_count_not (P : RandProtocol X Y O) (E : O → Prop) (x : X) (y : Y) :
    P.count E x y + P.count (fun o => ¬ E o) x y = Fintype.card P.Seed := by
  classical
  simp only [count]
  rw [← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : E ((P.run r).eval x y) <;> simp [h]

/-- Counting is monotone in the event. -/
theorem count_mono (P : RandProtocol X Y O) {E E' : O → Prop} (h : ∀ o, E o → E' o)
    (x : X) (y : Y) : P.count E x y ≤ P.count E' x y := by
  classical
  simp only [count]
  refine Finset.sum_le_sum (fun r _ => ?_)
  by_cases hE : E ((P.run r).eval x y)
  · simp [hE, h _ hE]
  · simp [hE]

end RandProtocol

/-! ## Section 4: The Göös–Pitassi reduction from unique disjointness -/

section Reduction

open scoped Classical

variable {n : ℕ} {O : Type} [Fintype O]

/-- The preimages of `α` under `VER^n`, the support of the distribution `μ_α` of the paper. -/
noncomputable def pre (α : Assignment n) : Finset ((Fin n → ZMod 4) × (Fin n → ZMod 4)) :=
  Finset.univ.filter (fun p => verAssign p.1 p.2 = α)

/-- The weight of output `q` under `μ_α`: the number of pairs (seed, preimage of `α`) on which
`P` outputs `q`. Dividing by `|Seed| · |pre α|` gives `Pr_{(x, y) ∼ μ_α}[P(x, y) = q]`. -/
noncomputable def weight (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O)
    (α : Assignment n) (q : O) : ℕ :=
  ∑ r, ∑ p ∈ pre α, if (P.run r).eval p.1 p.2 = q then 1 else 0

/-- The weights of all outputs add up to `|Seed| · |pre α|`. -/
theorem sum_weight (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (α : Assignment n) :
    ∑ q, weight P α q = Fintype.card P.Seed * (pre α).card := by
  unfold weight
  rw [Finset.sum_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp

/-- A most likely feasible output exists for every input of a total search problem. -/
theorem exists_mlf (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (α : Assignment n) :
    ∃ q, R α q ∧ ∀ q', R α q' → weight P α q' ≤ weight P α q := by
  obtain ⟨q₀, hq₀⟩ := hR α
  have hne : (Finset.univ.filter (R α)).Nonempty := ⟨q₀, by simpa using hq₀⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ (weight P α) hne
  exact ⟨q, by simpa using hq, fun q' hq' => hmax q' (by simpa using hq')⟩

/-- The function `f ⊆ S` of the paper (equation (7)): the most likely feasible output of `P` on
inputs drawn from `μ_α`. -/
noncomputable def mlf (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) : Assignment n → O :=
  fun α => Classical.choose (exists_mlf R hR P α)

/-- `mlf` returns a feasible output. -/
theorem mlf_feasible (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (α : Assignment n) :
    R α (mlf R hR P α) :=
  (Classical.choose_spec (exists_mlf R hR P α)).1

/-- `mlf` has maximal weight among feasible outputs. -/
theorem mlf_max (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (α : Assignment n) (q : O)
    (hq : R α q) : weight P α q ≤ weight P α (mlf R hR P α) :=
  (Classical.choose_spec (exists_mlf R hR P α)).2 q hq

/-- `mlf` solves `R`. -/
theorem mlf_solves (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) : Solves R (mlf R hR P) :=
  fun α => mlf_feasible R hR P α

omit [Fintype O] in
/-- The weight of `q` is at most the weight of the infeasible outputs, summed over preimages. -/
theorem weight_le_err (R : Assignment n → O → Prop)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (β : Assignment n) (q : O)
    (hq : ¬ R β q) :
    weight P β q ≤ ∑ p ∈ pre β, P.count (fun o => ¬ liftVer R p.1 p.2 o) p.1 p.2 := by
  unfold weight
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hpβ : verAssign p.1 p.2 = β := (Finset.mem_filter.mp hp).2
  unfold RandProtocol.count
  refine Finset.sum_le_sum (fun r _ => ?_)
  by_cases he : (P.run r).eval p.1 p.2 = q
  · have hbad : ¬ liftVer R p.1 p.2 ((P.run r).eval p.1 p.2) := by
      unfold liftVer
      rw [hpβ, he]
      exact hq
    rw [he] at hbad
    simp [he, hbad]
  · simp [he]

omit [Fintype O] in
/-- **Lemma 15, first half.** On a critical input `α` with unique solution `o`, the protocol
outputs `o` with probability at least `1 - ε` under `μ_α`. -/
theorem weight_critical_ge (R : Assignment n → O → Prop)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (ε : ℝ)
    (hP : P.ErrLe (liftVer R) ε) (α : Assignment n) (o : O) (huniq : ∀ o', R α o' → o' = o) :
    (1 - ε) * (Fintype.card P.Seed * (pre α).card) ≤ (weight P α o : ℝ) := by
  have hrw : (weight P α o : ℝ) = ∑ p ∈ pre α, (P.count (fun o' => o' = o) p.1 p.2 : ℝ) := by
    unfold weight RandProtocol.count
    rw [Finset.sum_comm]
    push_cast
    rfl
  rw [hrw]
  have hbound : ∀ p ∈ pre α,
      (1 - ε) * Fintype.card P.Seed ≤ (P.count (fun o' => o' = o) p.1 p.2 : ℝ) := by
    intro p hp
    have hpα : verAssign p.1 p.2 = α := (Finset.mem_filter.mp hp).2
    have hsum := P.count_add_count_not (fun o' => o' = o) p.1 p.2
    have hmono : P.count (fun o' => ¬ o' = o) p.1 p.2 ≤
        P.count (fun o' => ¬ liftVer R p.1 p.2 o') p.1 p.2 := by
      refine P.count_mono (fun o' ho' hR => ho' ?_) p.1 p.2
      unfold liftVer at hR
      rw [hpα] at hR
      exact huniq o' hR
    have h1 : (P.count (fun o' => o' = o) p.1 p.2 : ℝ) +
        P.count (fun o' => ¬ o' = o) p.1 p.2 = Fintype.card P.Seed := by
      exact_mod_cast hsum
    have h2 : (P.count (fun o' => ¬ o' = o) p.1 p.2 : ℝ) ≤ ε * Fintype.card P.Seed :=
      (Nat.cast_le.mpr hmono).trans (hP p.1 p.2)
    linarith
  calc (1 - ε) * (Fintype.card P.Seed * (pre α).card)
      = ∑ _p ∈ pre α, (1 - ε) * (Fintype.card P.Seed : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum hbound

/-- **Lemma 15, second half.** If the most likely feasible output on `β` is not `o`, then `P`
outputs `o` with probability at most `1/2` under `μ_β`. -/
theorem weight_le_half (R : Assignment n → O → Prop) (hR : IsTotal R)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (ε : ℝ) (hε : ε < 1 / 2)
    (hP : P.ErrLe (liftVer R) ε) (β : Assignment n) (o : O) (hne : mlf R hR P β ≠ o) :
    2 * (weight P β o : ℝ) ≤ Fintype.card P.Seed * (pre β).card := by
  set T : ℝ := Fintype.card P.Seed * (pre β).card with hT
  have hT0 : 0 ≤ T := by positivity
  by_contra hcon
  push Not at hcon
  have hfeas : R β o := by
    by_contra hno
    have h1 := weight_le_err R P β o hno
    have h2 : (weight P β o : ℝ) ≤ ∑ p ∈ pre β, ε * (Fintype.card P.Seed : ℝ) :=
      (Nat.cast_le.mpr h1).trans (by
        push_cast
        exact Finset.sum_le_sum (fun p _ => hP p.1 p.2))
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (weight P β o : ℝ) ≤ ε * T := by
      rw [hT]
      linarith
    nlinarith
  set q := mlf R hR P β
  have hmax := mlf_max R hR P β o hfeas
  have hpair : weight P β q + weight P β o ≤ ∑ q', weight P β q' := by
    have hsub : ({q, o} : Finset O) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset (f := weight P β) hsub
    rwa [Finset.sum_pair hne] at this
  rw [sum_weight] at hpair
  have hpairR : (weight P β q : ℝ) + weight P β o ≤ T := by
    rw [hT]
    exact_mod_cast hpair
  have hmaxR : (weight P β o : ℝ) ≤ weight P β q := by exact_mod_cast hmax
  linarith

variable {k : ℕ}

/-- The block containing coordinate `j`, if any. -/
noncomputable def blockIdx (B : Fin k → Finset (Fin n)) (j : Fin n) : Option (Fin k) :=
  if h : ∃ i, j ∈ B i then some (Classical.choose h) else none

/-- In a disjoint family, `blockIdx` finds the unique block containing `j`. -/
theorem blockIdx_of_mem {B : Fin k → Finset (Fin n)} (hdisj : BlocksDisjoint B) {i : Fin k}
    {j : Fin n} (hj : j ∈ B i) : blockIdx B j = some i := by
  have h : ∃ i, j ∈ B i := ⟨i, hj⟩
  unfold blockIdx
  simp only [h, ↓reduceDIte]
  congr 1
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec h) hj

/-- If `blockIdx` returns `i`, then `j` lies in block `i`. -/
theorem mem_of_blockIdx {B : Fin k → Finset (Fin n)} {i : Fin k} {j : Fin n}
    (h : blockIdx B j = some i) : j ∈ B i := by
  unfold blockIdx at h
  split_ifs at h with hex
  cases h
  exact Classical.choose_spec hex

/-- The bit of `a` assigned to the block containing `j` (or `false` outside all blocks). -/
noncomputable def blockBit (B : Fin k → Finset (Fin n)) (a : Fin k → Bool) (j : Fin n) : Bool :=
  match blockIdx B j with
  | some i => a i
  | none => false

/-- The `μ_α`-target of the reduction: `α` with the blocks `B_i` such that `a_i = b_i = 1`
flipped. -/
noncomputable def tgt (B : Fin k → Finset (Fin n)) (α : Assignment n) (a b : Fin k → Bool) :
    Assignment n :=
  fun j => xor (α j) (blockBit B a j && blockBit B b j)

/-- Alice's base gadget input at coordinate `j` (Steps 1–2 of the reduction): the `AND`
embedding of `a_i`, shifted by `2` when `α_j = 1` to flip the gadget. -/
noncomputable def baseA (B : Fin k → Finset (Fin n)) (α : Assignment n) (a : Fin k → Bool)
    (j : Fin n) : ZMod 4 :=
  bitZ (blockBit B a j) + (if α j then 2 else 0)

/-- Bob's base gadget input at coordinate `j`. -/
noncomputable def baseB (B : Fin k → Finset (Fin n)) (b : Fin k → Bool) (j : Fin n) : ZMod 4 :=
  bitZ (blockBit B b j)

/-- The gadget identity behind Steps 1–2: `VER(bit u + 2c, bit v) = c ⊕ (u ∧ v)`. -/
theorem ver_base_bits : ∀ u v c : Bool,
    ver (bitZ u + (if c then 2 else 0)) (bitZ v) = xor c (u && v) := by
  decide

/-- The base inputs encode the target. -/
theorem ver_base (B : Fin k → Finset (Fin n)) (α : Assignment n) (a b : Fin k → Bool)
    (j : Fin n) : ver (baseA B α a j) (baseB B b j) = tgt B α a b j :=
  ver_base_bits _ _ _

/-- Disjoint inputs yield the critical input itself. -/
theorem tgt_of_disjoint (B : Fin k → Finset (Fin n)) (α : Assignment n) (a b : Fin k → Bool)
    (hab : ∀ i, ¬ (a i = true ∧ b i = true)) : tgt B α a b = α := by
  funext j
  unfold tgt blockBit
  cases h : blockIdx B j with
  | none => simp
  | some i =>
      have := hab i
      cases ha : a i <;> cases hb : b i <;> simp_all

/-- A uniquely intersecting input with intersection `i` yields `α` with block `B_i` flipped. -/
theorem tgt_of_unique (B : Fin k → Finset (Fin n)) (hdisj : BlocksDisjoint B)
    (α : Assignment n) (a b : Fin k → Bool) (i : Fin k) (ha : a i = true) (hb : b i = true)
    (huniq : ∀ i', i' ≠ i → ¬ (a i' = true ∧ b i' = true)) :
    tgt B α a b = flipBlock α (B i) := by
  funext j
  by_cases hj : j ∈ B i
  · rw [flipBlock_of_mem hj]
    unfold tgt blockBit
    rw [blockIdx_of_mem hdisj hj]
    simp [ha, hb]
  · rw [flipBlock_of_not_mem hj]
    unfold tgt blockBit
    cases h : blockIdx B j with
    | none => simp
    | some i' =>
        have hi' : i' ≠ i := fun he => hj (he ▸ mem_of_blockIdx h)
        have := huniq i' hi'
        cases ha' : a i' <;> cases hb' : b i' <;> simp_all

/-- Alice's reduced input on seed `s` (Step 3: the random self-reduction). -/
noncomputable def xRed (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (s : Fin n → Bool × ZMod 4) (a : Fin k → Bool) : Fin n → ZMod 4 :=
  fun j => rsrA (s j) (baseA B α a j)

/-- Bob's reduced input on seed `s`. -/
noncomputable def yRed (B : Fin k → Finset (Fin n)) (s : Fin n → Bool × ZMod 4)
    (b : Fin k → Bool) : Fin n → ZMod 4 :=
  fun j => rsrB (s j) (baseB B b j)

/-- The reduced input encodes the target. -/
theorem verAssign_red (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (s : Fin n → Bool × ZMod 4) (a b : Fin k → Bool) :
    verAssign (xRed B α s a) (yRed B s b) = tgt B α a b := by
  funext j
  simp only [verAssign, xRed, yRed, ver_rsr, ver_base]

/-- **Exact distribution of the reduction.** For every input `(a, b)`, the map from seeds to
reduced inputs is a bijection onto the preimages of the target, so the reduced input is
distributed exactly as `μ_{tgt(a, b)}`. -/
theorem sum_seed_eq_sum_pre (B : Fin k → Finset (Fin n)) (α : Assignment n) (a b : Fin k → Bool)
    (g : (Fin n → ZMod 4) × (Fin n → ZMod 4) → ℕ) :
    ∑ s : Fin n → Bool × ZMod 4, g (xRed B α s a, yRed B s b) = ∑ p ∈ pre (tgt B α a b), g p := by
  refine Finset.sum_bij (fun s _ => (xRed B α s a, yRed B s b)) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, verAssign_red B α s a b⟩
  · intro s₁ _ s₂ _ h
    funext j
    have h1 := congrFun (congrArg Prod.fst h) j
    have h2 := congrFun (congrArg Prod.snd h) j
    exact rsr_injective _ _ _ _ h1 h2
  · intro p hp
    have hpt : verAssign p.1 p.2 = tgt B α a b := (Finset.mem_filter.mp hp).2
    have hj : ∀ j, ∃ s : Bool × ZMod 4,
        rsrA s (baseA B α a j) = p.1 j ∧ rsrB s (baseB B b j) = p.2 j := by
      intro j
      apply rsr_exists
      rw [ver_base]
      exact congrFun hpt j
    choose s hs using hj
    refine ⟨s, Finset.mem_univ _, ?_⟩
    ext j
    · exact (hs j).1
    · exact (hs j).2
  · intro s _
    rfl

/-- Every preimage set has `8^n` elements (the number of seeds). -/
theorem card_pre_tgt (B : Fin k → Finset (Fin n)) (α : Assignment n) (a b : Fin k → Bool) :
    (pre (tgt B α a b)).card = Fintype.card (Fin n → Bool × ZMod 4) := by
  have := sum_seed_eq_sum_pre B α a b (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [← this, Finset.card_univ]

/-- The reduction protocol `Π'` of the paper: on seed `(r, s)`, compute the reduced inputs
locally, run `P` with seed `r`, and answer `true` ("intersecting") iff the output is not `o`. -/
noncomputable def gpReduction (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (o : O) :
    RandProtocol (Fin k → Bool) (Fin k → Bool) Bool where
  Seed := P.Seed × (Fin n → Bool × ZMod 4)
  run := fun rs => protoMap (fun q => decide (q ≠ o))
    (protoComap (fun a => xRed B α rs.2 a) (fun b => yRed B rs.2 b) (P.run rs.1))

omit [Fintype O] in
/-- The reduction does not increase the cost. -/
theorem gpReduction_cost (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (o : O) :
    (gpReduction B α P o).cost ≤ P.cost := by
  unfold RandProtocol.cost
  refine Finset.sup_le (fun rs _ => ?_)
  simp only [gpReduction, protoMap_ccCost, protoComap_ccCost]
  exact P.ccCost_le_cost rs.1

omit [Fintype O] in
/-- The number of seeds on which the reduction answers `false` equals the weight of `o` under
`μ_{tgt(a, b)}`. -/
theorem gpReduction_count_false (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (o : O) (a b : Fin k → Bool) :
    (gpReduction B α P o).count (fun v => v = false) a b = weight P (tgt B α a b) o := by
  have hc : (gpReduction B α P o).count (fun v => v = false) a b =
      ∑ rs : P.Seed × (Fin n → Bool × ZMod 4),
        (if (P.run rs.1).eval (xRed B α rs.2 a) (yRed B rs.2 b) = o then 1 else 0) := by
    unfold RandProtocol.count
    refine Finset.sum_congr rfl (fun rs _ => ?_)
    simp only [gpReduction, protoMap_eval, protoComap_eval]
    by_cases h : (P.run rs.1).eval (xRed B α rs.2 a) (yRed B rs.2 b) = o <;> simp [h]
  rw [hc, Fintype.sum_prod_type]
  unfold weight
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact sum_seed_eq_sum_pre B α a b (fun p => if (P.run r).eval p.1 p.2 = o then 1 else 0)

omit [Fintype O] in
/-- The seed count of the reduction protocol. -/
theorem gpReduction_card (B : Fin k → Finset (Fin n)) (α : Assignment n)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (o : O) :
    Fintype.card (gpReduction B α P o).Seed =
      Fintype.card P.Seed * Fintype.card (Fin n → Bool × ZMod 4) := by
  simp [gpReduction, Fintype.card_prod]

/-- **The Göös–Pitassi reduction (Theorem 1, reduction part).** Let `R` be a total search
problem with `cbs(R) ≥ k`, and let `P` be a public-coin protocol solving `R ∘ VER^n` with error
`ε < 1/2`. Then there is a public-coin protocol `Q` on `k`-bit inputs, of cost at most the cost
of `P`, that answers `false` on every disjoint pair with probability at least `1 - ε` and answers
`true` on every uniquely intersecting pair with probability at least `1/2`. -/
theorem gp_cbs_reduction (R : Assignment n → O → Prop) (hR : IsTotal R) (hk : CbsGe R k)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (ε : ℝ) (hε : ε < 1 / 2)
    (hP : P.ErrLe (liftVer R) ε) :
    ∃ Q : RandProtocol (Fin k → Bool) (Fin k → Bool) Bool, Q.cost ≤ P.cost ∧
      (∀ a b : Fin k → Bool, (∀ i, ¬ (a i = true ∧ b i = true)) →
        (1 - ε) * Fintype.card Q.Seed ≤ (Q.count (fun v => v = false) a b : ℝ)) ∧
      (∀ (a b : Fin k → Bool) (i : Fin k), a i = true → b i = true →
        (∀ i', i' ≠ i → ¬ (a i' = true ∧ b i' = true)) →
        (Fintype.card Q.Seed : ℝ) ≤ 2 * Q.count (fun v => v = true) a b) := by
  obtain ⟨α, ⟨o, hαo, huniq⟩, B, hdisj, hsens⟩ := hk (mlf R hR P) (mlf_solves R hR P)
  have hmlfα : mlf R hR P α = o := huniq _ (mlf_feasible R hR P α)
  refine ⟨gpReduction B α P o, gpReduction_cost B α P o, ?_, ?_⟩
  · intro a b hab
    rw [gpReduction_count_false, gpReduction_card, tgt_of_disjoint B α a b hab]
    have h := weight_critical_ge R P ε hP α o huniq
    have hc := card_pre_tgt B α a b
    rw [tgt_of_disjoint B α a b hab] at hc
    rw [hc] at h
    push_cast
    linarith
  · intro a b i ha hb hu
    have htgt := tgt_of_unique B hdisj α a b i ha hb hu
    have hsum := (gpReduction B α P o).count_add_count_not (fun v => v = true) a b
    have hfalse : (gpReduction B α P o).count (fun v => ¬ v = true) a b =
        (gpReduction B α P o).count (fun v => v = false) a b := by
      congr 1
      funext v
      simp
    rw [hfalse, gpReduction_count_false, htgt] at hsum
    have hne : mlf R hR P (flipBlock α (B i)) ≠ o := by
      rw [← hmlfα]
      exact hsens i
    have hhalf := weight_le_half R hR P ε hε hP (flipBlock α (B i)) o hne
    have hc := card_pre_tgt B α a b
    rw [htgt] at hc
    rw [hc] at hhalf
    rw [gpReduction_card]
    have hsumR : ((gpReduction B α P o).count (fun v => v = true) a b : ℝ) +
        weight P (flipBlock α (B i)) o =
          (Fintype.card (gpReduction B α P o).Seed : ℝ) := by
      exact_mod_cast hsum
    rw [gpReduction_card] at hsumR
    push_cast at hsumR ⊢
    linarith

/-- The randomized lower bound for unique disjointness in the one-sided form produced by
`gp_cbs_reduction`: every protocol with these acceptance guarantees costs at least `c₀`. This
is the content of the Kalyanasundaram–Schnitger and Razborov theorems (with `c₀ = Ω(k)` for
`ε ≤ 1/4`); it is a named hypothesis here, not a theorem of this development. -/
def UDisjHard (k c₀ : ℕ) (ε : ℝ) : Prop :=
  ∀ Q : RandProtocol (Fin k → Bool) (Fin k → Bool) Bool,
    (∀ a b : Fin k → Bool, (∀ i, ¬ (a i = true ∧ b i = true)) →
      (1 - ε) * Fintype.card Q.Seed ≤ (Q.count (fun v => v = false) a b : ℝ)) →
    (∀ (a b : Fin k → Bool) (i : Fin k), a i = true → b i = true →
      (∀ i', i' ≠ i → ¬ (a i' = true ∧ b i' = true)) →
      (Fintype.card Q.Seed : ℝ) ≤ 2 * Q.count (fun v => v = true) a b) →
    c₀ ≤ Q.cost

/-- **Randomized critical-block-sensitivity lifting, relative to unique disjointness.** If
`cbs(R) ≥ k` and unique disjointness on `k` bits needs `c₀` bits in the sense of `UDisjHard`,
then every public-coin protocol solving `R ∘ VER^n` with error `ε < 1/2` costs at least `c₀`. -/
theorem gp_rand_cbs_lifting_of_udisj (R : Assignment n → O → Prop) (hR : IsTotal R)
    (hk : CbsGe R k) {c₀ : ℕ} {ε : ℝ} (hε : ε < 1 / 2) (hU : UDisjHard k c₀ ε)
    (P : RandProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O) (hP : P.ErrLe (liftVer R) ε) :
    c₀ ≤ P.cost := by
  obtain ⟨Q, hQc, h0, h1⟩ := gp_cbs_reduction R hR hk P ε hε hP
  exact (hU Q h0 h1).trans hQc

end Reduction

/-! ## Section 5: Inner product, Lindsey's lemma, and the discrepancy method -/

section Discrepancy

/-- The sign `(-1)^b` of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The inner-product character `(-1)^{⟨a, b⟩}`. -/
def ipSign {k : ℕ} (a b : Fin k → Bool) : ℝ := ∏ i, sgn (a i && b i)

/-- The one-coordinate orthogonality relation. -/
theorem sum_sgn_mul_sgn (u v : Bool) :
    ∑ t : Bool, sgn (t && u) * sgn (t && v) = if u = v then 2 else 0 := by
  cases u <;> cases v <;> norm_num [sgn]

/-- **Orthogonality of inner-product characters.** -/
theorem sum_ipSign_mul {k : ℕ} (b b' : Fin k → Bool) :
    ∑ a, ipSign a b * ipSign a b' = if b = b' then (2 : ℝ) ^ k else 0 := by
  have hprod : ∀ a : Fin k → Bool,
      ipSign a b * ipSign a b' = ∏ i, sgn (a i && b i) * sgn (a i && b' i) := by
    intro a
    unfold ipSign
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i t => sgn (t && b i) * sgn (t && b' i))]
  simp_rw [sum_sgn_mul_sgn]
  by_cases h : b = b'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have : ∃ i, b i ≠ b' i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Lindsey's lemma** (squared form): for all sets `A, B` of `k`-bit strings,
`(∑_{a ∈ A, b ∈ B} (-1)^{⟨a, b⟩})² ≤ |A| · |B| · 2^k`. -/
theorem lindsey_sq {k : ℕ} (A B : Finset (Fin k → Bool)) :
    (∑ a ∈ A, ∑ b ∈ B, ipSign a b) ^ 2 ≤ A.card * B.card * (2 : ℝ) ^ k := by
  set v : (Fin k → Bool) → ℝ := fun a => ∑ b ∈ B, ipSign a b with hv
  have h1 : (∑ a ∈ A, v a) ^ 2 ≤ A.card * ∑ a ∈ A, v a ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ a ∈ A, v a ^ 2 ≤ ∑ a, v a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun a _ _ => sq_nonneg (v a))
  have h3 : ∑ a, v a ^ 2 = B.card * (2 : ℝ) ^ k := by
    have hsq : ∀ a, v a ^ 2 = ∑ b ∈ B, ∑ b' ∈ B, ipSign a b * ipSign a b' := by
      intro a
      rw [sq, hv, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Bool))) (t := B)]
    simp_rw [sum_ipSign_mul]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.sum_ite_eq]
    simp [hb]
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc (∑ a ∈ A, ∑ b ∈ B, ipSign a b) ^ 2 = (∑ a ∈ A, v a) ^ 2 := rfl
    _ ≤ A.card * ∑ a ∈ A, v a ^ 2 := h1
    _ ≤ A.card * ∑ a, v a ^ 2 := mul_le_mul_of_nonneg_left h2 hA
    _ = A.card * B.card * (2 : ℝ) ^ k := by rw [h3]; ring

/-- `|sgn b| = 1`. -/
theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

/-- **The discrepancy method.** If every rectangle has `|∑_{A × B} (-1)^F| ≤ D`, then every
deterministic protocol `P` with Boolean output satisfies
`|∑_{A × B} (-1)^{F} (-1)^{P}| ≤ 2^{cost(P)} · D` on every rectangle. -/
theorem corr_le {X Y : Type} (F : X → Y → Bool) (D : ℝ)
    (hD : ∀ (A : Finset X) (B : Finset Y), |∑ a ∈ A, ∑ b ∈ B, sgn (F a b)| ≤ D) :
    ∀ (P : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y),
      |∑ a ∈ A, ∑ b ∈ B, sgn (F a b) * sgn (P.eval a b)| ≤ 2 ^ P.ccCost * D := by
  classical
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ∅ ∅)
  intro P
  induction P with
  | leaf out =>
      intro A B
      have hrw : ∑ a ∈ A, ∑ b ∈ B, sgn (F a b) * sgn ((DetCommProtocol.leaf out).eval a b) =
          sgn out * ∑ a ∈ A, ∑ b ∈ B, sgn (F a b) := by
        simp only [DetCommProtocol.eval, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        ring
      rw [hrw, abs_mul, abs_sgn, one_mul]
      simpa [DetCommProtocol.ccCost] using hD A B
  | alice f l r ihl ihr =>
      intro A B
      have hsplit := Finset.sum_filter_add_sum_filter_not A (fun a => f a = true)
        (fun a => ∑ b ∈ B, sgn (F a b) * sgn ((DetCommProtocol.alice f l r).eval a b))
      have h1 : ∑ a ∈ A.filter (fun a => f a = true),
          ∑ b ∈ B, sgn (F a b) * sgn ((DetCommProtocol.alice f l r).eval a b) =
          ∑ a ∈ A.filter (fun a => f a = true), ∑ b ∈ B, sgn (F a b) * sgn (r.eval a b) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have hfa : f a = true := (Finset.mem_filter.mp ha).2
        simp [DetCommProtocol.eval, hfa]
      have h2 : ∑ a ∈ A.filter (fun a => ¬ f a = true),
          ∑ b ∈ B, sgn (F a b) * sgn ((DetCommProtocol.alice f l r).eval a b) =
          ∑ a ∈ A.filter (fun a => ¬ f a = true), ∑ b ∈ B, sgn (F a b) * sgn (l.eval a b) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have hfa : ¬ f a = true := (Finset.mem_filter.mp ha).2
        simp [DetCommProtocol.eval, hfa]
      rw [← hsplit, h1, h2]
      have hr := ihr (A.filter (fun a => f a = true)) B
      have hl := ihl (A.filter (fun a => ¬ f a = true)) B
      have hpr : (2 : ℝ) ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have hpl : (2 : ℝ) ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      calc _ ≤ |∑ a ∈ A.filter (fun a => f a = true), ∑ b ∈ B, sgn (F a b) * sgn (r.eval a b)| +
            |∑ a ∈ A.filter (fun a => ¬ f a = true), ∑ b ∈ B, sgn (F a b) * sgn (l.eval a b)| :=
            abs_add_le _ _
        _ ≤ 2 ^ r.ccCost * D + 2 ^ l.ccCost * D := add_le_add hr hl
        _ ≤ 2 ^ max l.ccCost r.ccCost * D + 2 ^ max l.ccCost r.ccCost * D :=
            add_le_add (mul_le_mul_of_nonneg_right hpr hD0) (mul_le_mul_of_nonneg_right hpl hD0)
        _ = 2 ^ (DetCommProtocol.alice f l r).ccCost * D := by
            simp only [DetCommProtocol.ccCost, pow_succ]
            ring
  | bob g l r ihl ihr =>
      intro A B
      have hrow : ∀ a ∈ A, ∑ b ∈ B, sgn (F a b) * sgn ((DetCommProtocol.bob g l r).eval a b) =
          ∑ b ∈ B.filter (fun b => g b = true), sgn (F a b) * sgn (r.eval a b) +
          ∑ b ∈ B.filter (fun b => ¬ g b = true), sgn (F a b) * sgn (l.eval a b) := by
        intro a _
        rw [← Finset.sum_filter_add_sum_filter_not B (fun b => g b = true)]
        congr 1
        · refine Finset.sum_congr rfl (fun b hb => ?_)
          have hgb : g b = true := (Finset.mem_filter.mp hb).2
          simp [DetCommProtocol.eval, hgb]
        · refine Finset.sum_congr rfl (fun b hb => ?_)
          have hgb : ¬ g b = true := (Finset.mem_filter.mp hb).2
          simp [DetCommProtocol.eval, hgb]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      have hr := ihr A (B.filter (fun b => g b = true))
      have hl := ihl A (B.filter (fun b => ¬ g b = true))
      have hpr : (2 : ℝ) ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have hpl : (2 : ℝ) ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      calc _ ≤ |∑ a ∈ A, ∑ b ∈ B.filter (fun b => g b = true), sgn (F a b) * sgn (r.eval a b)| +
            |∑ a ∈ A, ∑ b ∈ B.filter (fun b => ¬ g b = true), sgn (F a b) * sgn (l.eval a b)| :=
            abs_add_le _ _
        _ ≤ 2 ^ r.ccCost * D + 2 ^ l.ccCost * D := add_le_add hr hl
        _ ≤ 2 ^ max l.ccCost r.ccCost * D + 2 ^ max l.ccCost r.ccCost * D :=
            add_le_add (mul_le_mul_of_nonneg_right hpr hD0) (mul_le_mul_of_nonneg_right hpl hD0)
        _ = 2 ^ (DetCommProtocol.bob g l r).ccCost * D := by
            simp only [DetCommProtocol.ccCost, pow_succ]
            ring

/-- The sign of an element of `ZMod 2`: `-1` for `1` and `1` for `0`. -/
def sgnZ (p : ZMod 2) : ℝ := if p = 1 then -1 else 1

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_cases : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by
  decide

/-- `1 + 1 = 0` in `ZMod 2`. -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  decide

/-- The sign is multiplicative: `sgnZ (bit u + p) = sgn u · sgnZ p`. -/
theorem sgnZ_bit_add (u : Bool) (p : ZMod 2) :
    sgnZ (TseitinGraph.bit u + p) = sgn u * sgnZ p := by
  rcases zmod2_cases p with hp | hp <;> subst hp <;> cases u <;>
    simp [sgnZ, sgn, TseitinGraph.bit, zmod2_one_add_one]

/-- The product of signs is the sign of the parity. -/
theorem prod_sgn_eq_sgnZ {k : ℕ} (z : Fin k → Bool) :
    ∏ i, sgn (z i) = sgnZ (∑ i, TseitinGraph.bit (z i)) := by
  classical
  have : ∀ s : Finset (Fin k), ∏ i ∈ s, sgn (z i) = sgnZ (∑ i ∈ s, TseitinGraph.bit (z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sgnZ]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, sgnZ_bit_add, ih]
  exact this Finset.univ

/-- Inner product mod `2`: the parity of `a ∧ b`. -/
def ipBool {k : ℕ} (a b : Fin k → Bool) : Bool :=
  decide (totalParity (fun i => a i && b i) = 1)

/-- The sign of the inner product is the inner-product character. -/
theorem sgn_ipBool {k : ℕ} (a b : Fin k → Bool) : sgn (ipBool a b) = ipSign a b := by
  unfold ipSign
  rw [prod_sgn_eq_sgnZ]
  unfold ipBool totalParity sgnZ
  by_cases h : ∑ e, TseitinGraph.bit (a e && b e) = 1 <;> simp [sgn, h]

/-- The rectangle bound for inner product: `|∑_{A × B} (-1)^{IP}| ≤ √(2^{3k})`. -/
theorem ip_rect_bound {k : ℕ} (A B : Finset (Fin k → Bool)) :
    |∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)| ≤ Real.sqrt ((2 : ℝ) ^ k * 2 ^ k * 2 ^ k) := by
  apply Real.abs_le_sqrt
  simp_rw [sgn_ipBool]
  refine (lindsey_sq A B).trans ?_
  have hA : (A.card : ℝ) ≤ 2 ^ k := by
    have := Finset.card_le_univ A
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hB : (B.card : ℝ) ≤ 2 ^ k := by
    have := Finset.card_le_univ B
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hAn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hA hB (Nat.cast_nonneg _) h2) h2

/-- On each input, the seed average of `(-1)^{F}(-1)^{P}` is at least `(1 - 2ε)`. -/
theorem seed_corr_ge {X Y : Type} (F : X → Y → Bool) (P : RandProtocol X Y Bool) (ε : ℝ)
    (hP : P.ErrLe (fun x y v => v = F x y) ε) (x : X) (y : Y) :
    (1 - 2 * ε) * Fintype.card P.Seed ≤ ∑ r, sgn (F x y) * sgn ((P.run r).eval x y) := by
  classical
  have hterm : ∀ r, sgn (F x y) * sgn ((P.run r).eval x y) =
      1 - 2 * (if ¬ (P.run r).eval x y = F x y then 1 else 0 : ℝ) := by
    intro r
    cases hF : F x y <;> cases hv : (P.run r).eval x y <;> norm_num [sgn]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcount : ∑ r, (if ¬ (P.run r).eval x y = F x y then 1 else 0 : ℝ) =
      (P.count (fun v => ¬ v = F x y) x y : ℝ) := by
    unfold RandProtocol.count
    push_cast
    rfl
  rw [hcount]
  have := hP x y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- **Unconditional randomized lower bound for inner product.** Every public-coin protocol that
computes `IP_k` with error at most `ε ≤ 1/2` satisfies `(1 - 2ε)² · 2^k ≤ 4^{cost}`. -/
theorem ip_rand_lower_bound {k : ℕ} (P : RandProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (ε : ℝ) (hε : ε ≤ 1 / 2) (hP : P.ErrLe (fun a b v => v = ipBool a b) ε) :
    (1 - 2 * ε) ^ 2 * (2 : ℝ) ^ k ≤ 4 ^ P.cost := by
  classical
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Real.sqrt ((2 : ℝ) ^ k * 2 ^ k * 2 ^ k) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 : ℝ) ^ k * 2 ^ k := ⟨_, rfl⟩
  have hcorr : ∀ r, ∑ a, ∑ b, sgn (ipBool a b) * sgn ((P.run r).eval a b) ≤
      2 ^ P.cost * D := by
    intro r
    have h := corr_le ipBool D (fun A B => hDdef ▸ ip_rect_bound A B) (P.run r) Finset.univ
      Finset.univ
    have hc : (2 : ℝ) ^ (P.run r).ccCost ≤ 2 ^ P.cost :=
      pow_le_pow_right₀ (by norm_num) (P.ccCost_le_cost r)
    have hD0 : 0 ≤ D := hDdef ▸ Real.sqrt_nonneg _
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hc hD0))
  have htotal : (1 - 2 * ε) * Fintype.card P.Seed * N ≤
      ∑ r, ∑ a, ∑ b, sgn (ipBool a b) * sgn ((P.run r).eval a b) := by
    have h1 : ∑ r, ∑ a, ∑ b, sgn (ipBool a b) * sgn ((P.run r).eval a b) =
        ∑ a, ∑ b, ∑ r, sgn (ipBool a b) * sgn ((P.run r).eval a b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
    have h2 : ∑ _a : Fin k → Bool, ∑ _b : Fin k → Bool, (1 - 2 * ε) * (Fintype.card P.Seed : ℝ) =
        (1 - 2 * ε) * Fintype.card P.Seed * N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, hN]
      push_cast
      ring
    rw [h1, ← h2]
    exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum
      (fun b _ => seed_corr_ge ipBool P ε hP a b))
  have hupper : ∑ r, ∑ a, ∑ b, sgn (ipBool a b) * sgn ((P.run r).eval a b) ≤
      Fintype.card P.Seed * (2 ^ P.cost * D) := by
    have := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hcorr r)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hS : (0 : ℝ) < Fintype.card P.Seed := by exact_mod_cast Fintype.card_pos
  have hkey : (1 - 2 * ε) * N ≤ 2 ^ P.cost * D := by
    have := htotal.trans hupper
    nlinarith
  have hNpos : 0 < N := by rw [hN]; positivity
  have hx0 : 0 ≤ (1 - 2 * ε) * N := by
    have : 0 ≤ 1 - 2 * ε := by linarith
    exact mul_nonneg this hNpos.le
  have hsq := pow_le_pow_left₀ hx0 hkey 2
  have hM : 0 < N * 2 ^ k := mul_pos hNpos (by positivity)
  have h4 : ((2 : ℝ) ^ P.cost) ^ 2 = 4 ^ P.cost := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD2 : D ^ 2 = N * 2 ^ k := by
    rw [hDdef, Real.sq_sqrt (by positivity), hN]
  rw [mul_pow, mul_pow, h4, hD2] at hsq
  have h5 : ((1 - 2 * ε) ^ 2 * 2 ^ k) * (N * 2 ^ k) ≤ 4 ^ P.cost * (N * 2 ^ k) := by
    have : (1 - 2 * ε) ^ 2 * N ^ 2 = ((1 - 2 * ε) ^ 2 * 2 ^ k) * (N * 2 ^ k) := by
      rw [hN]
      ring
    linarith
  exact le_of_mul_le_mul_right h5 hM

/-- **Unconditional deterministic lower bound for inner product.** A deterministic protocol
computing `IP_k` sends at least `k / 2` bits. -/
theorem ip_det_lower_bound {k : ℕ} (P : DetCommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (hP : P.SolvesRel (fun a b v => v = ipBool a b)) : k ≤ 2 * P.ccCost := by
  have h := ip_rand_lower_bound (RandProtocol.ofDet P) 0 (by norm_num)
    (RandProtocol.ofDet_errLe P _ hP)
  rw [RandProtocol.ofDet_cost] at h
  have h' : (2 : ℝ) ^ k ≤ 2 ^ (2 * P.ccCost) := by
    rw [pow_mul]
    norm_num at h ⊢
    exact h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'

end Discrepancy

/-! ## Section 6: Simulating decision trees by protocols -/

section Simulation

variable {n : ℕ} {O : Type}

/-- The low bit of an element of `ZMod 4`. -/
def lowBit (u : ZMod 4) : Bool := decide (u.val % 2 = 1)

/-- The high bit of an element of `ZMod 4`. -/
def highBit (u : ZMod 4) : Bool := decide (2 ≤ u.val)

/-- Reassemble an element of `ZMod 4` from its two bits. -/
def ofBits (b₀ b₁ : Bool) : ZMod 4 := (if b₀ then 1 else 0) + (if b₁ then 2 else 0)

/-- The two bits determine the element. -/
theorem ofBits_bits : ∀ u : ZMod 4, ofBits (lowBit u) (highBit u) = u := by
  decide

/-- Simulate a decision tree on `R ∘ VER^n`: for each query `j`, Alice sends the two bits of
`x_j` and Bob answers with the gadget value. -/
def simVer : QueryDT n O → DetCommProtocol (Fin n → ZMod 4) (Fin n → ZMod 4) O
  | .leaf o => .leaf o
  | .branch q k =>
      .alice (fun x => lowBit (x q))
        (.alice (fun x => highBit (x q))
          (.bob (fun y => ver (ofBits false false) (y q)) (simVer (k false)) (simVer (k true)))
          (.bob (fun y => ver (ofBits false true) (y q)) (simVer (k false)) (simVer (k true))))
        (.alice (fun x => highBit (x q))
          (.bob (fun y => ver (ofBits true false) (y q)) (simVer (k false)) (simVer (k true)))
          (.bob (fun y => ver (ofBits true true) (y q)) (simVer (k false)) (simVer (k true))))

/-- The simulation computes the tree on the lifted input. -/
theorem simVer_eval : ∀ (t : QueryDT n O) (x y : Fin n → ZMod 4),
    (simVer t).eval x y = t.eval (verAssign x y)
  | .leaf _, _, _ => rfl
  | .branch q k, x, y => by
      have hx := ofBits_bits (x q)
      have ih0 := simVer_eval (k false) x y
      have ih1 := simVer_eval (k true) x y
      show _ = (k (ver (x q) (y q))).eval (verAssign x y)
      cases h0 : lowBit (x q) <;> cases h1 : highBit (x q) <;>
        · rw [h0, h1] at hx
          simp only [simVer, DetCommProtocol.eval, h0, h1, Bool.false_eq_true, ↓reduceIte]
          rw [hx]
          by_cases hv : ver (x q) (y q) = true
          · simp only [hv, ↓reduceIte]
            exact ih1
          · simp only [Bool.not_eq_true] at hv
            simp only [hv, Bool.false_eq_true, ↓reduceIte]
            exact ih0

/-- The simulation sends at most three bits per query. -/
theorem simVer_ccCost : ∀ t : QueryDT n O, (simVer t).ccCost ≤ 3 * dtDepth t
  | .leaf _ => by simp [simVer, DetCommProtocol.ccCost]
  | .branch q k => by
      have ih0 := simVer_ccCost (k false)
      have ih1 := simVer_ccCost (k true)
      simp only [simVer, DetCommProtocol.ccCost, dtDepth, max_self]
      omega

/-- **Simulation upper bound for `VER`.** `D(R ∘ VER^n) ≤ 3 · D^{dt}(R)`. -/
theorem ver_cc_upper {R : Assignment n → O → Prop} {d : ℕ} (h : HasRelDTDepth R d) :
    HasRelCCCost (liftVer R) (3 * d) := by
  obtain ⟨t, htd, hts⟩ := h
  refine ⟨simVer t, (simVer_ccCost t).trans (Nat.mul_le_mul_left 3 htd), fun x y => ?_⟩
  show R (verAssign x y) ((simVer t).eval x y)
  rw [simVer_eval]
  exact hts _

end Simulation

end PNP.GoosPitassiCBSLiftingEngine
