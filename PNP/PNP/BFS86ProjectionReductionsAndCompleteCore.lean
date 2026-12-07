/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFS86CommClassTaxonomyCore
import PNP.GPWCommunicationSeparations
import PNP.LovettRootRankProtocolTheorem
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Babai–Frankl–Simon (1986) Rectangular Reductions & Complete Communication Problems

This module formalizes Sections 3–5 of László Babai, Péter Frankl, and János Simon,
*"Complexity Classes in Communication Complexity Theory"* (*FOCS 1986*, pp. 337–347,
`doi:10.1109/SFCS.1986.15`):

1. **Rectangular (Zero-Communication Projection) Reductions (`RectReduction`, `RectReduces`):**
   - `F ≤_{rect} G`: Alice locally maps `x ↦ α(x)` and Bob locally maps `y ↦ β(y)` into an
     instance of `G` with quasipolynomial input-length blowup `G.inputBits (idx n) ≤ 2^{polylog(n)}`
     such that `F_n(x, y) = G_{idx n}(α(x), β(y))`.
   - Reflexivity, transitivity, negation invariance, and **uniform downward closure** of every
     BFS 1986 class (`P^{cc}`, `UP^{cc}`, `coUP^{cc}`, `NP^{cc}`, `coNP^{cc}`, `ZPP^{cc}`,
     `RP^{cc}`, `coRP^{cc}`, `BPP^{cc}`, `PP^{cc}`, `UPP^{cc}`, `MA^{cc}`, `AM^{cc}`,
     `Σ_k^{cc}`, `Π_k^{cc}`, `PH^{cc}`, `PSPACE^{cc}`).
2. **`coNP^{cc}`-Completeness of `DISJ` & `NP^{cc}`-Completeness of `INTERSECT`:**
   - Standard-indexed `stdDisjFamily` and `stdIntersectFamily`, proved rectangularly equivalent
     to `GPWCommunicationSeparations.disjFamily` and `intersectFamily`.
   - `bfs86_disj_conp_complete`: `DISJ ∈ coNP^{cc}` and every `F ∈ coNP^{cc}` reduces to `DISJ`
     via the indicator vectors of its `0`-monochromatic rectangle cover (`x ↦ (x ∈ R_A)`,
     `y ↦ (y ∈ R_B)`).
   - Dual `bfs86_intersect_np_complete`: `INTERSECT` is `NP^{cc}`-complete.
3. **Greater-Than (`GT_n`) Upper & Lower Bounds:**
   - Exact sign-rank bound `rank_±((-1)^{GT_n}) ≤ 2` and explicit 1-bit private-coin unbounded-error
     protocol (`GT ∈ UPP^{cc}`).
   - Constructive `O(log n · log log n)` public-coin binary-search protocol using amplified inner-product
     prefix equality tests (`GT ∈ BPP^{cc} ⊆ PP^{cc}`), contrasting with `D^{cc}(GT_n) ≥ n`
     (`GT ∉ P^{cc}`) from `PNP.LovettRootRankProtocolTheorem.gtMatrix_comm_bounds`.
4. **Inner Product (`IP_n`) Sign-Rank Lower Bound & `PSPACE^{cc}` Membership:**
   - Hadamard spectral norm `‖(-1)^{IP_n}‖ ≤ 2^{n/2}` from
     `PNP.LovettRootRankProtocolTheorem.signedMatrix_ipMatrix_mul_transpose`, plugged into
     `PNP.SherstovDiscrepancyAndCommLB.generalized_forster_signRank_lb` to prove
     `rank_±((-1)^{IP_n}) ≥ 2^{n/2}` (`ip_signRank_lb`), hence `IP ∉ UPP^{cc}` and `IP ∉ PP^{cc}`.
   - Explicit `2 ⌈log₂ n⌉ + 1`-bit alternating binary-tree parity game proving `IP ∈ PSPACE^{cc}`,
     yielding an unconditional separation `PSPACE^{cc} ⊄ UPP^{cc}`.
5. **Explicit `Σ_2^{cc}`-Complete Communication Problem (`existsForallDisjFamily`):**
   - `ExistsForallDisj_n(x, y) := ∃ i < n, ∀ j < n, ¬(x_{i,j} ∧ y_{i,j})`.
   - `bfs86_existsForallDisj_sigma2_complete`: membership in `Σ_2^{cc}` and rectangular hardness
     for every `F ∈ Σ_2^{cc}` by encoding each inner deterministic leaf protocol as its
     `0`-monochromatic rectangle cover.
-/

namespace PNP.BFS86ProjectionReductionsAndCompleteCore

open scoped BigOperators
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore
open PNP.BFS86CommClassTaxonomyCore
open PNP.GPWQueryToCommClassLiftingCore (eqFn neqFn ipFn disjFn intersectFn disj_n0_ub)
open PNP.GPWCommunicationSeparations (eqFamily neqFamily disjFamily intersectFamily ipFamily
  not_polylogCost_linear_lb)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe
  generalized_forster_signRank_lb)
open PNP.LovettDiscrepancyAndRankCore (signedMatrix)
open PNP.LovettRootRankProtocolTheorem (gtMatrix ipMatrix gtMatrix_comm_bounds
  signedMatrix_ipMatrix_mul_transpose)

/-! ## Section 1: Quasipolynomial Polylog Composition & Rectangular Reductions (`≤_{rect}`) -/

/-- Composing a `PolylogCost` function on `G_bits` with a quasipolynomial schedule
`G_bits (idx n) ≤ 2 ^ e n` (where `e` is `PolylogCost F_bits`) yields a `PolylogCost` bound on
`F_bits`. -/
theorem polylogCost_comp_quasipoly {F_bits G_bits idx e costG : Nat → Nat}
    (he : PolylogCost F_bits e)
    (hG : ∀ n, G_bits (idx n) ≤ 2 ^ e n)
    (hcost : PolylogCost G_bits costG) :
    PolylogCost F_bits (fun n => costG (idx n)) := by
  obtain ⟨C1, k1, hC1⟩ := hcost
  have he2 : PolylogCost F_bits (fun n => e n + 2) :=
    polylogCost_add he (polylogCost_const F_bits 2)
  obtain ⟨C2, k2, hC2⟩ := he2
  refine ⟨C1 * C2 ^ k1, k2 * k1, fun n => ?_⟩
  have hlog_le : Nat.log 2 (G_bits (idx n) + 2) + 1 ≤ e n + 2 := by
    have hlt : G_bits (idx n) + 2 < 2 ^ (e n + 2) := by
      have h1 := hG n
      have hpos : 1 ≤ 2 ^ e n := Nat.one_le_two_pow
      have h4 : 2 ^ (e n + 2) = 4 * 2 ^ e n := by rw [Nat.pow_add]; ring
      omega
    have hlog : Nat.log 2 (G_bits (idx n) + 2) ≤ e n + 1 := by
      by_contra hgt
      have hge : e n + 2 ≤ Nat.log 2 (G_bits (idx n) + 2) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
        (Nat.pow_log_le_self 2 (by omega))
      omega
    omega
  have hbase : Nat.log 2 (G_bits (idx n) + 2) + 1 ≤ C2 * polylogBase F_bits n ^ k2 :=
    Nat.le_trans hlog_le (hC2 n)
  calc costG (idx n)
      ≤ C1 * (Nat.log 2 (G_bits (idx n) + 2) + 1) ^ k1 := hC1 (idx n)
    _ ≤ C1 * (C2 * polylogBase F_bits n ^ k2) ^ k1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k1)
    _ = (C1 * C2 ^ k1) * polylogBase F_bits n ^ (k2 * k1) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring

/-- A Babai–Frankl–Simon rectangular (zero-communication projection) reduction from `F` to `G`:
Alice locally maps `x ↦ mapX n x` and Bob locally maps `y ↦ mapY n y` into instance `idx n` of `G`
with quasipolynomial input-length blowup `G.inputBits (idx n) ≤ 2 ^ blowupExp n`. -/
structure RectReduction (F G : CommFamily) where
  -- Target size schedule `n ↦ idx n`.
  idx : Nat → Nat
  -- Polylogarithmic exponent bounding `G.inputBits (idx n) ≤ 2 ^ blowupExp n`.
  blowupExp : Nat → Nat
  -- Witness that `blowupExp` is polylogarithmic in `F.inputBits`.
  blowup_polylog : PolylogCost F.inputBits blowupExp
  -- Quasipolynomial input-length bound on the target instance.
  inputBits_le : ∀ n, G.inputBits (idx n) ≤ 2 ^ blowupExp n
  -- Alice's zero-communication local reduction map.
  mapX : ∀ n, F.X n → G.X (idx n)
  -- Bob's zero-communication local reduction map.
  mapY : ∀ n, F.Y n → G.Y (idx n)
  -- Pointwise correctness `F_n(x, y) = G_{idx n}(α(x), β(y))`.
  correct : ∀ n x y, F.fn n x y = G.fn (idx n) (mapX n x) (mapY n y)

/-- Propositional rectangular reducibility `F ≤_{rect} G`. -/
def RectReduces (F G : CommFamily) : Prop :=
  Nonempty (RectReduction F G)

/-- Rectangular reducibility is reflexive (`F ≤_{rect} F`). -/
theorem rectReduces_refl (F : CommFamily) : RectReduces F F := by
  refine ⟨{
    idx := fun n => n
    blowupExp := fun n => Nat.log 2 (F.inputBits n + 2) + 1
    blowup_polylog := polylogCost_log F.inputBits
    inputBits_le := fun n => by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (F.inputBits n + 2)
      omega
    mapX := fun _ => id
    mapY := fun _ => id
    correct := fun _ _ _ => rfl
  }⟩

/-- Rectangular reducibility is transitive (`F ≤_{rect} G → G ≤_{rect} H → F ≤_{rect} H`). -/
theorem rectReduces_trans {F G H : CommFamily} (hFG : RectReduces F G) (hGH : RectReduces G H) :
    RectReduces F H := by
  obtain ⟨r1⟩ := hFG
  obtain ⟨r2⟩ := hGH
  refine ⟨{
    idx := fun n => r2.idx (r1.idx n)
    blowupExp := fun n => r2.blowupExp (r1.idx n)
    blowup_polylog := polylogCost_comp_quasipoly r1.blowup_polylog r1.inputBits_le r2.blowup_polylog
    inputBits_le := fun n => r2.inputBits_le (r1.idx n)
    mapX := fun n x => r2.mapX (r1.idx n) (r1.mapX n x)
    mapY := fun n y => r2.mapY (r1.idx n) (r1.mapY n y)
    correct := fun n x y => by rw [r1.correct, r2.correct]
  }⟩

/-- Rectangular reducibility is preserved under complement (`F ≤_{rect} G → ¬F ≤_{rect} ¬G`). -/
theorem rectReduces_neg {F G : CommFamily} (hFG : RectReduces F G) : RectReduces F.neg G.neg := by
  obtain ⟨r⟩ := hFG
  refine ⟨{
    idx := r.idx
    blowupExp := r.blowupExp
    blowup_polylog := r.blowup_polylog
    inputBits_le := r.inputBits_le
    mapX := r.mapX
    mapY := r.mapY
    correct := fun n x y => by
      simp only [CommFamily.neg, negFn]
      rw [r.correct n x y]
  }⟩

/-! ## Section 2: Uniform Downward Closure of Every BFS86 Class Under `≤_{rect}` -/

/-- Pullback of deterministic communication cost along `(α, β)`. -/
theorem hasCCCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasCCCost g c) : HasCCCost f c := by
  obtain ⟨π, hcost, hcomp⟩ := hg
  refine ⟨detCommPullback α β π, by rw [detCommPullback_ccCost]; exact hcost, fun x y => ?_⟩
  rw [detCommPullback_eval, hcomp, heq]

/-- Pullback of a monochromatic rectangle along `(α, β)`. -/
def boolRectPullback {X Y X' Y' : Type} (α : X → X') (β : Y → Y') (R : BoolRect X' Y') :
    BoolRect X Y where
  A x := R.A (α x)
  B y := R.B (β y)

/-- Pullback of `UnambigRectPartition` along `(α, β)` (preserving size exactly). -/
theorem hasU1Cost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasU1Cost g c) : HasU1Cost f c := by
  obtain ⟨P, hsz⟩ := hg
  refine ⟨{
    rects := P.rects.map (boolRectPullback α β)
    mono := fun r hr x y hmem => by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hr
      rw [heq]
      exact P.mono R hR (α x) (β y) hmem
    covers := fun x y hf => by
      rw [heq] at hf
      obtain ⟨R, hR, hmem⟩ := P.covers (α x) (β y) hf
      exact ⟨boolRectPullback α β R, List.mem_map.mpr ⟨R, hR, rfl⟩, hmem⟩
    disjoint := fun i j hi hj hne x y hmi => by
      have hi' : i < P.rects.length := by simpa using hi
      have hj' : j < P.rects.length := by simpa using hj
      have hmi' : (P.rects[i]'hi').mem (α x) (β y) = true := by
        simpa [boolRectPullback, BoolRect.mem] using hmi
      have hmj' := P.disjoint i j hi' hj' hne (α x) (β y) hmi'
      simpa [boolRectPullback, BoolRect.mem] using hmj'
  }, by simpa [MonoRectCover.size] using hsz⟩

/-- Pullback of `HasU0Cost` along `(α, β)`. -/
theorem hasU0Cost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasU0Cost g c) : HasU0Cost f c :=
  (hasU0Cost_iff_hasU1Cost_neg f c).mpr
    (hasU1Cost_pullback α β (fun x y => by simp [negFn, heq])
      ((hasU0Cost_iff_hasU1Cost_neg g c).mp hg))

/-- Pullback of `HasN1Cost` along `(α, β)`. -/
theorem hasN1Cost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasN1Cost g c) : HasN1Cost f c := by
  obtain ⟨C, hsz⟩ := hg
  refine ⟨{
    rects := C.rects.map (boolRectPullback α β)
    mono := fun r hr x y hmem => by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hr
      rw [heq]; exact C.mono R hR (α x) (β y) hmem
    covers := fun x y hf => by
      rw [heq] at hf
      obtain ⟨R, hR, hmem⟩ := C.covers (α x) (β y) hf
      exact ⟨boolRectPullback α β R, List.mem_map.mpr ⟨R, hR, rfl⟩, hmem⟩
  }, by simpa [MonoRectCover.size] using hsz⟩

/-- Pullback of `HasN0Cost` along `(α, β)`. -/
theorem hasN0Cost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasN0Cost g c) : HasN0Cost f c :=
  (hasN0Cost_iff_hasN1Cost_neg f c).mpr
    (hasN1Cost_pullback α β (fun x y => by simp [negFn, heq])
      ((hasN0Cost_iff_hasN1Cost_neg g c).mp hg))

/-- Pullback of a public-coin randomized protocol along `(α, β)`. -/
def pubRandPullback {X Y X' Y' O : Type} (α : X → X') (β : Y → Y')
    (π : PubRandProtocol X' Y' O) : PubRandProtocol X Y O where
  R := π.R
  hR := π.hR
  prot r := detCommPullback α β (π.prot r)
  cost := π.cost
  cost_le r := by rw [detCommPullback_ccCost]; exact π.cost_le r

/-- Pullback of `HasZPPCost` along `(α, β)`. -/
theorem hasZPPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasZPPCost g c) : HasZPPCost f c := by
  obtain ⟨π, hcost, hzero, habort⟩ := hg
  refine ⟨pubRandPullback α β π, hcost, fun r x y b hb => ?_, fun x y => ?_⟩
  · rw [heq]; exact hzero r (α x) (β y) b (by simpa [pubRandPullback, detCommPullback_eval] using hb)
  · simpa [pubRandPullback, detCommPullback_eval] using habort (α x) (β y)

/-- Pullback of `HasRPCost` along `(α, β)`. -/
theorem hasRPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasRPCost g c) : HasRPCost f c := by
  obtain ⟨π, hcost, h0, h1⟩ := hg
  refine ⟨pubRandPullback α β π, hcost, fun x y hf r => ?_, fun x y hf => ?_⟩
  · rw [heq] at hf
    simpa [pubRandPullback, detCommPullback_eval] using h0 (α x) (β y) hf r
  · rw [heq] at hf
    simpa [pubRandPullback, detCommPullback_eval] using h1 (α x) (β y) hf

/-- Pullback of `HasCoRPCost` along `(α, β)`. -/
theorem hasCoRPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasCoRPCost g c) : HasCoRPCost f c := by
  obtain ⟨π, hcost, h1, h0⟩ := hg
  refine ⟨pubRandPullback α β π, hcost, fun x y hf r => ?_, fun x y hf => ?_⟩
  · rw [heq] at hf
    simpa [pubRandPullback, detCommPullback_eval] using h1 (α x) (β y) hf r
  · rw [heq] at hf
    simpa [pubRandPullback, detCommPullback_eval] using h0 (α x) (β y) hf

/-- Pullback of `HasBPPCost` along `(α, β)`. -/
theorem hasBPPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasBPPCost g c) : HasBPPCost f c := by
  obtain ⟨π, hcost, herr⟩ := hg
  refine ⟨pubRandPullback α β π, hcost, fun x y => ?_⟩
  simpa [pubRandPullback, detCommPullback_eval, heq] using herr (α x) (β y)

/-- Pullback of a private-coin randomized protocol along `(α, β)`. -/
def privRandPullback {X Y X' Y' O : Type} (α : X → X') (β : Y → Y')
    (P : PrivRandProtocol X' Y' O) : PrivRandProtocol X Y O where
  SeedA := P.SeedA
  SeedB := P.SeedB
  seedAFintype := P.seedAFintype
  seedANonempty := P.seedANonempty
  seedBFintype := P.seedBFintype
  seedBNonempty := P.seedBNonempty
  run := detCommPullback (fun p => (α p.1, p.2)) (fun q => (β q.1, q.2)) P.run

/-- Pullback of `HasPPCost` along `(α, β)`. -/
theorem hasPPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasPPCost g c) : HasPPCost f c := by
  obtain ⟨P, hcost, hbias⟩ := hg
  refine ⟨privRandPullback α β P,
    by simpa [privRandPullback, PrivRandProtocol.cost, detCommPullback_ccCost] using hcost,
    fun x y => ?_⟩
  have h0 := hbias (α x) (β y)
  have hfilt :
      (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        (detCommPullback (fun p => (α p.1, p.2)) (fun q => (β q.1, q.2)) P.run).eval (x, p.1) (y, p.2) =
          f x y) =
      (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        P.run.eval (α x, p.1) (β y, p.2) = g (α x) (β y)) := by
    ext p
    simp [detCommPullback_eval, heq]
  change (2 ^ c + 1) * (Fintype.card P.SeedA * Fintype.card P.SeedB) ≤
    2 * 2 ^ c * (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
      (detCommPullback (fun p => (α p.1, p.2)) (fun q => (β q.1, q.2)) P.run).eval (x, p.1) (y, p.2) =
        f x y).card
  rw [hfilt]
  exact h0

/-- Pullback of `HasUPPCost` along `(α, β)`. -/
theorem hasUPPCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasUPPCost g c) : HasUPPCost f c := by
  obtain ⟨P, hcost, hpp⟩ := hg
  refine ⟨privRandPullback α β P,
    by simpa [privRandPullback, PrivRandProtocol.cost, detCommPullback_ccCost] using hcost,
    fun x y => ?_⟩
  have h0 := hpp (α x) (β y)
  have hcongr : ∀ sa sb,
      ((if (detCommPullback (fun p => (α p.1, p.2)) (fun q => (β q.1, q.2)) P.run).eval (x, sa) (y, sb) =
          f x y then (1 : ℝ) else 0) =
        if P.run.eval (α x, sa) (β y, sb) = g (α x) (β y) then (1 : ℝ) else 0) := fun sa sb => by
    simp [detCommPullback_eval, heq]
  change ((Fintype.card P.SeedA * Fintype.card P.SeedB : Nat) : ℝ) <
    2 * ∑ sa : P.SeedA, ∑ sb : P.SeedB,
      if (detCommPullback (fun p => (α p.1, p.2)) (fun q => (β q.1, q.2)) P.run).eval (x, sa) (y, sb) =
        f x y then (1 : ℝ) else 0
  simp_rw [hcongr]
  exact h0

/-- Pullback of `HasMACost` along `(α, β)`. -/
theorem hasMACost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {m c : Nat}
    (hg : HasMACost g m c) : HasMACost f m c := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := hg
  refine ⟨R, hR, fun w r => detCommPullback α β (prot w r),
    fun w r => by rw [detCommPullback_ccCost]; exact hcost w r,
    fun x y hf => by rw [heq] at hf; simpa [detCommPullback_eval] using h1 (α x) (β y) hf,
    fun x y hf w => by rw [heq] at hf; simpa [detCommPullback_eval] using h0 (α x) (β y) hf w⟩

/-- Pullback of `HasAMCost` along `(α, β)`. -/
theorem hasAMCost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {m c : Nat}
    (hg : HasAMCost g m c) : HasAMCost f m c := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := hg
  refine ⟨R, hR, fun r w => detCommPullback α β (prot r w),
    fun r w => by rw [detCommPullback_ccCost]; exact hcost r w,
    fun x y hf => by rw [heq] at hf; simpa [detCommPullback_eval] using h1 (α x) (β y) hf,
    fun x y hf => by rw [heq] at hf; simpa [detCommPullback_eval] using h0 (α x) (β y) hf⟩

/-- Pullback of `HasSigmaKCost` along `(α, β)`. -/
theorem hasSigmaKCost_pullback {X Y X' Y' : Type} {k : Nat}
    {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasSigmaKCost k g c) : HasSigmaKCost k f c := by
  obtain ⟨gm, hsh, hcost, heval⟩ := hg
  exact ⟨gm.pullback α β, (gm.pullback_isSigma_isPi α β k).1 hsh,
    gm.pullback_costLe α β hcost,
    fun x y => by rw [heq, heval, gm.pullback_eval]⟩

/-- Pullback of `HasPiKCost` along `(α, β)`. -/
theorem hasPiKCost_pullback {X Y X' Y' : Type} {k : Nat}
    {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasPiKCost k g c) : HasPiKCost k f c := by
  obtain ⟨gm, hsh, hcost, heval⟩ := hg
  exact ⟨gm.pullback α β, (gm.pullback_isSigma_isPi α β k).2 hsh,
    gm.pullback_costLe α β hcost,
    fun x y => by rw [heq, heval, gm.pullback_eval]⟩

/-- Pullback of `HasPSPACECost` along `(α, β)`. -/
theorem hasPSPACECost_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    (α : X → X') (β : Y → Y') (heq : ∀ x y, f x y = g (α x) (β y)) {c : Nat}
    (hg : HasPSPACECost g c) : HasPSPACECost f c := by
  obtain ⟨gm, hcost, heval⟩ := hg
  exact ⟨gm.pullback α β, gm.pullback_costLe α β hcost,
    fun x y => by rw [heq, heval, gm.pullback_eval]⟩

/-- `P^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InPcc G) : InPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasCCCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `UP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inUPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InUPcc G) : InUPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasU1Cost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `coUP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inCoUPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InCoUPcc G) :
    InCoUPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasU0Cost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `NP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inNPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InNPcc G) : InNPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasN1Cost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `coNP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inCoNPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InCoNPcc G) :
    InCoNPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasN0Cost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `ZPP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inZPPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InZPPcc G) :
    InZPPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasZPPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `RP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inRPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InRPcc G) : InRPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasRPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `coRP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inCoRPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InCoRPcc G) :
    InCoRPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasCoRPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `BPP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inBPPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InBPPcc G) :
    InBPPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasBPPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `PP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inPPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InPPcc G) : InPPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasPPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `UPP^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inUPPcc {F G : CommFamily} (hR : RectReduces F G) (hG : InUPPcc G) :
    InUPPcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasUPPCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `MA^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inMAcc {F G : CommFamily} (hR : RectReduces F G) (hG : InMAcc G) : InMAcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨m, c, hm, hc, hma⟩ := hG
  exact ⟨fun n => m (r.idx n), fun n => c (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hm,
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hc,
    fun n => hasMACost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hma (r.idx n))⟩

/-- `AM^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inAMcc {F G : CommFamily} (hR : RectReduces F G) (hG : InAMcc G) : InAMcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨m, c, hm, hc, ham⟩ := hG
  exact ⟨fun n => m (r.idx n), fun n => c (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hm,
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hc,
    fun n => hasAMCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (ham (r.idx n))⟩

/-- `Σ_k^{cc}` is downward-closed under `≤_{rect}` for every `k : Nat`. -/
theorem rectReduces_inSigmaKcc {k : Nat} {F G : CommFamily} (hR : RectReduces F G)
    (hG : InSigmaKcc k G) : InSigmaKcc k F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasSigmaKCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `Π_k^{cc}` is downward-closed under `≤_{rect}` for every `k : Nat`. -/
theorem rectReduces_inPiKcc {k : Nat} {F G : CommFamily} (hR : RectReduces F G)
    (hG : InPiKcc k G) : InPiKcc k F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasPiKCost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- `PH^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inPHcc {F G : CommFamily} (hR : RectReduces F G) (hG : InPHcc G) : InPHcc F := by
  obtain ⟨k, hk⟩ := hG
  exact ⟨k, rectReduces_inSigmaKcc hR hk⟩

/-- `PSPACE^{cc}` is downward-closed under `≤_{rect}`. -/
theorem rectReduces_inPSPACEcc {F G : CommFamily} (hR : RectReduces F G) (hG : InPSPACEcc G) :
    InPSPACEcc F := by
  obtain ⟨r⟩ := hR; obtain ⟨cost, hpl, hc⟩ := hG
  exact ⟨fun n => cost (r.idx n),
    polylogCost_comp_quasipoly r.blowup_polylog r.inputBits_le hpl,
    fun n => hasPSPACECost_pullback (r.mapX n) (r.mapY n) (r.correct n) (hc (r.idx n))⟩

/-- **Master Downward-Closure Theorem under BFS86 Rectangular Reductions
(`bfs86_rectReduces_closure`):** every core class in the BFS 1986 hierarchy is closed downward
under `≤_{rect}`. -/
theorem bfs86_rectReduces_closure {F G : CommFamily} (hR : RectReduces F G) :
    (InPcc G → InPcc F) ∧
    (InNPcc G → InNPcc F) ∧
    (InCoNPcc G → InCoNPcc F) ∧
    (InZPPcc G → InZPPcc F) ∧
    (InRPcc G → InRPcc F) ∧
    (InCoRPcc G → InCoRPcc F) ∧
    (InBPPcc G → InBPPcc F) ∧
    (InPPcc G → InPPcc F) ∧
    (InUPPcc G → InUPPcc F) ∧
    (∀ k, InSigmaKcc k G → InSigmaKcc k F) ∧
    (∀ k, InPiKcc k G → InPiKcc k F) ∧
    (InPHcc G → InPHcc F) ∧
    (InPSPACEcc G → InPSPACEcc F) :=
  ⟨rectReduces_inPcc hR, rectReduces_inNPcc hR, rectReduces_inCoNPcc hR,
   rectReduces_inZPPcc hR, rectReduces_inRPcc hR, rectReduces_inCoRPcc hR,
   rectReduces_inBPPcc hR, rectReduces_inPPcc hR, rectReduces_inUPPcc hR,
   fun _ h => rectReduces_inSigmaKcc hR h, fun _ h => rectReduces_inPiKcc hR h,
   rectReduces_inPHcc hR, rectReduces_inPSPACEcc hR⟩

/-! ## Section 3: `coNP^{cc}`-Completeness of `DISJ` & `NP^{cc}`-Completeness of `INTERSECT` -/

/-- Standard-indexed Set Disjointness communication family `DISJ = {DISJ_n}` (`inputBits n = n`). -/
def stdDisjFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := disjFn n

/-- Standard-indexed Set Intersection communication family `INTERSECT = ¬DISJ`. -/
def stdIntersectFamily : CommFamily :=
  stdDisjFamily.neg

/-- `stdDisjFamily ∈ coNP^{cc}` via `1`-coordinate witness of intersection (`N⁰(DISJ_n) ≤ ⌈log₂ n⌉`). -/
theorem stdDisjFamily_in_conpcc : InCoNPcc stdDisjFamily := by
  refine ⟨fun n => Nat.clog 2 n, ?_, fun n => disj_n0_ub n⟩
  refine polylogCost_of_le (g := fun n => Nat.log 2 (n + 2) + 1) ?_
    (polylogCost_log stdDisjFamily.inputBits)
  intro n
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  omega

/-- **`DISJ` is `coNP^{cc}`-Hard (`bfs86_disj_conp_hard`):**
any `F ∈ coNP^{cc}` with `0`-monochromatic rectangle cover `{R_0, ..., R_{M-1}}` of size
`M ≤ 2^{polylog(n)}` reduces via `x ↦ (i ↦ R_i.A x)`, `y ↦ (i ↦ R_i.B y)` to `DISJ_M`. -/
theorem bfs86_disj_conp_hard (F : CommFamily) (hF : InCoNPcc F) :
    RectReduces F stdDisjFamily := by
  obtain ⟨cost, hpl, hN0⟩ := hF
  choose cover hcover_sz using hN0
  refine ⟨{
    idx := fun n => (cover n).rects.length
    blowupExp := cost
    blowup_polylog := hpl
    inputBits_le := fun n => hcover_sz n
    mapX := fun n x i => ((cover n).rects[i.val]'i.isLt).A x
    mapY := fun n y i => ((cover n).rects[i.val]'i.isLt).B y
    correct := fun n x y => by
      dsimp only [stdDisjFamily, disjFn]
      cases hf : F.fn n x y with
      | true =>
          symm
          rw [List.all_eq_true]
          intro i _
          cases hmem : ((cover n).rects[i.val]'i.isLt).mem x y with
          | false =>
              dsimp only [BoolRect.mem] at hmem
              simp [hmem]
          | true =>
              have h0 := (cover n).mono _ (List.getElem_mem i.isLt) x y hmem
              rw [hf] at h0
              cases h0
      | false =>
          symm
          rw [List.all_eq_false]
          obtain ⟨R, hRmem, hRxy⟩ := (cover n).covers x y hf
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hRmem
          refine ⟨⟨i, hi⟩, List.mem_finRange ⟨i, hi⟩, ?_⟩
          dsimp only [BoolRect.mem] at hRxy
          simp [hRxy]
  }⟩

/-- **`DISJ` is `coNP^{cc}`-Complete (`bfs86_disj_conp_complete`, BFS 1986 §3).** -/
theorem bfs86_disj_conp_complete :
    InCoNPcc stdDisjFamily ∧ ∀ F : CommFamily, InCoNPcc F → RectReduces F stdDisjFamily :=
  ⟨stdDisjFamily_in_conpcc, bfs86_disj_conp_hard⟩

/-- **`INTERSECT` is `NP^{cc}`-Complete (`bfs86_intersect_np_complete`, BFS 1986 §3).** -/
theorem bfs86_intersect_np_complete :
    InNPcc stdIntersectFamily ∧ ∀ F : CommFamily, InNPcc F → RectReduces F stdIntersectFamily := by
  refine ⟨(conpcc_iff_npcc_neg stdDisjFamily).mp stdDisjFamily_in_conpcc, fun F hF => ?_⟩
  have hnn : F.neg.neg = F := by
    cases F with
    | mk X Y finX finY ib cX cY fn =>
      simp only [CommFamily.neg]
      congr 1; funext n x y; simp [negFn]
  have hFneg : InCoNPcc F.neg := by
    rw [conpcc_iff_npcc_neg, hnn]
    exact hF
  have hred := rectReduces_neg (bfs86_disj_conp_hard F.neg hFneg)
  rwa [hnn] at hred

/-- Rectangular equivalence between `stdDisjFamily` and the Razborov-indexed `disjFamily` of
`PNP.GPWCommunicationSeparations`. -/
theorem stdDisjFamily_rectEquiv_disjFamily :
    RectReduces stdDisjFamily disjFamily ∧ RectReduces disjFamily stdDisjFamily := by
  constructor
  · refine ⟨{
      idx := fun n => n
      blowupExp := fun n => (Nat.log 2 (n + 2) + 1) + 8
      blowup_polylog := polylogCost_add (polylogCost_log stdDisjFamily.inputBits) (polylogCost_const _ 8)
      inputBits_le := fun n => by
        dsimp only [disjFamily]
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
        have hpow : 2 ^ ((Nat.log 2 (n + 2) + 1) + 8) = 256 * 2 ^ (Nat.log 2 (n + 2) + 1) := by
          rw [Nat.pow_add]; ring
        omega
      mapX := fun n x i => if hi : i.val < n then x ⟨i.val, hi⟩ else false
      mapY := fun n y i => if hi : i.val < n then y ⟨i.val, hi⟩ else false
      correct := fun n x y => by
        dsimp only [stdDisjFamily, disjFamily, disjFn]
        have hle : n ≤ 192 * (n + 1) - 1 := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · intro hall i
          split_ifs with hi
          · exact hall ⟨i.val, hi⟩
          · rfl
        · intro hall i
          have h1 := hall ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
          simpa [i.isLt] using h1
    }⟩
  · exact bfs86_disj_conp_hard disjFamily PNP.GPWCommunicationSeparations.disjFamily_in_conpcc

/-! ## Section 4: Greater-Than (`GT_n`): Sign-Rank 2, 1-Bit `UPP`, `O(log n log log n)` `BPP`, `∉ P` -/

/-- Canonical Greater-Than communication family `GT = {GT_n}` on `Fin (2^n) × Fin (2^n)`
(`GT_n(x, y) = 1 ↔ y < x`, `inputBits n = n`). -/
def gtFamily : CommFamily where
  X n := Fin (2 ^ n)
  Y n := Fin (2 ^ n)
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := gtMatrix n

/-- **Exact Sign-Rank `≤ 2` for `GT_n` (`gtMatrix_signRank_le_two`):**
`u(x) = (-2 x, 1)` and `v(y) = (1, 2 y + 1)` realize `sgn (GT_n(x, y))` in sign. -/
theorem gtMatrix_signRank_le_two (n : Nat) :
    HasSignRankLe (fun x y => sgn (gtMatrix n x y)) 2 := by
  let u : Fin (2 ^ n) → Fin 2 → ℝ := fun x i => if i.val = 0 then -2 * (x.val : ℝ) else 1
  let v : Fin (2 ^ n) → Fin 2 → ℝ := fun y i => if i.val = 0 then 1 else 2 * (y.val : ℝ) + 1
  refine ⟨u, v, fun x y => ?_⟩
  have hdot : dotProduct (u x) (v y) = 2 * (y.val : ℝ) + 1 - 2 * (x.val : ℝ) := by
    simp only [dotProduct, Fin.sum_univ_two, u, v]
    norm_num
    ring
  rw [hdot]
  dsimp only [gtMatrix, sgn]
  by_cases hlt : y.val < x.val
  · simp only [hlt, decide_true, ↓reduceIte]
    have hreal : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast hlt
    linarith
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hge : x.val ≤ y.val := Nat.le_of_not_lt hlt
    have hreal : (x.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast hge
    linarith

/-- **2-Bit Private-Coin Unbounded-Error Protocol for `GT_n` (`gtMatrix_hasUPPCost_two`):**
Alice privately samples `sa : Fin (2^n)` and sends `a := (sa < x)` (1 bit); Bob privately samples
`(sb, c) : Fin (2 · 2^n) × Bool`, sets `b := (sb < 2 y + 1)`, and outputs `a` if `a ≠ b` else `c`
(1 bit). On every `(x, y)`, the acceptance probability is `1/2 + (2 x - 2 y - 1) / (4 · 2^n)`,
strictly beating `1/2`. -/
theorem gtMatrix_hasUPPCost_two (n : Nat) : HasUPPCost (gtMatrix n) 2 := by
  classical
  let N := 2 ^ n
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  let runProt : DetCommProtocol (Fin N × Fin N) (Fin N × (Fin (2 * N) × Bool)) Bool :=
    .alice (fun xa => decide (xa.2.val < xa.1.val))
      (.bob (fun yb =>
        if decide (yb.2.1.val < 2 * yb.1.val + 1) then false else yb.2.2)
        (.leaf false) (.leaf true))
      (.bob (fun yb =>
        if decide (yb.2.1.val < 2 * yb.1.val + 1) then yb.2.2 else true)
        (.leaf false) (.leaf true))
  let P : PrivRandProtocol (Fin N) (Fin N) Bool :=
    { SeedA := Fin N
      SeedB := Fin (2 * N) × Bool
      seedANonempty := ⟨⟨0, hN_pos⟩⟩
      seedBNonempty := ⟨(⟨0, by omega⟩, false)⟩
      run := runProt }
  refine ⟨P, by simp [P, PrivRandProtocol.cost, runProt, DetCommProtocol.ccCost], fun x y => ?_⟩
  -- Compute `∑ sa, ∑ sb, (if runProt.eval (x, sa) (y, sb) = true then 1 else 0)` exactly.
  have hcardA : (Finset.univ.filter fun sa : Fin N => sa.val < x.val).card = x.val := by
    have hbij : (Finset.univ : Finset (Fin x.val)).card =
        (Finset.univ.filter fun sa : Fin N => sa.val < x.val).card := by
      refine Finset.card_bij (fun i _ => ⟨i.val, Nat.lt_trans i.isLt x.isLt⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
        (fun sa hsa => ⟨⟨sa.val, (Finset.mem_filter.mp hsa).2⟩, Finset.mem_univ _, rfl⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have h2y1_le : 2 * y.val + 1 ≤ 2 * N := by have := y.isLt; omega
  have hcardB : (Finset.univ.filter fun sb : Fin (2 * N) => sb.val < 2 * y.val + 1).card =
      2 * y.val + 1 := by
    have hbij : (Finset.univ : Finset (Fin (2 * y.val + 1))).card =
        (Finset.univ.filter fun sb : Fin (2 * N) => sb.val < 2 * y.val + 1).card := by
      refine Finset.card_bij (fun i _ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h2y1_le⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
        (fun sb hsb => ⟨⟨sb.val, (Finset.mem_filter.mp hsb).2⟩, Finset.mem_univ _, rfl⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hsum_true :
      (∑ sa : Fin N, ∑ sb : Fin (2 * N) × Bool,
        if runProt.eval (x, sa) (y, sb) = true then (1 : ℝ) else 0) =
      2 * (N : ℝ) ^ 2 + (N : ℝ) * (2 * (x.val : ℝ) - 2 * (y.val : ℝ) - 1) := by
    have hinner : ∀ sa : Fin N,
        (∑ sb : Fin (2 * N) × Bool,
          if runProt.eval (x, sa) (y, sb) = true then (1 : ℝ) else 0) =
        if sa.val < x.val then
          4 * (N : ℝ) - (2 * (y.val : ℝ) + 1)
        else
          2 * (N : ℝ) - (2 * (y.val : ℝ) + 1) := by
      intro sa
      rw [Fintype.sum_prod_type]
      have hbool : ∀ sb : Fin (2 * N),
          (∑ c : Bool, if runProt.eval (x, sa) (y, (sb, c)) = true then (1 : ℝ) else 0) =
          if sa.val < x.val then
            if sb.val < 2 * y.val + 1 then (1 : ℝ) else 2
          else
            if sb.val < 2 * y.val + 1 then (0 : ℝ) else 1 := by
        intro sb
        simp only [Fintype.sum_bool, runProt, DetCommProtocol.eval]
        by_cases ha : sa.val < x.val <;> by_cases hb : sb.val < 2 * y.val + 1 <;>
          (simp [ha, hb]; try norm_num)
      simp_rw [hbool]
      have hsum_lt : (∑ sb : Fin (2 * N), if sb.val < 2 * y.val + 1 then (1 : ℝ) else 0) =
          (2 * y.val + 1 : Nat) := by
        rw [Finset.sum_boole, hcardB]
      have hsum_ge : (∑ sb : Fin (2 * N), if sb.val < 2 * y.val + 1 then (0 : ℝ) else 1) =
          2 * (N : ℝ) - (2 * (y.val : ℝ) + 1) := by
        have htot :
            (∑ sb : Fin (2 * N), (if sb.val < 2 * y.val + 1 then (1 : ℝ) else 0)) +
            (∑ sb : Fin (2 * N), (if sb.val < 2 * y.val + 1 then (0 : ℝ) else 1)) =
            2 * (N : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ sb : Fin (2 * N),
              (if sb.val < 2 * y.val + 1 then (1 : ℝ) else 0) +
              (if sb.val < 2 * y.val + 1 then (0 : ℝ) else 1) = 1 := fun sb => by
            split_ifs <;> norm_num
          simp_rw [h1]
          simp [Nat.cast_mul]
        push_cast at hsum_lt
        linarith
      by_cases ha : sa.val < x.val
      · simp only [ha, ↓reduceIte]
        have hsplit : ∀ sb : Fin (2 * N),
            (if sb.val < 2 * y.val + 1 then (1 : ℝ) else 2) =
            (if sb.val < 2 * y.val + 1 then (1 : ℝ) else 0) +
            2 * (if sb.val < 2 * y.val + 1 then (0 : ℝ) else 1) := fun sb => by
          split_ifs <;> norm_num
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lt, hsum_ge]
        push_cast; ring
      · simp only [ha, ↓reduceIte, hsum_ge]
    simp_rw [hinner]
    have hsplit : ∀ sa : Fin N,
        (if sa.val < x.val then 4 * (N : ℝ) - (2 * (y.val : ℝ) + 1)
         else 2 * (N : ℝ) - (2 * (y.val : ℝ) + 1)) =
        (2 * (N : ℝ) - (2 * (y.val : ℝ) + 1)) +
        (2 * (N : ℝ)) * (if sa.val < x.val then (1 : ℝ) else 0) := fun sa => by
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsumA : (∑ sa : Fin N, if sa.val < x.val then (1 : ℝ) else 0) = (x.val : ℝ) := by
      rw [Finset.sum_boole, hcardA]
    rw [hsumA]
    ring
  have hcard_prod : ((Fintype.card P.SeedA * Fintype.card P.SeedB : Nat) : ℝ) = 4 * (N : ℝ) ^ 2 := by
    simp only [P, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    push_cast; ring
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  rw [hcard_prod]
  dsimp only [P, gtMatrix]
  by_cases hlt : y.val < x.val
  · simp only [hlt, decide_true]
    rw [hsum_true]
    have hxy : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast hlt
    nlinarith
  · simp only [hlt, decide_false]
    have hcomp :
        (∑ sa : Fin N, ∑ sb : Fin (2 * N) × Bool,
          if runProt.eval (x, sa) (y, sb) = false then (1 : ℝ) else 0) =
        4 * (N : ℝ) ^ 2 -
        (∑ sa : Fin N, ∑ sb : Fin (2 * N) × Bool,
          if runProt.eval (x, sa) (y, sb) = true then (1 : ℝ) else 0) := by
      have htot :
          (∑ sa : Fin N, ∑ sb : Fin (2 * N) × Bool,
            if runProt.eval (x, sa) (y, sb) = true then (1 : ℝ) else 0) +
          (∑ sa : Fin N, ∑ sb : Fin (2 * N) × Bool,
            if runProt.eval (x, sa) (y, sb) = false then (1 : ℝ) else 0) =
          4 * (N : ℝ) ^ 2 := by
        simp_rw [← Finset.sum_add_distrib]
        have h1 : ∀ (sa : Fin N) (sb : Fin (2 * N) × Bool),
            (if runProt.eval (x, sa) (y, sb) = true then (1 : ℝ) else 0) +
            (if runProt.eval (x, sa) (y, sb) = false then (1 : ℝ) else 0) = 1 := fun sa sb => by
          cases runProt.eval (x, sa) (y, sb) <;> norm_num
        simp_rw [h1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, mul_one]
        push_cast; ring
      linarith
    rw [hcomp, hsum_true]
    have hge : (x.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
    nlinarith

/-- **`GT ∈ UPP^{cc}` (`gtFamily_in_uppcc`).** -/
theorem gtFamily_in_uppcc : InUPPcc gtFamily :=
  ⟨fun _ => 2, polylogCost_const _ 2, fun n => gtMatrix_hasUPPCost_two n⟩

/-- Most-significant-bit-first bit extraction for `a : Fin (2^n)`: index `0` is the MSB `n - 1`,
and index `n - 1` is bit `0`. -/
def bitMSB (n : Nat) (a : Fin (2 ^ n)) (i : Fin n) : Bool :=
  Nat.testBit a.val (n - 1 - i.val)

/-- Two elements of `Fin (2^n)` are equal iff all their MSB-first bits agree. -/
private theorem bitMSB_eq_iff {n : Nat} (x y : Fin (2 ^ n)) :
    x = y ↔ ∀ i : Fin n, bitMSB n x i = bitMSB n y i := by
  constructor
  · intro h i; subst h; rfl
  · intro hall
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · have h := hall ⟨n - 1 - k, by omega⟩
      dsimp only [bitMSB] at h
      have hidx : n - 1 - (n - 1 - k) = k := by omega
      rwa [hidx] at h
    · have hge : n ≤ k := Nat.le_of_not_lt hk
      have hx : x.val < 2 ^ k := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge)
      have hy : y.val < 2 ^ k := Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

/-- At the smallest MSB-first index `i₀` where `x` and `y` differ, `y < x ↔ bitMSB n x i₀ = true`. -/
private theorem lt_iff_bitMSB_at_first_diff {n : Nat} (x y : Fin (2 ^ n)) (i0 : Fin n)
    (hpref : ∀ j : Fin n, j.val < i0.val → bitMSB n x j = bitMSB n y j)
    (hdiff : bitMSB n x i0 ≠ bitMSB n y i0) :
    y.val < x.val ↔ bitMSB n x i0 = true := by
  -- Compare `x.val` and `y.val` by splitting at bit `p := n - 1 - i0.val`.
  let p := n - 1 - i0.val
  have hp_lt : p < n := by omega
  have hdiv_eq : x.val / 2 ^ (p + 1) = y.val / 2 ^ (p + 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm k (p + 1)]
    by_cases hkn : p + 1 + k < n
    · have h := hpref ⟨n - 1 - (p + 1 + k), by omega⟩ (by dsimp only; omega)
      dsimp only [bitMSB] at h
      have hidx : n - 1 - (n - 1 - (p + 1 + k)) = p + 1 + k := by omega
      rwa [hidx] at h
    · have hge : n ≤ p + 1 + k := Nat.le_of_not_lt hkn
      have hx : x.val < 2 ^ (p + 1 + k) :=
        Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge)
      have hy : y.val < 2 ^ (p + 1 + k) :=
        Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]
  have hx_decomp := Nat.div_add_mod x.val (2 ^ (p + 1))
  have hy_decomp := Nat.div_add_mod y.val (2 ^ (p + 1))
  have hx_mod_div := Nat.div_add_mod (x.val % 2 ^ (p + 1)) (2 ^ p)
  have hy_mod_div := Nat.div_add_mod (y.val % 2 ^ (p + 1)) (2 ^ p)
  have hbit_eq : ∀ a : Nat, (a % 2 ^ (p + 1)) / 2 ^ p = if a.testBit p then 1 else 0 := by
    intro a
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (a % 2 ^ (p + 1)) / 2 ^ p = (a / 2 ^ p) % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_left_div_self]
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ p) with h | h <;> simp [h]
  have hx_bit := hbit_eq x.val
  have hy_bit := hbit_eq y.val
  have hx_rem : (x.val % 2 ^ (p + 1)) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hy_rem : (y.val % 2 ^ (p + 1)) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  dsimp only [bitMSB] at hdiff ⊢
  cases hxb : x.val.testBit p <;> cases hyb : y.val.testBit p
  · exact absurd (hxb.trans hyb.symm) hdiff
  · simp only [hxb, hyb, Bool.false_eq_true, ↓reduceIte] at hx_bit hy_bit
    rw [hx_bit] at hx_mod_div
    rw [hy_bit] at hy_mod_div
    rw [hdiv_eq] at hx_decomp
    simp only [Bool.false_eq_true, iff_false, not_lt]
    omega
  · simp only [hxb, hyb, Bool.false_eq_true, ↓reduceIte] at hx_bit hy_bit
    rw [hx_bit] at hx_mod_div
    rw [hy_bit] at hy_mod_div
    rw [hdiv_eq] at hx_decomp
    simp only [iff_true]
    omega
  · exact absurd (hxb.trans hyb.symm) hdiff

/-- Inner product mod 2 of a mask `mask : Fin n → Bool` with the prefix `< mid` of `bitMSB n a`. -/
def ipPrefix (n mid : Nat) (mask : Fin n → Bool) (a : Fin (2 ^ n)) : Bool :=
  (List.finRange n).foldl
    (fun acc i => if i.val < mid then xor acc (mask i && bitMSB n a i) else acc) false

/-- Flipping a single mask bit `i0 < mid` where `bitMSB n x i0 ≠ bitMSB n y i0` toggles
`ipPrefix n mid mask x == ipPrefix n mid mask y`. -/
private theorem ipPrefix_flip_toggle {n mid : Nat} {x y : Fin (2 ^ n)} {i0 : Fin n}
    (hi0_lt : i0.val < mid) (hdiff : bitMSB n x i0 ≠ bitMSB n y i0) (mask : Fin n → Bool) :
    let flip : Fin n → Bool := fun i => if i = i0 then !mask i else mask i
    (ipPrefix n mid flip x == ipPrefix n mid flip y) =
      !(ipPrefix n mid mask x == ipPrefix n mid mask y) := by
  intro flip
  -- Show `xor (ipPrefix flip x) (ipPrefix flip y) = !(xor (ipPrefix mask x) (ipPrefix mask y))`.
  have hfold_xor : ∀ (l : List (Fin n)) (a b : Bool) (g1 g2 : Fin n → Bool),
      xor (l.foldl (fun acc i => if i.val < mid then xor acc (g1 i) else acc) a)
          (l.foldl (fun acc i => if i.val < mid then xor acc (g2 i) else acc) b) =
      l.foldl (fun acc i => if i.val < mid then xor acc (xor (g1 i) (g2 i)) else acc) (xor a b) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons hd tl ih =>
        intro a b g1 g2
        simp only [List.foldl_cons]
        split_ifs with hlt
        · rw [ih]
          congr 1
          cases a <;> cases b <;> cases g1 hd <;> cases g2 hd <;> rfl
        · exact ih a b g1 g2
  have hflip_xor : ∀ (l : List (Fin n)) (acc : Bool) (hnd : l.Nodup),
      l.foldl (fun acc i => if i.val < mid then
        xor acc (xor (flip i && bitMSB n x i) (flip i && bitMSB n y i)) else acc) acc =
      xor (l.foldl (fun acc i => if i.val < mid then
        xor acc (xor (mask i && bitMSB n x i) (mask i && bitMSB n y i)) else acc) acc)
        (decide (i0 ∈ l)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
        intro acc hnd
        obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hhd : hd = i0
        · subst hhd
          simp only [hi0_lt, ↓reduceIte, true_or, decide_true]
          have hnot_dec : decide (hd ∈ tl) = false := decide_eq_false hnotmem
          have hstep :
              xor (flip hd && bitMSB n x hd) (flip hd && bitMSB n y hd) =
              !(xor (mask hd && bitMSB n x hd) (mask hd && bitMSB n y hd)) := by
            simp only [flip, ↓reduceIte]
            cases mask hd <;> cases hx : bitMSB n x hd <;> cases hy : bitMSB n y hd
            · exact absurd (hx.trans hy.symm) hdiff
            · rfl
            · rfl
            · exact absurd (hx.trans hy.symm) hdiff
            · exact absurd (hx.trans hy.symm) hdiff
            · rfl
            · rfl
            · exact absurd (hx.trans hy.symm) hdiff
          rw [hstep, ih _ hnd_tl, hnot_dec, Bool.xor_false]
          have hshift : ∀ (l' : List (Fin n)) (u : Bool) (f : Fin n → Bool),
              l'.foldl (fun acc i => if i.val < mid then xor acc (f i) else acc) (!u) =
              !(l'.foldl (fun acc i => if i.val < mid then xor acc (f i) else acc) u) := by
            intro l'
            induction l' with
            | nil => intros; rfl
            | cons h t iht =>
                intro u f
                simp only [List.foldl_cons]
                split_ifs
                · have hx1 : xor (!u) (f h) = !(xor u (f h)) := by cases u <;> cases f h <;> rfl
                  rw [hx1, iht]
                · exact iht u f
          have hneg : xor acc (!(xor (mask hd && bitMSB n x hd) (mask hd && bitMSB n y hd))) =
              !(xor acc (xor (mask hd && bitMSB n x hd) (mask hd && bitMSB n y hd))) := by
            cases acc <;> cases (xor (mask hd && bitMSB n x hd) (mask hd && bitMSB n y hd)) <;> rfl
          rw [hneg, hshift]
          cases (tl.foldl _ _) <;> rfl
        · have heq_hd :
              xor (flip hd && bitMSB n x hd) (flip hd && bitMSB n y hd) =
              xor (mask hd && bitMSB n x hd) (mask hd && bitMSB n y hd) := by
            simp [flip, hhd]
          have hmem_eq : decide (i0 = hd ∨ i0 ∈ tl) = decide (i0 ∈ tl) := by
            simp [Ne.symm hhd]
          rw [heq_hd, hmem_eq]
          exact ih _ hnd_tl
  have h1 := hfold_xor (List.finRange n) false false
    (fun i => flip i && bitMSB n x i) (fun i => flip i && bitMSB n y i)
  have h2 := hfold_xor (List.finRange n) false false
    (fun i => mask i && bitMSB n x i) (fun i => mask i && bitMSB n y i)
  have h3 := hflip_xor (List.finRange n) false (List.nodup_finRange n)
  have hmem : decide (i0 ∈ List.finRange n) = true := decide_eq_true (List.mem_finRange i0)
  rw [hmem] at h3
  change (ipPrefix n mid flip x == ipPrefix n mid flip y) =
    !(ipPrefix n mid mask x == ipPrefix n mid mask y)
  have hxeq : xor (ipPrefix n mid flip x) (ipPrefix n mid flip y) =
      !(xor (ipPrefix n mid mask x) (ipPrefix n mid mask y)) := by
    dsimp only [ipPrefix]
    rw [h1, h2]
    simpa [Bool.xor_false] using h3
  have hbool : ∀ a b c d : Bool, xor a b = !(xor c d) → (a == b) = !(c == d) := by decide
  exact hbool _ _ _ _ hxeq

/-- Exactly half of all masks `mask : Fin n → Bool` fail to distinguish `x` and `y` on prefix
`< mid` when `x` and `y` differ at some `i0 < mid`. -/
private theorem card_ipPrefix_agree_eq_half {n mid : Nat} {x y : Fin (2 ^ n)} {i0 : Fin n}
    (hi0_lt : i0.val < mid) (hdiff : bitMSB n x i0 ≠ bitMSB n y i0) :
    2 * (Finset.univ.filter fun mask : Fin n → Bool =>
      ipPrefix n mid mask x = ipPrefix n mid mask y).card = 2 ^ n := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun mask i => if i = i0 then !mask i else mask i
  have hinv : ∀ mask, flip (flip mask) = mask := fun mask => by
    funext i; dsimp only [flip]; split_ifs <;> simp
  have hbij :
      (Finset.univ.filter fun mask : Fin n → Bool =>
        ipPrefix n mid mask x = ipPrefix n mid mask y).card =
      (Finset.univ.filter fun mask : Fin n → Bool =>
        ipPrefix n mid mask x ≠ ipPrefix n mid mask y).card := by
    refine Finset.card_bij (fun mask _ => flip mask)
      (fun mask hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have heq := (Finset.mem_filter.mp hm).2
        have htog := ipPrefix_flip_toggle hi0_lt hdiff mask
        simp only [heq, beq_self_eq_true, Bool.not_true, beq_eq_false_iff_ne] at htog
        exact htog⟩)
      (fun a _ b _ hab => by rw [← hinv a, ← hinv b, hab])
      (fun mask hm => ⟨flip mask, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hne := (Finset.mem_filter.mp hm).2
        have htog := ipPrefix_flip_toggle hi0_lt hdiff mask
        have hbeq : (ipPrefix n mid mask x == ipPrefix n mid mask y) = false :=
          beq_false_of_ne hne
        rw [hbeq] at htog
        exact eq_of_beq htog⟩, hinv mask⟩)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun mask => ipPrefix n mid mask x = ipPrefix n mid mask y)
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [hcard_univ] at hpart
  have hne_eq :
      (Finset.univ.filter fun mask : Fin n → Bool =>
        ¬ ipPrefix n mid mask x = ipPrefix n mid mask y).card =
      (Finset.univ.filter fun mask : Fin n → Bool =>
        ipPrefix n mid mask x ≠ ipPrefix n mid mask y).card := rfl
  rw [hne_eq, ← hbij] at hpart
  omega

/-- Deterministic `t`-mask prefix equality test protocol of cost `t + 1` bits: Alice sends the `t`
inner products `ipPrefix n mid (masks j) x` and Bob replies `true` iff all `t` match his values. -/
private def prefixEqTestProt (n mid t : Nat) (masks : Fin t → Fin n → Bool) :
    DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool :=
  let encode : (Fin t → Bool) → Fin (2 ^ t) := fun v =>
    ⟨PNP.LovettRootRankProtocolTheorem.assignToNat v,
      PNP.LovettRootRankProtocolTheorem.assignToNat_lt v⟩
  sendFinAlice t (fun x => encode (fun j => ipPrefix n mid (masks j) x))
    (fun idx =>
      .bob (fun y => decide (idx = encode (fun j => ipPrefix n mid (masks j) y)))
        (.leaf false) (.leaf true))

/-- Exact evaluation and cost `≤ t + 1` of `prefixEqTestProt`. -/
private theorem prefixEqTestProt_spec (n mid t : Nat) (masks : Fin t → Fin n → Bool) :
    (prefixEqTestProt n mid t masks).ccCost ≤ t + 1 ∧
    ∀ x y, (prefixEqTestProt n mid t masks).eval x y =
      decide (∀ j : Fin t, ipPrefix n mid (masks j) x = ipPrefix n mid (masks j) y) := by
  constructor
  · dsimp only [prefixEqTestProt]
    exact sendFinAlice_ccCost_le 1 t _ _ (fun _ => by simp [DetCommProtocol.ccCost])
  · intro x y
    dsimp only [prefixEqTestProt]
    rw [sendFinAlice_eval]
    simp only [DetCommProtocol.eval]
    have hinj : ∀ u v : Fin t → Bool,
        (⟨PNP.LovettRootRankProtocolTheorem.assignToNat u,
          PNP.LovettRootRankProtocolTheorem.assignToNat_lt u⟩ : Fin (2 ^ t)) =
        ⟨PNP.LovettRootRankProtocolTheorem.assignToNat v,
          PNP.LovettRootRankProtocolTheorem.assignToNat_lt v⟩ ↔ ∀ j, u j = v j := by
      intro u v
      constructor
      · intro h
        have hv : PNP.LovettRootRankProtocolTheorem.assignToNat u =
            PNP.LovettRootRankProtocolTheorem.assignToNat v := congrArg Fin.val h
        have huv : u = v := by
          rw [← PNP.LovettRootRankProtocolTheorem.natToAssign_assignToNat u,
              ← PNP.LovettRootRankProtocolTheorem.natToAssign_assignToNat v, hv]
        intro j; rw [huv]
      · intro hall
        have huv : u = v := funext hall
        subst huv; rfl
    by_cases h : ∀ j : Fin t, ipPrefix n mid (masks j) x = ipPrefix n mid (masks j) y
    · have heq := (hinj _ _).mpr h
      simp [h]
    · have hne : ¬ (⟨PNP.LovettRootRankProtocolTheorem.assignToNat
          (fun j => ipPrefix n mid (masks j) x), _⟩ : Fin (2 ^ t)) =
          ⟨PNP.LovettRootRankProtocolTheorem.assignToNat
            (fun j => ipPrefix n mid (masks j) y), _⟩ := fun heq => h ((hinj _ _).mp heq)
      simp [hne, h]

/-- Recursive binary-search protocol for `GT_n` using `d` rounds of `t`-mask prefix equality tests
(`seed : Fin d → Fin t → Fin n → Bool`). -/
private def gtBinSearchProt (n t : Nat) :
    (s : Nat) → (Fin s → Fin t → Fin n → Bool) → Nat →
      DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool
  | 0, _, lo =>
      if h : lo < n then
        .alice (fun x => bitMSB n x ⟨lo, h⟩)
          (.leaf false)
          (.bob (fun y => !(bitMSB n y ⟨lo, h⟩)) (.leaf false) (.leaf true))
      else
        .leaf false
  | s + 1, seed, lo =>
      let mid := lo + 2 ^ s
      protBind (prefixEqTestProt n mid t (seed ⟨s, Nat.lt_succ_self s⟩)) fun eqFlag =>
        if eqFlag then
          gtBinSearchProt n t s (fun i => seed ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self s)⟩) mid
        else
          gtBinSearchProt n t s (fun i => seed ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self s)⟩) lo

/-- Cost upper bound `s * (t + 1) + 2` for `gtBinSearchProt`. -/
private theorem gtBinSearchProt_ccCost_le (n t : Nat) :
    ∀ (s : Nat) (seed : Fin s → Fin t → Fin n → Bool) (lo : Nat),
      (gtBinSearchProt n t s seed lo).ccCost ≤ s * (t + 1) + 2
  | 0, _, lo => by
      dsimp only [gtBinSearchProt]
      split_ifs <;> simp [DetCommProtocol.ccCost]
  | s + 1, seed, lo => by
      dsimp only [gtBinSearchProt]
      have h1 := protBind_ccCost_le (s * (t + 1) + 2)
        (prefixEqTestProt n (lo + 2 ^ s) t (seed ⟨s, Nat.lt_succ_self s⟩))
        (fun eqFlag => if eqFlag then
          gtBinSearchProt n t s (fun i => seed ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self s)⟩)
            (lo + 2 ^ s)
        else
          gtBinSearchProt n t s (fun i => seed ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self s)⟩)
            lo)
        (fun b => by
          cases b <;> exact gtBinSearchProt_ccCost_le n t s _ _)
      have h2 := (prefixEqTestProt_spec n (lo + 2 ^ s) t (seed ⟨s, Nat.lt_succ_self s⟩)).1
      rw [Nat.succ_mul]
      omega

/-- On equal inputs `x = y`, `gtBinSearchProt` ALWAYS returns `false = gtMatrix n x y`. -/
private theorem gtBinSearchProt_eval_eq (n t : Nat) (x : Fin (2 ^ n)) :
    ∀ (s : Nat) (seed : Fin s → Fin t → Fin n → Bool) (lo : Nat),
      (gtBinSearchProt n t s seed lo).eval x x = false
  | 0, _, lo => by
      dsimp only [gtBinSearchProt]
      split_ifs with h
      · simp only [DetCommProtocol.eval]
        rcases Bool.eq_false_or_eq_true (bitMSB n x ⟨lo, h⟩) with hxb | hxb <;> simp [hxb]
      · rfl
  | s + 1, seed, lo => by
      dsimp only [gtBinSearchProt]
      rw [protBind_eval, (prefixEqTestProt_spec _ _ _ _).2]
      have hdec : decide (∀ j : Fin t, ipPrefix n (lo + 2 ^ s) (seed ⟨s, Nat.lt_succ_self s⟩ j) x =
          ipPrefix n (lo + 2 ^ s) (seed ⟨s, Nat.lt_succ_self s⟩ j) x) = true :=
        decide_eq_true (fun _ => rfl)
      rw [hdec]
      simp only [↓reduceIte]
      exact gtBinSearchProt_eval_eq n t x s _ (lo + 2 ^ s)

/-- On distinct inputs `x ≠ y` with first MSB-first differing index `i0`, if the seed detects the
difference at every round `r < s` where `i0` falls in the left half `[lo_r, lo_r + 2^r)` along the
unique path from `lo` to `i0`, then `gtBinSearchProt` returns `gtMatrix n x y`. -/
private theorem gtBinSearchProt_eval_good (n t : Nat) (x y : Fin (2 ^ n)) (i0 : Fin n)
    (hpref : ∀ j : Fin n, j.val < i0.val → bitMSB n x j = bitMSB n y j)
    (hdiff : bitMSB n x i0 ≠ bitMSB n y i0) :
    ∀ (s : Nat) (seed : Fin s → Fin t → Fin n → Bool) (lo : Nat),
      lo ≤ i0.val → i0.val < lo + 2 ^ s →
      (∀ (r : Fin s),
        let lo_r := lo + ((i0.val - lo) / 2 ^ (r.val + 1)) * 2 ^ (r.val + 1)
        let mid_r := lo_r + 2 ^ r.val
        i0.val < mid_r →
          ∃ j : Fin t, ipPrefix n mid_r (seed r j) x ≠ ipPrefix n mid_r (seed r j) y) →
      (gtBinSearchProt n t s seed lo).eval x y = gtMatrix n x y
  | 0, _, lo, hlo_le, hlo_lt, _ => by
      have hlo_eq : lo = i0.val := by omega
      subst hlo_eq
      dsimp only [gtBinSearchProt]
      simp only [i0.isLt, ↓reduceDIte, DetCommProtocol.eval, gtMatrix]
      have hfin : (⟨i0.val, i0.isLt⟩ : Fin n) = i0 := Fin.eta i0 _
      rw [hfin]
      have hiff := lt_iff_bitMSB_at_first_diff x y i0 hpref hdiff
      rcases Bool.eq_false_or_eq_true (bitMSB n x i0) with hxb | hxb <;>
        rcases Bool.eq_false_or_eq_true (bitMSB n y i0) with hyb | hyb
      · exact absurd (hxb.trans hyb.symm) hdiff
      · have hlt : y.val < x.val := hiff.mpr hxb
        simp [hxb, hyb, hlt]
      · have hnotlt : ¬ y.val < x.val := by rw [hiff, hxb]; decide
        simp [hxb, hnotlt]
      · exact absurd (hxb.trans hyb.symm) hdiff
  | s + 1, seed, lo, hlo_le, hlo_lt, hgood => by
      dsimp only [gtBinSearchProt]
      rw [protBind_eval, (prefixEqTestProt_spec _ _ _ _).2]
      let mid := lo + 2 ^ s
      by_cases hleft : i0.val < mid
      · -- `i0 < mid`: by `hgood ⟨s, _⟩`, some mask distinguishes `x` and `y` on `< mid`.
        have hdiv0 : (i0.val - lo) / 2 ^ (s + 1) = 0 := by
          apply Nat.div_eq_of_lt
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ, Nat.mul_two]
          omega
        have hdetect : ∃ j : Fin t,
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) x ≠
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) y := by
          have hg := hgood ⟨s, Nat.lt_succ_self s⟩
          simp only [hdiv0, Nat.zero_mul, Nat.add_zero] at hg
          exact hg hleft
        have hflag : decide (∀ j : Fin t,
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) x =
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) y) = false := by
          rw [decide_eq_false_iff_not]
          push Not
          exact hdetect
        simp only [mid] at hflag
        rw [hflag]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine gtBinSearchProt_eval_good n t x y i0 hpref hdiff s _ lo hlo_le hleft fun r => ?_
        exact hgood ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self s)⟩
      · -- `mid ≤ i0`: all bits `< mid` agree, so `ipPrefix` agrees on every mask!
        have hagree : ∀ j : Fin t,
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) x =
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) y := by
          intro j
          dsimp only [ipPrefix]
          have hcongr : ∀ (l : List (Fin n)) (acc : Bool),
              l.foldl (fun acc i => if i.val < mid then xor acc (seed ⟨s, Nat.lt_succ_self s⟩ j i &&
                bitMSB n x i) else acc) acc =
              l.foldl (fun acc i => if i.val < mid then xor acc (seed ⟨s, Nat.lt_succ_self s⟩ j i &&
                bitMSB n y i) else acc) acc := by
            intro l
            induction l with
            | nil => intro acc; rfl
            | cons hd tl ih =>
                intro acc
                simp only [List.foldl_cons]
                split_ifs with hlt
                · have hbit := hpref hd (by omega)
                  rw [hbit]
                  exact ih _
                · exact ih _
          exact hcongr (List.finRange n) false
        have hflag : decide (∀ j : Fin t,
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) x =
            ipPrefix n mid (seed ⟨s, Nat.lt_succ_self s⟩ j) y) = true := decide_eq_true hagree
        simp only [mid] at hflag
        rw [hflag]
        simp only [↓reduceIte]
        have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ, Nat.mul_two]
        refine gtBinSearchProt_eval_good n t x y i0 hpref hdiff s _ mid (by omega) (by omega)
          fun r => ?_
        -- Relate `lo_r` from `mid = lo + 2^s` to `lo_r` from `lo`: `2^(r+1) ∣ 2^s` since `r < s`!
        have hle_rs : r.val + 1 ≤ s := r.isLt
        have hdvd : 2 ^ (r.val + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 hle_rs
        obtain ⟨q, hq⟩ := hdvd
        have hshift_lo :
            mid + ((i0.val - mid) / 2 ^ (r.val + 1)) * 2 ^ (r.val + 1) =
            lo + ((i0.val - lo) / 2 ^ (r.val + 1)) * 2 ^ (r.val + 1) := by
          have hsub : i0.val - lo = (i0.val - mid) + 2 ^ (r.val + 1) * q := by
            dsimp only [mid]; omega
          rw [hsub, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
          dsimp only [mid]
          rw [hq]
          ring
        have hg := hgood ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self s)⟩
        simpa [hshift_lo] using hg

/-- **Constructive `O(log n · log log n)` `BPP^{cc}` Protocol for `GT_n` (`gtMatrix_hasBPPCost`):**
MSB-first binary search over `d = ⌈log₂(n + 1)⌉` rounds, each running `t = ⌈log₂(3 d)⌉`
independent inner-product prefix equality tests, achieves error `≤ 1/3` with cost
`d * (t + 1) + 2`. -/
theorem gtMatrix_hasBPPCost (n : Nat) :
    let d := Nat.clog 2 (n + 1)
    let t := Nat.clog 2 (3 * d)
    HasBPPCost (gtMatrix n) (d * (t + 1) + 2) := by
  classical
  intro d t
  let Seed := Fin d → Fin t → Fin n → Bool
  let e : Seed ≃ Fin (Fintype.card Seed) := Fintype.equivFin Seed
  have hR_pos : 0 < Fintype.card Seed := Fintype.card_pos
  let π : PubRandProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool :=
    { R := Fintype.card Seed
      hR := hR_pos
      prot := fun idx => gtBinSearchProt n t d (e.symm idx) 0
      cost := d * (t + 1) + 2
      cost_le := fun idx => gtBinSearchProt_ccCost_le n t d (e.symm idx) 0 }
  refine ⟨π, Nat.le_refl _, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hzero : countFin (fun idx => (π.prot idx).eval x x != gtMatrix n x x) = 0 := by
      simp only [countFin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _
      simp [π, gtBinSearchProt_eval_eq, gtMatrix]
    rw [hzero]; omega
  · -- Find the smallest index `i0 : Fin n` where `bitMSB n x i0 ≠ bitMSB n y i0`.
    have hex_diff : ∃ k : Nat, ∃ hk : k < n, bitMSB n x ⟨k, hk⟩ ≠ bitMSB n y ⟨k, hk⟩ := by
      by_contra hall
      push Not at hall
      exact hxy ((bitMSB_eq_iff x y).mpr fun i => hall i.val i.isLt)
    let k0 := Nat.find hex_diff
    obtain ⟨hk0, hdiff0⟩ := Nat.find_spec hex_diff
    let i0 : Fin n := ⟨k0, hk0⟩
    have hpref0 : ∀ j : Fin n, j.val < i0.val → bitMSB n x j = bitMSB n y j := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex_diff hj ⟨j.isLt, hne⟩
    have hi0_lt_pow : i0.val < 0 + 2 ^ d := by
      have hle : n + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
      have := i0.isLt; omega
    -- Count failing seeds via union bound over the `d` fixed round midpoints `mid_r`.
    let midOf : Fin d → Nat := fun r =>
      (i0.val / 2 ^ (r.val + 1)) * 2 ^ (r.val + 1) + 2 ^ r.val
    let badRound : Fin d → Finset Seed := fun r =>
      Finset.univ.filter fun seed : Seed =>
        i0.val < midOf r ∧ ∀ j : Fin t, ipPrefix n (midOf r) (seed r j) x =
          ipPrefix n (midOf r) (seed r j) y
    have herr_eq :
        countFin (fun idx => (π.prot idx).eval x y != gtMatrix n x y) =
        (Finset.univ.filter fun seed : Seed =>
          (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card := by
      dsimp only [countFin, π]
      refine Finset.card_bij (fun idx _ => e.symm idx)
        (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hidx).2⟩)
        (fun a _ b _ hab => e.symm.injective hab)
        (fun seed hseed => ⟨e seed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [e.symm_apply_apply] using (Finset.mem_filter.mp hseed).2⟩, e.symm_apply_apply seed⟩)
    rw [herr_eq]
    have hsub : (Finset.univ.filter fun seed : Seed =>
          (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y) ⊆
        Finset.univ.biUnion badRound := by
      intro seed hseed
      have hne := (Finset.mem_filter.mp hseed).2
      by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, badRound, Finset.mem_filter,
        not_exists, not_and, not_forall] at hnot
      have heq := gtBinSearchProt_eval_good n t x y i0 hpref0 hdiff0 d seed 0
        (Nat.zero_le _) hi0_lt_pow fun r hlt => by
          simpa [midOf] using hnot r (by simpa [midOf] using hlt)
      exact hne heq
    -- Each `badRound r` has size at most `|Seed| / 2^t` (i.e. `2^t * |badRound r| ≤ |Seed|`).
    have hbad_round : ∀ r : Fin d, 2 ^ t * (badRound r).card ≤ Fintype.card Seed := by
      intro r
      by_cases hlt : i0.val < midOf r
      · -- Fix all coordinates other than `r`: for `seed r : Fin t → (Fin n → Bool)`, all `t`
        -- masks must agree, giving `(2^(n-1))^t` choices out of `(2^n)^t`.
        let goodMask : Finset (Fin n → Bool) :=
          Finset.univ.filter fun m => ipPrefix n (midOf r) m x = ipPrefix n (midOf r) m y
        have hgm : 2 * goodMask.card = 2 ^ n := card_ipPrefix_agree_eq_half hlt hdiff0
        let A : Fin d → Finset (Fin t → Fin n → Bool) := fun r' =>
          if r' = r then Fintype.piFinset (fun _ : Fin t => goodMask) else Finset.univ
        have heq_br : badRound r = Fintype.piFinset A := by
          ext seed
          simp only [badRound, Finset.mem_filter, Finset.mem_univ, true_and, hlt]
          rw [Fintype.mem_piFinset]
          constructor
          · intro hall r'
            by_cases hr' : r' = r
            · subst hr'
              simp only [A, ↓reduceIte]
              rw [Fintype.mem_piFinset]
              intro j
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
            · simp [A, hr']
          · intro hpi j
            have hr_mem := hpi r
            simp only [A, ↓reduceIte] at hr_mem
            rw [Fintype.mem_piFinset] at hr_mem
            exact (Finset.mem_filter.mp (hr_mem j)).2
        rw [heq_br, Fintype.card_piFinset]
        have hprod_eq : (∏ r' : Fin d, (A r').card) * (2 ^ t) =
            (∏ r' : Fin d, Fintype.card (Fin t → Fin n → Bool)) := by
          have hfac : ∀ r' : Fin d,
              (if r' = r then 2 ^ t else 1) * (A r').card =
              Fintype.card (Fin t → Fin n → Bool) := by
            intro r'
            by_cases hr' : r' = r
            · subst hr'
              simp only [A, ↓reduceIte, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
              rw [← Nat.mul_pow, hgm]
            · simp [A, hr']
          have hprod_mul :
              (∏ r' : Fin d, (if r' = r then 2 ^ t else 1)) * (∏ r' : Fin d, (A r').card) =
              ∏ r' : Fin d, Fintype.card (Fin t → Fin n → Bool) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun r' _ => hfac r'
          have hsingle : (∏ r' : Fin d, (if r' = r then 2 ^ t else 1)) = 2 ^ t := by
            simp
          rw [hsingle, Nat.mul_comm] at hprod_mul
          exact hprod_mul
        have hcard_seed : Fintype.card Seed = ∏ _r' : Fin d, Fintype.card (Fin t → Fin n → Bool) := by
          simp [Seed, Finset.prod_const, Fintype.card_fin]
        rw [hcard_seed, Nat.mul_comm]
        exact Nat.le_of_eq hprod_eq
      · have hemp : badRound r = ∅ := by
          ext seed; simp [badRound, hlt]
        rw [hemp, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
    have hunion : (Finset.univ.biUnion badRound).card ≤ ∑ r : Fin d, (badRound r).card :=
      Finset.card_biUnion_le
    have hsum_le : 2 ^ t * (∑ r : Fin d, (badRound r).card) ≤ d * Fintype.card Seed := by
      rw [Finset.mul_sum]
      calc ∑ r : Fin d, 2 ^ t * (badRound r).card
          ≤ ∑ _r : Fin d, Fintype.card Seed := Finset.sum_le_sum fun r _ => hbad_round r
        _ = d * Fintype.card Seed := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h3d : 3 * d ≤ 2 ^ t := Nat.le_pow_clog (by decide : 1 < 2) (3 * d)
    have hcard_sub := Finset.card_le_card hsub
    have h1 : 2 ^ t * (Finset.univ.filter fun seed : Seed =>
        (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card ≤ d * Fintype.card Seed :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hcard_sub hunion)) hsum_le
    by_cases hd0 : d = 0
    · have h0 : (Finset.univ.filter fun seed : Seed =>
          (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card = 0 := by
        have hpow_pos : 0 < 2 ^ t := Nat.pow_pos (by decide)
        have hle0 : 2 ^ t * (Finset.univ.filter fun seed : Seed =>
            (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card ≤ 0 := by
          calc 2 ^ t * (Finset.univ.filter fun seed : Seed =>
                (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card
              ≤ d * Fintype.card Seed := h1
            _ = 0 := mul_eq_zero_of_left hd0 _
        exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hle0)).resolve_left (Nat.ne_of_gt hpow_pos)
      rw [h0]; omega
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hmul : 3 * d * (Finset.univ.filter fun seed : Seed =>
          (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card ≤
          d * Fintype.card Seed :=
        Nat.le_trans (Nat.mul_le_mul_right _ h3d) h1
      have hmul' : d * (3 * (Finset.univ.filter fun seed : Seed =>
          (gtBinSearchProt n t d seed 0).eval x y ≠ gtMatrix n x y).card) ≤
          d * Fintype.card Seed := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
      exact Nat.le_of_mul_le_mul_left hmul' hd_pos

/-- **`GT ∈ BPP^{cc}` (`gtFamily_in_bppcc`).** -/
theorem gtFamily_in_bppcc : InBPPcc gtFamily := by
  refine ⟨fun n => Nat.clog 2 (n + 1) * (Nat.clog 2 (3 * Nat.clog 2 (n + 1)) + 1) + 2,
    ?_, fun n => gtMatrix_hasBPPCost n⟩
  have hd_pl : PolylogCost gtFamily.inputBits (fun n => Nat.clog 2 (n + 1)) := by
    refine polylogCost_of_le (g := fun n => Nat.log 2 (n + 2) + 1) ?_
      (polylogCost_log gtFamily.inputBits)
    intro n
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    omega
  have ht_pl : PolylogCost gtFamily.inputBits (fun n => Nat.clog 2 (3 * Nat.clog 2 (n + 1))) := by
    refine polylogCost_of_le (g := fun n => 3 * Nat.clog 2 (n + 1)) ?_
      (polylogCost_mul (polylogCost_const _ 3) hd_pl)
    intro n
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self.le)
  exact polylogCost_add
    (polylogCost_mul hd_pl (polylogCost_add ht_pl (polylogCost_const _ 1)))
    (polylogCost_const _ 2)

/-- **`GT ∈ PP^{cc}` (`gtFamily_in_ppcc`).** -/
theorem gtFamily_in_ppcc : InPPcc gtFamily :=
  bppcc_subset_ppcc gtFamily_in_bppcc

/-- **`GT ∉ P^{cc}` (`gtFamily_not_in_pcc`):** every deterministic protocol for `GT_n` requires
at least `n` bits (`n ≥ 2`), via `PNP.LovettRootRankProtocolTheorem.gtMatrix_comm_bounds`. -/
theorem gtFamily_not_in_pcc : ¬ InPcc gtFamily := by
  rintro ⟨cost, hpl, hcc⟩
  refine not_polylogCost_linear_lb 1 0 1
    (fun s _ => by dsimp only [gtFamily]; rw [Nat.one_mul, Nat.add_zero]) hpl fun s hs => ?_
  have h2 : 2 ≤ 2 ^ s := by
    have h1 : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    simpa using h1
  have hcc_s : HasCCCost (gtMatrix (2 ^ s)) (cost (2 ^ s)) := hcc (2 ^ s)
  obtain ⟨π, hcost, hcomp⟩ := hcc_s
  have hlb := (gtMatrix_comm_bounds (2 ^ s)).2.1 h2 π hcomp
  omega

/-! ## Section 5: Inner Product (`IP_n`): Forster Sign-Rank LB (`∉ UPP`, `∉ PP`) & `∈ PSPACE^{cc}` -/

/-- Exact pointwise equality between `GPWQueryToCommClassLiftingCore.ipFn` and
`LovettRootRankProtocolTheorem.ipMatrix`. -/
theorem ipFn_eq_ipMatrix (n : Nat) (x y : Fin n → Bool) :
    ipFn n x y = ipMatrix n x y := by
  dsimp only [ipFn, ipMatrix, PNP.BPSNOFDiscrepancyAndGIPBounds.gip,
    PNP.BPSNOFDiscrepancyAndGIPBounds.xorFinset]
  -- Simplify `(List.finRange 2).all (fun j => (if j = 0 then x else y) r)` to `x r && y r`.
  have hall : ∀ r : Fin n,
      (List.finRange 2).all (fun j : Fin 2 => (if j = 0 then x else y) r) = (x r && y r) := by
    intro r
    have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    rw [hfr]
    simp
  simp_rw [hall]
  -- Evaluate `∏ r, sgn (x r && y r) = (-1) ^ |(filter (x r && y r))|`.
  have hprod : (∏ r : Fin n, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (x r && y r)) =
      (-1 : Int) ^ (Finset.univ.filter fun r : Fin n => x r && y r).card := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun r : Fin n => x r && y r) ∪
        (Finset.univ.filter fun r : Fin n => !(x r && y r)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases x r && y r <;> simp
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin n => x r && y r)
        (Finset.univ.filter fun r : Fin n => !(x r && y r)) := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2; simp [h1] at h2
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin n => x r && y r),
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (x r && y r)) =
        (-1 : Int) ^ (Finset.univ.filter fun r : Fin n => x r && y r).card := by
      have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin n => x r && y r),
          PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (x r && y r) = (-1 : Int) := fun r hr => by
        have h := (Finset.mem_filter.mp hr).2
        simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn, h]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n => !(x r && y r)),
        PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (x r && y r)) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have h := (Finset.mem_filter.mp hr).2
      have hf : (x r && y r) = false := by cases hxy : x r && y r <;> simp [hxy] at h ⊢
      simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn, hf]
    rw [h1, h2, mul_one]
  rw [hprod]
  set k := (Finset.univ.filter fun r : Fin n => x r && y r).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    have hpow : (-1 : Int) ^ (m + m) = 1 := by
      rw [← Nat.two_mul, pow_mul]; norm_num
    have hmod : (m + m) % 2 = 0 := by omega
    simp [hpow, hmod]
  · rw [hm]
    have hpow : (-1 : Int) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [hpow, hmod]

/-- Real Cauchy–Schwarz inequality for finite `dotProduct`. -/
private theorem abs_dotProduct_le_sqrt_mul_sqrt {α : Type} [Fintype α] (a b : α → ℝ) :
    |dotProduct a b| ≤ Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := by
  have hsq_nn : 0 ≤ dotProduct a a :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have hcs : (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
    have hlag : 0 ≤ ∑ i : α, ∑ j : α, (a i * b j - a j * b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexpand :
        (∑ i : α, ∑ j : α, (a i * b j - a j * b i) ^ 2) =
        2 * (dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2) := by
      have hterm : ∀ i j : α,
          (a i * b j - a j * b i) ^ 2 =
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) :=
        fun i j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i : α, ∑ j : α, a i * a i * (b j * b j)) = dotProduct a a * dotProduct b b := by
        calc (∑ i : α, ∑ j : α, a i * a i * (b j * b j))
            = ∑ i : α, (a i * a i) * ∑ j : α, b j * b j := by simp_rw [← Finset.mul_sum]
          _ = (∑ i : α, a i * a i) * (∑ j : α, b j * b j) := by rw [← Finset.sum_mul]
          _ = dotProduct a a * dotProduct b b := rfl
      have h2 : (∑ i : α, ∑ j : α, a j * a j * (b i * b i)) = dotProduct a a * dotProduct b b := by
        rw [Finset.sum_comm]
        exact h1
      have h3 : (∑ i : α, ∑ j : α, 2 * (a i * b i * (a j * b j))) = 2 * (dotProduct a b) ^ 2 := by
        calc (∑ i : α, ∑ j : α, 2 * (a i * b i * (a j * b j)))
            = 2 * ∑ i : α, ∑ j : α, (a i * b i) * (a j * b j) := by simp_rw [← Finset.mul_sum]
          _ = 2 * ∑ i : α, (a i * b i) * ∑ j : α, a j * b j := by simp_rw [← Finset.mul_sum]
          _ = 2 * ((∑ i : α, a i * b i) * (∑ j : α, a j * b j)) := by rw [← Finset.sum_mul]
          _ = 2 * (dotProduct a b) ^ 2 := by simp only [dotProduct, sq]
      rw [h1, h2, h3]
      ring
    linarith
  rw [← Real.sqrt_mul hsq_nn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Spectral Norm of the Hadamard Inner-Product Matrix (`ipMatrix_spectral_norm_le`):**
from `H * Hᵀ = 2^n · I`, `|uᵀ H v| ≤ 2^{n/2} · ‖u‖₂ · ‖v‖₂`. -/
theorem ipMatrix_spectral_norm_le (n : Nat) (u v : (Fin n → Bool) → ℝ) :
    |dotProduct u (signedMatrix (ipMatrix n) *ᵥ v)| ≤
      Real.sqrt (2 ^ n : ℝ) * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  let H := signedMatrix (ipMatrix n)
  have hmul : H * Hᵀ = (2 ^ n : ℝ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) :=
    signedMatrix_ipMatrix_mul_transpose n
  have hdot_eq : ∀ w, dotProduct u (H *ᵥ w) = dotProduct (Hᵀ *ᵥ u) w := fun w => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hnorm_Ht : dotProduct (Hᵀ *ᵥ u) (Hᵀ *ᵥ u) = (2 ^ n : ℝ) * dotProduct u u := by
    calc dotProduct (Hᵀ *ᵥ u) (Hᵀ *ᵥ u)
        = dotProduct u (H *ᵥ (Hᵀ *ᵥ u)) := (hdot_eq (Hᵀ *ᵥ u)).symm
      _ = dotProduct u ((H * Hᵀ) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct u (((2 ^ n : ℝ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)) *ᵥ u) := by
            rw [hmul]
      _ = (2 ^ n : ℝ) * dotProduct u u := by
            simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdot_eq v]
  calc |dotProduct (Hᵀ *ᵥ u) v|
      ≤ Real.sqrt (dotProduct (Hᵀ *ᵥ u) (Hᵀ *ᵥ u)) * Real.sqrt (dotProduct v v) :=
        abs_dotProduct_le_sqrt_mul_sqrt (Hᵀ *ᵥ u) v
    _ = Real.sqrt ((2 ^ n : ℝ) * dotProduct u u) * Real.sqrt (dotProduct v v) := by rw [hnorm_Ht]
    _ = Real.sqrt (2 ^ n : ℝ) * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
        rw [Real.sqrt_mul (by positivity)]

/-- **Forster Sign-Rank Lower Bound for `IP_n` (`ip_signRank_lb`):**
every sign-rank realization of `(-1)^{IP_n}` in dimension `r` satisfies `2 ^ n ≤ r ^ 2`
(i.e. `rank_±((-1)^{IP_n}) ≥ 2^{n/2}`). Derived from
`PNP.SherstovDiscrepancyAndCommLB.generalized_forster_signRank_lb` and
`PNP.LovettRootRankProtocolTheorem.signedMatrix_ipMatrix_mul_transpose`. -/
theorem ip_signRank_lb (n r : Nat)
    (hsr : HasSignRankLe (fun x y => sgn (ipFn n x y)) r) :
    2 ^ n ≤ r ^ 2 := by
  let H := signedMatrix (ipMatrix n)
  have hS_eq : (fun x y => sgn (ipFn n x y)) = H := by
    funext x y
    rw [ipFn_eq_ipMatrix n x y]
    simp only [H, signedMatrix, Matrix.of_apply, sgn]
  rw [hS_eq] at hsr
  have hforster := (generalized_forster_signRank_lb
    (S := H) (r := r)
    (fun x y => by
      dsimp only [H, signedMatrix, Matrix.of_apply]
      cases ipMatrix n x y <;> simp)
    hsr H ∅ 1 (Real.sqrt (2 ^ n : ℝ))
    (by norm_num) (Real.sqrt_nonneg _)
    (fun x y => by
      dsimp only [H, signedMatrix, Matrix.of_apply]
      cases ipMatrix n x y <;> norm_num)
    (fun p _ => by
      dsimp only [H, signedMatrix, Matrix.of_apply]
      cases ipMatrix n p.1 p.2 <;> norm_num)
    (fun u v => ipMatrix_spectral_norm_le n u v)).2.2 rfl
  simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hforster
  have hcard_sq : Real.sqrt (((2 ^ n : Nat) : ℝ) * ((2 ^ n : Nat) : ℝ)) = (2 ^ n : ℝ) := by
    push_cast
    exact Real.sqrt_mul_self (by positivity)
  rw [hcard_sq] at hforster
  have hsq : ((2 ^ n : ℝ)) ^ 2 ≤ ((r : ℝ) * Real.sqrt (2 ^ n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hforster 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hreal : (2 ^ n : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hreal

/-- **Unbounded-Error Communication Lower Bound for `IP_n` (`ip_upp_lb`):**
every private-coin `UPP` protocol for `IP_n` requires at least `n / 2` bits (`n ≤ 2 * c`). -/
theorem ip_upp_lb {n c : Nat} (h : HasUPPCost (ipFn n) c) : n ≤ 2 * c := by
  have hsr := ip_signRank_lb n (2 ^ c) (hasUPPCost_to_signRank h)
  rw [← Nat.pow_mul, Nat.mul_comm c 2] at hsr
  by_contra hlt
  have hgt : 2 * c < n := by omega
  have hpow : 2 ^ (2 * c) < 2 ^ n := Nat.pow_lt_pow_right (by decide) hgt
  omega

/-- **`IP ∉ UPP^{cc}` (`ipFamily_not_in_uppcc`):** `IP_n` requires `Ω(n)` bits even with
unbounded-error private coins (Forster 2002 / Paturi–Simon 1986). -/
theorem ipFamily_not_in_uppcc : ¬ InUPPcc ipFamily := by
  rintro ⟨cost, hpl, hupp⟩
  refine not_polylogCost_linear_lb 1 0 2
    (fun s _ => by dsimp only [ipFamily]; rw [Nat.one_mul, Nat.add_zero]) hpl fun s _ => ?_
  have hlb := ip_upp_lb (hupp (2 ^ s))
  omega

/-- **`IP ∉ PP^{cc}` (`ipFamily_not_in_ppcc`).** -/
theorem ipFamily_not_in_ppcc : ¬ InPPcc ipFamily :=
  fun h => ipFamily_not_in_uppcc (ppcc_subset_uppcc h)

/-- Parity of `x i && y i` over indices `i ∈ [lo, lo + len)` (ignoring `i ≥ n`). -/
private def ipRangeParity (n : Nat) (x y : Fin n → Bool) (lo len : Nat) : Bool :=
  (List.range len).foldl
    (fun acc k => if h : lo + k < n then xor acc (x ⟨lo + k, h⟩ && y ⟨lo + k, h⟩) else acc) false

/-- Splitting a range of length `len1 + len2` splits `ipRangeParity` by Boolean XOR. -/
private theorem ipRangeParity_add (n : Nat) (x y : Fin n → Bool) (lo len1 len2 : Nat) :
    ipRangeParity n x y lo (len1 + len2) =
      xor (ipRangeParity n x y lo len1) (ipRangeParity n x y (lo + len1) len2) := by
  dsimp only [ipRangeParity]
  rw [List.range_add, List.foldl_append]
  have hfold_acc : ∀ (f : Nat → Bool) (l : List Nat) (acc : Bool),
      l.foldl (fun a k => xor a (f k)) acc = xor acc (l.foldl (fun a k => xor a (f k)) false) := by
    intro f l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor acc (f hd)), ih (f hd)]
        cases acc <;> cases f hd <;> cases tl.foldl (fun a k => xor a (f k)) false <;> rfl
  have hstep_eq : ∀ (a : Bool) (l : List Nat),
      (l.map (len1 + ·)).foldl
        (fun acc k => if h : lo + k < n then xor acc (x ⟨lo + k, h⟩ && y ⟨lo + k, h⟩) else acc) a =
      l.foldl (fun acc k => xor acc
        (if h : lo + len1 + k < n then x ⟨lo + len1 + k, h⟩ && y ⟨lo + len1 + k, h⟩ else false)) a := by
    intro a l
    induction l generalizing a with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.foldl_cons]
        have heq_idx : lo + (len1 + hd) = lo + len1 + hd := by omega
        by_cases hlt : lo + len1 + hd < n
        · have hlt' : lo + (len1 + hd) < n := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hfin : (⟨lo + (len1 + hd), hlt'⟩ : Fin n) = ⟨lo + len1 + hd, hlt⟩ := Fin.ext heq_idx
          rw [hfin]
          exact ih _
        · have hlt' : ¬ lo + (len1 + hd) < n := by omega
          simp only [hlt, hlt', ↓reduceDIte, Bool.xor_false]
          exact ih _
  have hrhs_eq : ∀ (a : Bool) (l : List Nat),
      l.foldl
        (fun acc k => if h : lo + len1 + k < n then
          xor acc (x ⟨lo + len1 + k, h⟩ && y ⟨lo + len1 + k, h⟩) else acc) a =
      l.foldl (fun acc k => xor acc
        (if h : lo + len1 + k < n then x ⟨lo + len1 + k, h⟩ && y ⟨lo + len1 + k, h⟩ else false)) a := by
    intro a l
    induction l generalizing a with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.foldl_cons]
        by_cases hlt : lo + len1 + hd < n
        · simp only [hlt, ↓reduceDIte]; exact ih _
        · simp only [hlt, ↓reduceDIte, Bool.xor_false]; exact ih _
  rw [hstep_eq, hrhs_eq]
  exact hfold_acc _ (List.range len2) _

/-- `ipRangeParity n x y 0 len = ipFn n x y` whenever `n ≤ len`. -/
private theorem ipRangeParity_eq_ipFn {n len : Nat} (hle : n ≤ len) (x y : Fin n → Bool) :
    ipRangeParity n x y 0 len = ipFn n x y := by
  have hpad : ipRangeParity n x y 0 len = ipRangeParity n x y 0 n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [ipRangeParity_add]
    have hzero : ipRangeParity n x y (0 + n) d = false := by
      dsimp only [ipRangeParity]
      have hgen : ∀ (l : List Nat),
          l.foldl (fun acc k => if h : 0 + n + k < n then
            xor acc (x ⟨0 + n + k, h⟩ && y ⟨0 + n + k, h⟩) else acc) false = false := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
            simp only [List.foldl_cons]
            have hnot : ¬ 0 + n + hd < n := by omega
            simp only [hnot, ↓reduceDIte]
            exact ih
      exact hgen (List.range d)
    rw [hzero, Bool.xor_false]
  rw [hpad, ipFn_eq_ipMatrix n x y]
  have hcount : ∀ (m : Nat) (hm : m ≤ n),
      ipRangeParity n x y 0 m =
        decide ((Finset.univ.filter fun i : Fin n => i.val < m ∧ (x i && y i) = true).card % 2 = 1) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [ipRangeParity]
    | succ m ih =>
        intro hm
        have hstep : ipRangeParity n x y 0 (m + 1) =
            xor (ipRangeParity n x y 0 m) (x ⟨m, hm⟩ && y ⟨m, hm⟩) := by
          rw [ipRangeParity_add]
          dsimp only [ipRangeParity]
          have h1 : List.range 1 = [0] := rfl
          have hltm : m < n := hm
          rw [h1]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.add_zero, hltm, ↓reduceDIte,
            Bool.false_xor]
        rw [hstep, ih (Nat.le_of_lt hm)]
        let S1 := Finset.univ.filter fun i : Fin n => i.val < m ∧ (x i && y i) = true
        let S2 := Finset.univ.filter fun i : Fin n => i.val < m + 1 ∧ (x i && y i) = true
        change xor (decide (S1.card % 2 = 1)) (x ⟨m, hm⟩ && y ⟨m, hm⟩) = decide (S2.card % 2 = 1)
        cases hxy : (x ⟨m, hm⟩ && y ⟨m, hm⟩) with
        | false =>
            have heqS : S2 = S1 := by
              ext i
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, htrue⟩
                refine ⟨?_, htrue⟩
                by_contra hge
                have hival : i.val = m := by omega
                have hmeq : i = ⟨m, hm⟩ := Fin.ext hival
                subst hmeq
                rw [hxy] at htrue; cases htrue
              · rintro ⟨hlt, htrue⟩
                exact ⟨by omega, htrue⟩
            rw [heqS, Bool.xor_false]
        | true =>
            have hins : S2 = insert ⟨m, hm⟩ S1 := by
              ext i
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, htrue⟩
                by_cases hmeq : i.val = m
                · left; exact Fin.ext hmeq
                · right; exact ⟨by omega, htrue⟩
              · rintro (rfl | ⟨hlt, htrue⟩)
                · exact ⟨Nat.lt_succ_self m, hxy⟩
                · exact ⟨by omega, htrue⟩
            have hnot : (⟨m, hm⟩ : Fin n) ∉ S1 := by simp [S1]
            rw [hins, Finset.card_insert_of_notMem hnot]
            rcases Nat.mod_two_eq_zero_or_one S1.card with h | h
            · have h1 : (S1.card + 1) % 2 = 1 := by omega
              simp [h, h1]
            · have h1 : (S1.card + 1) % 2 = 0 := by omega
              simp [h, h1]
  have hfinal := hcount n (Nat.le_refl n)
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n ∧ (x i && y i) = true) =
      Finset.univ.filter fun i : Fin n => x i && y i := by
    ext i; simp
  rw [hfilt] at hfinal
  exact hfinal

/-- Binary-tree alternating communication game computing `ipRangeParity n x y lo (2 ^ d) = target`
using `2 * d + 2` bits along every path (`1` existential bit guessing the left-half parity, `1`
universal bit picking left vs. right half, and `2` leaf bits). -/
private def ipParityGame (n : Nat) :
    (d : Nat) → Nat → Bool → AltCommGame (Fin n → Bool) (Fin n → Bool)
  | 0, lo, target =>
      if h : lo < n then
        .leaf (.alice (fun x => x ⟨lo, h⟩)
          (.leaf (false == target))
          (.bob (fun y => y ⟨lo, h⟩) (.leaf (false == target)) (.leaf (true == target))))
      else
        .leaf (.leaf (false == target))
  | d + 1, lo, target =>
      .ex 1 fun b =>
        .fa 1 fun side =>
          if side.val = 0 then
            ipParityGame n d lo (decide (b.val = 1))
          else
            ipParityGame n d (lo + 2 ^ d) (xor (decide (b.val = 1)) target)

/-- Path bit-cost bound `2 * d + 2` for `ipParityGame`. -/
private theorem ipParityGame_costLe (n : Nat) :
    ∀ (d lo : Nat) (target : Bool), (ipParityGame n d lo target).CostLe (2 * d + 2)
  | 0, lo, target => by
      dsimp only [ipParityGame]
      split_ifs <;> simp [AltCommGame.CostLe, DetCommProtocol.ccCost]
  | d + 1, lo, target => by
      dsimp only [ipParityGame, AltCommGame.CostLe]
      refine ⟨by omega, fun b => ⟨by omega, fun side => ?_⟩⟩
      have hsub : 2 * (d + 1) + 2 - 1 - 1 = 2 * d + 2 := by omega
      rw [hsub]
      split_ifs
      · exact ipParityGame_costLe n d lo _
      · exact ipParityGame_costLe n d (lo + 2 ^ d) _

/-- Exact evaluation of `ipParityGame`: `eval x y ↔ ipRangeParity n x y lo (2 ^ d) = target`. -/
private theorem ipParityGame_eval (n : Nat) (x y : Fin n → Bool) :
    ∀ (d lo : Nat) (target : Bool),
      (ipParityGame n d lo target).eval x y ↔ ipRangeParity n x y lo (2 ^ d) = target
  | 0, lo, target => by
      dsimp only [ipParityGame, ipRangeParity]
      have h1 : List.range (2 ^ 0) = [0] := rfl
      rw [h1]
      split_ifs with h
      · simp only [AltCommGame.eval, DetCommProtocol.eval, List.foldl_cons, List.foldl_nil,
          Nat.add_zero, h, ↓reduceDIte, Bool.false_xor]
        rcases Bool.eq_false_or_eq_true (x ⟨lo, h⟩) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (y ⟨lo, h⟩) with hy | hy <;>
          cases target <;> simp [hx, hy]
      · simp only [AltCommGame.eval, DetCommProtocol.eval, List.foldl_cons, List.foldl_nil,
          Nat.add_zero, h, ↓reduceDIte]
        cases target <;> simp
  | d + 1, lo, target => by
      dsimp only [ipParityGame, AltCommGame.eval]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow, ipRangeParity_add]
      constructor
      · rintro ⟨b, hall⟩
        have hL := (ipParityGame_eval n x y d lo (decide (b.val = 1))).mp
          (by simpa using hall ⟨0, by decide⟩)
        have hR := (ipParityGame_eval n x y d (lo + 2 ^ d) (xor (decide (b.val = 1)) target)).mp
          (by simpa using hall ⟨1, by decide⟩)
        rw [hL, hR]
        cases decide (b.val = 1) <;> cases target <;> rfl
      · intro hpar
        let bVal : Bool := ipRangeParity n x y lo (2 ^ d)
        refine ⟨if bVal then ⟨1, by decide⟩ else ⟨0, by decide⟩, fun side => ?_⟩
        have hdec : decide ((if bVal then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val = 1) =
            bVal := by cases bVal <;> rfl
        rw [hdec]
        split_ifs with hs
        · exact (ipParityGame_eval n x y d lo bVal).mpr rfl
        · refine (ipParityGame_eval n x y d (lo + 2 ^ d) (xor bVal target)).mpr ?_
          rw [← hpar]
          dsimp only [bVal]
          cases ipRangeParity n x y lo (2 ^ d) <;>
            cases ipRangeParity n x y (lo + 2 ^ d) (2 ^ d) <;> rfl

/-- **`IP ∈ PSPACE^{cc}` (`ipFamily_in_pspacecc`):** the binary-tree alternating parity game
computes `IP_n` in `2 ⌈log₂ n⌉ + 2 = O(log n)` alternating communication bits. -/
theorem ipFamily_in_pspacecc : InPSPACEcc ipFamily := by
  refine ⟨fun n => 2 * Nat.clog 2 n + 2, ?_, fun n => ?_⟩
  · refine polylogCost_add (polylogCost_mul (polylogCost_const _ 2) ?_) (polylogCost_const _ 2)
    refine polylogCost_of_le (g := fun n => Nat.log 2 (n + 2) + 1) ?_
      (polylogCost_log ipFamily.inputBits)
    intro n
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    omega
  · dsimp only [ipFamily]
    refine ⟨ipParityGame n (Nat.clog 2 n) 0 true, ipParityGame_costLe n (Nat.clog 2 n) 0 true,
      fun x y => ?_⟩
    rw [ipParityGame_eval, ipRangeParity_eq_ipFn (Nat.le_pow_clog (by decide : 1 < 2) n)]

/-! ## Section 6: Explicit `Σ_2^{cc}`-Complete Communication Problem (`existsForallDisjFamily`) -/

/-- Two-party `Σ_2` Disjointness (`QBF_2` / `ExistsForallDisj_n`):
`ExistsForallDisj_n(x, y) := ∃ i : Fin n, ∀ j : Fin n, ¬(x i j ∧ y i j)`. -/
def existsForallDisjFn (n : Nat) (x y : Fin n → Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, ∀ j : Fin n, !(x i j && y i j))

/-- Canonical `Σ_2^{cc}`-complete communication problem family (`inputBits n = n * n`). -/
def existsForallDisjFamily : CommFamily where
  X n := Fin n → Fin n → Bool
  Y n := Fin n → Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n * n
  cardX_le n := by
    simp [Fintype.card_fin, Fintype.card_bool, Nat.pow_mul]
  cardY_le n := by
    simp [Fintype.card_fin, Fintype.card_bool, Nat.pow_mul]
  fn n := existsForallDisjFn n

/-- `existsForallDisjFamily ∈ Σ_2^{cc}` (`2 ⌈log₂ n⌉ + 2` bits). -/
theorem existsForallDisjFamily_in_sigma2cc : InSigmaKcc 2 existsForallDisjFamily := by
  refine ⟨fun n => 2 * Nat.clog 2 n + 2, ?_, fun n => ?_⟩
  · refine polylogCost_add (polylogCost_mul (polylogCost_const _ 2) ?_) (polylogCost_const _ 2)
    refine polylogCost_of_le (g := fun n => Nat.log 2 (n * n + 2) + 1) ?_
      (polylogCost_log existsForallDisjFamily.inputBits)
    intro n
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n * n + 2)
    have hnsq : n ≤ n * n := Nat.le_mul_self n
    omega
  · let k := Nat.clog 2 n
    have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) n
    let leafProt : Fin (2 ^ k) → Fin (2 ^ k) →
        DetCommProtocol (Fin n → Fin n → Bool) (Fin n → Fin n → Bool) Bool := fun u v =>
      if hu : u.val < n then
        if hv : v.val < n then
          .alice (fun x => x ⟨u.val, hu⟩ ⟨v.val, hv⟩)
            (.leaf true)
            (.bob (fun y => !(y ⟨u.val, hu⟩ ⟨v.val, hv⟩)) (.leaf false) (.leaf true))
        else
          .leaf true
      else
        .leaf false
    let g : AltCommGame (Fin n → Fin n → Bool) (Fin n → Fin n → Bool) :=
      .ex k fun u => .fa k fun v => .leaf (leafProt u v)
    refine ⟨g, fun _ _ => trivial,
      ⟨by dsimp only [k]; omega, fun u => ⟨by dsimp only [k]; omega, fun v => ?_⟩⟩, fun x y => ?_⟩
    · change (leafProt u v).ccCost ≤ 2 * k + 2 - k - k
      have hsub : 2 * k + 2 - k - k = 2 := by omega
      rw [hsub]
      dsimp only [leafProt]
      split_ifs <;> simp [DetCommProtocol.ccCost]
    · dsimp only [existsForallDisjFamily, existsForallDisjFn, g, AltCommGame.eval]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hn_le⟩, fun v => ?_⟩
        dsimp only [leafProt]
        simp only [i.isLt, ↓reduceDIte]
        split_ifs with hv
        · simp only [DetCommProtocol.eval]
          have hfin : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i _
          rw [hfin]
          have hbit := hi ⟨v.val, hv⟩
          rcases Bool.eq_false_or_eq_true (x i ⟨v.val, hv⟩) with hx | hx <;>
            rcases Bool.eq_false_or_eq_true (y i ⟨v.val, hv⟩) with hy | hy <;>
            simp [hx, hy] at hbit ⊢
        · rfl
      · rintro ⟨u, hu⟩
        by_cases hlt : u.val < n
        · refine ⟨⟨u.val, hlt⟩, fun j => ?_⟩
          have hv := hu ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩
          dsimp only [leafProt] at hv
          simp only [hlt, j.isLt, ↓reduceDIte, DetCommProtocol.eval] at hv
          have hfin : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j _
          rw [hfin] at hv
          cases hx : x ⟨u.val, hlt⟩ j <;> cases hy : y ⟨u.val, hlt⟩ j <;> simp_all
        · have hv := hu ⟨0, Nat.pow_pos (by decide)⟩
          dsimp only [leafProt] at hv
          simp [hlt, DetCommProtocol.eval] at hv

/-- **`ExistsForallDisj` is `Σ_2^{cc}`-Hard (`bfs86_existsForallDisj_sigma2_hard`):**
every `F ∈ Σ_2^{cc}` reduces via rectangular projection to `existsForallDisjFamily` by
converting each inner deterministic leaf protocol `prot u v` into its `0`-monochromatic
rectangle partition of size `≤ 2^c`. -/
theorem bfs86_existsForallDisj_sigma2_hard (F : CommFamily) (hF : InSigmaKcc 2 F) :
    RectReduces F existsForallDisjFamily := by
  have hS2 : InSigma2cc F := (inSigmaKcc_two_iff_inSigma2cc F).mp hF
  obtain ⟨a, b, c, ha, hb, hc, hs2⟩ := hS2
  choose prot hprot_cost hprot_eval using hs2
  have hpart : ∀ n (u : Fin (2 ^ a n)) (v : Fin (2 ^ b n)),
      ∃ P : UnambigRectPartition (fun x y => (prot n u v).eval x y) false,
        P.size ≤ 2 ^ c n := fun n u v =>
    detComm_to_unambigRectPartition false ⟨prot n u v, hprot_cost n u v, fun _ _ => rfl⟩
  choose part hpart_le using hpart
  let eExp : Nat → Nat := fun n => max (a n) (b n + c n)
  have heExp_pl : PolylogCost F.inputBits eExp :=
    polylogCost_of_le (g := fun n => a n + (b n + c n))
      (fun n => Nat.max_le.mpr ⟨by omega, by omega⟩)
      (polylogCost_add ha (polylogCost_add hb hc))
  let M : Nat → Nat := fun n => 2 ^ eExp n
  have hM_pos : ∀ n, 0 < M n := fun n => Nat.pow_pos (by decide)
  have ha_le_M : ∀ n, 2 ^ a n ≤ M n := fun n =>
    Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hbc_le_M : ∀ n, 2 ^ (b n + c n) ≤ M n := fun n =>
    Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  refine ⟨{
    idx := M
    blowupExp := fun n => 2 * eExp n
    blowup_polylog := polylogCost_mul (polylogCost_const _ 2) heExp_pl
    inputBits_le := fun n => by
      dsimp only [existsForallDisjFamily, M]
      rw [← Nat.pow_add, Nat.two_mul]
    mapX := fun n x i j =>
      if hi : i.val < 2 ^ a n then
        if hj : j.val < 2 ^ (b n + c n) then
          let vIdx : Nat := j.val / 2 ^ c n
          let rIdx : Nat := j.val % 2 ^ c n
          have hv : vIdx < 2 ^ b n := by
            rw [Nat.pow_add, Nat.mul_comm] at hj
            exact Nat.div_lt_of_lt_mul hj
          let P := part n ⟨i.val, hi⟩ ⟨vIdx, hv⟩
          if hr : rIdx < P.rects.length then (P.rects[rIdx]'hr).A x else false
        else false
      else true
    mapY := fun n y i j =>
      if hi : i.val < 2 ^ a n then
        if hj : j.val < 2 ^ (b n + c n) then
          let vIdx : Nat := j.val / 2 ^ c n
          let rIdx : Nat := j.val % 2 ^ c n
          have hv : vIdx < 2 ^ b n := by
            rw [Nat.pow_add, Nat.mul_comm] at hj
            exact Nat.div_lt_of_lt_mul hj
          let P := part n ⟨i.val, hi⟩ ⟨vIdx, hv⟩
          if hr : rIdx < P.rects.length then (P.rects[rIdx]'hr).B y else false
        else false
      else true
    correct := fun n x y => by
      dsimp only [existsForallDisjFamily, existsForallDisjFn]
      apply Bool.eq_iff_iff.mpr
      rw [hprot_eval n x y, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt (ha_le_M n)⟩, fun j => ?_⟩
        simp only [u.isLt, ↓reduceDIte]
        split_ifs with hj hr
        · let vIdx : Nat := j.val / 2 ^ c n
          let rIdx : Nat := j.val % 2 ^ c n
          have hv : vIdx < 2 ^ b n := by
            rw [Nat.pow_add, Nat.mul_comm] at hj
            exact Nat.div_lt_of_lt_mul hj
          have hfin_u : (⟨u.val, u.isLt⟩ : Fin (2 ^ a n)) = u := Fin.eta u _
          cases hmem : ((part n u ⟨vIdx, hv⟩).rects[rIdx]'hr).mem x y with
          | false =>
              dsimp only [BoolRect.mem] at hmem
              simpa [hfin_u, vIdx, rIdx] using congrArg (!·) hmem
          | true =>
              have h0 : (prot n u ⟨vIdx, hv⟩).eval x y = false :=
                (part n u ⟨vIdx, hv⟩).mono _ (List.getElem_mem hr) x y hmem
              have h1 := hu ⟨vIdx, hv⟩
              rw [h1] at h0; cases h0
        · rfl
        · rfl
      · rintro ⟨i, hi⟩
        by_cases hlt : i.val < 2 ^ a n
        · refine ⟨⟨i.val, hlt⟩, fun v => ?_⟩
          by_contra hfalse
          have h0 : (prot n ⟨i.val, hlt⟩ v).eval x y = false := Bool.eq_false_iff.mpr hfalse
          obtain ⟨R, hRmem, hRxy⟩ := (part n ⟨i.val, hlt⟩ v).covers x y h0
          obtain ⟨rIdx, hrIdx, rfl⟩ := List.mem_iff_getElem.mp hRmem
          have hr_lt_pow : rIdx < 2 ^ c n := Nat.lt_of_lt_of_le hrIdx (hpart_le n ⟨i.val, hlt⟩ v)
          have hj_lt_bc : v.val * 2 ^ c n + rIdx < 2 ^ (b n + c n) := by
            rw [Nat.pow_add]
            have h1 : (v.val + 1) * 2 ^ c n ≤ 2 ^ b n * 2 ^ c n :=
              Nat.mul_le_mul_right _ v.isLt
            have h2 : v.val * 2 ^ c n + rIdx < (v.val + 1) * 2 ^ c n := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le h2 h1
          let j : Fin (M n) := ⟨v.val * 2 ^ c n + rIdx, Nat.lt_of_lt_of_le hj_lt_bc (hbc_le_M n)⟩
          have hdiv : j.val / 2 ^ c n = v.val := by
            dsimp only [j]
            rw [Nat.mul_comm v.val (2 ^ c n),
              Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt hr_lt_pow, Nat.add_zero]
          have hmod : j.val % 2 ^ c n = rIdx := by
            dsimp only [j]
            rw [Nat.mul_comm v.val (2 ^ c n), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt_pow]
          have hfail := hi j
          have hj_lt : j.val < 2 ^ (b n + c n) := hj_lt_bc
          simp only [hlt, hj_lt, ↓reduceDIte] at hfail
          have hveq : ∀ h : j.val < 2 ^ (b n + c n),
              (⟨j.val / 2 ^ c n, by
                rw [Nat.pow_add, Nat.mul_comm] at h
                exact Nat.div_lt_of_lt_mul h⟩ : Fin (2 ^ b n)) = v := fun _ => Fin.ext hdiv
          have hmem_true :
              ((part n ⟨i.val, hlt⟩ v).rects[rIdx]'hrIdx).A x = true ∧
              ((part n ⟨i.val, hlt⟩ v).rects[rIdx]'hrIdx).B y = true :=
            Bool.and_eq_true_iff.mp hRxy
          have hA : (if hr : j.val % 2 ^ c n <
                (part n ⟨i.val, hlt⟩ ⟨j.val / 2 ^ c n, by
                  have h' := hj_lt; rw [Nat.pow_add, Nat.mul_comm] at h'
                  exact Nat.div_lt_of_lt_mul h'⟩).rects.length then
              ((part n ⟨i.val, hlt⟩ ⟨j.val / 2 ^ c n, by
                  have h' := hj_lt; rw [Nat.pow_add, Nat.mul_comm] at h'
                  exact Nat.div_lt_of_lt_mul h'⟩).rects[j.val % 2 ^ c n]'hr).A x
              else false) = true := by
            rw [hveq hj_lt]
            simp only [hmod, hrIdx, ↓reduceDIte, hmem_true.1]
          have hB : (if hr : j.val % 2 ^ c n <
                (part n ⟨i.val, hlt⟩ ⟨j.val / 2 ^ c n, by
                  have h' := hj_lt; rw [Nat.pow_add, Nat.mul_comm] at h'
                  exact Nat.div_lt_of_lt_mul h'⟩).rects.length then
              ((part n ⟨i.val, hlt⟩ ⟨j.val / 2 ^ c n, by
                  have h' := hj_lt; rw [Nat.pow_add, Nat.mul_comm] at h'
                  exact Nat.div_lt_of_lt_mul h'⟩).rects[j.val % 2 ^ c n]'hr).B y
              else false) = true := by
            rw [hveq hj_lt]
            simp only [hmod, hrIdx, ↓reduceDIte, hmem_true.2]
          rw [hA, hB] at hfail
          cases hfail
        · have hfail := hi ⟨0, hM_pos n⟩
          simp [hlt] at hfail
  }⟩

/-- **`ExistsForallDisj` is `Σ_2^{cc}`-Complete (`bfs86_existsForallDisj_sigma2_complete`,
BFS 1986 §5).** -/
theorem bfs86_existsForallDisj_sigma2_complete :
    InSigmaKcc 2 existsForallDisjFamily ∧
    ∀ F : CommFamily, InSigmaKcc 2 F → RectReduces F existsForallDisjFamily :=
  ⟨existsForallDisjFamily_in_sigma2cc, bfs86_existsForallDisj_sigma2_hard⟩

end PNP.BFS86ProjectionReductionsAndCompleteCore
