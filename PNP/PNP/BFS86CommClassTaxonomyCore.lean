/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommunicationComplexityClassesCore
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Babai–Frankl–Simon (1986) Communication Complexity Class Taxonomy

This module formalizes the full two-party communication complexity class hierarchy introduced by
László Babai, Péter Frankl, and János Simon (*FOCS 1986*, pp. 337–347,
`doi:10.1109/SFCS.1986.15`), extending the core deterministic, nondeterministic, bounded-error
randomized, and Arthur–Merlin classes of `PNP.CommunicationComplexityClassesCore` with:

1. **One-Sided Randomized vs. Nondeterministic Inclusions (`RP^{cc} ⊆ NP^{cc}`,
   `coRP^{cc} ⊆ coNP^{cc}`):** proved via constructive greedy hitting sets of size `2 B + 1`
   over the random seed space, avoiding any blowup in `log₂` cover size.
2. **Probabilistic Unbounded-Error Classes (`PP^{cc}` and `UPP^{cc}`):**
   - `HasPPCost` / `InPPcc`: private-coin weakly unbounded-error protocols with bias at least
     `2^{-(c+1)}` (error at most `1/2 - 2^{-(c+1)}`) and polylogarithmic cost `c = O(log^k n)`.
   - `HasUPPCost` / `InUPPcc`: private-coin strictly unbounded-error protocols (error `< 1/2`),
     connected to sign-rank `rank_±((-1)^f) ≤ 2^c` via the Paturi–Simon lemma from
     `PNP.SherstovDiscrepancyAndCommLB`.
   - Quantitative and class-level inclusions `BPP^{cc} ⊆ PP^{cc} ⊆ UPP^{cc}` and
     `NP^{cc} ∪ coNP^{cc} ⊆ PP^{cc}` (via slight-bias majority over `1`-cover rectangles).
3. **Full Alternating Communication Hierarchy (`Σ_k^{cc}`, `Π_k^{cc}`, `PH^{cc}`, `PSPACE^{cc}`):**
   - `AltCommGame X Y`: finite alternating existential/universal game trees with deterministic
     communication protocol leaves and path-wise total bit-cost predicate `AltCommGame.CostLe`.
   - Bounded-alternation predicates `HasSigmaKCost` / `HasPiKCost` (`InSigmaKcc` / `InPiKcc`),
     exact level identifications `Σ_0^{cc} = Π_0^{cc} = P^{cc}`, `Σ_1^{cc} = NP^{cc}`,
     `Π_1^{cc} = coNP^{cc}`, `Σ_2^{cc} = InSigma2cc`, `Π_2^{cc} = InPi2cc`, exact level
     monotonicity `Σ_k^{cc} ∪ Π_k^{cc} ⊆ Σ_{k+1}^{cc} ∩ Π_{k+1}^{cc}`, complement duality
     `Π_k^{cc} = co-Σ_k^{cc}`, `InPHcc`, and unbounded-alternation `InPSPACEcc`.
4. **Master Structural Inclusion Lattice (`bfs86_taxonomy_lattice`):**
   - `P^{cc} = NP^{cc} ∩ coNP^{cc}` (Aho–Ullman–Yannakakis collapse),
   - `P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ∩ coRP^{cc} ⊆ BPP^{cc} ⊆ PP^{cc} ⊆ UPP^{cc}`,
   - `RP^{cc} ⊆ NP^{cc}`, `coRP^{cc} ⊆ coNP^{cc}`, `NP^{cc} ∪ coNP^{cc} ⊆ PP^{cc}`,
   - `NP^{cc} ∪ coNP^{cc} ⊆ Σ_2^{cc} ∩ Π_2^{cc} ⊆ PH^{cc} ⊆ PSPACE^{cc}`.
-/

namespace PNP.BFS86CommClassTaxonomyCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe
  paturi_simon_signRank_le_two_pow_pp)

/-! ## Section 1: Pullback Combinators & One-Sided Randomized to Nondeterministic (`RP ⊆ NP`) -/

/-- Pull a deterministic communication protocol `π` back along local Alice/Bob maps `(α, β)`. -/
def detCommPullback {X Y X' Y' O : Type} (α : X → X') (β : Y → Y') :
    DetCommProtocol X' Y' O → DetCommProtocol X Y O
  | .leaf o => .leaf o
  | .alice f l r => .alice (fun x => f (α x)) (detCommPullback α β l) (detCommPullback α β r)
  | .bob g l r => .bob (fun y => g (β y)) (detCommPullback α β l) (detCommPullback α β r)

/-- Pullback preserves deterministic protocol evaluation pointwise. -/
theorem detCommPullback_eval {X Y X' Y' O : Type} (α : X → X') (β : Y → Y') :
    ∀ (π : DetCommProtocol X' Y' O) (x : X) (y : Y),
      (detCommPullback α β π).eval x y = π.eval (α x) (β y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      simp only [detCommPullback, DetCommProtocol.eval]
      cases f (α x) <;> simp [detCommPullback_eval α β]
  | .bob g l r, x, y => by
      simp only [detCommPullback, DetCommProtocol.eval]
      cases g (β y) <;> simp [detCommPullback_eval α β]

/-- Pullback preserves deterministic communication cost exactly. -/
theorem detCommPullback_ccCost {X Y X' Y' O : Type} (α : X → X') (β : Y → Y') :
    ∀ (π : DetCommProtocol X' Y' O), (detCommPullback α β π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp [detCommPullback, DetCommProtocol.ccCost, detCommPullback_ccCost α β l,
        detCommPullback_ccCost α β r]
  | .bob _ l r => by
      simp [detCommPullback, DetCommProtocol.ccCost, detCommPullback_ccCost α β l,
        detCommPullback_ccCost α β r]

/-- Greedy halving hitting-set lemma: if every element `u ∈ U` is hit by at least half of
`Fin R`, then `k` elements of `Fin R` leave a subset of size at most `|U| / 2^k` (i.e.
`2 ^ k * |uncovered| ≤ |U|`). -/
private theorem greedy_halving_hitting_set {U : Type} [Fintype U] [DecidableEq U] {R : Nat}
    (hR : 0 < R) (hit : U → Fin R → Bool)
    (hhit : ∀ u : U, R ≤ 2 * countFin (hit u)) :
    ∀ (k : Nat) (S : Finset U),
      ∃ L : List (Fin R), L.length = k ∧
        2 ^ k * (S.filter fun u => ∀ r ∈ L, hit u r = false).card ≤ S.card := by
  intro k
  induction k with
  | zero =>
      intro S
      refine ⟨[], rfl, ?_⟩
      simp
  | succ k ih =>
      intro S
      -- Double-count pairs `(u, r)` with `u ∈ S` and `hit u r = true`.
      have hsum : R * S.card ≤
          2 * ∑ r : Fin R, (S.filter fun u => hit u r = true).card := by
        have hswap :
            (∑ r : Fin R, (S.filter fun u => hit u r = true).card) =
              ∑ u ∈ S, countFin (hit u) := by
          simp only [countFin, Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap, Finset.mul_sum]
        calc R * S.card
            = ∑ _u ∈ S, R := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ u ∈ S, 2 * countFin (hit u) := Finset.sum_le_sum fun u _ => hhit u
      -- Pick a seed `r₀` hitting at least half of `S`.
      have hex : ∃ r0 : Fin R, S.card ≤ 2 * (S.filter fun u => hit u r0 = true).card := by
        by_contra hall
        push Not at hall
        have hlt : ∑ r : Fin R, (2 * (S.filter fun u => hit u r = true).card) <
            ∑ _r : Fin R, S.card := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun r _ => hall r
          exact ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hlt
        omega
      obtain ⟨r0, hr0⟩ := hex
      let S' := S.filter fun u => hit u r0 = false
      have hsplit : S'.card + (S.filter fun u => hit u r0 = true).card = S.card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := S) (p := fun u => hit u r0 = true)
        have heq : S.filter (fun u => ¬ hit u r0 = true) = S' := by
          ext u; simp [S']
        rw [heq] at hpart
        omega
      have hS'_le : 2 * S'.card ≤ S.card := by omega
      obtain ⟨L, hLlen, hLcard⟩ := ih S'
      refine ⟨r0 :: L, by simp [hLlen], ?_⟩
      have hfilt : (S.filter fun u => ∀ r ∈ r0 :: L, hit u r = false) =
          (S'.filter fun u => ∀ r ∈ L, hit u r = false) := by
        ext u
        simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp, S']
        tauto
      rw [hfilt, Nat.pow_succ']
      calc 2 * 2 ^ k * (S'.filter fun u => ∀ r ∈ L, hit u r = false).card
          = 2 * (2 ^ k * (S'.filter fun u => ∀ r ∈ L, hit u r = false).card) := by ring
        _ ≤ 2 * S'.card := Nat.mul_le_mul_left 2 hLcard
        _ ≤ S.card := hS'_le

/-- Quantitative `RP → N¹` reduction: any `RP` protocol of cost `c` over domains with
`|X| * |Y| < 2 ^ k` yields a `1`-monochromatic rectangle cover of size at most `k * 2 ^ c`,
hence `HasN1Cost f (c + Nat.clog 2 (k + 1))`. -/
theorem hasRP_to_hasN1 {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c k : Nat}
    (hcard : Fintype.card X * Fintype.card Y < 2 ^ k) (hRP : HasRPCost f c) :
    HasN1Cost f (c + Nat.clog 2 (k + 1)) := by
  classical
  obtain ⟨π, hcost, hzero, hone⟩ := hRP
  -- Every `1`-input is accepted by at least `2/3 ≥ 1/2` of the seeds.
  let ones : Finset (X × Y) := Finset.univ.filter fun p => f p.1 p.2 = true
  let hit : X × Y → Fin π.R → Bool := fun p r =>
    if f p.1 p.2 = true then (π.prot r).eval p.1 p.2 else true
  have hhit : ∀ p : X × Y, π.R ≤ 2 * countFin (hit p) := by
    intro p
    by_cases hf : f p.1 p.2 = true
    · have h1 := hone p.1 p.2 hf
      have heq : countFin (hit p) = countFin (fun r => (π.prot r).eval p.1 p.2) := by
        simp [countFin, hit, hf]
      rw [heq]
      omega
    · have heq : countFin (hit p) = π.R := by
        simp [countFin, hit, hf]
      rw [heq]
      omega
  obtain ⟨L, hLlen, hLcard⟩ := greedy_halving_hitting_set π.hR hit hhit k ones
  have hones_le : ones.card < 2 ^ k := by
    calc ones.card ≤ (Finset.univ : Finset (X × Y)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card X * Fintype.card Y := by rw [Finset.card_univ, Fintype.card_prod]
      _ < 2 ^ k := hcard
  have huncov_zero : (ones.filter fun p => ∀ r ∈ L, hit p r = false).card = 0 := by
    by_contra hne
    have hpos : 1 ≤ (ones.filter fun p => ∀ r ∈ L, hit p r = false).card := Nat.pos_of_ne_zero hne
    have hge : 2 ^ k ≤ 2 ^ k * (ones.filter fun p => ∀ r ∈ L, hit p r = false).card :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  have hcover_L : ∀ x y, f x y = true → ∃ r ∈ L, (π.prot r).eval x y = true := by
    intro x y hf
    by_contra hno
    push Not at hno
    have hmem : (x, y) ∈ ones.filter fun p => ∀ r ∈ L, hit p r = false := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, fun r hr => ?_⟩
      simp only [hit, hf, ↓reduceIte]
      exact Bool.eq_false_iff.mpr (hno r hr)
    have hpos : 0 < (ones.filter fun p => ∀ r ∈ L, hit p r = false).card :=
      Finset.card_pos.mpr ⟨(x, y), hmem⟩
    omega
  -- Extract at most `2 ^ c` `1`-monochromatic rectangles per seed `r ∈ L`.
  have hpart : ∀ r : Fin π.R,
      ∃ P : UnambigRectPartition (fun x y => (π.prot r).eval x y) true, P.size ≤ 2 ^ c := fun r =>
    detComm_to_unambigRectPartition true ⟨π.prot r, Nat.le_trans (π.cost_le r) hcost, fun _ _ => rfl⟩
  choose part hpart_le using hpart
  let allRects : List (BoolRect X Y) := L.flatMap fun r => (part r).rects
  have hall_len : allRects.length ≤ k * 2 ^ c := by
    have hsum : allRects.length = (L.map fun r => (part r).rects.length).sum :=
      List.length_flatMap
    rw [hsum]
    have hbound : ∀ l : List (Fin π.R),
        (l.map fun r => (part r).rects.length).sum ≤ l.length * 2 ^ c := by
      intro l
      induction l with
      | nil => simp
      | cons r tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hr : (part r).rects.length ≤ 2 ^ c := hpart_le r
          omega
    rw [← hLlen]
    exact hbound L
  have hk_pow : k ≤ 2 ^ Nat.clog 2 (k + 1) := by
    have h1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
    omega
  refine ⟨{
    rects := allRects
    mono := fun R hR x y hmem => by
      obtain ⟨r, _hrL, hRr⟩ := List.mem_flatMap.mp hR
      have heval : (π.prot r).eval x y = true := (part r).mono R hRr x y hmem
      cases hf : f x y with
      | true => rfl
      | false =>
          have h0 := hzero x y hf r
          rw [h0] at heval
          cases heval
    covers := fun x y hf => by
      obtain ⟨r, hrL, heval⟩ := hcover_L x y hf
      obtain ⟨R, hRr, hmem⟩ := (part r).covers x y heval
      exact ⟨R, List.mem_flatMap.mpr ⟨r, hrL, hRr⟩, hmem⟩
  }, ?_⟩
  dsimp only [MonoRectCover.size]
  calc allRects.length ≤ k * 2 ^ c := hall_len
    _ ≤ 2 ^ Nat.clog 2 (k + 1) * 2 ^ c := Nat.mul_le_mul_right _ hk_pow
    _ = 2 ^ (c + Nat.clog 2 (k + 1)) := by rw [Nat.pow_add, Nat.mul_comm]

/-- Helper bound: `Nat.clog 2 (2 * B + 2) ≤ Nat.log 2 (B + 2) + 3`. -/
private theorem clog2_two_mul_add_two_le (B : Nat) :
    Nat.clog 2 (2 * B + 2) ≤ Nat.log 2 (B + 2) + 3 := by
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  have h1 : B + 2 < 2 ^ (Nat.log 2 (B + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 2)
  have h2 : 2 ^ (Nat.log 2 (B + 2) + 3) = 4 * 2 ^ (Nat.log 2 (B + 2) + 1) := by
    rw [show Nat.log 2 (B + 2) + 3 = (Nat.log 2 (B + 2) + 1) + 2 by omega, Nat.pow_add]
    ring
  omega

/-- **`RP^{cc} ⊆ NP^{cc}` (`rpcc_subset_npcc`):** every communication family with a polylogarithmic
one-sided-error randomized protocol has a polylogarithmic nondeterministic `1`-cover. -/
theorem rpcc_subset_npcc {F : CommFamily} (h : InRPcc F) : InNPcc F := by
  obtain ⟨cost, hpl, hRP⟩ := h
  refine ⟨fun n => cost n + Nat.clog 2 ((2 * F.inputBits n + 1) + 1), ?_, fun n => ?_⟩
  · refine polylogCost_add hpl ?_
    refine polylogCost_of_le
      (g := fun n => (Nat.log 2 (F.inputBits n + 2) + 1) + 2) ?_
      (polylogCost_add (polylogCost_log F.inputBits) (polylogCost_const _ 2))
    intro n
    have := clog2_two_mul_add_two_le (F.inputBits n)
    omega
  · refine hasRP_to_hasN1 ?_ (hRP n)
    calc Fintype.card (F.X n) * Fintype.card (F.Y n)
        ≤ 2 ^ F.inputBits n * 2 ^ F.inputBits n :=
          Nat.mul_le_mul (F.cardX_le n) (F.cardY_le n)
      _ = 2 ^ (2 * F.inputBits n) := by rw [← Nat.pow_add, Nat.two_mul]
      _ < 2 ^ (2 * F.inputBits n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- **`coRP^{cc} ⊆ coNP^{cc}` (`corpcc_subset_conpcc`):** dual of `rpcc_subset_npcc`. -/
theorem corpcc_subset_conpcc {F : CommFamily} (h : InCoRPcc F) : InCoNPcc F := by
  have hRP_neg : InRPcc F.neg := by
    obtain ⟨cost, hpl, hco⟩ := h
    refine ⟨cost, hpl, fun n => ?_⟩
    have h1 := (hasRP_iff_hasCoRP_neg (F.neg.fn n) (cost n)).mpr
    have hneg_neg : negFn (F.neg.fn n) = F.fn n := by
      funext x y; simp [CommFamily.neg, negFn]
    rw [hneg_neg] at h1
    exact h1 (hco n)
  exact (conpcc_iff_npcc_neg F).mpr (rpcc_subset_npcc hRP_neg)

/-! ## Section 2: `PP^{cc}` (Weakly Unbounded Error) & `UPP^{cc}` (Sign-Rank / Unbounded Error) -/

/-- Weakly unbounded-error communication cost `PP^{cc}`: there exists a private-coin protocol
`P : PrivRandProtocol X Y Bool` of cost at most `c` achieving bias at least `2^{-(c+1)}` on every
input `(x, y)` (error at most `1/2 - 2^{-(c+1)}`). -/
def HasPPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : PrivRandProtocol X Y Bool,
    P.cost ≤ c ∧
    ∀ x y, (2 ^ c + 1) * (Fintype.card P.SeedA * Fintype.card P.SeedB) ≤
      2 * 2 ^ c * (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        P.run.eval (x, p.1) (y, p.2) = f x y).card

/-- Strictly unbounded-error communication cost `UPP^{cc}` (Paturi–Simon / BFS 1986): there exists a
private-coin protocol `P : PrivRandProtocol X Y Bool` of cost at most `c` whose acceptance
probability strictly exceeds `1 / 2` on every input (`PrivComputesPP P f`). -/
def HasUPPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : PrivRandProtocol X Y Bool, P.cost ≤ c ∧ PrivComputesPP P f

/-- Weakly unbounded-error probabilistic communication class `PP^{cc}`. -/
def InPPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPPCost (F.fn n) (cost n)

/-- Strictly unbounded-error (sign-rank) communication class `UPP^{cc}`. -/
def InUPPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasUPPCost (F.fn n) (cost n)

/-- `HasPPCost` is monotone in the cost parameter `c`. -/
theorem hasPPCost_mono {X Y : Type} {f : X → Y → Bool} {c c' : Nat}
    (h : HasPPCost f c) (hle : c ≤ c') : HasPPCost f c' := by
  obtain ⟨P, hcost, hbias⟩ := h
  refine ⟨P, Nat.le_trans hcost hle, fun x y => ?_⟩
  have h0 := hbias x y
  set S := Fintype.card P.SeedA * Fintype.card P.SeedB
  set K := (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
    P.run.eval (x, p.1) (y, p.2) = f x y).card
  have hpow : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right (by decide) hle
  -- From `(2^c + 1) * S ≤ 2 * 2^c * K` we get `2^c * (2*K - S) ≥ S`, hence `2^c' * (2*K - S) ≥ S`.
  have h2K_ge : S ≤ 2 * K := by
    have hpow_pos : 0 < 2 ^ c := Nat.pow_pos (by decide)
    nlinarith
  have hdiff : S ≤ 2 ^ c * (2 * K - S) := by
    have hmul : 2 ^ c * S + S ≤ 2 ^ c * (2 * K) := by
      calc 2 ^ c * S + S = (2 ^ c + 1) * S := by ring
        _ ≤ 2 * 2 ^ c * K := h0
        _ = 2 ^ c * (2 * K) := by ring
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdiff' : S ≤ 2 ^ c' * (2 * K - S) :=
    Nat.le_trans hdiff (Nat.mul_le_mul_right _ hpow)
  rw [Nat.mul_sub_left_distrib] at hdiff'
  have hmul' : 2 ^ c' * S ≤ 2 ^ c' * (2 * K) := Nat.mul_le_mul_left _ h2K_ge
  have hgoal : 2 ^ c' * S + S ≤ 2 ^ c' * (2 * K) := by omega
  calc (2 ^ c' + 1) * S = 2 ^ c' * S + S := by ring
    _ ≤ 2 ^ c' * (2 * K) := hgoal
    _ = 2 * 2 ^ c' * K := by ring

/-- `HasUPPCost` is monotone in the cost parameter `c`. -/
theorem hasUPPCost_mono {X Y : Type} {f : X → Y → Bool} {c c' : Nat}
    (h : HasUPPCost f c) (hle : c ≤ c') : HasUPPCost f c' := by
  obtain ⟨P, hcost, hpp⟩ := h
  exact ⟨P, Nat.le_trans hcost hle, hpp⟩

/-- Every `PP^{cc}` protocol of cost `c` is a `UPP^{cc}` protocol of cost `c`. -/
theorem hasPPCost_to_hasUPPCost {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasPPCost f c) : HasUPPCost f c := by
  obtain ⟨P, hcost, hbias⟩ := h
  refine ⟨P, hcost, fun x y => ?_⟩
  have h0 := hbias x y
  have hSpos : 0 < Fintype.card P.SeedA * Fintype.card P.SeedB :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hpow_pos : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hnat : Fintype.card P.SeedA * Fintype.card P.SeedB <
      2 * (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        P.run.eval (x, p.1) (y, p.2) = f x y).card := by
    nlinarith
  have hsum_eq :
      (∑ sa : P.SeedA, ∑ sb : P.SeedB,
        if P.run.eval (x, sa) (y, sb) = f x y then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        P.run.eval (x, p.1) (y, p.2) = f x y).card : ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hsum_eq]
  have hreal : ((Fintype.card P.SeedA * Fintype.card P.SeedB : Nat) : ℝ) <
      ((2 * (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
        P.run.eval (x, p.1) (y, p.2) = f x y).card : Nat) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul] using hreal

/-- **`PP^{cc} ⊆ UPP^{cc}` (`ppcc_subset_uppcc`).** -/
theorem ppcc_subset_uppcc {F : CommFamily} (h : InPPcc F) : InUPPcc F := by
  obtain ⟨cost, hpl, hpp⟩ := h
  exact ⟨cost, hpl, fun n => hasPPCost_to_hasUPPCost (hpp n)⟩

/-- **Paturi–Simon Sign-Rank Upper Bound for `UPP^{cc}` (`hasUPPCost_to_signRank`):**
every `c`-bit unbounded-error private-coin protocol witnesses `rank_±((-1)^f) ≤ 2 ^ c`. -/
theorem hasUPPCost_to_signRank {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasUPPCost f c) : HasSignRankLe (fun x y => sgn (f x y)) (2 ^ c) := by
  obtain ⟨P, hcost, hpp⟩ := h
  obtain ⟨u, v, huv⟩ := paturi_simon_signRank_le_two_pow_pp f P hpp
  have hle : 2 ^ P.cost ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hcost
  refine ⟨fun x i => if hi : i.val < 2 ^ P.cost then u x ⟨i.val, hi⟩ else 0,
    fun y i => if hi : i.val < 2 ^ P.cost then v y ⟨i.val, hi⟩ else 0, fun x y => ?_⟩
  have hdot :
      dotProduct
        (fun i : Fin (2 ^ c) => if hi : i.val < 2 ^ P.cost then u x ⟨i.val, hi⟩ else 0)
        (fun i : Fin (2 ^ c) => if hi : i.val < 2 ^ P.cost then v y ⟨i.val, hi⟩ else 0) =
      dotProduct (u x) (v y) := by
    simp only [dotProduct]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ c)))
      (fun i : Fin (2 ^ c) => i.val < 2 ^ P.cost)
      (fun i : Fin (2 ^ c) =>
        (if hi : i.val < 2 ^ P.cost then u x ⟨i.val, hi⟩ else 0) *
        (if hi : i.val < 2 ^ P.cost then v y ⟨i.val, hi⟩ else 0))
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ c) => ¬ i.val < 2 ^ P.cost),
        (if hi : i.val < 2 ^ P.cost then u x ⟨i.val, hi⟩ else 0) *
        (if hi : i.val < 2 ^ P.cost then v y ⟨i.val, hi⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hni := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_bij (fun (i : Fin (2 ^ c)) (hi : i ∈ _) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (2 ^ P.cost)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by
        have hlt : i.val < 2 ^ P.cost := (Finset.mem_filter.mp hi).2
        simp [hlt])
  rw [hdot]
  exact huv x y

/-- `HasPPCost` is closed under Boolean negation. -/
theorem hasPPCost_neg {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasPPCost f c) : HasPPCost (negFn f) c := by
  obtain ⟨P, hcost, hbias⟩ := h
  let P' : PrivRandProtocol X Y Bool :=
    { SeedA := P.SeedA
      SeedB := P.SeedB
      run := protMapOut (!·) P.run }
  refine ⟨P', ?_, fun x y => ?_⟩
  · simpa [P', PrivRandProtocol.cost, protMapOut_ccCost] using hcost
  · have h0 := hbias x y
    have heq :
        (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
          (protMapOut (!·) P.run).eval (x, p.1) (y, p.2) = negFn f x y) =
        (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
          P.run.eval (x, p.1) (y, p.2) = f x y) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, protMapOut_eval, negFn]
      cases P.run.eval (x, p.1) (y, p.2) <;> cases f x y <;> simp
    simpa [P', heq] using h0

/-- `HasUPPCost` is closed under Boolean negation. -/
theorem hasUPPCost_neg {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasUPPCost f c) : HasUPPCost (negFn f) c := by
  obtain ⟨P, hcost, hpp⟩ := h
  let P' : PrivRandProtocol X Y Bool :=
    { SeedA := P.SeedA
      SeedB := P.SeedB
      run := protMapOut (!·) P.run }
  refine ⟨P', ?_, fun x y => ?_⟩
  · simpa [P', PrivRandProtocol.cost, protMapOut_ccCost] using hcost
  · have h0 := hpp x y
    have hcongr : ∀ sa sb,
        ((if (protMapOut (!·) P.run).eval (x, sa) (y, sb) = negFn f x y then (1 : ℝ) else 0) =
          if P.run.eval (x, sa) (y, sb) = f x y then (1 : ℝ) else 0) := fun sa sb => by
      simp only [protMapOut_eval, negFn]
      cases P.run.eval (x, sa) (y, sb) <;> cases f x y <;> simp
    simpa [P', hcongr] using h0

/-- `PP^{cc}` is closed under complement. -/
theorem ppcc_neg {F : CommFamily} (h : InPPcc F) : InPPcc F.neg := by
  obtain ⟨cost, hpl, hpp⟩ := h
  exact ⟨cost, hpl, fun n => hasPPCost_neg (hpp n)⟩

/-- `UPP^{cc}` is closed under complement. -/
theorem uppcc_neg {F : CommFamily} (h : InUPPcc F) : InUPPcc F.neg := by
  obtain ⟨cost, hpl, hupp⟩ := h
  exact ⟨cost, hpl, fun n => hasUPPCost_neg (hupp n)⟩

/-- **`NP^{cc} ⊆ PP^{cc}` (Quantitative Slight-Bias Rectangle Cover Protocol):**
any `1`-monochromatic rectangle cover of size `m ≤ 2^c` yields a private-coin `PP^{cc}` protocol
of cost at most `c + 4` with bias at least `2^{-(c+5)}`. Alice privately draws `r : Fin (2m + 1)`,
sends `r` in `c + 2` bits, and for `r < m` tests rectangle `R_r` (2 bits), for `m ≤ r < 2m`
outputs `true`, and for `r = 2m` outputs `false`. -/
theorem hasN1_to_hasPP {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (hN1 : HasN1Cost f c) : HasPPCost f (c + 4) := by
  classical
  obtain ⟨C, hsz⟩ := hN1
  let m := C.rects.length
  have hm : m ≤ 2 ^ c := hsz
  have h2m1_lt : 2 * m + 1 < 2 ^ (c + 2) := by
    have hpow : 2 ^ (c + 2) = 4 * 2 ^ c := by rw [Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  let branch : Fin (2 ^ (c + 2)) → DetCommProtocol (X × Fin (2 * m + 1)) (Y × Unit) Bool :=
    fun idx =>
      if h1 : idx.val < m then
        detCommPullback Prod.fst Prod.fst (rectTestProtocol (C.rects[idx.val]'h1))
      else if idx.val < 2 * m then
        .leaf true
      else
        .leaf false
  let runProt : DetCommProtocol (X × Fin (2 * m + 1)) (Y × Unit) Bool :=
    sendFinAlice (c + 2) (fun xa => ⟨xa.2.val, Nat.lt_trans xa.2.isLt h2m1_lt⟩) branch
  let P : PrivRandProtocol X Y Bool :=
    { SeedA := Fin (2 * m + 1)
      SeedB := Unit
      run := runProt }
  have hcost : P.cost ≤ c + 4 := by
    dsimp only [P, PrivRandProtocol.cost, runProt]
    have h1 := sendFinAlice_ccCost_le 2 (c + 2)
      (fun xa : X × Fin (2 * m + 1) => (⟨xa.2.val, Nat.lt_trans xa.2.isLt h2m1_lt⟩ : Fin (2 ^ (c + 2))))
      branch fun idx => by
        dsimp only [branch]
        split_ifs with h1 h2
        · rw [detCommPullback_ccCost]
          exact (rectTestProtocol_spec _).1
        · simp [DetCommProtocol.ccCost]
        · simp [DetCommProtocol.ccCost]
    omega
  have heval : ∀ x y (r : Fin (2 * m + 1)),
      runProt.eval (x, r) (y, ()) =
        if h1 : r.val < m then (C.rects[r.val]'h1).mem x y
        else if r.val < 2 * m then true
        else false := by
    intro x y r
    dsimp only [runProt]
    rw [sendFinAlice_eval]
    dsimp only [branch]
    split_ifs with h1 h2
    · rw [detCommPullback_eval]
      exact (rectTestProtocol_spec _).2 x y
    · rfl
    · rfl
  refine ⟨P, hcost, fun x y => ?_⟩
  -- Count agreeing seeds `(r, ())` out of `2m + 1`.
  have hcard_prod : Fintype.card P.SeedA * Fintype.card P.SeedB = 2 * m + 1 := by
    simp [P]
  rw [hcard_prod]
  -- Count `r : Fin (2 * m + 1)` with `runProt.eval (x, r) (y, ()) = f x y`.
  have hfilter_eq :
      (Finset.univ.filter fun p : Fin (2 * m + 1) × Unit =>
        runProt.eval (x, p.1) (y, p.2) = f x y).card =
      (Finset.univ.filter fun r : Fin (2 * m + 1) =>
        runProt.eval (x, r) (y, ()) = f x y).card := by
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        obtain ⟨_, heq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases p.2
        exact heq)
      (fun a _ b _ hab => Prod.ext hab (Subsingleton.elim _ _))
      (fun r hr => ⟨(r, ()), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩,
        rfl⟩)
  change (2 ^ (c + 4) + 1) * (2 * m + 1) ≤
    2 * 2 ^ (c + 4) * (Finset.univ.filter fun p : Fin (2 * m + 1) × Unit =>
      runProt.eval (x, p.1) (y, p.2) = f x y).card
  rw [hfilter_eq]
  have hge_m1 : m + 1 ≤
      (Finset.univ.filter fun r : Fin (2 * m + 1) =>
        runProt.eval (x, r) (y, ()) = f x y).card := by
    cases hf : f x y with
    | false =>
        -- All `r < m` return `false` (by `1`-monochromaticity) and `r = 2m` returns `false`.
        let S : Finset (Fin (2 * m + 1)) :=
          Finset.univ.filter fun r : Fin (2 * m + 1) => r.val < m ∨ r.val = 2 * m
        have hsub : S ⊆ Finset.univ.filter fun r : Fin (2 * m + 1) =>
            runProt.eval (x, r) (y, ()) = false := by
          intro r hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [heval]
          rcases (Finset.mem_filter.mp hr).2 with hlt | heq2m
          · simp only [hlt, ↓reduceDIte]
            cases hmem : (C.rects[r.val]'hlt).mem x y with
            | false => rfl
            | true =>
                have htrue := C.mono _ (List.getElem_mem hlt) x y hmem
                rw [hf] at htrue; cases htrue
          · have h1 : ¬ r.val < m := by omega
            have h2 : ¬ r.val < 2 * m := by omega
            simp [h1, h2]
        have hScard : S.card = m + 1 := by
          have hbij : (Finset.univ : Finset (Fin (m + 1))).card = S.card := by
            refine Finset.card_bij
              (fun i _ => if h : i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 1)) else ⟨2 * m, by omega⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                split_ifs with hi
                · left; exact hi
                · right; rfl⟩)
              (fun a _ b _ hab => by
                have hval := congrArg Fin.val hab
                split_ifs at hval with ha hb hb
                · exact Fin.ext hval
                · dsimp only at hval; omega
                · dsimp only at hval; omega
                · exact Fin.ext (by omega))
              (fun r hr => by
                rcases (Finset.mem_filter.mp hr).2 with hlt | heq2m
                · refine ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
                  simp only [hlt, ↓reduceDIte]
                · refine ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
                  simp only [lt_irrefl, ↓reduceDIte]
                  exact Fin.ext heq2m.symm)
          rw [← hbij, Finset.card_univ, Fintype.card_fin]
        exact hScard ▸ Finset.card_le_card hsub
    | true =>
        -- At least one `r0 < m` returns `true` (by `covers`), plus all `m ≤ r < 2m` return `true`.
        obtain ⟨R, hRmem, hRxy⟩ := C.covers x y hf
        obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hRmem
        let S : Finset (Fin (2 * m + 1)) :=
          Finset.univ.filter fun r : Fin (2 * m + 1) => r.val = i0 ∨ (m ≤ r.val ∧ r.val < 2 * m)
        have hsub : S ⊆ Finset.univ.filter fun r : Fin (2 * m + 1) =>
            runProt.eval (x, r) (y, ()) = true := by
          intro r hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [heval]
          rcases (Finset.mem_filter.mp hr).2 with heq0 | ⟨hge, hlt⟩
          · have hltm : r.val < m := by omega
            simp only [hltm, ↓reduceDIte]
            have hget : C.rects[r.val]'hltm = C.rects[i0]'hi0 := by congr 1
            rw [hget]
            exact hRxy
          · have h1 : ¬ r.val < m := by omega
            simp [h1, hlt]
        have hScard : S.card = m + 1 := by
          have hbij : (Finset.univ : Finset (Fin (m + 1))).card = S.card := by
            refine Finset.card_bij
              (fun i _ => if h : i.val < m then (⟨m + i.val, by omega⟩ : Fin (2 * m + 1)) else ⟨i0, by omega⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                split_ifs with hi
                · right; dsimp only; omega
                · left; rfl⟩)
              (fun a _ b _ hab => by
                have hval := congrArg Fin.val hab
                split_ifs at hval with ha hb hb
                · dsimp only at hval; exact Fin.ext (by omega)
                · dsimp only at hval; omega
                · dsimp only at hval; omega
                · exact Fin.ext (by omega))
              (fun r hr => by
                rcases (Finset.mem_filter.mp hr).2 with heq0 | ⟨hge, hlt⟩
                · refine ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
                  simp only [lt_irrefl, ↓reduceDIte]
                  exact Fin.ext heq0.symm
                · refine ⟨⟨r.val - m, by omega⟩, Finset.mem_univ _, ?_⟩
                  have hltm : r.val - m < m := by omega
                  simp only [hltm, ↓reduceDIte]
                  exact Fin.ext (by dsimp only; omega))
          rw [← hbij, Finset.card_univ, Fintype.card_fin]
        exact hScard ▸ Finset.card_le_card hsub
  have h2m1_le_pow : 2 * m + 1 ≤ 2 ^ (c + 4) := by
    have hpow : 2 ^ (c + 4) = 16 * 2 ^ c := by rw [Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  calc (2 ^ (c + 4) + 1) * (2 * m + 1)
      = 2 ^ (c + 4) * (2 * m + 1) + (2 * m + 1) := by ring
    _ ≤ 2 ^ (c + 4) * (2 * m + 1) + 2 ^ (c + 4) := Nat.add_le_add_left h2m1_le_pow _
    _ = 2 * 2 ^ (c + 4) * (m + 1) := by ring
    _ ≤ 2 * 2 ^ (c + 4) * (Finset.univ.filter fun r : Fin (2 * m + 1) =>
          runProt.eval (x, r) (y, ()) = f x y).card := Nat.mul_le_mul_left _ hge_m1

/-- **`NP^{cc} ⊆ PP^{cc}` (`npcc_subset_ppcc`).** -/
theorem npcc_subset_ppcc {F : CommFamily} (h : InNPcc F) : InPPcc F := by
  obtain ⟨cost, hpl, hn1⟩ := h
  exact ⟨fun n => cost n + 4, polylogCost_add hpl (polylogCost_const _ 4),
    fun n => hasN1_to_hasPP (hn1 n)⟩

/-- **`coNP^{cc} ⊆ PP^{cc}` (`conpcc_subset_ppcc`).** -/
theorem conpcc_subset_ppcc {F : CommFamily} (h : InCoNPcc F) : InPPcc F := by
  have hneg : InPPcc F.neg := npcc_subset_ppcc ((conpcc_iff_npcc_neg F).mp h)
  have hneg_neg : F.neg.neg = F := by
    cases F with
    | mk X Y finX finY ib cX cY fn =>
      simp only [CommFamily.neg]
      congr 1
      funext n x y
      simp [negFn]
  exact hneg_neg ▸ ppcc_neg hneg

/-- Quantitative `BPP → PP` reduction via majority amplification + Newman randomness reduction:
every public-coin `BPP` protocol of cost `c` yields a private-coin `PP` protocol of cost
`O(c + log(|X| * |Y|))` with constant bias `> 1 / 6`. -/
theorem hasBPP_to_hasPP {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Nat}
    (hBPP : HasBPPCost f c) :
    let M := 4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2)
    HasPPCost f (max (Nat.clog 2 (3 * M) + 48 * c) 2) := by
  classical
  intro M
  obtain ⟨π, hcost, herr⟩ := hBPP
  -- Step 1: Amplify `BPP` error from `1/3` to `≤ 1/10` via 48-fold majority (`2^4 = 16 > 10`).
  let t : Nat := 48
  let R' : Nat := π.R ^ t
  have hR'_pos : 0 < R' := Nat.pow_pos π.hR
  let ampProt : Fin R' → DetCommProtocol X Y Bool := fun r =>
    majorityProtocol 24 (fun j : Fin t => π.prot (finPowEquiv π.R t r j))
  have hamp_cost : ∀ r, (ampProt r).ccCost ≤ 48 * c := fun r =>
    majorityProtocol_ccCost_le 24 (fun j : Fin t => π.prot (finPowEquiv π.R t r j))
      (fun j => Nat.le_trans (π.cost_le _) hcost)
  have hamp_err : ∀ x y,
      10 * countFin (fun r : Fin R' => (ampProt r).eval x y != f x y) ≤ R' := by
    intro x y
    let bad : Fin π.R → Bool := fun r => (π.prot r).eval x y != f x y
    have hbad : 3 * countFin bad ≤ π.R := herr x y
    have hpow4 := majority_amp_two_pow bad hbad 4
    -- `12 * 4 = 48 = t`, `2 ^ 4 = 16 ≥ 10`.
    have hcard_le :
        countFin (fun r : Fin R' => (ampProt r).eval x y != f x y) ≤
        (Finset.univ.filter fun tup : Fin 48 → Fin π.R =>
          24 ≤ (Finset.univ.filter fun j : Fin 48 => bad (tup j) = true).card).card := by
      dsimp only [countFin]
      have hbij :
          (Finset.univ.filter fun r : Fin R' => ((ampProt r).eval x y != f x y) = true).card =
          (Finset.univ.filter fun tup : Fin t → Fin π.R =>
            ((majorityProtocol 24 (fun j : Fin t => π.prot (tup j))).eval x y !=
              f x y) = true).card := by
        refine Finset.card_bij (fun r _ => finPowEquiv π.R t r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          (fun a _ b _ hab => (finPowEquiv π.R t).injective hab)
          (fun tup htup => ⟨(finPowEquiv π.R t).symm tup,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [ampProt, (finPowEquiv π.R t).apply_symm_apply] using
                (Finset.mem_filter.mp htup).2⟩,
            (finPowEquiv π.R t).apply_symm_apply tup⟩)
      rw [hbij]
      refine Finset.card_le_card fun tup htup => ?_
      have hne := (Finset.mem_filter.mp htup).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [majorityProtocol_eval] at hne
      -- Whether `f x y = true` or `false`, misclassifying requires at least 24 bad coordinates.
      cases hf : f x y with
      | true =>
          rw [hf] at hne
          have hlt24 : (Finset.univ.filter fun j : Fin t => (π.prot (tup j)).eval x y = true).card < 24 := by
            by_contra hge
            have hle : 24 ≤ (Finset.univ.filter fun j : Fin t => (π.prot (tup j)).eval x y = true).card :=
              Nat.le_of_not_lt hge
            simp [hle] at hne
          have hcomp :
              (Finset.univ.filter fun j : Fin t => bad (tup j) = true).card =
              t - (Finset.univ.filter fun j : Fin t => (π.prot (tup j)).eval x y = true).card := by
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin t)))
              (p := fun j => (π.prot (tup j)).eval x y = true)
            have heq : (Finset.univ.filter fun j : Fin t => ¬ (π.prot (tup j)).eval x y = true) =
                (Finset.univ.filter fun j : Fin t => bad (tup j) = true) := by
              ext j; simp [bad, hf]
            rw [heq, Finset.card_univ, Fintype.card_fin] at hpart
            omega
          rw [hcomp]; omega
      | false =>
          rw [hf] at hne
          have hge24 : 24 ≤ (Finset.univ.filter fun j : Fin t => (π.prot (tup j)).eval x y = true).card := by
            by_contra hlt
            have hnot : ¬ (24 ≤ (Finset.univ.filter fun j : Fin t =>
                (π.prot (tup j)).eval x y = true).card) := hlt
            simp [hnot] at hne
          have heq : (Finset.univ.filter fun j : Fin t => bad (tup j) = true) =
              (Finset.univ.filter fun j : Fin t => (π.prot (tup j)).eval x y = true) := by
            ext j; simp [bad, hf]
          rw [heq]
          exact hge24
    have h16 : 16 * countFin (fun r : Fin R' => (ampProt r).eval x y != f x y) ≤ R' := by
      have h1 := Nat.mul_le_mul_left 16 hcard_le
      exact Nat.le_trans h1 (by simpa [R', t] using hpow4)
    omega
  -- Step 2: Apply Newman's lemma (`newman_sample_exists`) over `X × Y` to get `3 * M` seeds.
  let e := Fintype.equivFin (X × Y)
  let badPair : Fin (Fintype.card (X × Y)) → Fin R' → Bool := fun i r =>
    (ampProt r).eval (e.symm i).1 (e.symm i).2 != f (e.symm i).1 (e.symm i).2
  have hbadPair : ∀ i, 10 * countFin (badPair i) ≤ R' := fun i =>
    hamp_err (e.symm i).1 (e.symm i).2
  obtain ⟨tup, htup⟩ := newman_sample_exists hR'_pos badPair hbadPair
  let M' : Nat := 4 * (Nat.log 2 (Fintype.card (X × Y) + 1) + 2)
  have hM_eq : M' = M := by
    simp [M', M, Fintype.card_prod]
  let tupM : Fin (3 * M) → Fin R' := fun j => tup ⟨j.val, by have := j.isLt; omega⟩
  -- Step 3: Alice privately draws `j : Fin (3 * M)`, sends `j` in `Nat.clog 2 (3 * M)` bits,
  -- and they run `ampProt (tupM j)`.
  have h3M_pos : 0 < 3 * M := by dsimp only [M]; omega
  let kbits : Nat := Nat.clog 2 (3 * M)
  have h3M_le : 3 * M ≤ 2 ^ kbits := Nat.le_pow_clog (by decide : 1 < 2) (3 * M)
  let branch : Fin (2 ^ kbits) → DetCommProtocol (X × Fin (3 * M)) (Y × Unit) Bool := fun idx =>
    if h : idx.val < 3 * M then
      detCommPullback Prod.fst Prod.fst (ampProt (tupM ⟨idx.val, h⟩))
    else
      .leaf false
  let runProt : DetCommProtocol (X × Fin (3 * M)) (Y × Unit) Bool :=
    sendFinAlice kbits (fun xa => ⟨xa.2.val, Nat.lt_of_lt_of_le xa.2.isLt h3M_le⟩) branch
  let P : PrivRandProtocol X Y Bool :=
    { SeedA := Fin (3 * M)
      SeedB := Unit
      seedANonempty := ⟨⟨0, h3M_pos⟩⟩
      run := runProt }
  have hP_cost : P.cost ≤ kbits + 48 * c := by
    dsimp only [P, PrivRandProtocol.cost, runProt]
    refine sendFinAlice_ccCost_le (48 * c) kbits _ branch fun idx => ?_
    dsimp only [branch]
    split_ifs with hlt
    · rw [detCommPullback_ccCost]
      exact hamp_cost _
    · simp [DetCommProtocol.ccCost]
  have hP_bias : HasPPCost f (max (kbits + 48 * c) 2) := by
    refine ⟨P, Nat.le_trans hP_cost (Nat.le_max_left _ _), fun x y => ?_⟩
    have hcard_prod : Fintype.card P.SeedA * Fintype.card P.SeedB = 3 * M := by
      simp [P]
    rw [hcard_prod]
    have hfilter_eq :
        (Finset.univ.filter fun p : Fin (3 * M) × Unit =>
          runProt.eval (x, p.1) (y, p.2) = f x y).card =
        (Finset.univ.filter fun j : Fin (3 * M) =>
          (ampProt (tupM j)).eval x y = f x y).card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => by
          obtain ⟨_, heq⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases p.2
          dsimp only [runProt] at heq
          rw [sendFinAlice_eval] at heq
          dsimp only [branch] at heq
          simp only [p.1.isLt, ↓reduceDIte, detCommPullback_eval] at heq
          exact heq)
        (fun a _ b _ hab => Prod.ext hab (Subsingleton.elim _ _))
        (fun j hj => by
          refine ⟨(j, ()), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [runProt]
          rw [sendFinAlice_eval]
          dsimp only [branch]
          simp only [j.isLt, ↓reduceDIte, detCommPullback_eval]
          exact (Finset.mem_filter.mp hj).2)
    change (2 ^ max (kbits + 48 * c) 2 + 1) * (3 * M) ≤
      2 * 2 ^ max (kbits + 48 * c) 2 * (Finset.univ.filter fun p : Fin (3 * M) × Unit =>
        runProt.eval (x, p.1) (y, p.2) = f x y).card
    rw [hfilter_eq]
    -- From `htup (e (x, y))`, strictly fewer than `M` out of `3 * M` seeds err, so `> 2 * M` succeed.
    have herr_lt :
        (Finset.univ.filter fun j : Fin (3 * M) =>
          (ampProt (tupM j)).eval x y ≠ f x y).card < M := by
      have h0 := htup (e (x, y))
      have hbij :
          (Finset.univ.filter fun j : Fin (3 * M) =>
            (ampProt (tupM j)).eval x y ≠ f x y).card =
          (Finset.univ.filter fun j : Fin (3 * M') =>
            badPair (e (x, y)) (tup j) = true).card := by
        refine Finset.card_bij (fun j _ => ⟨j.val, by have := j.isLt; omega⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hne := (Finset.mem_filter.mp hj).2
            simp [badPair, tupM, e.symm_apply_apply, hne]⟩)
          (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
          (fun j hj => ⟨⟨j.val, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hne := (Finset.mem_filter.mp hj).2
              simpa [badPair, tupM, e.symm_apply_apply] using hne⟩, rfl⟩)
      rw [hbij, ← hM_eq]
      exact h0
    have hsucc_ge : 2 * M ≤
        (Finset.univ.filter fun j : Fin (3 * M) =>
          (ampProt (tupM j)).eval x y = f x y).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (3 * M))))
        (p := fun j => (ampProt (tupM j)).eval x y = f x y)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hne_eq :
          (Finset.univ.filter fun j : Fin (3 * M) => ¬ (ampProt (tupM j)).eval x y = f x y).card =
          (Finset.univ.filter fun j : Fin (3 * M) => (ampProt (tupM j)).eval x y ≠ f x y).card := rfl
      rw [hne_eq] at hpart
      omega
    have hpow_ge4 : 4 ≤ 2 ^ max (kbits + 48 * c) 2 :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_right _ _))
    nlinarith
  exact hP_bias

/-- **`BPP^{cc} ⊆ PP^{cc}` (`bppcc_subset_ppcc`).** -/
theorem bppcc_subset_ppcc {F : CommFamily} (h : InBPPcc F) : InPPcc F := by
  obtain ⟨cost, hpl, hBPP⟩ := h
  let M : Nat → Nat := fun n =>
    4 * (Nat.log 2 (Fintype.card (F.X n) * Fintype.card (F.Y n) + 1) + 2)
  refine ⟨fun n => max (Nat.clog 2 (3 * M n) + 48 * cost n) 2, ?_,
    fun n => hasBPP_to_hasPP (hBPP n)⟩
  have hM_log : PolylogCost F.inputBits (fun n => Nat.clog 2 (3 * M n)) := by
    refine polylogCost_of_le
      (g := fun n => (Nat.log 2 (F.inputBits n + 2) + 1) + 6) ?_
      (polylogCost_add (polylogCost_log F.inputBits) (polylogCost_const _ 6))
    intro n
    have hcard : Nat.log 2 (Fintype.card (F.X n) * Fintype.card (F.Y n) + 1) ≤
        2 * F.inputBits n + 1 := log2_card_prod_le (F.cardX_le n) (F.cardY_le n)
    have h3M : 3 * M n ≤ 32 * (F.inputBits n + 2) := by
      dsimp only [M]; omega
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have hlt : F.inputBits n + 2 < 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hpow : 2 ^ ((Nat.log 2 (F.inputBits n + 2) + 1) + 6) =
        64 * 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) := by
      rw [Nat.pow_add]; ring
    omega
  refine polylogCost_of_le (g := fun n => (Nat.clog 2 (3 * M n) + 48 * cost n) + 2)
    (fun n => Nat.max_le.mpr ⟨by omega, by omega⟩)
    (polylogCost_add
      (polylogCost_add hM_log (polylogCost_mul (polylogCost_const _ 48) hpl))
      (polylogCost_const _ 2))

/-! ## Section 3: Alternating Communication Games (`Σ_k^{cc}`, `Π_k^{cc}`, `PH^{cc}`, `PSPACE^{cc}`) -/

/-- An alternating communication game tree over `(X, Y)`:
- `leaf π`: evaluate a deterministic communication protocol `π : DetCommProtocol X Y Bool`;
- `ex bits next`: existential move choosing a `bits`-bit witness `w : Fin (2 ^ bits)`;
- `fa bits next`: universal move choosing a `bits`-bit challenge `w : Fin (2 ^ bits)`. -/
inductive AltCommGame (X Y : Type) : Type where
  | leaf (π : DetCommProtocol X Y Bool) : AltCommGame X Y
  | ex (bits : Nat) (next : Fin (2 ^ bits) → AltCommGame X Y) : AltCommGame X Y
  | fa (bits : Nat) (next : Fin (2 ^ bits) → AltCommGame X Y) : AltCommGame X Y

/-- Truth value of an alternating communication game on input `(x, y)`. -/
def AltCommGame.eval {X Y : Type} : AltCommGame X Y → X → Y → Prop
  | .leaf π, x, y => π.eval x y = true
  | .ex _ next, x, y => ∃ w, (next w).eval x y
  | .fa _ next, x, y => ∀ w, (next w).eval x y

/-- Total worst-case bit-cost predicate `g.CostLe c`: along every root-to-leaf path, the sum of
all quantifier witness bit-lengths plus the leaf deterministic protocol cost is at most `c`. -/
def AltCommGame.CostLe {X Y : Type} : AltCommGame X Y → Nat → Prop
  | .leaf π, c => π.ccCost ≤ c
  | .ex bits next, c => bits ≤ c ∧ ∀ w, (next w).CostLe (c - bits)
  | .fa bits next, c => bits ≤ c ∧ ∀ w, (next w).CostLe (c - bits)

/-- `AltCommGame.CostLe` is monotone in the cost bound `c`. -/
theorem AltCommGame.costLe_mono {X Y : Type} :
    ∀ {g : AltCommGame X Y} {c c' : Nat}, g.CostLe c → c ≤ c' → g.CostLe c'
  | .leaf _, _, _, hc, hle => Nat.le_trans hc hle
  | .ex _ _, _, _, ⟨hb, hnext⟩, hle =>
      ⟨Nat.le_trans hb hle, fun w => costLe_mono (hnext w) (by omega)⟩
  | .fa _ _, _, _, ⟨hb, hnext⟩, hle =>
      ⟨Nat.le_trans hb hle, fun w => costLe_mono (hnext w) (by omega)⟩

/-- Negate an alternating communication game by swapping `∃ ↔ ∀` and negating leaf outputs. -/
def AltCommGame.neg {X Y : Type} : AltCommGame X Y → AltCommGame X Y
  | .leaf π => .leaf (protMapOut (!·) π)
  | .ex bits next => .fa bits (fun w => (next w).neg)
  | .fa bits next => .ex bits (fun w => (next w).neg)

/-- Negating an alternating game negates its truth value pointwise. -/
theorem AltCommGame.neg_eval {X Y : Type} :
    ∀ (g : AltCommGame X Y) (x : X) (y : Y), g.neg.eval x y ↔ ¬ g.eval x y
  | .leaf π, x, y => by
      simp only [neg, eval, protMapOut_eval]
      cases π.eval x y <;> simp
  | .ex _ next, x, y => by
      simp only [neg, eval, not_exists]
      exact forall_congr' fun w => neg_eval (next w) x y
  | .fa _ next, x, y => by
      simp only [neg, eval, not_forall]
      exact exists_congr fun w => neg_eval (next w) x y

/-- Negating an alternating game preserves the total path cost bound. -/
theorem AltCommGame.neg_costLe {X Y : Type} :
    ∀ {g : AltCommGame X Y} {c : Nat}, g.CostLe c → g.neg.CostLe c
  | .leaf π, _, hc => by simpa [neg, CostLe, protMapOut_ccCost] using hc
  | .ex _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => neg_costLe (hnext w)⟩
  | .fa _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => neg_costLe (hnext w)⟩

/-- Pull an alternating communication game back along local Alice/Bob maps `(α, β)`. -/
def AltCommGame.pullback {X Y X' Y' : Type} (α : X → X') (β : Y → Y') :
    AltCommGame X' Y' → AltCommGame X Y
  | .leaf π => .leaf (detCommPullback α β π)
  | .ex bits next => .ex bits (fun w => (next w).pullback α β)
  | .fa bits next => .fa bits (fun w => (next w).pullback α β)

/-- Pullback preserves alternating game evaluation pointwise. -/
theorem AltCommGame.pullback_eval {X Y X' Y' : Type} (α : X → X') (β : Y → Y') :
    ∀ (g : AltCommGame X' Y') (x : X) (y : Y),
      (g.pullback α β).eval x y ↔ g.eval (α x) (β y)
  | .leaf π, x, y => by simp [pullback, eval, detCommPullback_eval]
  | .ex _ next, x, y => exists_congr fun w => pullback_eval α β (next w) x y
  | .fa _ next, x, y => forall_congr' fun w => pullback_eval α β (next w) x y

/-- Pullback preserves the total path cost bound exactly. -/
theorem AltCommGame.pullback_costLe {X Y X' Y' : Type} (α : X → X') (β : Y → Y') :
    ∀ {g : AltCommGame X' Y'} {c : Nat}, g.CostLe c → (g.pullback α β).CostLe c
  | .leaf π, _, hc => by simpa [pullback, CostLe, detCommPullback_ccCost] using hc
  | .ex _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => pullback_costLe α β (hnext w)⟩
  | .fa _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => pullback_costLe α β (hnext w)⟩

mutual
/-- `AltCommGame.IsSigma k g` asserts that `g` is a `Σ_k` alternating game (starts with `∃` when
`k > 0`, alternating `∃, ∀, ∃, ...` for `k` quantifier blocks ending at deterministic leaves). -/
def AltCommGame.IsSigma {X Y : Type} : Nat → AltCommGame X Y → Prop
  | 0, .leaf _ => True
  | 0, .ex _ _ => False
  | 0, .fa _ _ => False
  | _ + 1, .leaf _ => False
  | k + 1, .ex _ next => ∀ w, AltCommGame.IsPi k (next w)
  | _ + 1, .fa _ _ => False

/-- `AltCommGame.IsPi k g` asserts that `g` is a `Π_k` alternating game (starts with `∀` when
`k > 0`, alternating `∀, ∃, ∀, ...` for `k` quantifier blocks ending at deterministic leaves). -/
def AltCommGame.IsPi {X Y : Type} : Nat → AltCommGame X Y → Prop
  | 0, .leaf _ => True
  | 0, .ex _ _ => False
  | 0, .fa _ _ => False
  | _ + 1, .leaf _ => False
  | _ + 1, .ex _ _ => False
  | k + 1, .fa _ next => ∀ w, AltCommGame.IsSigma k (next w)
end

/-- Negation maps `IsSigma k` to `IsPi k` and vice versa. -/
theorem AltCommGame.isSigma_neg_iff {X Y : Type} :
    ∀ (k : Nat) (g : AltCommGame X Y),
      (g.IsSigma k ↔ g.neg.IsPi k) ∧ (g.IsPi k ↔ g.neg.IsSigma k)
  | 0, .leaf _ => by simp [IsSigma, IsPi, neg]
  | 0, .ex _ _ => by simp [IsSigma, IsPi, neg]
  | 0, .fa _ _ => by simp [IsSigma, IsPi, neg]
  | k + 1, .leaf _ => by simp [IsSigma, IsPi, neg]
  | k + 1, .ex _ next => by
      simp only [IsSigma, IsPi, neg]
      exact ⟨forall_congr' fun w => (isSigma_neg_iff k (next w)).2, trivial⟩
  | k + 1, .fa _ next => by
      simp only [IsSigma, IsPi, neg]
      exact ⟨trivial, forall_congr' fun w => (isSigma_neg_iff k (next w)).1⟩

/-- Pullback preserves `IsSigma k` and `IsPi k`. -/
theorem AltCommGame.pullback_isSigma_isPi {X Y X' Y' : Type} (α : X → X') (β : Y → Y') :
    ∀ (k : Nat) (g : AltCommGame X' Y'),
      (g.IsSigma k → (g.pullback α β).IsSigma k) ∧ (g.IsPi k → (g.pullback α β).IsPi k)
  | 0, .leaf _ => ⟨id, id⟩
  | 0, .ex _ _ => ⟨id, id⟩
  | 0, .fa _ _ => ⟨id, id⟩
  | _ + 1, .leaf _ => ⟨id, id⟩
  | k + 1, .ex _ next =>
      ⟨fun h w => (pullback_isSigma_isPi α β k (next w)).2 (h w), False.elim⟩
  | k + 1, .fa _ next =>
      ⟨False.elim, fun h w => (pullback_isSigma_isPi α β k (next w)).1 (h w)⟩

/-- Pad every leaf of an alternating game with a single dummy `0`-bit quantifier (choosing `∃` on
even remaining depth or `∀` on odd remaining depth) to lift a `Σ_k`/`Π_k` game to level `k + 1`
without changing truth value or cost. -/
def AltCommGame.padLeaf {X Y : Type} (useEx : Bool) : AltCommGame X Y → AltCommGame X Y
  | .leaf π => if useEx then .ex 0 (fun _ => .leaf π) else .fa 0 (fun _ => .leaf π)
  | .ex bits next => .ex bits (fun w => (next w).padLeaf (!useEx))
  | .fa bits next => .fa bits (fun w => (next w).padLeaf (!useEx))

/-- Leaf padding preserves evaluation pointwise. -/
theorem AltCommGame.padLeaf_eval {X Y : Type} :
    ∀ (useEx : Bool) (g : AltCommGame X Y) (x : X) (y : Y),
      (g.padLeaf useEx).eval x y ↔ g.eval x y
  | true, .leaf π, x, y => by simp [padLeaf, eval]
  | false, .leaf π, x, y => by simp [padLeaf, eval]
  | useEx, .ex _ next, x, y => exists_congr fun w => padLeaf_eval (!useEx) (next w) x y
  | useEx, .fa _ next, x, y => forall_congr' fun w => padLeaf_eval (!useEx) (next w) x y

/-- Leaf padding preserves the cost bound with zero overhead. -/
theorem AltCommGame.padLeaf_costLe {X Y : Type} :
    ∀ (useEx : Bool) {g : AltCommGame X Y} {c : Nat}, g.CostLe c → (g.padLeaf useEx).CostLe c
  | true, .leaf _, _, hc => ⟨Nat.zero_le _, fun _ => by simpa using hc⟩
  | false, .leaf _, _, hc => ⟨Nat.zero_le _, fun _ => by simpa using hc⟩
  | useEx, .ex _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => padLeaf_costLe (!useEx) (hnext w)⟩
  | useEx, .fa _ _, _, ⟨hb, hnext⟩ => ⟨hb, fun w => padLeaf_costLe (!useEx) (hnext w)⟩

/-- Leaf padding raises the alternation level by `1` while keeping the root quantifier fixed. -/
theorem AltCommGame.padLeaf_level {X Y : Type} :
    ∀ (k : Nat) (g : AltCommGame X Y),
      (g.IsSigma k → (g.padLeaf true).IsSigma (k + 1)) ∧
      (g.IsPi k → (g.padLeaf false).IsPi (k + 1))
  | 0, .leaf _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | 0, .ex _ _ => ⟨False.elim, False.elim⟩
  | 0, .fa _ _ => ⟨False.elim, False.elim⟩
  | _ + 1, .leaf _ => ⟨False.elim, False.elim⟩
  | k + 1, .ex _ next =>
      ⟨fun h w => (padLeaf_level k (next w)).2 (h w), False.elim⟩
  | k + 1, .fa _ next =>
      ⟨False.elim, fun h w => (padLeaf_level k (next w)).1 (h w)⟩

/-- `Σ_k` alternating communication cost bound `HasSigmaKCost k f c`. -/
def HasSigmaKCost {X Y : Type} (k : Nat) (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ g : AltCommGame X Y, g.IsSigma k ∧ g.CostLe c ∧ ∀ x y, f x y = true ↔ g.eval x y

/-- `Π_k` alternating communication cost bound `HasPiKCost k f c`. -/
def HasPiKCost {X Y : Type} (k : Nat) (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ g : AltCommGame X Y, g.IsPi k ∧ g.CostLe c ∧ ∀ x y, f x y = true ↔ g.eval x y

/-- Unbounded-alternation `PSPACE^{cc}` communication cost bound `HasPSPACECost f c`. -/
def HasPSPACECost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ g : AltCommGame X Y, g.CostLe c ∧ ∀ x y, f x y = true ↔ g.eval x y

/-- `k`-th existential level `Σ_k^{cc}` of the Babai–Frankl–Simon polynomial communication
hierarchy. -/
def InSigmaKcc (k : Nat) (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasSigmaKCost k (F.fn n) (cost n)

/-- `k`-th universal level `Π_k^{cc}` of the Babai–Frankl–Simon polynomial communication
hierarchy. -/
def InPiKcc (k : Nat) (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPiKCost k (F.fn n) (cost n)

/-- The Babai–Frankl–Simon communication polynomial hierarchy `PH^{cc} = ⋃_k Σ_k^{cc}`. -/
def InPHcc (F : CommFamily) : Prop :=
  ∃ k : Nat, InSigmaKcc k F

/-- Unbounded-alternation communication class `PSPACE^{cc}`. -/
def InPSPACEcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPSPACECost (F.fn n) (cost n)

/-- Exact complement duality `HasPiKCost k f c ↔ HasSigmaKCost k (negFn f) c`. -/
theorem hasPiKCost_iff_hasSigmaKCost_neg {X Y : Type} (k : Nat) (f : X → Y → Bool) (c : Nat) :
    HasPiKCost k f c ↔ HasSigmaKCost k (negFn f) c := by
  constructor <;> rintro ⟨g, hsh, hcost, heval⟩
  · refine ⟨g.neg, (AltCommGame.isSigma_neg_iff k g).2.mp hsh, g.neg_costLe hcost, fun x y => ?_⟩
    rw [g.neg_eval, ← heval x y]
    cases hf : f x y <;> simp [negFn, hf]
  · refine ⟨g.neg, (AltCommGame.isSigma_neg_iff k g).1.mp hsh, g.neg_costLe hcost, fun x y => ?_⟩
    rw [g.neg_eval, ← heval x y]
    cases hf : f x y <;> simp [negFn, hf]

/-- Exact complement duality `Π_k^{cc} = co-Σ_k^{cc}`. -/
theorem inPiKcc_iff_inSigmaKcc_neg (k : Nat) (F : CommFamily) :
    InPiKcc k F ↔ InSigmaKcc k F.neg := by
  constructor <;> rintro ⟨cost, hpl, h⟩
  · exact ⟨cost, hpl, fun n => (hasPiKCost_iff_hasSigmaKCost_neg k (F.fn n) (cost n)).mp (h n)⟩
  · exact ⟨cost, hpl, fun n => (hasPiKCost_iff_hasSigmaKCost_neg k (F.fn n) (cost n)).mpr (h n)⟩

/-- `HasSigmaKCost k f c → HasSigmaKCost (k + 1) f c` (via zero-cost leaf padding). -/
theorem hasSigmaKCost_succ {X Y : Type} {k : Nat} {f : X → Y → Bool} {c : Nat}
    (h : HasSigmaKCost k f c) : HasSigmaKCost (k + 1) f c := by
  obtain ⟨g, hsh, hcost, heval⟩ := h
  exact ⟨g.padLeaf true, (AltCommGame.padLeaf_level k g).1 hsh,
    AltCommGame.padLeaf_costLe true hcost, fun x y => (heval x y).trans (g.padLeaf_eval true x y).symm⟩

/-- `HasPiKCost k f c → HasSigmaKCost (k + 1) f c` (via dummy `0`-bit outer `∃`). -/
theorem hasPiKCost_to_hasSigmaKCost_succ {X Y : Type} {k : Nat} {f : X → Y → Bool} {c : Nat}
    (h : HasPiKCost k f c) : HasSigmaKCost (k + 1) f c := by
  obtain ⟨g, hsh, hcost, heval⟩ := h
  refine ⟨.ex 0 (fun _ => g), fun _ => hsh, ⟨Nat.zero_le _, fun _ => by simpa using hcost⟩,
    fun x y => ?_⟩
  simpa [AltCommGame.eval] using heval x y

/-- `HasSigmaKCost k f c → HasPiKCost (k + 1) f c` (via dummy `0`-bit outer `∀`). -/
theorem hasSigmaKCost_to_hasPiKCost_succ {X Y : Type} {k : Nat} {f : X → Y → Bool} {c : Nat}
    (h : HasSigmaKCost k f c) : HasPiKCost (k + 1) f c := by
  obtain ⟨g, hsh, hcost, heval⟩ := h
  refine ⟨.fa 0 (fun _ => g), fun _ => hsh, ⟨Nat.zero_le _, fun _ => by simpa using hcost⟩,
    fun x y => ?_⟩
  simpa [AltCommGame.eval] using heval x y

/-- `HasPiKCost k f c → HasPiKCost (k + 1) f c` (via zero-cost leaf padding). -/
theorem hasPiKCost_succ {X Y : Type} {k : Nat} {f : X → Y → Bool} {c : Nat}
    (h : HasPiKCost k f c) : HasPiKCost (k + 1) f c := by
  obtain ⟨g, hsh, hcost, heval⟩ := h
  exact ⟨g.padLeaf false, (AltCommGame.padLeaf_level k g).2 hsh,
    AltCommGame.padLeaf_costLe false hcost, fun x y => (heval x y).trans (g.padLeaf_eval false x y).symm⟩

/-- `Σ_k^{cc} ⊆ Σ_{k+1}^{cc}`. -/
theorem inSigmaKcc_succ {k : Nat} {F : CommFamily} (h : InSigmaKcc k F) : InSigmaKcc (k + 1) F := by
  obtain ⟨cost, hpl, hg⟩ := h
  exact ⟨cost, hpl, fun n => hasSigmaKCost_succ (hg n)⟩

/-- `Π_k^{cc} ⊆ Σ_{k+1}^{cc}`. -/
theorem inPiKcc_subset_inSigmaKcc_succ {k : Nat} {F : CommFamily} (h : InPiKcc k F) :
    InSigmaKcc (k + 1) F := by
  obtain ⟨cost, hpl, hg⟩ := h
  exact ⟨cost, hpl, fun n => hasPiKCost_to_hasSigmaKCost_succ (hg n)⟩

/-- `Σ_k^{cc} ⊆ Π_{k+1}^{cc}`. -/
theorem inSigmaKcc_subset_inPiKcc_succ {k : Nat} {F : CommFamily} (h : InSigmaKcc k F) :
    InPiKcc (k + 1) F := by
  obtain ⟨cost, hpl, hg⟩ := h
  exact ⟨cost, hpl, fun n => hasSigmaKCost_to_hasPiKCost_succ (hg n)⟩

/-- `Π_k^{cc} ⊆ Π_{k+1}^{cc}`. -/
theorem inPiKcc_succ {k : Nat} {F : CommFamily} (h : InPiKcc k F) : InPiKcc (k + 1) F := by
  obtain ⟨cost, hpl, hg⟩ := h
  exact ⟨cost, hpl, fun n => hasPiKCost_succ (hg n)⟩

/-- Every `Σ_k^{cc}` level lies inside `PH^{cc}`. -/
theorem inSigmaKcc_subset_inPHcc {k : Nat} {F : CommFamily} (h : InSigmaKcc k F) : InPHcc F :=
  ⟨k, h⟩

/-- Every `Π_k^{cc}` level lies inside `PH^{cc}`. -/
theorem inPiKcc_subset_inPHcc {k : Nat} {F : CommFamily} (h : InPiKcc k F) : InPHcc F :=
  ⟨k + 1, inPiKcc_subset_inSigmaKcc_succ h⟩

/-- `PH^{cc}` is closed under complement. -/
theorem inPHcc_neg {F : CommFamily} (h : InPHcc F) : InPHcc F.neg := by
  obtain ⟨k, hk⟩ := h
  have hpi : InPiKcc (k + 1) F := inSigmaKcc_subset_inPiKcc_succ hk
  exact ⟨k + 1, (inPiKcc_iff_inSigmaKcc_neg (k + 1) F).mp hpi⟩

/-- **`PH^{cc} ⊆ PSPACE^{cc}` (`inPHcc_subset_inPSPACEcc`).** -/
theorem inPHcc_subset_inPSPACEcc {F : CommFamily} (h : InPHcc F) : InPSPACEcc F := by
  obtain ⟨_, cost, hpl, hg⟩ := h
  exact ⟨cost, hpl, fun n => let ⟨g, _, hc, he⟩ := hg n; ⟨g, hc, he⟩⟩

/-- `PSPACE^{cc}` is closed under complement. -/
theorem inPSPACEcc_neg {F : CommFamily} (h : InPSPACEcc F) : InPSPACEcc F.neg := by
  obtain ⟨cost, hpl, hg⟩ := h
  refine ⟨cost, hpl, fun n => ?_⟩
  obtain ⟨g, hc, he⟩ := hg n
  refine ⟨g.neg, g.neg_costLe hc, fun x y => ?_⟩
  have hng : g.neg.eval x y ↔ ¬ g.eval x y := AltCommGame.neg_eval g x y
  change negFn (F.fn n) x y = true ↔ g.neg.eval x y
  rw [hng, ← he x y]
  cases hf : F.fn n x y <;> simp [negFn, hf]

/-! ## Section 4: Exact Level Identifications (`Σ_0 = P`, `Σ_1 = NP`, `Π_1 = coNP`, `Σ_2`, `Π_2`) -/

/-- Exact level-0 identification: `HasSigmaKCost 0 f c ↔ HasCCCost f c`. -/
theorem hasSigmaKCost_zero_iff_hasCC {X Y : Type} (f : X → Y → Bool) (c : Nat) :
    HasSigmaKCost 0 f c ↔ HasCCCost f c := by
  constructor
  · rintro ⟨g, hsh, hcost, heval⟩
    cases g with
    | leaf π =>
        refine ⟨π, hcost, fun x y => ?_⟩
        have h := heval x y
        cases hf : f x y <;> cases hp : π.eval x y <;> simp_all [AltCommGame.eval]
    | ex _ _ => cases hsh
    | fa _ _ => cases hsh
  · rintro ⟨π, hcost, hcomp⟩
    exact ⟨.leaf π, trivial, hcost, fun x y => by simp [AltCommGame.eval, hcomp x y]⟩

/-- Exact class-level identification `Σ_0^{cc} = P^{cc}`. -/
theorem inSigmaKcc_zero_iff_inPcc (F : CommFamily) : InSigmaKcc 0 F ↔ InPcc F := by
  constructor <;> rintro ⟨cost, hpl, h⟩
  · exact ⟨cost, hpl, fun n => (hasSigmaKCost_zero_iff_hasCC (F.fn n) (cost n)).mp (h n)⟩
  · exact ⟨cost, hpl, fun n => (hasSigmaKCost_zero_iff_hasCC (F.fn n) (cost n)).mpr (h n)⟩

/-- Exact class-level identification `Π_0^{cc} = P^{cc}`. -/
theorem inPiKcc_zero_iff_inPcc (F : CommFamily) : InPiKcc 0 F ↔ InPcc F := by
  constructor
  · rintro ⟨cost, hpl, h⟩
    refine ⟨cost, hpl, fun n => ?_⟩
    obtain ⟨g, hsh, hcost, heval⟩ := h n
    cases g with
    | leaf π =>
        refine ⟨π, hcost, fun x y => ?_⟩
        have h1 := heval x y
        cases hf : F.fn n x y <;> cases hp : π.eval x y <;> simp_all [AltCommGame.eval]
    | ex _ _ => cases hsh
    | fa _ _ => cases hsh
  · rintro ⟨cost, hpl, h⟩
    refine ⟨cost, hpl, fun n => ?_⟩
    obtain ⟨π, hcost, hcomp⟩ := h n
    exact ⟨.leaf π, trivial, hcost, fun x y => by simp [AltCommGame.eval, hcomp x y]⟩

/-- Forward level-1 reduction: `HasN1Cost f c → HasSigmaKCost 1 f (c + 2)`. -/
theorem hasN1_to_hasSigmaKCost_one {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasN1Cost f c) : HasSigmaKCost 1 f (c + 2) := by
  obtain ⟨C, hsz⟩ := h
  let next : Fin (2 ^ c) → AltCommGame X Y := fun w =>
    if hw : w.val < C.rects.length then .leaf (rectTestProtocol (C.rects[w.val]'hw))
    else .leaf (.leaf false)
  refine ⟨.ex c next, fun w => by dsimp only [next]; split_ifs <;> trivial,
    ⟨by omega, fun w => ?_⟩, fun x y => ?_⟩
  · dsimp only [next]
    split_ifs with hw
    · have hspec := (rectTestProtocol_spec (C.rects[w.val]'hw)).1
      change (rectTestProtocol (C.rects[w.val]'hw)).ccCost ≤ c + 2 - c
      omega
    · simp [AltCommGame.CostLe, DetCommProtocol.ccCost]
  · simp only [AltCommGame.eval]
    constructor
    · intro hf
      obtain ⟨R, hRmem, hRxy⟩ := C.covers x y hf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hRmem
      refine ⟨⟨i, Nat.lt_of_lt_of_le hi hsz⟩, ?_⟩
      dsimp only [next]
      simp only [hi, ↓reduceDIte, AltCommGame.eval]
      rw [(rectTestProtocol_spec _).2 x y]
      exact hRxy
    · rintro ⟨w, hw⟩
      dsimp only [next] at hw
      split_ifs at hw with hlt
      · simp only [AltCommGame.eval] at hw
        rw [(rectTestProtocol_spec _).2 x y] at hw
        exact C.mono _ (List.getElem_mem hlt) x y hw
      · simp [AltCommGame.eval, DetCommProtocol.eval] at hw

/-- Reverse level-1 reduction: `HasSigmaKCost 1 f c → HasN1Cost f c`. -/
theorem hasSigmaKCost_one_to_hasN1 {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasSigmaKCost 1 f c) : HasN1Cost f c := by
  classical
  obtain ⟨g, hsh, hcost, heval⟩ := h
  cases g with
  | leaf _ => cases hsh
  | fa _ _ => cases hsh
  | ex bits next =>
      obtain ⟨hbits, hnext_cost⟩ := hcost
      -- Every branch `next w` is a deterministic leaf `.leaf (π w)` of cost `≤ c - bits`.
      have hleaf : ∀ w : Fin (2 ^ bits), ∃ π : DetCommProtocol X Y Bool,
          next w = .leaf π ∧ π.ccCost ≤ c - bits := by
        intro w
        have hpi := hsh w
        have hc := hnext_cost w
        cases hw : next w with
        | leaf π =>
            rw [hw] at hc
            exact ⟨π, rfl, hc⟩
        | ex _ _ => rw [hw] at hpi; cases hpi
        | fa _ _ => rw [hw] at hpi; cases hpi
      choose prot hprot_eq hprot_cost using hleaf
      have hpart : ∀ w : Fin (2 ^ bits),
          ∃ P : UnambigRectPartition (fun x y => (prot w).eval x y) true,
            P.size ≤ 2 ^ (c - bits) := fun w =>
        detComm_to_unambigRectPartition true ⟨prot w, hprot_cost w, fun _ _ => rfl⟩
      choose part hpart_le using hpart
      let allRects : List (BoolRect X Y) :=
        (List.finRange (2 ^ bits)).flatMap fun w => (part w).rects
      have hall_len : allRects.length ≤ 2 ^ c := by
        rw [List.length_flatMap]
        have hbound : ∀ l : List (Fin (2 ^ bits)),
            (l.map fun w => (part w).rects.length).sum ≤ l.length * 2 ^ (c - bits) := by
          intro l
          induction l with
          | nil => simp
          | cons w tl iht =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hw : (part w).rects.length ≤ 2 ^ (c - bits) := hpart_le w
              omega
        calc (List.map (fun w => (part w).rects.length) (List.finRange (2 ^ bits))).sum
            ≤ (List.finRange (2 ^ bits)).length * 2 ^ (c - bits) := hbound _
          _ = 2 ^ bits * 2 ^ (c - bits) := by rw [List.length_finRange]
          _ = 2 ^ (bits + (c - bits)) := (Nat.pow_add _ _ _).symm
          _ = 2 ^ c := by congr 1; omega
      refine ⟨{
        rects := allRects
        mono := fun R hR x y hmem => by
          obtain ⟨w, _, hRw⟩ := List.mem_flatMap.mp hR
          have h1 : (prot w).eval x y = true := (part w).mono R hRw x y hmem
          exact (heval x y).mpr ⟨w, by rw [hprot_eq w]; exact h1⟩
        covers := fun x y hf => by
          obtain ⟨w, hw⟩ := (heval x y).mp hf
          rw [hprot_eq w] at hw
          obtain ⟨R, hRw, hmem⟩ := (part w).covers x y hw
          exact ⟨R, List.mem_flatMap.mpr ⟨w, List.mem_finRange w, hRw⟩, hmem⟩
      }, hall_len⟩

/-- Exact class-level identification `Σ_1^{cc} = NP^{cc}`. -/
theorem inSigmaKcc_one_iff_inNPcc (F : CommFamily) : InSigmaKcc 1 F ↔ InNPcc F := by
  constructor
  · rintro ⟨cost, hpl, h⟩
    exact ⟨cost, hpl, fun n => hasSigmaKCost_one_to_hasN1 (h n)⟩
  · rintro ⟨cost, hpl, h⟩
    exact ⟨fun n => cost n + 2, polylogCost_add hpl (polylogCost_const _ 2),
      fun n => hasN1_to_hasSigmaKCost_one (h n)⟩

/-- Exact class-level identification `Π_1^{cc} = coNP^{cc}`. -/
theorem inPiKcc_one_iff_inCoNPcc (F : CommFamily) : InPiKcc 1 F ↔ InCoNPcc F := by
  rw [inPiKcc_iff_inSigmaKcc_neg, inSigmaKcc_one_iff_inNPcc, ← conpcc_iff_npcc_neg]

/-- Exact class-level identification `Σ_2^{cc}` matches `CommunicationComplexityClassesCore.InSigma2cc`. -/
theorem inSigmaKcc_two_iff_inSigma2cc (F : CommFamily) : InSigmaKcc 2 F ↔ InSigma2cc F := by
  constructor
  · rintro ⟨cost, hpl, hg⟩
    refine ⟨cost, cost, cost, hpl, hpl, hpl, fun n => ?_⟩
    obtain ⟨g, hsh, hcost, heval⟩ := hg n
    cases g with
    | leaf _ => cases hsh
    | fa _ _ => cases hsh
    | ex a next1 =>
        obtain ⟨ha, hnext1_cost⟩ := hcost
        have hstep : ∀ u : Fin (2 ^ a),
            ∃ (b : Nat) (next2 : Fin (2 ^ b) → DetCommProtocol (F.X n) (F.Y n) Bool),
              b ≤ cost n - a ∧
              (∀ v, (next2 v).ccCost ≤ cost n - a - b) ∧
              (∀ x y, (next1 u).eval x y ↔ ∀ v, (next2 v).eval x y = true) := by
          intro u
          have hpi := hsh u
          have hc1 := hnext1_cost u
          cases h1 : next1 u with
          | leaf _ => rw [h1] at hpi; cases hpi
          | ex _ _ => rw [h1] at hpi; cases hpi
          | fa b next2 =>
              rw [h1] at hpi hc1
              obtain ⟨hb, hnext2_cost⟩ := hc1
              have hleaf : ∀ v : Fin (2 ^ b), ∃ π : DetCommProtocol (F.X n) (F.Y n) Bool,
                  next2 v = .leaf π ∧ π.ccCost ≤ cost n - a - b := by
                intro v
                have hs := hpi v
                have hc2 := hnext2_cost v
                cases h2 : next2 v with
                | leaf π => rw [h2] at hc2; exact ⟨π, rfl, hc2⟩
                | ex _ _ => rw [h2] at hs; cases hs
                | fa _ _ => rw [h2] at hs; cases hs
              choose prot hpeq hpcost using hleaf
              refine ⟨b, prot, hb, hpcost, fun x y => ?_⟩
              simp only [AltCommGame.eval]
              exact forall_congr' fun v => by rw [hpeq v]; rfl
        choose bOf next2 hb_le hnext2_cost hnext2_eval using hstep
        have ha_pow : 2 ^ a ≤ 2 ^ cost n := Nat.pow_le_pow_right (by decide) ha
        let prot : Fin (2 ^ cost n) → Fin (2 ^ cost n) → DetCommProtocol (F.X n) (F.Y n) Bool :=
          fun u v =>
            if hu : u.val < 2 ^ a then
              let u' : Fin (2 ^ a) := ⟨u.val, hu⟩
              if hv : v.val < 2 ^ bOf u' then
                next2 u' ⟨v.val, hv⟩
              else
                .leaf true
            else
              .leaf false
        refine ⟨prot, fun u v => ?_, fun x y => ?_⟩
        · dsimp only [prot]
          split_ifs with hu hv
          · exact Nat.le_trans (hnext2_cost ⟨u.val, hu⟩ ⟨v.val, hv⟩) (by omega)
          · simp [DetCommProtocol.ccCost]
          · simp [DetCommProtocol.ccCost]
        · rw [heval x y]
          simp only [AltCommGame.eval]
          constructor
          · rintro ⟨u, hu⟩
            refine ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt ha_pow⟩, fun v => ?_⟩
            dsimp only [prot]
            simp only [u.isLt, ↓reduceDIte]
            split_ifs with hv
            · exact (hnext2_eval u x y).mp hu ⟨v.val, hv⟩
            · rfl
          · rintro ⟨u, hu⟩
            by_cases hlt : u.val < 2 ^ a
            · refine ⟨⟨u.val, hlt⟩, (hnext2_eval ⟨u.val, hlt⟩ x y).mpr fun v => ?_⟩
              have hbv : 2 ^ bOf ⟨u.val, hlt⟩ ≤ 2 ^ cost n :=
                Nat.pow_le_pow_right (by decide) (Nat.le_trans (hb_le _) (by omega))
              have h1 := hu ⟨v.val, Nat.lt_of_lt_of_le v.isLt hbv⟩
              dsimp only [prot] at h1
              simpa [hlt, v.isLt] using h1
            · have h0 := hu ⟨0, Nat.pow_pos (by decide)⟩
              dsimp only [prot] at h0
              simp [hlt, DetCommProtocol.eval] at h0
  · rintro ⟨a, b, c, ha, hb, hc, hs2⟩
    refine ⟨fun n => a n + b n + c n, polylogCost_add (polylogCost_add ha hb) hc, fun n => ?_⟩
    obtain ⟨prot, hcost, heval⟩ := hs2 n
    let g : AltCommGame (F.X n) (F.Y n) :=
      .ex (a n) fun u => .fa (b n) fun v => .leaf (prot u v)
    refine ⟨g, fun _ _ => trivial, ⟨by dsimp only; omega, fun u => ⟨by dsimp only; omega, fun v => ?_⟩⟩, heval⟩
    change (prot u v).ccCost ≤ a n + b n + c n - a n - b n
    have h1 := hcost u v
    omega

/-- Exact class-level identification `Π_2^{cc}` matches `CommunicationComplexityClassesCore.InPi2cc`. -/
theorem inPiKcc_two_iff_inPi2cc (F : CommFamily) : InPiKcc 2 F ↔ InPi2cc F := by
  have hneg : InPi2cc F ↔ InSigma2cc F.neg := by
    constructor <;> rintro ⟨a, b, c, ha, hb, hc, h⟩
    · refine ⟨a, b, c, ha, hb, hc, fun n => ?_⟩
      have h1 := (hasSigma2_iff_hasPi2_neg (F.neg.fn n) (a n) (b n) (c n)).mpr
      have hnn : negFn (F.neg.fn n) = F.fn n := by funext x y; simp [CommFamily.neg, negFn]
      rw [hnn] at h1
      exact h1 (h n)
    · refine ⟨a, b, c, ha, hb, hc, fun n => ?_⟩
      have h1 := (hasSigma2_iff_hasPi2_neg (F.neg.fn n) (a n) (b n) (c n)).mp (h n)
      have hnn : negFn (F.neg.fn n) = F.fn n := by funext x y; simp [CommFamily.neg, negFn]
      rwa [hnn] at h1
  rw [inPiKcc_iff_inSigmaKcc_neg, inSigmaKcc_two_iff_inSigma2cc, ← hneg]

/-- `BPP^{cc} ⊆ PH^{cc}` (via `BPP^{cc} ⊆ MA^{cc} ⊆ Σ_2^{cc} ⊆ PH^{cc}`). -/
theorem bppcc_subset_inPHcc {F : CommFamily} (h : InBPPcc F) : InPHcc F :=
  inSigmaKcc_subset_inPHcc ((inSigmaKcc_two_iff_inSigma2cc F).mpr
    (macc_subset_sigma2cc (bppcc_subset_macc h)))

/-! ## Section 5: Master Structural Inclusion Lattice (`bfs86_taxonomy_lattice`) -/

/-- **Master Babai–Frankl–Simon (1986) Structural Inclusion Lattice (`bfs86_taxonomy_lattice`):**
Collects every unconditional inclusion and exact identity among `P^{cc}`, `NP^{cc}`, `coNP^{cc}`,
`ZPP^{cc}`, `RP^{cc}`, `coRP^{cc}`, `BPP^{cc}`, `PP^{cc}`, `UPP^{cc}`, `Σ_k^{cc}`, `Π_k^{cc}`,
`PH^{cc}`, and `PSPACE^{cc}`:
1. Aho–Ullman–Yannakakis collapse `P^{cc} = NP^{cc} ∩ coNP^{cc}`;
2. Randomized chain `P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ∩ coRP^{cc} ⊆ BPP^{cc} ⊆ PP^{cc} ⊆ UPP^{cc}`;
3. One-sided randomized vs. nondeterminism: `RP^{cc} ⊆ NP^{cc}` and `coRP^{cc} ⊆ coNP^{cc}`;
4. Nondeterminism inside counting: `NP^{cc} ∪ coNP^{cc} ⊆ PP^{cc}`;
5. Alternating hierarchy: `Σ_0^{cc} = P^{cc}`, `Σ_1^{cc} = NP^{cc}`, `Π_1^{cc} = coNP^{cc}`,
   `Σ_2^{cc} = InSigma2cc`, `Π_2^{cc} = InPi2cc`, `NP^{cc} ⊆ Σ_2^{cc} ⊆ PH^{cc} ⊆ PSPACE^{cc}`,
   and `BPP^{cc} ⊆ PH^{cc}`. -/
theorem bfs86_taxonomy_lattice (F : CommFamily) :
    (InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (InPcc F → InZPPcc F) ∧
    (InZPPcc F → InRPcc F ∧ InCoRPcc F) ∧
    (InRPcc F → InBPPcc F) ∧
    (InCoRPcc F → InBPPcc F) ∧
    (InRPcc F → InNPcc F) ∧
    (InCoRPcc F → InCoNPcc F) ∧
    (InBPPcc F → InPPcc F) ∧
    (InPPcc F → InUPPcc F) ∧
    (InNPcc F → InPPcc F) ∧
    (InCoNPcc F → InPPcc F) ∧
    (InSigmaKcc 0 F ↔ InPcc F) ∧
    (InSigmaKcc 1 F ↔ InNPcc F) ∧
    (InPiKcc 1 F ↔ InCoNPcc F) ∧
    (InSigmaKcc 2 F ↔ InSigma2cc F) ∧
    (InPiKcc 2 F ↔ InPi2cc F) ∧
    (∀ k, InSigmaKcc k F → InSigmaKcc (k + 1) F) ∧
    (∀ k, InPiKcc k F → InSigmaKcc (k + 1) F) ∧
    (InNPcc F → InSigma2cc F) ∧
    (InSigma2cc F → InPHcc F) ∧
    (InBPPcc F → InPHcc F) ∧
    (InPHcc F → InPSPACEcc F) :=
  ⟨pcc_eq_npcc_inter_conpcc F,
   pcc_subset_zppcc,
   fun h => ⟨zppcc_subset_rpcc h, zppcc_subset_corpcc h⟩,
   rpcc_subset_bppcc,
   corpcc_subset_bppcc,
   rpcc_subset_npcc,
   corpcc_subset_conpcc,
   bppcc_subset_ppcc,
   ppcc_subset_uppcc,
   npcc_subset_ppcc,
   conpcc_subset_ppcc,
   inSigmaKcc_zero_iff_inPcc F,
   inSigmaKcc_one_iff_inNPcc F,
   inPiKcc_one_iff_inCoNPcc F,
   inSigmaKcc_two_iff_inSigma2cc F,
   inPiKcc_two_iff_inPi2cc F,
   fun _ h => inSigmaKcc_succ h,
   fun _ h => inPiKcc_subset_inSigmaKcc_succ h,
   npcc_subset_sigma2cc,
   fun h => inSigmaKcc_subset_inPHcc ((inSigmaKcc_two_iff_inSigma2cc F).mpr h),
   bppcc_subset_inPHcc,
   inPHcc_subset_inPSPACEcc⟩

end PNP.BFS86CommClassTaxonomyCore
