/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNSW98CellProbePredecessorTheorem

/-!
# Published-Bits Cell-Probe Direct-Sum Model & Predecessor Building Blocks (`PT06 §2.1–§2.2`)

This module formalizes the published-bits, a-priori-rejection cell-probe data structure model,
direct-sum (`⊕^k f`) and query-prefix (`f^{(h)}`) problem lifts, and the three core predecessor
building blocks (`Lemmas 2–4`) from Mihai Pătraşcu and Mikkel Thorup,
*"Time-Space Trade-Offs for Predecessor Search"* (*STOC 2006*, pp. 232–240,
`doi:10.1145/1132516.1132551`; full version `arXiv:cs/0603043v1`,
`doi:10.48550/arXiv.cs/0603043`):

1. **Published-Bits A-Priori-Rejection Cell-Probe Data Structures (`Section 1`):**
   - Defines `PubCellProbeDS` embedding `PNP.MNSW98AsymmetricCommCore.CellProbeDS` with
     `P` published bits inspected at preprocessing/query admission time, explicit a-priori
     rejection (`accept : Fin (2 ^ P) → Q → Bool`), and zero silent error on domain invariants
     (`SolvesWithProb`).
2. **Direct-Sum `⊕^k f` and Query-Prefix `f^{(h)}` Operators (`Section 2`):**
   - Defines `directSumFn`, `directSumDist`, `directSumValid`, together with the exact pushforward
     acceptance-probability invariance theorem (`acceptProb_directSum_pushDist`).
   - Defines `ValidPrefix`, `extendPrefix`, `LiftHDB`, `liftHFn`, `liftHDist`, `liftHValid`, and
     the exact marginal factorization of `liftHDist` (`margX_liftHDist`, `liftHDist_pos_valid`).
3. **Predecessor Reductions & Zero-Probe Impossibility (`Lemmas 2–4`, `Section 3`):**
   - **`pt06_lemma2_packChunks` (`Lemma 2`):** reduces `⊕^k P(n, ℓ)^{(h)}` to `⊕^k P(n, hℓ)`
     with identical `(s, w, t, P)` via `PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packChunks`.
   - **`pt06_lemma3_packBlock` (`Lemma 3`):** reduces `⊕^{k * 2^c} P(n, ℓ)` to
     `⊕^k P(2^c * n, c + ℓ)` with identical `(s, w, t, P)` via
     `PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packBlock`.
   - **`pt06_lemma4_zero_probe_lb` (`Lemma 4`):** proves that for `1 ≤ n` and
     `⌈log₂(n + 1)⌉ ≤ ℓ` (i.e. `n + 1 ≤ 2 ^ ℓ`), no `0`-probe solution for `⊕^k P(n, ℓ)`
     can achieve success probability `δ ∈ (0, 1]` using fewer than `δ * k` published bits,
     via `PNP.MNSW98RoundEliminationCore.entropy` and `entropy_le_log_card`.

## References

- Mihai Pătraşcu and Mikkel Thorup (2006), *Time-Space Trade-Offs for Predecessor Search*,
  *STOC 2006*, pp. 232–240, `doi:10.1145/1132516.1132551` (`arXiv:cs/0603043v1`).
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *J. Comput. System Sci.* **57**(1):37–49,
  `doi:10.1006/jcss.1998.1577`.
-/

set_option autoImplicit false

namespace PNP.PT06CellProbeDirectSumModelCore

open Finset Real
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem

/-! ## Section 1: Published-Bits A-Priori-Rejection Cell-Probe Data Structures -/

/-- Static cell-probe data structure augmented with `P` published bits and an a-priori query
admission/rejection predicate `accept`. On input `(d, q)`, preprocessing computes `p := pub d`
and table `table d : Fin s → Fin (2 ^ w)`; at query time the querier inspects `(p, q)` for free,
accepts iff `accept p q = true`, and otherwise rejects without probes. -/
structure PubCellProbeDS (Q D α : Type) (s w t P : Nat) where
  -- Published bits computed from the database `d : D` at preprocessing time.
  pub : D → Fin (2 ^ P)
  -- Memory table of `s` cells of `w` bits each.
  table : D → (Fin s → Fin (2 ^ w))
  -- A-priori acceptance predicate inspected before any cell probe.
  accept : Fin (2 ^ P) → Q → Bool
  -- Deterministic `t`-probe query decision tree selected by the published bits `p`.
  query : Fin (2 ^ P) → CellProbeQuery Q α s w t

/-- View a `PubCellProbeDS` at fixed published bits `p` as a standard
`PNP.MNSW98AsymmetricCommCore.CellProbeDS`. -/
def PubCellProbeDS.toCellProbeDS {Q D α : Type} {s w t P : Nat}
    (A : PubCellProbeDS Q D α s w t P) (p : Fin (2 ^ P)) : CellProbeDS Q D α s w t :=
  ⟨A.table, A.query p⟩

/-- Embed a standard deterministic `CellProbeDS` into `PubCellProbeDS` with `0` published bits and
universal acceptance. -/
def PubCellProbeDS.ofCellProbeDS {Q D α : Type} {s w t : Nat}
    (ds : CellProbeDS Q D α s w t) : PubCellProbeDS Q D α s w t 0 where
  pub := fun _ => ⟨0, Nat.two_pow_pos 0⟩
  table := ds.table
  accept := fun _ _ => true
  query := fun _ => ds.query

/-- Evaluate the underlying `CellProbeDS` of `A` on database `d` and query `q`. -/
def PubCellProbeDS.eval {Q D α : Type} {s w t P : Nat}
    (A : PubCellProbeDS Q D α s w t P) (d : D) (q : Q) : α :=
  (A.toCellProbeDS (A.pub d)).eval q d

/-- Map inputs of a `CellProbeQuery` along `gQ : Q' → Q`. -/
def mapCellProbeQuery {Q Q' α : Type} {s w : Nat} (gQ : Q' → Q) :
    ∀ {t : Nat}, CellProbeQuery Q α s w t → CellProbeQuery Q' α s w t
  | _, .answer out => .answer (fun q' => out (gQ q'))
  | _, .probe addr next => .probe (fun q' => addr (gQ q')) (fun v => mapCellProbeQuery gQ (next v))

/-- Evaluation law for `mapCellProbeQuery`. -/
theorem mapCellProbeQuery_eval {Q Q' α : Type} {s w : Nat} (gQ : Q' → Q) :
    ∀ {t : Nat} (qry : CellProbeQuery Q α s w t) (q' : Q') (mem : Fin s → Fin (2 ^ w)),
      (mapCellProbeQuery gQ qry).eval q' mem = qry.eval (gQ q') mem
  | _, .answer _, _, _ => rfl
  | _, .probe addr next, q', mem => mapCellProbeQuery_eval gQ (next (mem (addr (gQ q')))) q' mem

/-- Pull back a `PubCellProbeDS` along database and query maps `(gD, gQ)` preserving `(s, w, t, P)`. -/
def PubCellProbeDS.mapInputs {Q Q' D D' α : Type} {s w t P : Nat}
    (A : PubCellProbeDS Q D α s w t P) (gD : D' → D) (gQ : Q' → Q) :
    PubCellProbeDS Q' D' α s w t P where
  pub := fun d' => A.pub (gD d')
  table := fun d' => A.table (gD d')
  accept := fun p q' => A.accept p (gQ q')
  query := fun p => mapCellProbeQuery gQ (A.query p)

/-- Evaluation law for `PubCellProbeDS.mapInputs`. -/
theorem PubCellProbeDS.mapInputs_eval {Q Q' D D' α : Type} {s w t P : Nat}
    (A : PubCellProbeDS Q D α s w t P) (gD : D' → D) (gQ : Q' → Q) (d' : D') (q' : Q') :
    (A.mapInputs gD gQ).eval d' q' = A.eval (gD d') (gQ q') := by
  unfold PubCellProbeDS.eval PubCellProbeDS.toCellProbeDS CellProbeDS.eval PubCellProbeDS.mapInputs
  dsimp only
  exact mapCellProbeQuery_eval gQ (A.query (A.pub (gD d'))) q' (A.table (gD d'))

/-- Acceptance probability of `A : PubCellProbeDS` under joint distribution `𝒟 : D × Q → ℝ`. -/
noncomputable def PubCellProbeDS.acceptProb {Q D α : Type} [Fintype D] [Fintype Q]
    {s w t P : Nat} (A : PubCellProbeDS Q D α s w t P) (𝒟 : D × Q → ℝ) : ℝ :=
  ∑ dq : D × Q, 𝒟 dq * (if A.accept (A.pub dq.1) dq.2 then 1 else 0)

/-- Acceptance probability of `PubCellProbeDS.ofCellProbeDS ds` equals `1` on any distribution. -/
theorem PubCellProbeDS.acceptProb_ofCellProbeDS {Q D α : Type} [Fintype D] [Fintype Q]
    {s w t : Nat} (ds : CellProbeDS Q D α s w t) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    (PubCellProbeDS.ofCellProbeDS ds).acceptProb 𝒟 = 1 := by
  unfold PubCellProbeDS.acceptProb PubCellProbeDS.ofCellProbeDS
  simp [h𝒟.sum_eq_one]

/-- Predicate asserting that `A` solves `f : D → Q → α` on valid inputs `Valid` with zero silent
error whenever accepted, and achieves acceptance probability at least `δ` under `𝒟`. -/
def PubCellProbeDS.SolvesWithProb {Q D α : Type} [Fintype D] [Fintype Q]
    {s w t P : Nat} (A : PubCellProbeDS Q D α s w t P)
    (f : D → Q → α) (Valid : D → Q → Prop) (𝒟 : D × Q → ℝ) (δ : ℝ) : Prop :=
  (∀ d q, Valid d q → A.accept (A.pub d) q = true → A.eval d q = f d q) ∧
  δ ≤ A.acceptProb 𝒟

/-- Any `CellProbeDS` computing `f` yields a `PubCellProbeDS` with `0` published bits solving `f`
with acceptance probability `1` on any distribution `𝒟`. -/
theorem PubCellProbeDS.ofCellProbeDS_solves {Q D α : Type} [Fintype D] [Fintype Q]
    {s w t : Nat} (ds : CellProbeDS Q D α s w t) {f : D → Q → α}
    (hds : ds.ComputesFn (fun q d => f d q)) (Valid : D → Q → Prop)
    {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    (PubCellProbeDS.ofCellProbeDS ds).SolvesWithProb f Valid 𝒟 1 := by
  refine ⟨fun d q _ _ => hds q d, ?_⟩
  rw [PubCellProbeDS.acceptProb_ofCellProbeDS ds h𝒟]

/-! ## Section 2: Direct-Sum `⊕^k f` and Query-Prefix `f^{(h)}` Operators -/

/-- Direct-sum problem `⊕^k f` (`PT06 §2.1`): database is `(d_0, …, d_{k-1})`, query is `(i, q)`,
and output is `f (d_i) q`. -/
def directSumFn {D Q α : Type} (f : D → Q → α) (k : Nat) :
    (Fin k → D) → (Fin k × Q) → α :=
  fun ds iq => f (ds iq.1) iq.2

/-- Validity predicate lifted to `⊕^k`: all database components satisfy `ValidDB` and the
queried subproblem satisfies `Valid (ds iq.1) iq.2`. -/
def directSumValid {D Q : Type} (ValidDB : D → Prop) (Valid : D → Q → Prop) (k : Nat) :
    (Fin k → D) → (Fin k × Q) → Prop :=
  fun ds iq => (∀ j : Fin k, ValidDB (ds j)) ∧ Valid (ds iq.1) iq.2

/-- Direct-sum distribution `⊕^k 𝒟` (`PT06 §2.1`): each `d_j` is independent from `margX 𝒟`,
subproblem `i` is uniform on `Fin k`, and `q` is drawn from `condY 𝒟 (ds i)`. -/
noncomputable def directSumDist {D Q : Type} [Fintype D] [Fintype Q]
    (k : Nat) (𝒟 : D × Q → ℝ) : (Fin k → D) × (Fin k × Q) → ℝ :=
  fun dsiq =>
    prodDist (margX 𝒟) k dsiq.1 * ((1 : ℝ) / k) * condY 𝒟 (dsiq.1 dsiq.2.1) dsiq.2.2

/-- `directSumDist k 𝒟` is a valid probability distribution when `0 < k` and `IsDist 𝒟`. -/
theorem isDist_directSumDist {D Q : Type} [Fintype D] [Fintype Q]
    {k : Nat} (hk : 0 < k) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    IsDist (directSumDist k 𝒟) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun dsiq => mul_nonneg (mul_nonneg
      ((isDist_prodDist (isDist_margX h𝒟) k).nonneg dsiq.1) (by positivity))
      (condY_nonneg h𝒟 _ _), ?_⟩
  unfold directSumDist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (ds : Fin k → D) (i : Fin k),
      ∑ q : Q, prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) * condY 𝒟 (ds i) q =
        prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) := by
    intro ds i
    rw [← Finset.mul_sum]
    rcases ((isDist_margX h𝒟).nonneg (ds i)).eq_or_lt with hm0 | hmp
    · have hp0 : prodDist (margX 𝒟) k ds = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hm0.symm
      simp [hp0]
    · have hsum1 : ∑ q : Q, condY 𝒟 (ds i) q = 1 := by
        unfold condY
        simp only [hmp.ne', ↓reduceIte]
        rw [← Finset.sum_div]
        exact div_self hmp.ne'
      rw [hsum1, mul_one]
  simp_rw [hinner]
  have hsum_i : ∀ ds : Fin k → D,
      ∑ _i : Fin k, prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) = prodDist (margX 𝒟) k ds := by
    intro ds
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  simp_rw [hsum_i]
  exact (isDist_prodDist (isDist_margX h𝒟) k).sum_eq_one

/-- Every point in the support of `directSumDist k 𝒟` has positive `𝒟`-weight on its active pair
and positive `margX 𝒟`-weight on all coordinates. -/
theorem directSumDist_pos_support {D Q : Type} [Fintype D] [Fintype Q]
    {k : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    {ds : Fin k → D} {i : Fin k} {q : Q} (hpos : 0 < directSumDist k 𝒟 (ds, (i, q))) :
    0 < 𝒟 (ds i, q) ∧ ∀ j : Fin k, 0 < margX 𝒟 (ds j) := by
  unfold directSumDist at hpos
  have h1 : 0 < prodDist (margX 𝒟) k ds := by
    by_contra hle
    have h0 : prodDist (margX 𝒟) k ds = 0 :=
      le_antisymm (not_lt.mp hle) ((isDist_prodDist (isDist_margX h𝒟) k).nonneg ds)
    rw [h0, zero_mul, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have h2 : 0 < condY 𝒟 (ds i) q := by
    by_contra hle
    have h0 : condY 𝒟 (ds i) q = 0 :=
      le_antisymm (not_lt.mp hle) (condY_nonneg h𝒟 _ _)
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hj : ∀ j : Fin k, 0 < margX 𝒟 (ds j) := by
    intro j
    by_contra hle
    have h0 : margX 𝒟 (ds j) = 0 :=
      le_antisymm (not_lt.mp hle) ((isDist_margX h𝒟).nonneg (ds j))
    have hp0 : prodDist (margX 𝒟) k ds = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith
  have hdq : 0 < 𝒟 (ds i, q) := by
    rw [← margX_mul_condY h𝒟 (ds i) q]
    exact mul_pos (hj i) h2
  exact ⟨hdq, hj⟩

/-- Marginal of `directSumDist k 𝒟` on `Fin k → D` equals `prodDist (margX 𝒟) k`. -/
theorem margX_directSumDist {D Q : Type} [Fintype D] [Fintype Q]
    {k : Nat} (hk : 0 < k) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    margX (directSumDist k 𝒟) = prodDist (margX 𝒟) k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  funext ds
  unfold margX directSumDist
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k,
      ∑ q : Q, prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) * condY 𝒟 (ds i) q =
        prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) := by
    intro i
    rw [← Finset.mul_sum]
    rcases ((isDist_margX h𝒟).nonneg (ds i)).eq_or_lt with hm0 | hmp
    · have hp0 : prodDist (margX 𝒟) k ds = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hm0.symm
      simp [hp0]
    · have hsum1 : ∑ q : Q, condY 𝒟 (ds i) q = 1 := by
        unfold condY
        simp only [hmp.ne', ↓reduceIte]
        rw [← Finset.sum_div]
        exact div_self hmp.ne'
      rw [hsum1, mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkpos.ne']
  rfl

-- Pushforward of a `k`-fold product distribution along a coordinate map `g : D → D'`.
private theorem sum_prodDist_comp {D D' : Type} [Fintype D] [Fintype D'] [DecidableEq D']
    (μ : D → ℝ) (g : D → D') :
    ∀ (k : Nat) (H : (Fin k → D') → ℝ),
      ∑ p : Fin k → D, prodDist μ k p * H (fun j => g (p j)) =
        ∑ p' : Fin k → D', prodDist (pushDist g μ) k p' * H p'
  | 0, H => by
      let eD : (Fin 0 → D) ≃ Fin 1 :=
        { toFun := fun _ => 0, invFun := fun _ => Fin.elim0,
          left_inv := fun f => funext fun i => Fin.elim0 i, right_inv := fun i => Fin.ext (by omega) }
      let eD' : (Fin 0 → D') ≃ Fin 1 :=
        { toFun := fun _ => 0, invFun := fun _ => Fin.elim0,
          left_inv := fun f => funext fun i => Fin.elim0 i, right_inv := fun i => Fin.ext (by omega) }
      have h1 : ∑ p : Fin 0 → D, prodDist μ 0 p * H (fun j => g (p j)) = H Fin.elim0 := by
        rw [Fintype.sum_equiv eD _ (fun _ => H Fin.elim0) (fun p => by
          have hp : (fun j : Fin 0 => g (p j)) = Fin.elim0 := funext fun j => Fin.elim0 j
          simp [prodDist, hp])]
        simp
      have h2 : ∑ p' : Fin 0 → D', prodDist (pushDist g μ) 0 p' * H p' = H Fin.elim0 := by
        rw [Fintype.sum_equiv eD' _ (fun _ => H Fin.elim0) (fun p' => by
          have hp' : p' = Fin.elim0 := funext fun j => Fin.elim0 j
          simp [prodDist, hp'])]
        simp
      rw [h1, h2]
  | k + 1, H => by
      let eD : (Fin (k + 1) → D) ≃ D × (Fin k → D) :=
        { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cases p.1 p.2,
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      let eD' : (Fin (k + 1) → D') ≃ D' × (Fin k → D') :=
        { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cases p.1 p.2,
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      calc
        ∑ p : Fin (k + 1) → D, prodDist μ (k + 1) p * H (fun j => g (p j))
            = ∑ d : D, μ d * ∑ q : Fin k → D, prodDist μ k q * H (Fin.cases (g d) (fun j => g (q j))) := by
              rw [Fintype.sum_equiv eD _ (fun p =>
                μ p.1 * prodDist μ k p.2 * H (Fin.cases (g p.1) (fun j => g (p.2 j)))) (fun f => by
                  dsimp only [eD, prodDist]
                  rw [Fin.prod_univ_succ]
                  have hf : (fun j : Fin (k + 1) => g (f j)) =
                      Fin.cases (g (f 0)) (fun j => g (f j.succ)) := by
                    funext j; cases j using Fin.cases <;> rfl
                  rw [hf]; rfl)]
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro d _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _; ring
        _ = ∑ d : D, μ d * ∑ q' : Fin k → D', prodDist (pushDist g μ) k q' * H (Fin.cases (g d) q') := by
              apply Finset.sum_congr rfl; intro d _
              rw [sum_prodDist_comp μ g k (fun q' => H (Fin.cases (g d) q'))]
        _ = ∑ q' : Fin k → D', prodDist (pushDist g μ) k q' *
              ∑ d : D, μ d * H (Fin.cases (g d) q') := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro q' _
              apply Finset.sum_congr rfl; intro d _; ring
        _ = ∑ q' : Fin k → D', prodDist (pushDist g μ) k q' *
              ∑ d' : D', pushDist g μ d' * H (Fin.cases d' q') := by
              apply Finset.sum_congr rfl; intro q' _
              congr 1
              exact (sum_pushDist_mul g μ (fun d' => H (Fin.cases d' q'))).symm
        _ = ∑ p' : Fin (k + 1) → D', prodDist (pushDist g μ) (k + 1) p' * H p' := by
              rw [← Fintype.sum_equiv eD'.symm
                (fun p => prodDist (pushDist g μ) k p.2 * (pushDist g μ p.1 * H (Fin.cases p.1 p.2)))
                (fun p' => prodDist (pushDist g μ) (k + 1) p' * H p')
                (fun p => by
                  change prodDist (pushDist g μ) k p.2 * (pushDist g μ p.1 * H (Fin.cases p.1 p.2)) =
                    prodDist (pushDist g μ) (k + 1) (Fin.cases p.1 p.2) * H (Fin.cases p.1 p.2)
                  unfold prodDist
                  rw [Fin.prod_univ_succ]
                  simp only [Fin.cases_zero, Fin.cases_succ]
                  ring)]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro q' _
              rw [Finset.mul_sum]

-- Marginal of a pushforward distribution `(gD, gQ)` equals pushforward of the marginal.
private theorem margX_pushDist_pair {D Q D' Q' : Type} [Fintype D] [Fintype Q] [Fintype D'] [Fintype Q']
    [DecidableEq D'] [DecidableEq Q'] (gD : D → D') (gQ : Q → Q') (𝒟 : D × Q → ℝ) :
    margX (pushDist (fun dq : D × Q => (gD dq.1, gQ dq.2)) 𝒟) = pushDist gD (margX 𝒟) := by
  funext d'
  unfold margX pushDist
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_comm]
  have hterm : ∀ q : Q,
      (∑ q' : Q', if (gD d, gQ q) = (d', q') then 𝒟 (d, q) else 0) =
        if gD d = d' then 𝒟 (d, q) else 0 := by
    intro q
    by_cases hd : gD d = d'
    · subst hd
      have hite : ∀ q' : Q', (if (gD d, gQ q) = (gD d, q') then 𝒟 (d, q) else 0) =
          if gQ q = q' then 𝒟 (d, q) else 0 := fun q' => by
        by_cases hq : gQ q = q' <;> simp [hq]
      simp_rw [hite]
      simp
    · simp [hd]
  simp_rw [hterm]
  by_cases hd : gD d = d' <;> simp [hd]

/-- **Exact Pushforward Acceptance-Probability Invariance for `⊕^k`:**
Pulling back a `PubCellProbeDS` along `(gD, gQ)` on each coordinate preserves exact acceptance
probability between `⊕^k 𝒟` and `⊕^k (pushDist (gD, gQ) 𝒟)` without requiring injectivity. -/
theorem acceptProb_directSum_pushDist {D Q D' Q' α : Type}
    [Fintype D] [Fintype Q] [Fintype D'] [Fintype Q'] [DecidableEq D'] [DecidableEq Q']
    {k s w t P : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (gD : D → D') (gQ : Q → Q')
    (A : PubCellProbeDS (Fin k × Q') (Fin k → D') α s w t P) :
    (A.mapInputs (fun ds j => gD (ds j)) (fun iq => (iq.1, gQ iq.2))).acceptProb
        (directSumDist k 𝒟) =
      A.acceptProb (directSumDist k (pushDist (fun dq : D × Q => (gD dq.1, gQ dq.2)) 𝒟)) := by
  let gPair : D × Q → D' × Q' := fun dq => (gD dq.1, gQ dq.2)
  let 𝒟' := pushDist gPair 𝒟
  have h𝒟' : IsDist 𝒟' := isDist_pushDist gPair h𝒟
  let F : (Fin k → D') → Fin k → Q' → ℝ :=
    fun ds' i q' => if A.accept (A.pub ds') (i, q') then 1 else 0
  have hmarg : margX 𝒟' = pushDist gD (margX 𝒟) := margX_pushDist_pair gD gQ 𝒟
  have hL : (A.mapInputs (fun ds j => gD (ds j)) (fun iq => (iq.1, gQ iq.2))).acceptProb
      (directSumDist k 𝒟) =
      ((1 : ℝ) / k) * ∑ i : Fin k, ∑ ds : Fin k → D, prodDist (margX 𝒟) k ds *
        ∑ q : Q, condY 𝒟 (ds i) q * F (fun j => gD (ds j)) i (gQ q) := by
    unfold PubCellProbeDS.acceptProb PubCellProbeDS.mapInputs directSumDist
    dsimp only [F]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro ds _
    apply Finset.sum_congr rfl; intro q _; ring
  have hR : A.acceptProb (directSumDist k 𝒟') =
      ((1 : ℝ) / k) * ∑ i : Fin k, ∑ ds' : Fin k → D', prodDist (margX 𝒟') k ds' *
        ∑ q' : Q', condY 𝒟' (ds' i) q' * F ds' i q' := by
    unfold PubCellProbeDS.acceptProb directSumDist
    dsimp only [F]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro ds' _
    apply Finset.sum_congr rfl; intro q' _; ring
  rw [hL, hR]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  have hstep1 : ∑ ds : Fin k → D, prodDist (margX 𝒟) k ds *
      ∑ q : Q, condY 𝒟 (ds i) q * F (fun j => gD (ds j)) i (gQ q) =
      ∑ p : Fin k → D, prodDist (margX 𝒟) k p *
        ∑ dq : D × Q, 𝒟 dq * F (Function.update (fun j => gD (p j)) i (gD dq.1)) i (gQ dq.2) := by
    have hupd := sum_update_prodDist (isDist_margX h𝒟) i
      (fun z => ∑ q : Q, condY 𝒟 (z i) q * F (fun j => gD (z j)) i (gQ q))
    rw [← hupd]
    apply Finset.sum_congr rfl; intro p _
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    have hgf : (fun j => gD (Function.update p i d j)) =
        Function.update (fun j => gD (p j)) i (gD d) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hgf, Function.update_self, ← mul_assoc, margX_mul_condY h𝒟 d q]
  have hstep2 : ∀ p : Fin k → D,
      (∑ dq : D × Q, 𝒟 dq * F (Function.update (fun j => gD (p j)) i (gD dq.1)) i (gQ dq.2)) =
      ∑ dq' : D' × Q', 𝒟' dq' * F (Function.update (fun j => gD (p j)) i dq'.1) i dq'.2 := by
    intro p
    exact (sum_pushDist_mul gPair 𝒟 (fun dq' => F (Function.update (fun j => gD (p j)) i dq'.1) i dq'.2)).symm
  have hstep3 : ∑ p : Fin k → D, prodDist (margX 𝒟) k p *
      (∑ dq' : D' × Q', 𝒟' dq' * F (Function.update (fun j => gD (p j)) i dq'.1) i dq'.2) =
      ∑ p' : Fin k → D', prodDist (margX 𝒟') k p' *
        ∑ dq' : D' × Q', 𝒟' dq' * F (Function.update p' i dq'.1) i dq'.2 := by
    rw [hmarg]
    exact sum_prodDist_comp (margX 𝒟) gD k
      (fun p' => ∑ dq' : D' × Q', 𝒟' dq' * F (Function.update p' i dq'.1) i dq'.2)
  have hstep4 : ∑ p' : Fin k → D', prodDist (margX 𝒟') k p' *
      (∑ dq' : D' × Q', 𝒟' dq' * F (Function.update p' i dq'.1) i dq'.2) =
      ∑ ds' : Fin k → D', prodDist (margX 𝒟') k ds' *
        ∑ q' : Q', condY 𝒟' (ds' i) q' * F ds' i q' := by
    have hupd := sum_update_prodDist (isDist_margX h𝒟') i
      (fun z => ∑ q' : Q', condY 𝒟' (z i) q' * F z i q')
    rw [← hupd]
    apply Finset.sum_congr rfl; intro p' _
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro d' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q' _
    rw [Function.update_self, ← mul_assoc, margX_mul_condY h𝒟' d' q']
  rw [hstep1]
  simp_rw [hstep2]
  rw [hstep3, hstep4]

/-- Prefix validity predicate for `(r, pref)` in `f^{(h)}`: `pref j` is `some _` strictly before
`r` and `none` from `r` onward. -/
def ValidPrefix {Q : Type} {h : Nat} (r : Fin h) (pref : Fin h → Option Q) : Prop :=
  ∀ j : Fin h, if j.val < r.val then (pref j).isSome = true else pref j = none

/-- Decidable instance for `ValidPrefix`. -/
instance {Q : Type} {h : Nat} (r : Fin h) (pref : Fin h → Option Q) :
    Decidable (ValidPrefix r pref) :=
  inferInstanceAs (Decidable (∀ j : Fin h, if j.val < r.val then (pref j).isSome = true else pref j = none))

/-- Every `prefixOf r q` satisfies `ValidPrefix r`. -/
theorem validPrefix_prefixOf {Q : Type} {h : Nat} (r : Fin h) (q : Fin h → Q) :
    ValidPrefix r (prefixOf r q) := by
  intro j
  dsimp only [prefixOf]
  split_ifs <;> simp

/-- Extend `(r, pref)` with coordinate `q` at index `r` and suffix `suf` at indices `> r`. -/
def extendPrefix {Q : Type} {h : Nat} (r : Fin h) (pref : Fin h → Option Q)
    (q : Q) (suf : Fin h → Q) : Fin h → Q :=
  fun j => if j.val < r.val then (pref j).getD q else if j = r then q else suf j

/-- `extendPrefix r pref q suf` places `q` at coordinate `r`. -/
@[simp]
theorem extendPrefix_self {Q : Type} {h : Nat} (r : Fin h) (pref : Fin h → Option Q)
    (q : Q) (suf : Fin h → Q) :
    extendPrefix r pref q suf r = q := by
  simp [extendPrefix]

/-- For any `ValidPrefix r pref`, `prefixOf r (extendPrefix r pref q suf) = pref`. -/
theorem prefixOf_extendPrefix {Q : Type} {h : Nat} {r : Fin h} {pref : Fin h → Option Q}
    (hp : ValidPrefix r pref) (q : Q) (suf : Fin h → Q) :
    prefixOf r (extendPrefix r pref q suf) = pref := by
  funext j
  dsimp only [prefixOf, extendPrefix]
  have hj := hp j
  by_cases hlt : j.val < r.val
  · simp only [hlt, ↓reduceIte] at hj ⊢
    cases ho : pref j with
    | none => simp [ho] at hj
    | some val => rfl
  · simp only [hlt, ↓reduceIte] at hj ⊢
    exact hj.symm

/-- Any query `qs : Fin h → Q` recovers itself via `extendPrefix r (prefixOf r qs) (qs r) qs`. -/
theorem extendPrefix_prefixOf_self {Q : Type} {h : Nat} (r : Fin h) (qs : Fin h → Q) :
    extendPrefix r (prefixOf r qs) (qs r) qs = qs := by
  funext j
  dsimp only [extendPrefix, prefixOf]
  by_cases hlt : j.val < r.val
  · simp [hlt]
  · by_cases heq : j = r
    · subst heq; simp
    · simp [hlt, heq]

/-- Database type `LiftHDB D Q h` for the query-prefix problem `f^{(h)}` (`PT06 §2.1`):
holds `(d, r, pref)` where `d : D`, `r : Fin h`, and `pref : Fin h → Option Q`. -/
abbrev LiftHDB (D Q : Type) (h : Nat) : Type :=
  D × Fin h × (Fin h → Option Q)

/-- Target function `liftHFn f h` (`f^{(h)}`): evaluates `f d (qs r)`. -/
def liftHFn {D Q α : Type} (f : D → Q → α) (h : Nat) :
    LiftHDB D Q h → (Fin h → Q) → α :=
  fun drp qs => f drp.1 (qs drp.2.1)

/-- Database-side validity predicate for `f^{(h)}`: `d` satisfies `ValidDB` and `pref` is valid for `r`. -/
def liftHDBValid {D Q : Type} (ValidDB : D → Prop) (h : Nat) : LiftHDB D Q h → Prop :=
  fun drp => ValidDB drp.1 ∧ ValidPrefix drp.2.1 drp.2.2

/-- Query-side validity predicate for `f^{(h)}`: the prefix `pref` matches `prefixOf r qs`, and
`Valid d (qs r)` holds. -/
def liftHValid {D Q : Type} (Valid : D → Q → Prop) (h : Nat) :
    LiftHDB D Q h → (Fin h → Q) → Prop :=
  fun drp qs => drp.2.2 = prefixOf drp.2.1 qs ∧ Valid drp.1 (qs drp.2.1)

/-- Lifted joint distribution `𝒟^{(h)}` (`PT06 §2.1`):
`r` is uniform on `Fin h`, coordinates `j ≠ r` of `qs` are independent from `margY 𝒟`,
`(d, qs r)` is drawn from `𝒟`, and `pref = prefixOf r qs`. -/
noncomputable def liftHDist {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    (h : Nat) (𝒟 : D × Q → ℝ) : LiftHDB D Q h × (Fin h → Q) → ℝ :=
  fun drpqs =>
    if drpqs.1.2.2 = prefixOf drpqs.1.2.1 drpqs.2 then
      ((1 : ℝ) / h) * (∏ j : Fin h, if j = drpqs.1.2.1 then 1 else margY 𝒟 (drpqs.2 j)) *
        𝒟 (drpqs.1.1, drpqs.2 drpqs.1.2.1)
    else 0

/-- `liftHDist h 𝒟` is a valid probability distribution whenever `0 < h` and `IsDist 𝒟`. -/
theorem isDist_liftHDist {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {h : Nat} (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    IsDist (liftHDist h 𝒟) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  refine ⟨fun drpqs => ?_, ?_⟩
  · unfold liftHDist
    by_cases heq : drpqs.1.2.2 = prefixOf drpqs.1.2.1 drpqs.2
    · simp only [heq, ↓reduceIte]
      refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_))
        (h𝒟.nonneg _)
      split_ifs
      · exact zero_le_one
      · exact (isDist_margY h𝒟).nonneg _
    · simp only [heq, ↓reduceIte, le_rfl]
  · unfold liftHDist
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum_pref : ∀ (d : D) (r : Fin h) (qs : Fin h → Q),
        ∑ pref : Fin h → Option Q,
          (if pref = prefixOf r qs then
            ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) *
              𝒟 (d, qs r)
          else 0) =
        ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) * 𝒟 (d, qs r) := by
      intro d r qs
      rw [Finset.sum_ite_eq']
      simp
    calc
      ∑ d : D, ∑ r : Fin h, ∑ pref : Fin h → Option Q, ∑ qs : Fin h → Q,
          (if pref = prefixOf r qs then
            ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) *
              𝒟 (d, qs r)
          else 0)
          = ∑ d : D, ∑ r : Fin h, ∑ qs : Fin h → Q,
              ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) *
                𝒟 (d, qs r) := by
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro qs _
            exact hsum_pref d r qs
      _ = ∑ r : Fin h, ∑ qs : Fin h → Q,
              ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) *
                ∑ d : D, 𝒟 (d, qs r) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro qs _
            rw [← Finset.mul_sum]
      _ = ∑ r : Fin h, ((1 : ℝ) / h) * ∑ qs : Fin h → Q, prodDist (margY 𝒟) h qs := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro qs _
            have hmY : ∑ d : D, 𝒟 (d, qs r) = margY 𝒟 (qs r) := rfl
            rw [hmY]
            have hprod : (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) * margY 𝒟 (qs r) =
                prodDist (margY 𝒟) h qs := by
              unfold prodDist
              rw [← Finset.mul_prod_erase Finset.univ (fun j => margY 𝒟 (qs j)) (Finset.mem_univ r)]
              rw [mul_comm (margY 𝒟 (qs r)) _]
              congr 1
              rw [← Finset.mul_prod_erase Finset.univ
                (fun j => if j = r then (1 : ℝ) else margY 𝒟 (qs j)) (Finset.mem_univ r)]
              simp only [↓reduceIte, one_mul]
              apply Finset.prod_congr rfl; intro j hj
              simp [Finset.ne_of_mem_erase hj]
            rw [mul_assoc ((1 : ℝ) / h), hprod]
      _ = ∑ _r : Fin h, ((1 : ℝ) / h) := by
            apply Finset.sum_congr rfl; intro r _
            rw [(isDist_prodDist (isDist_margY h𝒟) h).sum_eq_one, mul_one]
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hhpos.ne']

/-- Every point in the support of `liftHDist h 𝒟` has `pref = prefixOf r qs` and `0 < 𝒟 (d, qs r)`. -/
theorem liftHDist_pos_support {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {h : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    {drp : LiftHDB D Q h} {qs : Fin h → Q} (hpos : 0 < liftHDist h 𝒟 (drp, qs)) :
    drp.2.2 = prefixOf drp.2.1 qs ∧ 0 < 𝒟 (drp.1, qs drp.2.1) := by
  unfold liftHDist at hpos
  by_cases heq : drp.2.2 = prefixOf drp.2.1 qs
  · simp only [heq, ↓reduceIte] at hpos
    refine ⟨heq, ?_⟩
    by_contra hle
    have h0 : 𝒟 (drp.1, qs drp.2.1) = 0 := le_antisymm (not_lt.mp hle) (h𝒟.nonneg _)
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · simp only [heq, ↓reduceIte] at hpos
    exact False.elim (lt_irrefl 0 hpos)

/-- Support validity preservation for `liftHDist`. -/
theorem liftHDist_pos_valid {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {h : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) {Valid : D → Q → Prop}
    (hValid : ∀ d q, 0 < 𝒟 (d, q) → Valid d q)
    {drp : LiftHDB D Q h} {qs : Fin h → Q} (hpos : 0 < liftHDist h 𝒟 (drp, qs)) :
    liftHValid Valid h drp qs :=
  let hsup := liftHDist_pos_support h𝒟 hpos
  ⟨hsup.1, hValid drp.1 (qs drp.2.1) hsup.2⟩

/-- Prefix weight `prefixWeight 𝒟 r pref := ∏_{j < r} margY 𝒟 (pref j)` when `ValidPrefix r pref`,
and `0` otherwise. -/
noncomputable def prefixWeight {D Q : Type} [Fintype D] [Fintype Q]
    (𝒟 : D × Q → ℝ) {h : Nat} (r : Fin h) (pref : Fin h → Option Q) : ℝ :=
  if ValidPrefix r pref then
    ∏ j : Fin h, if j.val < r.val then (pref j).elim 0 (margY 𝒟) else 1
  else 0

/-- `prefixWeight` is nonnegative for any distribution `𝒟`. -/
theorem prefixWeight_nonneg {D Q : Type} [Fintype D] [Fintype Q]
    {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) {h : Nat} (r : Fin h) (pref : Fin h → Option Q) :
    0 ≤ prefixWeight 𝒟 r pref := by
  unfold prefixWeight
  split_ifs
  · refine Finset.prod_nonneg fun j _ => ?_
    split_ifs
    · cases pref j with
      | none => exact le_rfl
      | some q => exact (isDist_margY h𝒟).nonneg q
    · exact zero_le_one
  · exact le_rfl

/-- `margX (liftHDist h 𝒟)` factors cleanly into `((1 / h) * prefixWeight 𝒟 r pref) * margX 𝒟 d`. -/
theorem margX_liftHDist {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {h : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) (d : D) (r : Fin h) (pref : Fin h → Option Q) :
    margX (liftHDist h 𝒟) (d, r, pref) = ((1 : ℝ) / h) * prefixWeight 𝒟 r pref * margX 𝒟 d := by
  unfold margX liftHDist prefixWeight
  by_cases hp : ValidPrefix r pref
  · simp only [hp, ↓reduceIte]
    have hfactor : ∀ qs : Fin h → Q,
        (if pref = prefixOf r qs then
          ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) * 𝒟 (d, qs r)
        else 0) =
        ((1 : ℝ) / h) * ∏ j : Fin h,
          (if j.val < r.val then (if pref j = some (qs j) then (pref j).elim 0 (margY 𝒟) else 0)
          else if j = r then 𝒟 (d, qs j)
          else margY 𝒟 (qs j)) := by
      intro qs
      by_cases hpeq : pref = prefixOf r qs
      · have hjlt : ∀ j : Fin h, j.val < r.val → pref j = some (qs j) := fun j hj => by
          rw [hpeq]; simp [prefixOf, hj]
        have hprod_eq : (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) * 𝒟 (d, qs r) =
            ∏ j : Fin h,
              (if j.val < r.val then (if pref j = some (qs j) then (pref j).elim 0 (margY 𝒟) else 0)
              else if j = r then 𝒟 (d, qs j)
              else margY 𝒟 (qs j)) := by
          have hr_eq : (∏ j : Fin h,
              (if j.val < r.val then (if pref j = some (qs j) then (pref j).elim 0 (margY 𝒟) else 0)
              else if j = r then 𝒟 (d, qs j)
              else margY 𝒟 (qs j))) =
              𝒟 (d, qs r) * ∏ j ∈ Finset.univ.erase r,
                (if j.val < r.val then (pref j).elim 0 (margY 𝒟) else margY 𝒟 (qs j)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
            have hr_lt : ¬ (r.val < r.val) := Nat.lt_irrefl _
            simp only [hr_lt, ↓reduceIte]
            congr 1
            apply Finset.prod_congr rfl; intro j hj
            have hne : j ≠ r := Finset.ne_of_mem_erase hj
            by_cases hlt : j.val < r.val
            · simp [hlt, hjlt j hlt]
            · simp [hlt, hne]
          rw [hr_eq, mul_comm (𝒟 (d, qs r)) _]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = r then (1 : ℝ) else margY 𝒟 (qs j))
            (Finset.mem_univ r)]
          simp only [↓reduceIte, one_mul]
          apply Finset.prod_congr rfl; intro j hj
          have hne : j ≠ r := Finset.ne_of_mem_erase hj
          by_cases hlt : j.val < r.val
          · simp [hne, hlt, hjlt j hlt]
          · simp [hne, hlt]
        split_ifs
        rw [mul_assoc ((1 : ℝ) / h), hprod_eq]
      · simp only [hpeq, ↓reduceIte]
        have hnot : ∃ j : Fin h, j.val < r.val ∧ pref j ≠ some (qs j) := by
          by_contra hall
          push Not at hall
          apply hpeq
          funext j
          dsimp only [prefixOf]
          by_cases hlt : j.val < r.val
          · simp only [hlt, ↓reduceIte]
            exact hall j hlt
          · have hj := hp j
            simp only [hlt, ↓reduceIte] at hj ⊢
            exact hj
        obtain ⟨j0, hj0_lt, hj0_ne⟩ := hnot
        symm
        rw [mul_eq_zero]
        right
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0_lt, hj0_ne])
    simp_rw [hfactor]
    let f : Fin h → Q → ℝ := fun j q =>
      if j.val < r.val then (if pref j = some q then (pref j).elim 0 (margY 𝒟) else 0)
      else if j = r then 𝒟 (d, q) else margY 𝒟 q
    have hps : (∑ qs : Fin h → Q, ∏ j : Fin h,
        if j.val < r.val then (if pref j = some (qs j) then (pref j).elim 0 (margY 𝒟) else 0)
        else if j = r then 𝒟 (d, qs j) else margY 𝒟 (qs j)) =
        ∏ j : Fin h, ∑ q : Q,
          (if j.val < r.val then (if pref j = some q then (pref j).elim 0 (margY 𝒟) else 0)
          else if j = r then 𝒟 (d, q) else margY 𝒟 q) :=
      (Fintype.prod_sum f).symm
    rw [← Finset.mul_sum, hps]
    have hprod_eval : (∏ j : Fin h, ∑ q : Q,
        (if j.val < r.val then (if pref j = some q then (pref j).elim 0 (margY 𝒟) else 0)
        else if j = r then 𝒟 (d, q)
        else margY 𝒟 q)) =
        (∏ j : Fin h, if j.val < r.val then (pref j).elim 0 (margY 𝒟) else 1) * margX 𝒟 d := by
      have hterm : ∀ j : Fin h, (∑ q : Q,
          (if j.val < r.val then (if pref j = some q then (pref j).elim 0 (margY 𝒟) else 0)
          else if j = r then 𝒟 (d, q)
          else margY 𝒟 q)) =
          if j.val < r.val then (pref j).elim 0 (margY 𝒟)
          else if j = r then margX 𝒟 d else 1 := by
        intro j
        by_cases hlt : j.val < r.val
        · simp only [hlt, ↓reduceIte]
          have hj := hp j
          simp only [hlt, ↓reduceIte] at hj
          cases ho : pref j with
          | none => simp [ho] at hj
          | some q0 =>
              have hite : ∀ q : Q, (if some q0 = some q then margY 𝒟 q0 else (0 : ℝ)) =
                  if q = q0 then margY 𝒟 q0 else 0 := fun q => by
                by_cases hq : q = q0
                · subst hq; simp
                · have hne : some q0 ≠ some q := fun h => hq (Option.some.inj h).symm
                  simp [hq, hne]
              simp only [Option.elim_some]
              simp_rw [hite]
              simp
        · by_cases heq : j = r
          · subst heq
            simp only [hlt, ↓reduceIte]
            rfl
          · simp only [hlt, heq, ↓reduceIte]
            exact (isDist_margY h𝒟).sum_eq_one
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hr_lt : ¬ (r.val < r.val) := Nat.lt_irrefl _
      simp only [hr_lt, ↓reduceIte]
      rw [mul_comm (margX 𝒟 d) _]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => if j.val < r.val then (pref j).elim 0 (margY 𝒟) else 1) (Finset.mem_univ r)]
      simp only [hr_lt, ↓reduceIte, one_mul]
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ r := Finset.ne_of_mem_erase hj
      split_ifs <;> simp
    rw [hprod_eval, mul_assoc]
    rfl
  · simp only [hp, ↓reduceIte, mul_zero, zero_mul]
    apply Finset.sum_eq_zero; intro qs _
    have hne : pref ≠ prefixOf r qs := fun h => hp (h ▸ validPrefix_prefixOf r qs)
    simp [hne]

/-- Conditional query law `condY (liftHDist h 𝒟) (d, r, pref) qs` whenever `0 < prefixWeight 𝒟 r pref`
and `0 < margX 𝒟 d`: equals `condY 𝒟 d (qs r) * ∏_{j > r} margY 𝒟 (qs j)` when `pref = prefixOf r qs`
and `0` otherwise. -/
theorem condY_liftHDist {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {h : Nat} (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    {d : D} {r : Fin h} {pref : Fin h → Option Q}
    (hpw : 0 < prefixWeight 𝒟 r pref) (hd : 0 < margX 𝒟 d) (qs : Fin h → Q) :
    condY (liftHDist h 𝒟) (d, r, pref) qs =
      if pref = prefixOf r qs then
        condY 𝒟 d (qs r) * (∏ j : Fin h, if r.val < j.val then margY 𝒟 (qs j) else 1)
      else 0 := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hm : margX (liftHDist h 𝒟) (d, r, pref) =
      ((1 : ℝ) / h) * prefixWeight 𝒟 r pref * margX 𝒟 d :=
    margX_liftHDist h𝒟 d r pref
  have hmpos : 0 < margX (liftHDist h 𝒟) (d, r, pref) := by
    rw [hm]
    exact mul_pos (mul_pos (by positivity) hpw) hd
  unfold condY
  simp only [hmpos.ne', ↓reduceIte]
  by_cases hpeq : pref = prefixOf r qs
  · simp only [hpeq, ↓reduceIte, hd.ne']
    have hvp : ValidPrefix r (prefixOf r qs) := validPrefix_prefixOf r qs
    have hpw_eq : prefixWeight 𝒟 r (prefixOf r qs) =
        ∏ j : Fin h, if j.val < r.val then margY 𝒟 (qs j) else 1 := by
      unfold prefixWeight
      simp only [hvp, ↓reduceIte]
      apply Finset.prod_congr rfl; intro j _
      by_cases hlt : j.val < r.val
      · simp [hlt, prefixOf]
      · simp [hlt]
    have htop : liftHDist h 𝒟 ((d, r, prefixOf r qs), qs) =
        (((1 : ℝ) / h) * prefixWeight 𝒟 r (prefixOf r qs) * margX 𝒟 d) *
          ((𝒟 (d, qs r) / margX 𝒟 d) * ∏ j : Fin h, if r.val < j.val then margY 𝒟 (qs j) else 1) := by
      unfold liftHDist
      simp only [↓reduceIte]
      rw [hpw_eq]
      have hsplit : (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) =
          (∏ j : Fin h, if j.val < r.val then margY 𝒟 (qs j) else 1) *
          (∏ j : Fin h, if r.val < j.val then margY 𝒟 (qs j) else 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rcases lt_trichotomy j.val r.val with hlt | heq | hgt
        · have hne : j ≠ r := fun h => by subst h; omega
          have hngt : ¬ (r.val < j.val) := by omega
          simp [hne, hlt, hngt]
        · have hjr : j = r := Fin.ext heq
          subst hjr
          simp
        · have hne : j ≠ r := fun h => by subst h; omega
          have hnlt : ¬ (j.val < r.val) := by omega
          simp [hne, hnlt, hgt]
      rw [hsplit]
      field_simp [hd.ne']
    subst hpeq
    have hm_ne : ((1 : ℝ) / h) * prefixWeight 𝒟 r (prefixOf r qs) * margX 𝒟 d ≠ 0 := by
      rw [← hm]; exact hmpos.ne'
    rw [htop, hm, mul_div_cancel_left₀ _ hm_ne]
  · simp only [hpeq, ↓reduceIte]
    unfold liftHDist
    simp [hpeq]

/-! ## Section 3: Predecessor Reductions (`Lemmas 2–3`) & Zero-Probe Impossibility (`Lemma 4`) -/

/-- Database invariant for colored predecessor search: all `n` keys are pairwise distinct. -/
def ValidColorDB {n ℓ : Nat} (S : ColorDB n ℓ) : Prop :=
  ∀ j1 j2 : Fin n, (S j1).1 = (S j2).1 → j1 = j2

/-- Every valid colored predecessor instance `(x, S)` has a valid database `ValidColorDB S`. -/
theorem validColorDB_of_validColorPred {n ℓ : Nat} {x : Fin (2 ^ ℓ)} {S : ColorDB n ℓ}
    (hv : ValidColorPred x S) : ValidColorDB S :=
  hv.1

/-- Colored predecessor validity invariant `colorPredValid n ℓ S x := ValidColorPred x S`. -/
def colorPredValid (n ℓ : Nat) : ColorDB n ℓ → Fin (2 ^ ℓ) → Prop :=
  fun S x => ValidColorPred x S

/-- Colored predecessor target function with database first: `colorPredDBFn n ℓ S x := colorPredFn n ℓ x S`. -/
def colorPredDBFn (n ℓ : Nat) : ColorDB n ℓ → Fin (2 ^ ℓ) → Bool :=
  fun S x => colorPredFn n ℓ x S

/-- **`Lemma 2` (`PT06 §2.2`, `pt06_lemma2_packChunks`):**
For `1 ≤ n, ℓ, h, k` and any distribution `𝒟` supported on `ValidColorPred`, there exists a
distribution `𝒟^{*(h)}` on `P(n, hℓ)` supported on `ValidColorPred` such that any solution to
`⊕^k P(n, hℓ)` with success probability `δ` over `⊕^k 𝒟^{*(h)}` yields a solution to
`⊕^k P(n, ℓ)^{(h)}` with success probability `δ` over `⊕^k 𝒟^{(h)}` and identical
`(s, w, t, P)`. Uses `PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packChunks`. -/
theorem pt06_lemma2_packChunks {n ℓ h k : Nat}
    (_hn : 1 ≤ n) (_hℓ : 1 ≤ ℓ) (hh : 1 ≤ h) (_hk : 1 ≤ k)
    {𝒟 : ColorDB n ℓ × Fin (2 ^ ℓ) → ℝ} (h𝒟 : IsDist 𝒟)
    (hValid : ∀ S x, 0 < 𝒟 (S, x) → ValidColorPred x S) :
    ∃ 𝒟star : ColorDB n (h * ℓ) × Fin (2 ^ (h * ℓ)) → ℝ,
      IsDist 𝒟star ∧
      (∀ S' x', 0 < 𝒟star (S', x') → ValidColorPred x' S') ∧
      ∀ {s w t P : Nat}
        (A : PubCellProbeDS (Fin k × Fin (2 ^ (h * ℓ))) (Fin k → ColorDB n (h * ℓ)) Bool s w t P)
        {δ : ℝ},
        A.SolvesWithProb (directSumFn (colorPredDBFn n (h * ℓ)) k)
          (directSumValid (@ValidColorDB n (h * ℓ)) (colorPredValid n (h * ℓ)) k)
          (directSumDist k 𝒟star) δ →
        ∃ B : PubCellProbeDS (Fin k × (Fin h → Fin (2 ^ ℓ)))
            (Fin k → LiftHDB (ColorDB n ℓ) (Fin (2 ^ ℓ)) h) Bool s w t P,
          B.SolvesWithProb (directSumFn (liftHFn (colorPredDBFn n ℓ) h) k)
            (directSumValid (liftHDBValid (@ValidColorDB n ℓ) h)
              (liftHValid (colorPredValid n ℓ) h) k)
            (directSumDist k (liftHDist h 𝒟)) δ := by
  let gD : LiftHDB (ColorDB n ℓ) (Fin (2 ^ ℓ)) h → ColorDB n (h * ℓ) :=
    fun drp => packAtChunkDB h ℓ n drp.2.1 drp.2.2 drp.1
  let gQ : (Fin h → Fin (2 ^ ℓ)) → Fin (2 ^ (h * ℓ)) := packChunks h ℓ
  let 𝒟star := pushDist (fun drp_qs => (gD drp_qs.1, gQ drp_qs.2)) (liftHDist h 𝒟)
  have hL : IsDist (liftHDist h 𝒟) := isDist_liftHDist hh h𝒟
  refine ⟨𝒟star, isDist_pushDist _ hL, fun S' x' hpos => ?_, fun {s w t P} A δ hA => ?_⟩
  · have hpre : ∃ drp_qs, (gD drp_qs.1, gQ drp_qs.2) = (S', x') ∧ 0 < liftHDist h 𝒟 drp_qs := by
      by_contra hnone
      push Not at hnone
      have h0 : 𝒟star (S', x') = 0 := by
        unfold 𝒟star pushDist
        apply Finset.sum_eq_zero; intro drp_qs _
        split_ifs with heq
        · exact le_antisymm (hnone drp_qs heq) (hL.nonneg _)
        · rfl
      linarith
    obtain ⟨⟨⟨S, r, pref⟩, xs⟩, heq, hpos'⟩ := hpre
    have hsup := liftHDist_pos_support h𝒟 hpos'
    have hpeq : pref = prefixOf r xs := hsup.1
    have hvc : ValidColorPred (xs r) S := hValid S (xs r) hsup.2
    have hS : S' = packAtChunkDB h ℓ n r pref S := (Prod.mk.inj heq).1.symm
    have hx : x' = packChunks h ℓ xs := (Prod.mk.inj heq).2.symm
    rw [hS, hx, hpeq]
    exact (colorPredFn_packChunks r xs S hvc).1
  · let B := A.mapInputs
        (fun (ds : Fin k → LiftHDB (ColorDB n ℓ) (Fin (2 ^ ℓ)) h) j => gD (ds j))
        (fun (iq : Fin k × (Fin h → Fin (2 ^ ℓ))) => (iq.1, gQ iq.2))
    refine ⟨B, fun ds iq hval hacc => ?_, ?_⟩
    · rcases hval with ⟨hdb, ⟨hpeq, hvc⟩⟩
      rcases h2 : (ds iq.1).2 with ⟨r, pref⟩
      let S := (ds iq.1).1
      have hpeq' : pref = prefixOf r iq.2 := by rw [h2] at hpeq; exact hpeq
      have hvc' : ValidColorPred (iq.2 r) S := by dsimp only [colorPredValid] at hvc; rw [h2] at hvc; exact hvc
      have hpack := colorPredFn_packChunks r iq.2 S hvc'
      have hvalidA : directSumValid (@ValidColorDB n (h * ℓ)) (colorPredValid n (h * ℓ)) k
          (fun j => gD (ds j)) (iq.1, gQ iq.2) := by
        refine ⟨fun j => ?_, ?_⟩
        · have hj := hdb j
          rcases hj with ⟨hjDB, hjPref⟩
          -- `packAtChunkDB` is strictly monotone on distinct keys even without a bound on `x`!
          intro k1 k2 heq_k
          by_contra hne
          have hkne : ((ds j).1 k1).1 ≠ ((ds j).1 k2).1 := fun h => hne (hjDB k1 k2 h)
          rcases lt_or_gt_of_ne (fun h => hkne (Fin.ext h)) with hlt | hgt
          · have := packAtChunk_strictMono h ℓ (ds j).2.1 (ds j).2.2 hlt
            dsimp only [gD, packAtChunkDB] at heq_k
            rw [heq_k] at this
            exact lt_irrefl _ this
          · have := packAtChunk_strictMono h ℓ (ds j).2.1 (ds j).2.2 hgt
            dsimp only [gD, packAtChunkDB] at heq_k
            rw [heq_k] at this
            exact lt_irrefl _ this
        · dsimp only [colorPredValid, gD, gQ, packAtChunkDB]
          rw [h2, hpeq']
          exact hpack.1
      have heval : B.eval ds iq = A.eval (fun j => gD (ds j)) (iq.1, gQ iq.2) :=
        PubCellProbeDS.mapInputs_eval A (fun ds j => gD (ds j)) (fun iq => (iq.1, gQ iq.2)) ds iq
      rw [heval, hA.1 _ _ hvalidA hacc]
      dsimp only [directSumFn, colorPredDBFn, liftHFn, gD, gQ, packAtChunkDB]
      rw [h2, hpeq']
      exact hpack.2
    · have hA2 := hA.2
      dsimp only [𝒟star] at hA2
      rw [← acceptProb_directSum_pushDist hL gD gQ A] at hA2
      exact hA2

-- Unflatten `Fin (k * 2^c) → D` into `Fin k → Fin (2^c) → D` via `finProdFinEquiv`, preserving
-- exact `directSumDist`.
private theorem acceptProb_directSum_flatten {D Q α : Type} [Fintype D] [Fintype Q]
    {k c s w t P : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin (2 ^ c) × Q)) (Fin k → Fin (2 ^ c) → D) α s w t P) :
    (A.mapInputs
        (fun (ds : Fin (k * 2 ^ c) → D) i j => ds (finProdFinEquiv (i, j)))
        (fun iq => let p := finProdFinEquiv.symm iq.1; (p.1, (p.2, iq.2)))).acceptProb
        (directSumDist (k * 2 ^ c) 𝒟) =
      A.acceptProb (directSumDist k (directSumDist (2 ^ c) 𝒟)) := by
  let e := finProdFinEquiv (m := k) (n := 2 ^ c)
  let unflat : (Fin (k * 2 ^ c) → D) ≃ (Fin k → Fin (2 ^ c) → D) :=
    { toFun := fun ds i j => ds (e (i, j))
      invFun := fun Ss idx => let p := e.symm idx; Ss p.1 p.2
      left_inv := fun ds => by funext idx; simp [e.apply_symm_apply idx]
      right_inv := fun Ss => by funext i j; simp [e.symm_apply_apply (i, j)] }
  let qEquiv : (Fin (k * 2 ^ c) × Q) ≃ (Fin k × (Fin (2 ^ c) × Q)) :=
    { toFun := fun iq => let p := e.symm iq.1; (p.1, (p.2, iq.2))
      invFun := fun ijq => (e (ijq.1, ijq.2.1), ijq.2.2)
      left_inv := fun iq => by ext <;> simp [e.apply_symm_apply]
      right_inv := fun ijq => by ext <;> simp [e.symm_apply_apply] }
  let pairEquiv : ((Fin (k * 2 ^ c) → D) × (Fin (k * 2 ^ c) × Q)) ≃
      ((Fin k → Fin (2 ^ c) → D) × (Fin k × (Fin (2 ^ c) × Q))) :=
    Equiv.prodCongr unflat qEquiv
  have hmargAll : margX (directSumDist (2 ^ c) 𝒟) = prodDist (margX 𝒟) (2 ^ c) :=
    margX_directSumDist (Nat.two_pow_pos c) h𝒟
  have hprod_eq : ∀ ds : Fin (k * 2 ^ c) → D,
      prodDist (margX (directSumDist (2 ^ c) 𝒟)) k (unflat ds) =
        prodDist (margX 𝒟) (k * 2 ^ c) ds := by
    intro ds
    rw [hmargAll]
    unfold prodDist unflat
    dsimp only
    have h1 : (∏ ij : Fin k × Fin (2 ^ c), margX 𝒟 (ds (e ij))) =
        ∏ idx : Fin (k * 2 ^ c), margX 𝒟 (ds idx) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    have h2 : (∏ i : Fin k, ∏ j : Fin (2 ^ c), margX 𝒟 (ds (e (i, j)))) =
        ∏ ij : Fin k × Fin (2 ^ c), margX 𝒟 (ds (e ij)) :=
      (Fintype.prod_prod_type (fun ij : Fin k × Fin (2 ^ c) => margX 𝒟 (ds (e ij)))).symm
    exact h2.trans h1
  have hwt_eq : ∀ dsiq : (Fin (k * 2 ^ c) → D) × (Fin (k * 2 ^ c) × Q),
      directSumDist (k * 2 ^ c) 𝒟 dsiq =
        directSumDist k (directSumDist (2 ^ c) 𝒟) (pairEquiv dsiq) := by
    rintro ⟨ds, ⟨idx, q⟩⟩
    dsimp only [pairEquiv, Equiv.prodCongr_apply, qEquiv, Equiv.coe_fn_mk]
    let i := (e.symm idx).1
    let j := (e.symm idx).2
    change directSumDist (k * 2 ^ c) 𝒟 (ds, (idx, q)) =
      directSumDist k (directSumDist (2 ^ c) 𝒟) (unflat ds, (i, (j, q)))
    have hidx : e (i, j) = idx := e.apply_symm_apply idx
    by_cases hzero : ∃ idx0 : Fin (k * 2 ^ c), margX 𝒟 (ds idx0) = 0
    · obtain ⟨idx0, hidx0⟩ := hzero
      have hp0 : prodDist (margX 𝒟) (k * 2 ^ c) ds = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx0) hidx0
      have hp1 : prodDist (margX (directSumDist (2 ^ c) 𝒟)) k (unflat ds) = 0 := by
        rw [hprod_eq, hp0]
      dsimp only [directSumDist]
      rw [hp0, hp1]
      simp
    · push Not at hzero
      have hsub_ne : prodDist (margX 𝒟) (2 ^ c) (unflat ds i) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j0 _ => ?_
        exact hzero (e (i, j0))
      dsimp only [directSumDist]
      rw [hprod_eq]
      have hcond_eq : condY (directSumDist (2 ^ c) 𝒟) (unflat ds i) (j, q) =
          ((1 : ℝ) / (2 ^ c : Nat)) * condY 𝒟 (ds idx) q := by
        have hdsij : unflat ds i j = ds idx := by
          change ds (e (i, j)) = ds idx
          rw [hidx]
        unfold condY
        simp only [hmargAll, hsub_ne, ↓reduceIte]
        change (prodDist (margX 𝒟) (2 ^ c) (unflat ds i) * ((1 : ℝ) / (2 ^ c : Nat)) *
          (if margX 𝒟 (unflat ds i j) = 0 then 0 else 𝒟 (unflat ds i j, q) / margX 𝒟 (unflat ds i j))) /
          prodDist (margX 𝒟) (2 ^ c) (unflat ds i) =
          ((1 : ℝ) / (2 ^ c : Nat)) * (if margX 𝒟 (ds idx) = 0 then 0 else 𝒟 (ds idx, q) / margX 𝒟 (ds idx))
        rw [hdsij]
        simp only [hzero idx, ↓reduceIte]
        rw [mul_assoc (prodDist (margX 𝒟) (2 ^ c) (unflat ds i)),
          mul_div_cancel_left₀ _ hsub_ne]
      rw [hcond_eq]
      have hmul_k : ((k * 2 ^ c : Nat) : ℝ) = (k : ℝ) * ((2 ^ c : Nat) : ℝ) := by push_cast; ring
      rw [hmul_k]
      ring
  unfold PubCellProbeDS.acceptProb PubCellProbeDS.mapInputs
  dsimp only [unflat, qEquiv, e, Equiv.coe_fn_mk]
  rw [← Fintype.sum_equiv pairEquiv
    (fun dsiq => directSumDist (k * 2 ^ c) 𝒟 dsiq *
      (if A.accept (A.pub (unflat dsiq.1)) (qEquiv dsiq.2) = true then 1 else 0))
    (fun dsiq' => directSumDist k (directSumDist (2 ^ c) 𝒟) dsiq' *
      (if A.accept (A.pub dsiq'.1) dsiq'.2 = true then 1 else 0))
    (fun dsiq => by rw [hwt_eq dsiq]; rfl)]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- **`Lemma 3` (`PT06 §2.2`, `pt06_lemma3_packBlock`):**
For `1 ≤ n, ℓ, k` and any `c : Nat` (setting `t = 2 ^ c`), given any distribution `𝒟` supported
on `ValidColorPred`, there exists a distribution `𝒟^{*(2^c)}` on `P(2^c * n, c + ℓ)` supported
on `ValidColorPred` such that any solution to `⊕^k P(2^c * n, c + ℓ)` with success probability
`δ` over `⊕^k 𝒟^{*(2^c)}` yields a solution to `⊕^{k * 2^c} P(n, ℓ)` with success probability `δ`
over `⊕^{k * 2^c} 𝒟` and identical `(s, w, t, P)`.
Uses `PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packBlock`. -/
theorem pt06_lemma3_packBlock {n ℓ c k : Nat}
    (_hn : 1 ≤ n) (_hℓ : 1 ≤ ℓ) (_hk : 1 ≤ k)
    {𝒟 : ColorDB n ℓ × Fin (2 ^ ℓ) → ℝ} (h𝒟 : IsDist 𝒟)
    (hValid : ∀ S x, 0 < 𝒟 (S, x) → ValidColorPred x S) :
    ∃ 𝒟star : ColorDB (2 ^ c * n) (c + ℓ) × Fin (2 ^ (c + ℓ)) → ℝ,
      IsDist 𝒟star ∧
      (∀ S' x', 0 < 𝒟star (S', x') → ValidColorPred x' S') ∧
      ∀ {s w t P : Nat}
        (A : PubCellProbeDS (Fin k × Fin (2 ^ (c + ℓ)))
          (Fin k → ColorDB (2 ^ c * n) (c + ℓ)) Bool s w t P) {δ : ℝ},
        A.SolvesWithProb (directSumFn (colorPredDBFn (2 ^ c * n) (c + ℓ)) k)
          (directSumValid (@ValidColorDB (2 ^ c * n) (c + ℓ))
            (colorPredValid (2 ^ c * n) (c + ℓ)) k)
          (directSumDist k 𝒟star) δ →
        ∃ B : PubCellProbeDS (Fin (k * 2 ^ c) × Fin (2 ^ ℓ))
            (Fin (k * 2 ^ c) → ColorDB n ℓ) Bool s w t P,
          B.SolvesWithProb (directSumFn (colorPredDBFn n ℓ) (k * 2 ^ c))
            (directSumValid (@ValidColorDB n ℓ) (colorPredValid n ℓ) (k * 2 ^ c))
            (directSumDist (k * 2 ^ c) 𝒟) δ := by
  let gD : (Fin (2 ^ c) → ColorDB n ℓ) → ColorDB (2 ^ c * n) (c + ℓ) := packBlockDB c ℓ n
  let gQ : Fin (2 ^ c) × Fin (2 ^ ℓ) → Fin (2 ^ (c + ℓ)) := fun rx => packBlockQuery c ℓ rx.1 rx.2
  let 𝒟inner := directSumDist (2 ^ c) 𝒟
  have h𝒟inner : IsDist 𝒟inner := isDist_directSumDist (Nat.two_pow_pos c) h𝒟
  let 𝒟star := pushDist (fun Ss_rx => (gD Ss_rx.1, gQ Ss_rx.2)) 𝒟inner
  refine ⟨𝒟star, isDist_pushDist _ h𝒟inner, fun S' x' hpos => ?_, fun {s w t P} A δ hA => ?_⟩
  · have hpre : ∃ Ss_rx, (gD Ss_rx.1, gQ Ss_rx.2) = (S', x') ∧ 0 < 𝒟inner Ss_rx := by
      by_contra hnone
      push Not at hnone
      have h0 : 𝒟star (S', x') = 0 := by
        unfold 𝒟star pushDist
        apply Finset.sum_eq_zero; intro Ss_rx _
        split_ifs with heq
        · exact le_antisymm (hnone Ss_rx heq) (h𝒟inner.nonneg _)
        · rfl
      linarith
    obtain ⟨⟨Ss, ⟨r, x⟩⟩, heq, hpos'⟩ := hpre
    have hsup := directSumDist_pos_support h𝒟 hpos'
    have hvalidAll : ∀ j : Fin (2 ^ c), ∀ r1 r2 : Fin n, (Ss j r1).1 = (Ss j r2).1 → r1 = r2 := by
      intro j
      have hmj : 0 < margX 𝒟 (Ss j) := hsup.2 j
      have hex : ∃ x0 : Fin (2 ^ ℓ), 0 < 𝒟 (Ss j, x0) := by
        by_contra hnone
        push Not at hnone
        have h0 : margX 𝒟 (Ss j) = 0 := by
          unfold margX
          apply Finset.sum_eq_zero; intro x0 _
          have hnot : ¬ (0 < 𝒟 (Ss j, x0)) := not_lt.mpr (hnone x0)
          exact le_antisymm (not_lt.mp hnot) (h𝒟.nonneg _)
        linarith
      obtain ⟨x0, hx0⟩ := hex
      exact (hValid (Ss j) x0 hx0).1
    have hvi : ValidColorPred x (Ss r) := hValid (Ss r) x hsup.1
    have hS : S' = packBlockDB c ℓ n Ss := (Prod.mk.inj heq).1.symm
    have hx : x' = packBlockQuery c ℓ r x := (Prod.mk.inj heq).2.symm
    rw [hS, hx]
    exact (colorPredFn_packBlock r x Ss hvalidAll hvi).1
  · let e := finProdFinEquiv (m := k) (n := 2 ^ c)
    let unflat : (Fin (k * 2 ^ c) → ColorDB n ℓ) → (Fin k → Fin (2 ^ c) → ColorDB n ℓ) :=
      fun ds i j => ds (e (i, j))
    let qMap : Fin (k * 2 ^ c) × Fin (2 ^ ℓ) → Fin k × (Fin (2 ^ c) × Fin (2 ^ ℓ)) :=
      fun iq => let p := e.symm iq.1; (p.1, (p.2, iq.2))
    let A1 := A.mapInputs
      (fun (Ss : Fin k → Fin (2 ^ c) → ColorDB n ℓ) i => gD (Ss i))
      (fun (ijq : Fin k × (Fin (2 ^ c) × Fin (2 ^ ℓ))) => (ijq.1, gQ ijq.2))
    let B := A1.mapInputs unflat qMap
    refine ⟨B, fun ds iq hval hacc => ?_, ?_⟩
    · rcases hval with ⟨hdb, hvc⟩
      let i := (e.symm iq.1).1
      let j := (e.symm iq.1).2
      have hij : e (i, j) = iq.1 := e.apply_symm_apply iq.1
      have hvalidAll : ∀ m : Fin (2 ^ c), ∀ r1 r2 : Fin n,
          (unflat ds i m r1).1 = (unflat ds i m r2).1 → r1 = r2 := fun m => hdb (e (i, m))
      have hvi : ValidColorPred iq.2 (unflat ds i j) := by
        dsimp only [unflat]; rw [hij]; exact hvc
      have hpack := colorPredFn_packBlock j iq.2 (unflat ds i) hvalidAll hvi
      have hvalidA : directSumValid (@ValidColorDB (2 ^ c * n) (c + ℓ))
          (colorPredValid (2 ^ c * n) (c + ℓ)) k
          (fun u => gD (unflat ds u)) (i, gQ (j, iq.2)) := by
        refine ⟨fun u => ?_, ?_⟩
        · -- `packBlockDB` preserves pairwise distinct keys on every coordinate `u`.
          have hAllU : ∀ m : Fin (2 ^ c), ∀ r1 r2 : Fin n,
              (unflat ds u m r1).1 = (unflat ds u m r2).1 → r1 = r2 := fun m => hdb (e (u, m))
          intro idx1 idx2 heq
          dsimp only [gD, packBlockDB, packBlockQuery] at heq
          have hvalEq := congrArg Fin.val heq
          dsimp only at hvalEq
          let p1 := finProdFinEquiv.symm idx1
          let p2 := finProdFinEquiv.symm idx2
          have hu1 : (unflat ds u p1.1 p1.2).1.val < 2 ^ ℓ := (unflat ds u p1.1 p1.2).1.isLt
          have hu2 : (unflat ds u p2.1 p2.2).1.val < 2 ^ ℓ := (unflat ds u p2.1 p2.2).1.isLt
          change p1.1.val * 2 ^ ℓ + (unflat ds u p1.1 p1.2).1.val =
            p2.1.val * 2 ^ ℓ + (unflat ds u p2.1 p2.2).1.val at hvalEq
          have hp1eq : p1.1.val = p2.1.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 : (p1.1.val + 1) * 2 ^ ℓ ≤ p2.1.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hlt
              have h2 : p1.1.val * 2 ^ ℓ + 2 ^ ℓ = (p1.1.val + 1) * 2 ^ ℓ := by ring
              linarith
            · have h1 : (p2.1.val + 1) * 2 ^ ℓ ≤ p1.1.val * 2 ^ ℓ := Nat.mul_le_mul_right _ hgt
              have h2 : p2.1.val * 2 ^ ℓ + 2 ^ ℓ = (p2.1.val + 1) * 2 ^ ℓ := by ring
              linarith
          have hp1fst : p1.1 = p2.1 := Fin.ext hp1eq
          have hkVal : (unflat ds u p1.1 p1.2).1.val = (unflat ds u p2.1 p2.2).1.val := by
            rw [hp1eq] at hvalEq; exact Nat.add_left_cancel hvalEq
          have hp1snd : p1.2 = p2.2 := by
            apply hAllU p2.1
            rw [hp1fst] at hkVal
            exact Fin.ext hkVal
          exact finProdFinEquiv.symm.injective (Prod.ext hp1fst hp1snd)
        · exact hpack.1
      have heval : B.eval ds iq = A.eval (fun u => gD (unflat ds u)) (i, gQ (j, iq.2)) := by
        rw [PubCellProbeDS.mapInputs_eval, PubCellProbeDS.mapInputs_eval]
      have haccA : A.accept (A.pub (fun u => gD (unflat ds u))) (i, gQ (j, iq.2)) = true := hacc
      rw [heval, hA.1 _ _ hvalidA haccA]
      dsimp only [directSumFn, colorPredDBFn, gD, gQ]
      rw [hpack.2]
      dsimp only [unflat]; rw [hij]
    · rw [acceptProb_directSum_flatten h𝒟 A1]
      dsimp only [A1]
      rw [acceptProb_directSum_pushDist h𝒟inner gD gQ A]
      exact hA.2

/-- Base-case equivalence for Eq. `(3)` (`[PT06-E4]`): `⌈log₂(n + 1)⌉ ≤ ℓ ↔ n + 1 ≤ 2 ^ ℓ`. -/
theorem clog_succ_le_iff_le_pow (n ℓ : Nat) : Nat.clog 2 (n + 1) ≤ ℓ ↔ n + 1 ≤ 2 ^ ℓ :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

/-- Hard database `lemma4HardDB n ℓ hℓ b`: keys are `0, 1, …, n - 1`, with color `b` on `n - 1`
and `false` on all smaller keys. -/
def lemma4HardDB (n ℓ : Nat) (hℓ : n + 1 ≤ 2 ^ ℓ) (b : Bool) : ColorDB n ℓ :=
  fun j => (⟨j.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt j.isLt) hℓ⟩,
    if j.val + 1 = n then b else false)

/-- Hard query `lemma4HardQuery n ℓ hℓ := ⟨n, hℓ⟩`. -/
def lemma4HardQuery (n ℓ : Nat) (hℓ : n + 1 ≤ 2 ^ ℓ) : Fin (2 ^ ℓ) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hℓ⟩

/-- `lemma4HardDB n ℓ hℓ` satisfies `ValidColorPred` against `lemma4HardQuery` and maps `b ↦ b`. -/
theorem lemma4HardDB_valid_and_eval {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : n + 1 ≤ 2 ^ ℓ) (b : Bool) :
    ValidColorPred (lemma4HardQuery n ℓ hℓ) (lemma4HardDB n ℓ hℓ b) ∧
    colorPredFn n ℓ (lemma4HardQuery n ℓ hℓ) (lemma4HardDB n ℓ hℓ b) = b := by
  have hv : ValidColorPred (lemma4HardQuery n ℓ hℓ) (lemma4HardDB n ℓ hℓ b) := by
    refine ⟨fun j1 j2 heq => Fin.ext (by
      have h1 := congrArg Fin.val heq
      dsimp only [lemma4HardDB] at h1
      exact h1), ⟨⟨n - 1, by omega⟩, ?_⟩⟩
    dsimp only [lemma4HardDB, lemma4HardQuery]
    omega
  refine ⟨hv, ?_⟩
  let jStar : Fin n := ⟨n - 1, by omega⟩
  have hle : (lemma4HardDB n ℓ hℓ b jStar).1.val ≤ (lemma4HardQuery n ℓ hℓ).val := by
    dsimp only [lemma4HardDB, lemma4HardQuery, jStar]; omega
  have hmax : ∀ j : Fin n, (lemma4HardDB n ℓ hℓ b j).1.val ≤ (lemma4HardQuery n ℓ hℓ).val →
      (lemma4HardDB n ℓ hℓ b j).1.val ≤ (lemma4HardDB n ℓ hℓ b jStar).1.val := by
    intro j _; dsimp only [lemma4HardDB, jStar]; omega
  rw [colorPredFn_eq_of_valid hv jStar hle hmax]
  dsimp only [lemma4HardDB, jStar]
  simp [show n - 1 + 1 = n by omega]

/-- Hard distribution for `Lemma 4` (`PT06 §2.2`): query is fixed at `n`, keys are `0..n-1`, and
the color of `n - 1` is uniform over `{false, true}`. -/
noncomputable def lemma4HardDist (n ℓ : Nat) (hℓ : n + 1 ≤ 2 ^ ℓ) :
    ColorDB n ℓ × Fin (2 ^ ℓ) → ℝ :=
  fun Sx =>
    if Sx.2 = lemma4HardQuery n ℓ hℓ then
      if Sx.1 = lemma4HardDB n ℓ hℓ false then (1 / 2 : ℝ)
      else if Sx.1 = lemma4HardDB n ℓ hℓ true then (1 / 2 : ℝ)
      else 0
    else 0

-- Distinctness of `lemma4HardDB false` and `lemma4HardDB true`.
private theorem lemma4HardDB_false_ne_true {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : n + 1 ≤ 2 ^ ℓ) :
    lemma4HardDB n ℓ hℓ false ≠ lemma4HardDB n ℓ hℓ true := by
  intro heq
  have h1 := congrFun heq ⟨n - 1, by omega⟩
  dsimp only [lemma4HardDB] at h1
  have hn1 : n - 1 + 1 = n := by omega
  simp [hn1] at h1

/-- `lemma4HardDist` is a probability distribution supported on `ValidColorPred`. -/
theorem isDist_and_valid_lemma4HardDist {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : n + 1 ≤ 2 ^ ℓ) :
    IsDist (lemma4HardDist n ℓ hℓ) ∧
    ∀ S x, 0 < lemma4HardDist n ℓ hℓ (S, x) → ValidColorPred x S := by
  have hne := lemma4HardDB_false_ne_true hn hℓ
  refine ⟨⟨fun Sx => by unfold lemma4HardDist; split_ifs <;> norm_num, ?_⟩, fun S x hpos => ?_⟩
  · unfold lemma4HardDist
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hq : ∀ x : Fin (2 ^ ℓ), (∑ S : ColorDB n ℓ,
        if x = lemma4HardQuery n ℓ hℓ then
          if S = lemma4HardDB n ℓ hℓ false then (1 / 2 : ℝ)
          else if S = lemma4HardDB n ℓ hℓ true then (1 / 2 : ℝ) else 0
        else 0) = if x = lemma4HardQuery n ℓ hℓ then 1 else 0 := by
      intro x
      by_cases hx : x = lemma4HardQuery n ℓ hℓ
      · subst hx
        simp only [↓reduceIte]
        have hsplit : ∀ S : ColorDB n ℓ,
            (if S = lemma4HardDB n ℓ hℓ false then (1 / 2 : ℝ)
            else if S = lemma4HardDB n ℓ hℓ true then (1 / 2 : ℝ) else 0) =
            (if S = lemma4HardDB n ℓ hℓ false then (1 / 2 : ℝ) else 0) +
            (if S = lemma4HardDB n ℓ hℓ true then (1 / 2 : ℝ) else 0) := by
          intro S
          by_cases h1 : S = lemma4HardDB n ℓ hℓ false
          · subst h1; simp [hne]
          · by_cases h2 : S = lemma4HardDB n ℓ hℓ true <;> simp [h1, h2, hne.symm]
        simp_rw [hsplit, Finset.sum_add_distrib]
        norm_num
      · simp [hx]
    simp_rw [hq]
    simp
  · unfold lemma4HardDist at hpos
    split_ifs at hpos with hx hF hT
    · subst hx; subst hF; exact (lemma4HardDB_valid_and_eval hn hℓ false).1
    · subst hx; subst hT; exact (lemma4HardDB_valid_and_eval hn hℓ true).1
    · exact False.elim (lt_irrefl 0 hpos)
    · exact False.elim (lt_irrefl 0 hpos)

/-- **`Lemma 4` (`PT06 §2.2`, `pt06_lemma4_zero_probe_lb`):**
For any `n ≥ 1`, `ℓ ≥ ⌈log₂(n + 1)⌉` (equivalently `n + 1 ≤ 2 ^ ℓ`), `k ≥ 1`, and `0 < δ ≤ 1`,
no `0`-probe solution to `⊕^k P(n, ℓ)` with fewer than `δ * k` published bits (`(P : ℝ) < δ * k`)
can achieve success probability `δ` over `⊕^k (lemma4HardDist n ℓ hℓ)`.
Proved via `PNP.MNSW98RoundEliminationCore.entropy` and `entropy_le_log_card`. -/
theorem pt06_lemma4_zero_probe_lb {n ℓ k s w P : Nat} (hn : 1 ≤ n) (hℓ : n + 1 ≤ 2 ^ ℓ)
    (hk : 1 ≤ k) {δ : ℝ} (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1) (hP : (P : ℝ) < δ * (k : ℝ))
    (A : PubCellProbeDS (Fin k × Fin (2 ^ ℓ)) (Fin k → ColorDB n ℓ) Bool s w 0 P) :
    ¬ A.SolvesWithProb (directSumFn (colorPredDBFn n ℓ) k)
        (directSumValid (@ValidColorDB n ℓ) (colorPredValid n ℓ) k)
        (directSumDist k (lemma4HardDist n ℓ hℓ)) δ := by
  intro hSol
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hne := lemma4HardDB_false_ne_true hn hℓ
  let xN := lemma4HardQuery n ℓ hℓ
  let 𝒟 := lemma4HardDist n ℓ hℓ
  let dsOfBits : (Fin k → Bool) → (Fin k → ColorDB n ℓ) := fun bs j => lemma4HardDB n ℓ hℓ (bs j)
  have hdsOfBits_inj : Function.Injective dsOfBits := by
    intro b1 b2 heq
    funext j
    have hj := congrFun heq j
    dsimp only [dsOfBits] at hj
    cases h1 : b1 j <;> cases h2 : b2 j
    · rfl
    · rw [h1, h2] at hj; exact absurd hj hne
    · rw [h1, h2] at hj; exact absurd hj.symm hne
    · rfl
  have hmarg : ∀ S : ColorDB n ℓ, margX 𝒟 S =
      if S = lemma4HardDB n ℓ hℓ false then (1 / 2 : ℝ)
      else if S = lemma4HardDB n ℓ hℓ true then (1 / 2 : ℝ) else 0 := by
    intro S
    unfold margX 𝒟 lemma4HardDist
    simp
  have hcond : ∀ b : Bool, ∀ x : Fin (2 ^ ℓ),
      condY 𝒟 (lemma4HardDB n ℓ hℓ b) x = if x = xN then 1 else 0 := by
    intro b x
    have hm : margX 𝒟 (lemma4HardDB n ℓ hℓ b) = (1 / 2 : ℝ) := by
      rw [hmarg]
      cases b <;> simp [hne.symm]
    unfold condY
    simp only [hm, ↓reduceIte, one_div, inv_eq_zero, OfNat.ofNat_ne_zero]
    unfold 𝒟 lemma4HardDist
    cases b <;> by_cases hx : x = xN <;> simp [xN, hx, hne.symm]
  have hprod_ds : ∀ ds : Fin k → ColorDB n ℓ,
      prodDist (margX 𝒟) k ds =
        if ∃ bs : Fin k → Bool, ds = dsOfBits bs then (1 / 2 : ℝ) ^ k else 0 := by
    intro ds
    by_cases hex : ∃ bs : Fin k → Bool, ds = dsOfBits bs
    · obtain ⟨bs, rfl⟩ := hex
      have hex' : ∃ bs' : Fin k → Bool, dsOfBits bs = dsOfBits bs' := ⟨bs, rfl⟩
      simp only [hex', ↓reduceIte]
      unfold prodDist
      have hfac : ∀ j : Fin k, margX 𝒟 (dsOfBits bs j) = (1 / 2 : ℝ) := by
        intro j; rw [hmarg]; cases hb : bs j <;> simp [dsOfBits, hb, hne.symm]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp only [hex, ↓reduceIte]
      have hbad : ∃ j0 : Fin k, ds j0 ≠ lemma4HardDB n ℓ hℓ false ∧ ds j0 ≠ lemma4HardDB n ℓ hℓ true := by
        by_contra hall
        push Not at hall
        apply hex
        refine ⟨fun j => decide (ds j = lemma4HardDB n ℓ hℓ true), funext fun j => ?_⟩
        dsimp only [dsOfBits]
        by_cases ht : ds j = lemma4HardDB n ℓ hℓ true
        · simp [ht]
        · have hf : ds j = lemma4HardDB n ℓ hℓ false := by
            by_contra hnf
            exact ht (hall j hnf)
          rw [hf, decide_eq_false hne]
      obtain ⟨j0, hf, ht⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [hmarg]
      simp [hf, ht]
  have hacc_eq : A.acceptProb (directSumDist k 𝒟) =
      ∑ bs : Fin k → Bool, (1 / 2 : ℝ) ^ k *
        ((1 / (k : ℝ)) * ∑ i : Fin k, if A.accept (A.pub (dsOfBits bs)) (i, xN) then 1 else 0) := by
    unfold PubCellProbeDS.acceptProb directSumDist
    rw [Fintype.sum_prod_type]
    have hsplit_ds : ∀ ds : Fin k → ColorDB n ℓ,
        (∑ iq : Fin k × Fin (2 ^ ℓ),
          prodDist (margX 𝒟) k ds * ((1 : ℝ) / k) * condY 𝒟 (ds iq.1) iq.2 *
            (if A.accept (A.pub ds) iq then 1 else 0)) =
        if ∃ bs : Fin k → Bool, ds = dsOfBits bs then
          (1 / 2 : ℝ) ^ k * ((1 / (k : ℝ)) * ∑ i : Fin k, if A.accept (A.pub ds) (i, xN) then 1 else 0)
        else 0 := by
      intro ds
      rw [hprod_ds ds]
      split_ifs with hex
      · obtain ⟨bs, rfl⟩ := hex
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hinner : ∑ x : Fin (2 ^ ℓ),
            (1 / 2 : ℝ) ^ k * ((1 : ℝ) / k) * condY 𝒟 (dsOfBits bs i) x *
              (if A.accept (A.pub (dsOfBits bs)) (i, x) then 1 else 0) =
            (1 / 2 : ℝ) ^ k * ((1 : ℝ) / k) *
              (if A.accept (A.pub (dsOfBits bs)) (i, xN) then 1 else 0) := by
          have hterm : ∀ x : Fin (2 ^ ℓ),
              (1 / 2 : ℝ) ^ k * ((1 : ℝ) / k) * condY 𝒟 (dsOfBits bs i) x *
                (if A.accept (A.pub (dsOfBits bs)) (i, x) then 1 else 0) =
              if x = xN then (1 / 2 : ℝ) ^ k * ((1 : ℝ) / k) *
                (if A.accept (A.pub (dsOfBits bs)) (i, xN) then 1 else 0) else 0 := by
            intro x
            dsimp only [dsOfBits]
            rw [hcond (bs i) x]
            by_cases hx : x = xN <;> simp [hx]
          simp_rw [hterm]
          simp
        rw [hinner]
        ring
      · simp
    simp_rw [hsplit_ds]
    rw [← Finset.sum_filter]
    have himg : (Finset.univ : Finset (Fin k → Bool)).image dsOfBits =
        Finset.univ.filter (fun ds : Fin k → ColorDB n ℓ => ∃ bs : Fin k → Bool, ds = dsOfBits bs) := by
      ext ds
      simp [eq_comm]
    rw [← himg, Finset.sum_image (fun b1 _ b2 _ heq => hdsOfBits_inj heq)]
  -- Extract the output function `out p` at `0` probes and bound each fiber size `|{bs | pub = p}|`.
  let accSet (p : Fin (2 ^ P)) : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k => A.accept p (i, xN) = true
  let cnt (p : Fin (2 ^ P)) : Nat := (Finset.univ.filter fun bs : Fin k → Bool => A.pub (dsOfBits bs) = p).card
  let probP (p : Fin (2 ^ P)) : ℝ := (cnt p : ℝ) / ((2 ^ k : Nat) : ℝ)
  have hprobP_dist : IsDist probP := by
    refine ⟨fun p => by unfold probP; positivity, ?_⟩
    unfold probP cnt
    rw [← Finset.sum_div]
    have hcard_sum : ∑ p : Fin (2 ^ P),
        (Finset.univ.filter fun bs : Fin k → Bool => A.pub (dsOfBits bs) = p).card =
        (Finset.univ : Finset (Fin k → Bool)).card :=
      (Finset.card_eq_sum_card_fiberwise (f := fun bs => A.pub (dsOfBits bs))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hcard_k : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hsumR : (∑ p : Fin (2 ^ P),
        ((Finset.univ.filter fun bs : Fin k → Bool => A.pub (dsOfBits bs) = p).card : ℝ)) =
        ((2 ^ k : Nat) : ℝ) := by
      rw [← Nat.cast_sum, hcard_sum, hcard_k]
    rw [hsumR]
    have h2k_pos : (0 : ℝ) < ((2 ^ k : Nat) : ℝ) := by positivity
    exact div_self h2k_pos.ne'
  have hfiber_bound : ∀ p : Fin (2 ^ P), probP p * (2 : ℝ) ^ (accSet p).card ≤ 1 := by
    intro p
    cases hq : A.query p with
    | answer out =>
        let fib := Finset.univ.filter fun bs : Fin k → Bool => A.pub (dsOfBits bs) = p
        let freeIdx := {i : Fin k // i ∉ accSet p}
        let restr : (Fin k → Bool) → (freeIdx → Bool) := fun bs i => bs i.1
        have hinj : Set.InjOn restr (↑fib : Set (Fin k → Bool)) := by
          intro b1 hb1 b2 hb2 heq
          simp only [Finset.mem_coe, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
          funext i
          by_cases hi : i ∈ accSet p
          · have hacc1 : A.accept (A.pub (dsOfBits b1)) (i, xN) = true := by
              rw [hb1]; exact (Finset.mem_filter.mp hi).2
            have hacc2 : A.accept (A.pub (dsOfBits b2)) (i, xN) = true := by
              rw [hb2]; exact (Finset.mem_filter.mp hi).2
            have hval1 : directSumValid (@ValidColorDB n ℓ) (colorPredValid n ℓ) k
                (dsOfBits b1) (i, xN) :=
              ⟨fun j => (lemma4HardDB_valid_and_eval hn hℓ (b1 j)).1.1,
               (lemma4HardDB_valid_and_eval hn hℓ (b1 i)).1⟩
            have hval2 : directSumValid (@ValidColorDB n ℓ) (colorPredValid n ℓ) k
                (dsOfBits b2) (i, xN) :=
              ⟨fun j => (lemma4HardDB_valid_and_eval hn hℓ (b2 j)).1.1,
               (lemma4HardDB_valid_and_eval hn hℓ (b2 i)).1⟩
            have hev1 := hSol.1 (dsOfBits b1) (i, xN) hval1 hacc1
            have hev2 := hSol.1 (dsOfBits b2) (i, xN) hval2 hacc2
            have heval1 : A.eval (dsOfBits b1) (i, xN) = out (i, xN) := by
              unfold PubCellProbeDS.eval PubCellProbeDS.toCellProbeDS CellProbeDS.eval
              rw [hb1, hq]; rfl
            have heval2 : A.eval (dsOfBits b2) (i, xN) = out (i, xN) := by
              unfold PubCellProbeDS.eval PubCellProbeDS.toCellProbeDS CellProbeDS.eval
              rw [hb2, hq]; rfl
            rw [heval1] at hev1
            rw [heval2] at hev2
            dsimp only [directSumFn, colorPredDBFn, dsOfBits] at hev1 hev2
            rw [(lemma4HardDB_valid_and_eval hn hℓ (b1 i)).2] at hev1
            rw [(lemma4HardDB_valid_and_eval hn hℓ (b2 i)).2] at hev2
            rw [← hev1, ← hev2]
          · exact congrFun heq ⟨i, hi⟩
        have hle_free : fib.card ≤ Fintype.card (freeIdx → Bool) := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_univ _
        have hfree_card : Fintype.card (freeIdx → Bool) = 2 ^ (k - (accSet p).card) := by
          rw [Fintype.card_fun, Fintype.card_bool]
          congr 1
          have hcompl : (Finset.univ.filter fun i : Fin k => i ∉ accSet p) = Finset.univ \ accSet p := by
            ext i; simp
          rw [show Fintype.card freeIdx = (Finset.univ.filter fun i : Fin k => i ∉ accSet p).card by
            exact Fintype.card_subtype _]
          rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hacc_le : (accSet p).card ≤ k := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (accSet p)
        have hcnt_mul : fib.card * 2 ^ (accSet p).card ≤ 2 ^ k := by
          calc
            fib.card * 2 ^ (accSet p).card ≤ 2 ^ (k - (accSet p).card) * 2 ^ (accSet p).card :=
              Nat.mul_le_mul_right _ (hfree_card ▸ hle_free)
            _ = 2 ^ (k - (accSet p).card + (accSet p).card) := (Nat.pow_add 2 _ _).symm
            _ = 2 ^ k := by rw [Nat.sub_add_cancel hacc_le]
        have hcnt_mulR : (cnt p : ℝ) * (2 : ℝ) ^ (accSet p).card ≤ ((2 ^ k : Nat) : ℝ) := by
          exact_mod_cast hcnt_mul
        have h2k_pos : (0 : ℝ) < ((2 ^ k : Nat) : ℝ) := by positivity
        unfold probP
        rw [div_mul_eq_mul_div, div_le_one h2k_pos]
        exact hcnt_mulR
  have hacc_probP : A.acceptProb (directSumDist k 𝒟) =
      ∑ p : Fin (2 ^ P), probP p * (((accSet p).card : ℝ) / (k : ℝ)) := by
    rw [hacc_eq]
    have hre : ∑ bs : Fin k → Bool, (1 / 2 : ℝ) ^ k *
        ((1 / (k : ℝ)) * ∑ i : Fin k, if A.accept (A.pub (dsOfBits bs)) (i, xN) then 1 else 0) =
        ∑ p : Fin (2 ^ P), ∑ bs ∈ (Finset.univ.filter fun bs : Fin k → Bool => A.pub (dsOfBits bs) = p),
          (1 / 2 : ℝ) ^ k * ((1 / (k : ℝ)) * ((accSet p).card : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun bs => A.pub (dsOfBits bs))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro bs hbs
      have hp : A.pub (dsOfBits bs) = p := (Finset.mem_filter.mp hbs).2
      rw [hp]
      congr 2
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hre]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold probP cnt
    have hpow2 : (1 / 2 : ℝ) ^ k = 1 / ((2 ^ k : Nat) : ℝ) := by
      push_cast; simp [one_div, inv_pow]
    rw [hpow2]
    ring
  have hδ_sum : δ * (k : ℝ) * Real.log 2 ≤ ∑ p : Fin (2 ^ P), probP p * (((accSet p).card : ℝ) * Real.log 2) := by
    have h1 := hSol.2
    rw [hacc_probP] at h1
    have h2 : δ * ((k : ℝ) * Real.log 2) ≤
        (∑ p : Fin (2 ^ P), probP p * (((accSet p).card : ℝ) / (k : ℝ))) * ((k : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hkpos.le (Real.log_nonneg (by norm_num)))
    have hrhs : (∑ p : Fin (2 ^ P), probP p * (((accSet p).card : ℝ) / (k : ℝ))) * ((k : ℝ) * Real.log 2) =
        ∑ p : Fin (2 ^ P), probP p * (((accSet p).card : ℝ) * Real.log 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      field_simp [hkpos.ne']
    linarith
  have hterm_le : ∀ p : Fin (2 ^ P),
      probP p * (((accSet p).card : ℝ) * Real.log 2) ≤ Real.negMulLog (probP p) := by
    intro p
    rcases (hprobP_dist.nonneg p).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hmul_le := hfiber_bound p
      have hpos2 : 0 < probP p * (2 : ℝ) ^ (accSet p).card :=
        mul_pos hpos (pow_pos (by norm_num) _)
      have hlog_le : Real.log (probP p * (2 : ℝ) ^ (accSet p).card) ≤ 0 := by
        simpa using Real.log_le_log hpos2 hmul_le
      rw [Real.log_mul hpos.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow] at hlog_le
      rw [Real.negMulLog]
      nlinarith
  have hent : δ * (k : ℝ) * Real.log 2 ≤ entropy probP := by
    unfold entropy
    exact le_trans hδ_sum (Finset.sum_le_sum fun p _ => hterm_le p)
  have hent_ub : entropy probP ≤ (P : ℝ) * Real.log 2 := by
    have h1 := entropy_le_log_card hprobP_dist
    have hcardP : (Fintype.card (Fin (2 ^ P)) : ℝ) = (2 : ℝ) ^ P := by
      simp [Fintype.card_fin]
    rw [hcardP, Real.log_pow] at h1
    exact h1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle_P : δ * (k : ℝ) ≤ (P : ℝ) := by nlinarith
  linarith

end PNP.PT06CellProbeDirectSumModelCore
