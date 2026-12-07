/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val79CountingReductionCore

/-!
# Valiant (1979b) Core Reductions: `#MONOTONE-2SAT`, `#ALL-MATCHINGS`, & `#ST-CONNECTEDNESS`

This module mechanizes the core polynomial-interpolation and gadget reductions of Leslie G.
Valiant's (*SIAM J. Comput.* 8(3):410–421, 1979, `doi:10.1137/0208032`) `#P`-completeness web:

1. **Finite Fiber-Sum & Product Counting Helpers (`Section 1`):**
   - `filter_allAssignments_eq_card`, `finset_card_pi_filter`, `prod_ite_pow_card`, and
     `prod_ite_two_pow_card` unifying the exponential-weight polynomial identities across all
     reductions.

2. **Reduction 1 — `#3SAT ≤_T^p #2SAT ≤_T^p #MONOTONE-2SAT` & Parsimonious Graph Equivalences
   (`Section 2`):**
   - `val79_3sat_to_2sat`: for `Φ : ThreeCNF n` with `m` clauses, attaching `r` auxiliary
     variables per clause with `(¬u_{j,t} ∨ ¬l_{j,k})` yields `#2SAT(twoCNFOfThreeCNF Φ r) =
     ∑_{k=0}^m f_k(Φ) · (2^r)^k`, recovering `f_0(Φ) = #3SAT(Φ)` at `r = 0, …, m` via
     `recoverNatCoeffRat_eq`.
   - `val79_2sat_to_monotone2sat`: replacing each variable `x_i` by complementary pair `(x_i, x̄_i)`
     with `(x_i ∨ x̄_i)` and `r` weight-2 gadgets `(x_i ∨ u_{i,t}) ∧ (x̄_i ∨ u_{i,t})` yields
     `#Mon2SAT(mon2SATOfTwoCNF Ψ r) = ∑_{k=0}^n c_k(Ψ) · (2^r)^k`, recovering `c_0(Ψ) = #2SAT(Ψ)`
     via `recoverNatCoeffRat_eq`.
   - Composes to `val79_3sat_to_monotone2sat` (`#3SAT ≤_T^p #MONOTONE-2SAT`) and establishes
     exact bidirectional parsimonious equivalences `#MONOTONE-2SAT ≡_pars^p #VERTEX-COVER ≡_pars^p
     #INDEPENDENT-SET` (`mon2SAT_to_vertexCover_pars`, `vertexCover_to_mon2SAT_pars`,
     `mon2SAT_to_indSet_pars`, `indSet_to_mon2SAT_pars`).

3. **Reduction 2 — `#PerfMatch ≤_T^p #AllMatchings` & `#01-PERMANENT ≤_T^p #ALL-MATCHINGS`
   (`Section 3`):**
   - Attaching `r` pendant degree-1 leaves to every vertex of a `2n`-vertex graph `G`
     (`attachLeaves G r`) satisfies the exact matching-polynomial identity
     `#Match(G^{(r)}) = ∑_{k=0}^n m_k(G) · (r + 1)^{2(n - k)}`
     (`countMatchings_attachLeaves_eq`), recovering `m_n(G) = #PerfMatch(G)` from `r = 0, …, 2n`
     (`val79_perfMatch_to_allMatchings`, `val79_perm01_to_allMatchings`).

4. **Reduction 3 — `#2SAT ≤_T^p #BIPARTITE-VERTEX-COVER ≤_T^p #ST-CONNECTEDNESS` (`Section 4`):**
   - `val79_2sat_to_bipVC`: bipartite `2-SAT` reduction using `r` 4-cycle complement-enforcement
     gadgets (weights `2^r` vs `3^r`) and `s` clause-penalty vertices (weights `1` vs `2^s`),
     recovering `#2SAT(Ψ)` via nested Vandermonde interpolation on `((3/2)^r, 2^s)`.
   - `val79_bipVC_to_stReliability`: simple-graph two-terminal network reliability reduction
     (`stSimpleNet B r`), replacing each base edge of the `3m`-edge `s-t` path decomposition by `r`
     parallel 2-edge paths (`3^r` closed vs `4^r - 3^r` open) so `#STDisconn / 3^{3mr}` is a
     degree-`≤ 2m` polynomial in `(4/3)^r - 1` whose leading `[X^{2m}]` coefficient recovers
     `#BIPARTITE-VERTEX-COVER(B) / 2^{iso(B)}`.
   - Composes to `val79_mon2sat_to_stReliability`, `val79_vertexCover_to_stReliability`, and
     `val79_3sat_to_stReliability`.

## References

- Leslie G. Valiant (1979), *"The Complexity of Enumeration and Reliability Problems"*,
  *SIAM J. Comput.* 8(3):410–421 (`doi:10.1137/0208032`).
- J. Scott Provan and Michael O. Ball (1983), *"The Complexity of Counting Cuts and of Computing
  the Probability that a Graph is Connected"*, *SIAM J. Comput.* 12(4):777–788.
-/

set_option autoImplicit false

namespace PNP.Val79Monotone2SATAndMatchingsCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet IsVertexCover)
open PNP.ValiantPermanentSelfReduce
  (Lit3 Clause3 ThreeCNF evalLit3 evalClause3 evalThreeCNF satCount3
   mem_and_nodup_allAssignments)
open PNP.Val79CountingReductionCore

/-! ## Section 1: Finite Fiber-Sum & Product Counting Helpers -/

section CountingHelpers

/-- Convert a filtered `allAssignments n` list length into a `Finset.card`. -/
theorem filter_allAssignments_eq_card {n : ℕ} (p : Assignment n → Bool) :
    ((PNP.IdealProofSystem.allAssignments n).filter p).length =
      (Finset.univ.filter fun a : Assignment n => p a = true).card := by
  have hmem := (mem_and_nodup_allAssignments n).1
  have hnd := (mem_and_nodup_allAssignments n).2
  have hperm : List.Perm
      ((PNP.IdealProofSystem.allAssignments n).filter p)
      (Finset.univ.filter fun a : Assignment n => p a = true).toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter p) (Finset.nodup_toList _)]
    intro a
    simp [hmem a]
  rw [hperm.length_eq, Finset.length_toList]

/-- Product-of-fibers cardinality lemma over arbitrary finite index types `ι → α`. -/
theorem fintype_card_pi_filter {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (P : ι → α → Prop) [∀ j x, Decidable (P j x)]
    [DecidablePred fun u : ι → α => ∀ j : ι, P j (u j)] :
    (Finset.univ.filter fun u : ι → α => ∀ j : ι, P j (u j)).card =
      ∏ j : ι, (Finset.univ.filter fun x : α => P j x).card := by
  have heq : (Finset.univ.filter fun u : ι → α => ∀ j : ι, P j (u j)) =
      Fintype.piFinset fun j => Finset.univ.filter fun x : α => P j x := by
    ext u; simp
  rw [heq, Fintype.card_piFinset]

/-- Product-of-fibers cardinality lemma over `Fin m → α`. -/
theorem finset_card_pi_filter {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : Fin m → α → Prop) [∀ j x, Decidable (P j x)]
    [DecidablePred fun u : Fin m → α => ∀ j : Fin m, P j (u j)] :
    (Finset.univ.filter fun u : Fin m → α => ∀ j : Fin m, P j (u j)).card =
      ∏ j : Fin m, (Finset.univ.filter fun x : α => P j x).card :=
  fintype_card_pi_filter P

/-- Product of `if p j then base else 1` equals `base ^ #{j | p j = true}`. -/
theorem prod_ite_pow_card {m : ℕ} (p : Fin m → Bool) (base : ℕ) :
    (∏ j : Fin m, if p j then base else 1) =
      base ^ (Finset.univ.filter fun j : Fin m => p j = true).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Product of `if p j then a else b` equals `a ^ k * b ^ (m - k)`. -/
theorem prod_ite_two_pow_card {m : ℕ} (p : Fin m → Bool) (a b : ℕ) :
    (∏ j : Fin m, if p j then a else b) =
      a ^ (Finset.univ.filter fun j : Fin m => p j = true).card *
        b ^ (m - (Finset.univ.filter fun j : Fin m => p j = true).card) := by
  have hcompl : (Finset.univ.filter fun j : Fin m => ¬ (p j = true)).card =
      m - (Finset.univ.filter fun j : Fin m => p j = true).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j => p j = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcompl]

/-- Sum over `S` grouped by a bounded natural-number key `f : α → Fin (d + 1)`. -/
theorem sum_filter_eq_fiber_sum {α : Type} (S : Finset α) {d : ℕ}
    (f : α → Fin (d + 1)) (w : α → ℕ) :
    ∑ a ∈ S, w a = ∑ k : Fin (d + 1), ∑ a ∈ S.filter (fun a => f a = k), w a := by
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w

private theorem penaltyBlock_card {m s : ℕ} (p : Fin m → Bool) (v : Bool) :
    (Finset.univ.filter fun u : Fin m → Fin s → Bool =>
      ∀ j : Fin m, p j = false → ∀ q : Fin s, u j q = v).card =
      (2 ^ s) ^ (Finset.univ.filter fun j : Fin m => p j = true).card := by
  have hpi := finset_card_pi_filter (m := m) (α := Fin s → Bool)
    (P := fun j x => p j = false → ∀ q : Fin s, x q = v)
  have hterm : ∀ j : Fin m,
      (Finset.univ.filter fun x : Fin s → Bool => p j = false → ∀ q : Fin s, x q = v).card =
      if p j then 2 ^ s else 1 := by
    intro j; cases hj : p j
    · simp only [Bool.false_eq_true, ↓reduceIte, true_implies]
      have hu : (Finset.univ.filter fun x : Fin s → Bool => ∀ q : Fin s, x q = v) =
          {fun _ => v} := by ext x; simp [funext_iff]
      rw [hu, Finset.card_singleton]
    · simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  have heq : (Finset.univ.filter fun u : Fin m → Fin s → Bool =>
        ∀ j : Fin m, p j = false → ∀ q : Fin s, u j q = v) =
      Finset.univ.filter fun u : Fin m → Fin s → Bool =>
        ∀ j : Fin m, p j = false → ∀ q : Fin s, u j q = v := by
    ext u; simp only [Finset.mem_filter]
  rw [heq, hpi]
  simp_rw [hterm]
  exact prod_ite_pow_card p (2 ^ s)

private theorem nat_mul_add_div_mod (i : ℕ) {t r : ℕ} (ht : t < r) :
    (i * r + t) / r = i ∧ (i * r + t) % r = t :=
  ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ht),
        Nat.div_eq_of_lt ht, Nat.zero_add],
   by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]⟩

private theorem base_mul_div_mod_eq {v b r : ℕ} (hb : b ≤ v) :
    b + ((v - b) / r) * r + (v - b) % r = v := by
  have hdm := Nat.div_add_mod (v - b) r
  have hmul : ((v - b) / r) * r = r * ((v - b) / r) := Nat.mul_comm _ _
  omega

private theorem list_flatMap_length_const {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hk x List.mem_cons_self, ih (fun y hy => hk y (List.mem_cons_of_mem x hy)), Nat.add_comm k]

private theorem list_flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hk x List.mem_cons_self
      have hxs := ih (fun y hy => hk y (List.mem_cons_of_mem x hy))
      omega

private theorem card_filter_prod_sigma {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : α → Prop) [DecidablePred P]
    (Q : α → β → Prop) [∀ a b, Decidable (Q a b)] :
    (Finset.univ.filter fun p : α × β => P p.1 ∧ Q p.1 p.2).card =
      ∑ a ∈ Finset.univ.filter P, (Finset.univ.filter fun b : β => Q a b).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ |>.symm
  · intro s hs; simpa [Finset.mem_sigma, Finset.mem_filter] using hs
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
  · rintro ⟨a, b⟩ h; exact ⟨⟨a, b⟩, by simpa [Finset.mem_sigma, Finset.mem_filter] using h, rfl⟩

end CountingHelpers

/-! ## Section 2: `#3SAT ≤_T^p #2SAT ≤_T^p #MONOTONE-2SAT` & Graph Equivalences -/

section Reduction1

/-! ### Part 2A: `#3SAT ≤_T^p #2SAT` (`val79_3sat_to_2sat`) -/

/-- Auxiliary `2-CNF` clauses for 3-clause `c` and copy `t`: `(¬u_{j,t} ∨ ¬l₁)`,
`(¬u_{j,t} ∨ ¬l₂)`, `(¬u_{j,t} ∨ ¬l₃)`. -/
def clauseGadget3To2 {n m r : ℕ} (j : Fin m) (t : Fin r) (c : Clause3 n) :
    TwoCNF (n + m * r) :=
  let u : Fin (n + m * r) := ⟨n + j.val * r + t.val, by
    have hj := j.isLt; have ht := t.isLt
    calc n + j.val * r + t.val < n + j.val * r + r := by omega
      _ = n + (j.val + 1) * r := by ring
      _ ≤ n + m * r := Nat.add_le_add_left (Nat.mul_le_mul_right r hj) n⟩
  let negL : Lit3 n → Lit2 (n + m * r) := fun l => (⟨l.1.val, by omega⟩, !l.2)
  [((u, false), negL c.1),
   ((u, false), negL c.2.1),
   ((u, false), negL c.2.2)]

/-- `2-CNF` formula `twoCNFOfThreeCNF Φ r` encoding weighted violation penalty `2^r` per
falsified clause of `Φ : ThreeCNF n`. -/
def twoCNFOfThreeCNF {n : ℕ} (Φ : ThreeCNF n) (r : ℕ) : TwoCNF (n + Φ.length * r) :=
  (List.finRange Φ.length).flatMap fun j =>
    (List.finRange r).flatMap fun t =>
      clauseGadget3To2 j t (Φ[j.val]'j.isLt)

private theorem twoCNFOfThreeCNF_length {n : ℕ} (Φ : ThreeCNF n) (r : ℕ) :
    (twoCNFOfThreeCNF Φ r).length = 3 * Φ.length * r := by
  unfold twoCNFOfThreeCNF
  rw [list_flatMap_length_const _ _ (3 * r) fun j _ => by
    rw [list_flatMap_length_const _ _ 3 fun t _ => rfl, List.length_finRange]; ring]
  rw [List.length_finRange]; ring

private def join3To2 {n m r : ℕ} (a : Assignment n) (u : Fin m → Fin r → Bool) :
    Assignment (n + m * r) := fun idx =>
  if h : idx.val < n then a ⟨idx.val, h⟩
  else
    let off := idx.val - n
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by
      subst h0; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
    have hlt : off < r * m := by
      have hidx : idx.val < n + m * r := idx.isLt
      have hmul : m * r = r * m := Nat.mul_comm m r
      dsimp [off]; omega
    u ⟨off / r, Nat.div_lt_of_lt_mul hlt⟩ ⟨off % r, Nat.mod_lt off hr⟩

private theorem join3To2_orig {n m r : ℕ} (a : Assignment n) (u : Fin m → Fin r → Bool)
    (i : Fin n) : join3To2 a u ⟨i.val, by omega⟩ = a i := by
  dsimp [join3To2]; simp [i.isLt]

private theorem join3To2_aux {n m r : ℕ} (a : Assignment n) (u : Fin m → Fin r → Bool)
    (j : Fin m) (t : Fin r) (hlt : n + j.val * r + t.val < n + m * r) :
    join3To2 a u ⟨n + j.val * r + t.val, hlt⟩ = u j t := by
  dsimp [join3To2]
  have hnot : ¬ (n + j.val * r + t.val < n) := by omega
  have hoff : n + j.val * r + t.val - n = j.val * r + t.val := by omega
  obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod j.val t.isLt
  simp only [hnot, ↓reduceDIte]
  exact congrArg₂ u (Fin.ext (by dsimp; rw [hoff, hdiv])) (Fin.ext (by dsimp; rw [hoff, hmod]))

private theorem join3To2_bijective (n m r : ℕ) :
    Function.Bijective (fun p : Assignment n × (Fin m → Fin r → Bool) => join3To2 p.1 p.2) := by
  let split : Assignment (n + m * r) → Assignment n × (Fin m → Fin r → Bool) := fun σ =>
    (fun i => σ ⟨i.val, by omega⟩, fun j t => σ ⟨n + j.val * r + t.val, by nlinarith [j.isLt, t.isLt]⟩)
  refine ⟨fun p₁ p₂ h => ?_, fun σ => ⟨split σ, ?_⟩⟩
  · apply Prod.ext
    · funext i; simpa [join3To2_orig] using congrFun h ⟨i.val, by omega⟩
    · funext j t
      have hlt : n + j.val * r + t.val < n + m * r := by nlinarith [j.isLt, t.isLt]
      simpa [join3To2_aux] using congrFun h ⟨n + j.val * r + t.val, hlt⟩
  · funext idx
    by_cases h : idx.val < n
    · simp [split, join3To2, h]
    · have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by
        subst h0; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
      dsimp [join3To2, split]
      simp only [h, ↓reduceDIte]
      have hdm := Nat.div_add_mod (idx.val - n) r
      have hmul : ((idx.val - n) / r) * r = r * ((idx.val - n) / r) := Nat.mul_comm _ _
      exact congrArg σ (Fin.ext (by dsimp; omega))

private theorem evalTwoCNF_twoCNFOfThreeCNF_iff {n : ℕ} (Φ : ThreeCNF n) (r : ℕ)
    (a : Assignment n) (u : Fin Φ.length → Fin r → Bool) :
    evalTwoCNF (twoCNFOfThreeCNF Φ r) (join3To2 a u) = true ↔
      ∀ j : Fin Φ.length, evalClause3 (Φ[j.val]'j.isLt) a = true → ∀ t : Fin r, u j t = false := by
  unfold evalTwoCNF twoCNFOfThreeCNF
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro hall j hcl t
    have h0 := hall ((⟨n + j.val * r + t.val, _⟩, false),
      (⟨(Φ[j.val]'j.isLt).1.1.val, by omega⟩, !(Φ[j.val]'j.isLt).1.2))
      ⟨j, t, List.mem_cons_self⟩
    have h1 := hall ((⟨n + j.val * r + t.val, _⟩, false),
      (⟨(Φ[j.val]'j.isLt).2.1.1.val, by omega⟩, !(Φ[j.val]'j.isLt).2.1.2))
      ⟨j, t, List.mem_cons_of_mem _ List.mem_cons_self⟩
    have h2 := hall ((⟨n + j.val * r + t.val, _⟩, false),
      (⟨(Φ[j.val]'j.isLt).2.2.1.val, by omega⟩, !(Φ[j.val]'j.isLt).2.2.2))
      ⟨j, t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    simp only [evalClause2, evalLit2, join3To2_orig, join3To2_aux] at h0 h1 h2
    simp only [evalClause3, evalLit3, Bool.or_eq_true] at hcl
    rcases hcl with (hc | hc) | hc <;> cases hu : u j t <;> [rfl; skip; rfl; skip; rfl; skip]
    · simp [hu] at h0
      cases h0' : a (Φ[j.val]'j.isLt).1.1 <;> cases h0b : (Φ[j.val]'j.isLt).1.2 <;>
        simp [h0', h0b] at h0 hc
    · simp [hu] at h1
      cases h1' : a (Φ[j.val]'j.isLt).2.1.1 <;> cases h1b : (Φ[j.val]'j.isLt).2.1.2 <;>
        simp [h1', h1b] at h1 hc
    · simp [hu] at h2
      cases h2' : a (Φ[j.val]'j.isLt).2.2.1 <;> cases h2b : (Φ[j.val]'j.isLt).2.2.2 <;>
        simp [h2', h2b] at h2 hc
  · intro himp cl ⟨j, t, hc⟩
    have hcheck : ∀ (v : Fin n) (pol : Bool),
        (evalLit3 (v, pol) a = true → evalClause3 (Φ[j.val]'j.isLt) a = true) →
        evalClause2 ((⟨n + j.val * r + t.val, by nlinarith [j.isLt, t.isLt]⟩, false),
          (⟨v.val, by omega⟩, !pol)) (join3To2 a u) = true := by
      intro v pol hlit
      simp only [evalClause2, evalLit2, join3To2_orig, join3To2_aux]
      cases hu : u j t
      · simp
      · have hlt_f : evalLit3 (v, pol) a = false := by
          by_contra ht
          rw [himp j (hlit (Bool.eq_true_of_not_eq_false ht)) t] at hu; cases hu
        simp only [evalLit3, beq_eq_false_iff_ne] at hlt_f
        cases ha : a v <;> cases pol <;> simp_all
    dsimp only [clauseGadget3To2] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact hcheck _ _ (fun h => by simp [evalClause3, h])

/-- Number of clauses of `Φ : ThreeCNF n` falsified by `a : Assignment n`. -/
def violCount3 {n : ℕ} (Φ : ThreeCNF n) (a : Assignment n) : ℕ :=
  (Finset.univ.filter fun j : Fin Φ.length => (!evalClause3 (Φ[j.val]'j.isLt) a) = true).card

private theorem violCount3_le {n : ℕ} (Φ : ThreeCNF n) (a : Assignment n) :
    violCount3 Φ a ≤ Φ.length := by
  simpa [violCount3, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun j : Fin Φ.length => (!evalClause3 (Φ[j.val]'j.isLt) a) = true)

private theorem violCount3_eq_zero_iff {n : ℕ} (Φ : ThreeCNF n) (a : Assignment n) :
    violCount3 Φ a = 0 ↔ evalThreeCNF Φ a = true := by
  unfold violCount3 evalThreeCNF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' := h (Finset.mem_univ ⟨j, hj⟩)
    cases hval : evalClause3 Φ[j] a
    · simp [hval] at hj'
    · rfl
  · intro h j _
    simp only [Bool.not_eq_true']
    have ht := h (Φ[j.val]'j.isLt) (List.getElem_mem _)
    simp [ht]

/-- Exact violation-bucket count for `Φ : ThreeCNF n`. -/
def violBucket3 {n : ℕ} (Φ : ThreeCNF n) (k : Fin (Φ.length + 1)) : ℕ :=
  (Finset.univ.filter fun a : Assignment n =>
    (⟨violCount3 Φ a, Nat.lt_succ_of_le (violCount3_le Φ a)⟩ : Fin (Φ.length + 1)) = k).card

private theorem violBucket3_zero_eq_satCount3 {n : ℕ} (Φ : ThreeCNF n) :
    violBucket3 Φ 0 = satCount3 Φ := by
  unfold violBucket3 satCount3
  rw [filter_allAssignments_eq_card]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
  exact violCount3_eq_zero_iff Φ a

/-- **Exact `#2SAT` Polynomial Identity for `twoCNFOfThreeCNF Φ r` (`satCount2_twoCNFOfThreeCNF`):**
`#2SAT(twoCNFOfThreeCNF Φ r) = ∑_{k=0}^m violBucket3 Φ k · (2^r)^k`, with constant term `satCount3 Φ`. -/
theorem satCount2_twoCNFOfThreeCNF {n : ℕ} (Φ : ThreeCNF n) (r : ℕ) :
    (satCount2 (twoCNFOfThreeCNF Φ r) : ℚ) =
      ∑ k : Fin (Φ.length + 1), (violBucket3 Φ k : ℚ) * ((2 : ℚ) ^ r) ^ k.val := by
  unfold satCount2
  rw [filter_allAssignments_eq_card]
  have hcard_bij :
      (Finset.univ.filter fun σ : Assignment (n + Φ.length * r) =>
        evalTwoCNF (twoCNFOfThreeCNF Φ r) σ = true).card =
      (Finset.univ.filter fun p : Assignment n × (Fin Φ.length → Fin r → Bool) =>
        ∀ j : Fin Φ.length, evalClause3 (Φ[j.val]'j.isLt) p.1 = true → ∀ t : Fin r, p.2 j t = false).card := by
    refine Finset.card_bij (fun p _ => join3To2 p.1 p.2) ?_ ?_ ?_ |>.symm
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (evalTwoCNF_twoCNFOfThreeCNF_iff Φ r p.1 p.2).mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      exact (join3To2_bijective n Φ.length r).1 h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨p, hp⟩ := (join3To2_bijective n Φ.length r).2 σ
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
      rw [← hp] at hσ
      exact (evalTwoCNF_twoCNFOfThreeCNF_iff Φ r p.1 p.2).mp hσ.2
  rw [hcard_bij]
  have hsigma :
      (Finset.univ.filter fun p : Assignment n × (Fin Φ.length → Fin r → Bool) =>
        ∀ j : Fin Φ.length, evalClause3 (Φ[j.val]'j.isLt) p.1 = true → ∀ t : Fin r, p.2 j t = false).card =
      ∑ a : Assignment n,
        (Finset.univ.filter fun u : Fin Φ.length → Fin r → Bool =>
          ∀ j : Fin Φ.length, (!evalClause3 (Φ[j.val]'j.isLt) a) = false → ∀ t : Fin r, u j t = false).card := by
    have h1 := card_filter_prod_sigma (fun _ : Assignment n => True)
      (fun a (u : Fin Φ.length → Fin r → Bool) =>
        ∀ j : Fin Φ.length, (!evalClause3 (Φ[j.val]'j.isLt) a) = false → ∀ t : Fin r, u j t = false)
    simpa [Finset.filter_true] using h1
  rw [hsigma]
  have hfiber : ∀ a : Assignment n,
      (Finset.univ.filter fun u : Fin Φ.length → Fin r → Bool =>
        ∀ j : Fin Φ.length, (!evalClause3 (Φ[j.val]'j.isLt) a) = false → ∀ t : Fin r, u j t = false).card =
      (2 ^ r) ^ violCount3 Φ a := by
    intro a
    unfold violCount3
    exact penaltyBlock_card (s := r) (fun j => !evalClause3 (Φ[j.val]'j.isLt) a) false
  simp_rw [hfiber]
  let key : Assignment n → Fin (Φ.length + 1) := fun a =>
    ⟨violCount3 Φ a, Nat.lt_succ_of_le (violCount3_le Φ a)⟩
  rw [sum_filter_eq_fiber_sum (Finset.univ : Finset (Assignment n)) key]
  have hnat_sum :
      (∑ k : Fin (Φ.length + 1),
        ∑ a ∈ Finset.univ.filter (fun a => key a = k), (2 ^ r) ^ violCount3 Φ a) =
      ∑ k : Fin (Φ.length + 1), violBucket3 Φ k * (2 ^ r) ^ k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∑ a ∈ Finset.univ.filter (fun a => key a = k), (2 ^ r) ^ violCount3 Φ a =
        ∑ _a ∈ Finset.univ.filter (fun a => key a = k), (2 ^ r) ^ k.val := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hk := congrArg Fin.val (Finset.mem_filter.mp ha).2
      dsimp [key] at hk
      rw [hk]
    rw [hc, Finset.sum_const, smul_eq_mul]
    rfl
  rw [hnat_sum]
  push_cast
  rfl

/-- **Valiant (1979b) `#3SAT ≤_T^p #2SAT` Reduction (`val79_3sat_to_2sat`):**
Recovers `#3SAT(Φ)` from `m + 1` queries `twoCNFOfThreeCNF Φ r` (`r = 0, …, m`) via computable
Vandermonde interpolation over `ℚ`. -/
def val79_3sat_to_2sat :
    CountTuringRed threeSATSize twoSATSize probThreeSAT probTwoSAT where
  queries x := (List.finRange (x.2.length + 1)).map fun r =>
    ⟨x.1 + x.2.length * r.val, twoCNFOfThreeCNF x.2 r.val⟩
  eval x o :=
    recoverNatCoeffRat x.2.length (fun r => (2 : ℚ) ^ r.val)
      (fun r => o ⟨x.1 + x.2.length * r.val, twoCNFOfThreeCNF x.2 r.val⟩) 0
  local_eval x o₁ o₂ ho := by
    refine recoverNatCoeffRat_congr _ _ (fun r => ?_) 0
    exact ho _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  correct x := by
    have hpts : Function.Injective (fun r : Fin (x.2.length + 1) => (2 : ℚ) ^ r.val) :=
      strictMono_fin_inj two_pow_rat_strictMono
    have hvals : ∀ r : Fin (x.2.length + 1),
        (probTwoSAT ⟨x.1 + x.2.length * r.val, twoCNFOfThreeCNF x.2 r.val⟩ : ℚ) =
          ∑ k : Fin (x.2.length + 1), (violBucket3 x.2 k : ℚ) * ((2 : ℚ) ^ r.val) ^ k.val := by
      intro r
      exact satCount2_twoCNFOfThreeCNF x.2 r.val
    rw [recoverNatCoeffRat_eq hpts hvals 0]
    exact violBucket3_zero_eq_satCount3 x.2
  qC := 1
  qK := 1
  queries_len_le x := by
    simp only [List.length_map, List.length_finRange, threeSATSize, one_mul, pow_one]
    omega
  sC := 4
  sK := 2
  query_size_le x q hq := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    have hr : r.val ≤ x.2.length := Nat.le_of_lt_succ r.isLt
    dsimp only [twoSATSize, threeSATSize]
    rw [twoCNFOfThreeCNF_length]
    have hm1 : x.2.length * r.val ≤ x.2.length * x.2.length := Nat.mul_le_mul_left _ hr
    have hsq : x.2.length * x.2.length ≤ (x.1 + x.2.length + 2) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-! ### Part 2B: `#2SAT ≤_T^p #MONOTONE-2SAT` (`val79_2sat_to_monotone2sat`) -/

/-- Map a signed literal `Lit2 n` to `pos i` (`0..n-1`) or `neg i` (`n..2n-1`). -/
def mapLit2ToMon {n m : ℕ} (h : 2 * n ≤ m) (l : Lit2 n) : Fin m :=
  if l.2 then ⟨l.1.val, by omega⟩ else ⟨n + l.1.val, by omega⟩

/-- Auxiliary variable index `u_{i,t}` in `mon2SATOfTwoCNF Ψ r`. -/
def mon2AuxVar (n r : ℕ) (i : Fin n) (t : Fin r) : Fin (2 * n + n * r) :=
  ⟨2 * n + i.val * r + t.val, by
    have hi := i.isLt; have ht := t.isLt
    calc 2 * n + i.val * r + t.val < 2 * n + i.val * r + r := by omega
      _ = 2 * n + (i.val + 1) * r := by ring
      _ ≤ 2 * n + n * r := Nat.add_le_add_left (Nat.mul_le_mul_right r hi) _⟩

/-- Monotone `2-CNF` formula `mon2SATOfTwoCNF Ψ r` encoding Valiant's `2^r`-amplification
complement-pair gadget for `Ψ : TwoCNF n`. -/
def mon2SATOfTwoCNF {n : ℕ} (Ψ : TwoCNF n) (r : ℕ) : Mon2SATFormula (2 * n + n * r) :=
  let hle : 2 * n ≤ 2 * n + n * r := by omega
  let mapped := Ψ.map fun c => (mapLit2ToMon hle c.1, mapLit2ToMon hle c.2)
  let pairs := (List.finRange n).map fun i =>
    ((⟨i.val, by omega⟩ : Fin (2 * n + n * r)), ⟨n + i.val, by omega⟩)
  let aux := (List.finRange n).flatMap fun i =>
    (List.finRange r).flatMap fun t =>
      [(⟨i.val, by omega⟩, mon2AuxVar n r i t),
       (⟨n + i.val, by omega⟩, mon2AuxVar n r i t)]
  mapped ++ pairs ++ aux

private theorem mon2SATOfTwoCNF_length {n : ℕ} (Ψ : TwoCNF n) (r : ℕ) :
    (mon2SATOfTwoCNF Ψ r).length = Ψ.length + n + 2 * n * r := by
  unfold mon2SATOfTwoCNF
  have haux : ((List.finRange n).flatMap fun i => (List.finRange r).flatMap fun t =>
      [((⟨i.val, by omega⟩ : Fin (2 * n + n * r)), mon2AuxVar n r i t),
       (⟨n + i.val, by omega⟩, mon2AuxVar n r i t)]).length = n * (2 * r) := by
    rw [list_flatMap_length_const _ _ (2 * r) fun i _ => by
      rw [list_flatMap_length_const _ _ 2 fun t _ => rfl, List.length_finRange]; ring]
    simp
  simp only [List.length_append, List.length_map, List.length_finRange, haux]; ring

private def join2ToMon {n r : ℕ} (x y : Assignment n) (u : Fin n → Fin r → Bool) :
    Assignment (2 * n + n * r) := fun idx =>
  if h1 : idx.val < n then x ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * n then y ⟨idx.val - n, by omega⟩
  else
    let off := idx.val - 2 * n
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by
      subst h0; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
    have hlt : off < r * n := by
      have hidx : idx.val < 2 * n + n * r := idx.isLt
      have hmul : n * r = r * n := Nat.mul_comm n r
      dsimp [off]; omega
    u ⟨off / r, Nat.div_lt_of_lt_mul hlt⟩ ⟨off % r, Nat.mod_lt off hr⟩

private theorem join2ToMon_pos {n r : ℕ} (x y : Assignment n) (u : Fin n → Fin r → Bool)
    (i : Fin n) (hlt : i.val < 2 * n + n * r) :
    join2ToMon x y u ⟨i.val, hlt⟩ = x i := by
  dsimp [join2ToMon]; simp [i.isLt]

private theorem join2ToMon_neg {n r : ℕ} (x y : Assignment n) (u : Fin n → Fin r → Bool)
    (i : Fin n) (hlt : n + i.val < 2 * n + n * r) :
    join2ToMon x y u ⟨n + i.val, hlt⟩ = y i := by
  dsimp [join2ToMon]
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < 2 * n := by omega
  simp [h1, h2]

private theorem join2ToMon_aux {n r : ℕ} (x y : Assignment n) (u : Fin n → Fin r → Bool)
    (i : Fin n) (t : Fin r) :
    join2ToMon x y u (mon2AuxVar n r i t) = u i t := by
  dsimp [join2ToMon, mon2AuxVar]
  have h1 : ¬ (2 * n + i.val * r + t.val < n) := by omega
  have h2 : ¬ (2 * n + i.val * r + t.val < 2 * n) := by omega
  have hoff : 2 * n + i.val * r + t.val - 2 * n = i.val * r + t.val := by omega
  obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod i.val t.isLt
  simp only [h1, ↓reduceDIte, h2]
  exact congrArg₂ u (Fin.ext (by dsimp; rw [hoff, hdiv])) (Fin.ext (by dsimp; rw [hoff, hmod]))

private theorem join2ToMon_bijective (n r : ℕ) :
    Function.Bijective
      (fun p : (Assignment n × Assignment n) × (Fin n → Fin r → Bool) =>
        join2ToMon p.1.1 p.1.2 p.2) := by
  let split : Assignment (2 * n + n * r) →
      (Assignment n × Assignment n) × (Fin n → Fin r → Bool) := fun σ =>
    ((fun i => σ ⟨i.val, by omega⟩, fun i => σ ⟨n + i.val, by omega⟩),
     fun i t => σ (mon2AuxVar n r i t))
  refine ⟨fun p₁ p₂ h => ?_, fun σ => ⟨split σ, ?_⟩⟩
  · apply Prod.ext
    · apply Prod.ext
      · funext i
        have hi := congrFun h ⟨i.val, by omega⟩
        simpa [join2ToMon_pos p₁.1.1 p₁.1.2 p₁.2 i (by omega),
          join2ToMon_pos p₂.1.1 p₂.1.2 p₂.2 i (by omega)] using hi
      · funext i
        have hi := congrFun h ⟨n + i.val, by omega⟩
        simpa [join2ToMon_neg p₁.1.1 p₁.1.2 p₁.2 i (by omega),
          join2ToMon_neg p₂.1.1 p₂.1.2 p₂.2 i (by omega)] using hi
    · funext i t
      have hi := congrFun h (mon2AuxVar n r i t)
      simpa [join2ToMon_aux] using hi
  · funext idx
    by_cases h1 : idx.val < n
    · simp [split, join2ToMon, h1]
    · by_cases h2 : idx.val < 2 * n
      · dsimp [split, join2ToMon]
        simp only [h1, ↓reduceDIte, h2]
        exact congrArg σ (Fin.ext (by dsimp; omega))
      · have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by
          subst h0; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
        dsimp [split, join2ToMon, mon2AuxVar]
        simp only [h1, ↓reduceDIte, h2]
        have hdm := Nat.div_add_mod (idx.val - 2 * n) r
        have hmul : ((idx.val - 2 * n) / r) * r = r * ((idx.val - 2 * n) / r) := Nat.mul_comm _ _
        exact congrArg σ (Fin.ext (by dsimp; omega))

/-- Base validity of a pair `(x, y) : Assignment n × Assignment n` for `Ψ : TwoCNF n`:
every mapped clause of `Ψ` holds and `x i || y i = true` for all `i`. -/
def isBasePairValid {n : ℕ} (Ψ : TwoCNF n) (x y : Assignment n) : Bool :=
  (Ψ.all fun c =>
    (if c.1.2 then x c.1.1 else y c.1.1) || (if c.2.2 then x c.2.1 else y c.2.1)) &&
  ((List.finRange n).all fun i => x i || y i)

private theorem evalMon2SAT_mon2SATOfTwoCNF_iff {n : ℕ} (Ψ : TwoCNF n) (r : ℕ)
    (x y : Assignment n) (u : Fin n → Fin r → Bool) :
    evalMon2SAT (mon2SATOfTwoCNF Ψ r) (join2ToMon x y u) = true ↔
      isBasePairValid Ψ x y = true ∧
      ∀ i : Fin n, (x i = false ∨ y i = false) → ∀ t : Fin r, u i t = true := by
  unfold evalMon2SAT mon2SATOfTwoCNF isBasePairValid
  simp only [List.all_append, Bool.and_eq_true, List.all_map, Function.comp_def, List.all_eq_true,
    List.mem_finRange, true_implies]
  have hmap_lit : ∀ l : Lit2 n,
      join2ToMon x y u (mapLit2ToMon (m := 2 * n + n * r) (by omega) l) =
        if l.2 then x l.1 else y l.1 := by
    intro l; unfold mapLit2ToMon
    cases hl : l.2 <;> [simp [join2ToMon_neg]; simp [join2ToMon_pos]]
  have hclauses :
      (∀ c ∈ Ψ, evalMonClause2 (mapLit2ToMon (by omega) c.1, mapLit2ToMon (by omega) c.2)
          (join2ToMon x y u) = true) ↔
        (∀ c ∈ Ψ, ((if c.1.2 then x c.1.1 else y c.1.1) ||
          (if c.2.2 then x c.2.1 else y c.2.1)) = true) := by
    simp [evalMonClause2, hmap_lit]
  have hpairs :
      (∀ i : Fin n, evalMonClause2 (⟨i.val, by omega⟩, ⟨n + i.val, by omega⟩)
          (join2ToMon x y u) = true) ↔ (∀ i : Fin n, (x i || y i) = true) := by
    simp [evalMonClause2, join2ToMon_pos, join2ToMon_neg]
  have haux :
      (∀ c ∈ (List.finRange n).flatMap (fun i => (List.finRange r).flatMap fun t =>
          [(⟨i.val, by omega⟩, mon2AuxVar n r i t),
           (⟨n + i.val, by omega⟩, mon2AuxVar n r i t)]),
          evalMonClause2 c (join2ToMon x y u) = true) ↔
        ∀ i : Fin n, (x i = false ∨ y i = false) → ∀ t : Fin r, u i t = true := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro h i hxy t
      rcases hxy with hx | hy
      · have ht := h _ ⟨i, t, Or.inl rfl⟩
        simp only [evalMonClause2, join2ToMon_pos, join2ToMon_aux, hx, Bool.false_or] at ht
        exact ht
      · have ht := h _ ⟨i, t, Or.inr rfl⟩
        simp only [evalMonClause2, join2ToMon_neg, join2ToMon_aux, hy, Bool.false_or] at ht
        exact ht
    · rintro h c ⟨i, t, rfl | rfl⟩
      · simp only [evalMonClause2, join2ToMon_pos, join2ToMon_aux, Bool.or_eq_true]
        cases hx : x i <;> [exact Or.inr (h i (Or.inl hx) t); exact Or.inl rfl]
      · simp only [evalMonClause2, join2ToMon_neg, join2ToMon_aux, Bool.or_eq_true]
        cases hy : y i <;> [exact Or.inr (h i (Or.inr hy) t); exact Or.inl rfl]
  constructor
  · rintro ⟨⟨hc, hp⟩, ha⟩; exact ⟨⟨hclauses.mp hc, hpairs.mp hp⟩, haux.mp ha⟩
  · rintro ⟨⟨hc, hp⟩, ha⟩; exact ⟨⟨hclauses.mpr hc, hpairs.mpr hp⟩, haux.mpr ha⟩

/-- Number of variable indices `i` with `x i = true ∧ y i = true`. -/
def bothTrueCount {n : ℕ} (x y : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (x i && y i) = true).card

private theorem bothTrueCount_le {n : ℕ} (x y : Assignment n) : bothTrueCount x y ≤ n := by
  simpa [bothTrueCount, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n => (x i && y i) = true)

/-- Bucket count of base-valid `(x, y)` pairs with `bothTrueCount x y = k`. -/
def monBucket {n : ℕ} (Ψ : TwoCNF n) (k : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun p : Assignment n × Assignment n =>
    isBasePairValid Ψ p.1 p.2 = true ∧
      (⟨bothTrueCount p.1 p.2, Nat.lt_succ_of_le (bothTrueCount_le p.1 p.2)⟩ : Fin (n + 1)) = k).card

private theorem monBucket_zero_eq_satCount2 {n : ℕ} (Ψ : TwoCNF n) :
    monBucket Ψ 0 = satCount2 Ψ := by
  unfold monBucket satCount2
  rw [filter_allAssignments_eq_card]
  have hneg : ∀ {x y : Assignment n},
      isBasePairValid Ψ x y = true → bothTrueCount x y = 0 → y = fun i => !x i := by
    intro x y hv hb
    unfold bothTrueCount at hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
    unfold isBasePairValid at hv
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hv
    funext i
    have hor := hv.2 i (List.mem_finRange i)
    have hand := hb (Finset.mem_univ i)
    cases hx : x i <;> cases hy' : y i <;> simp_all
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨_, hval, hk⟩ := hp
    have hy := hneg hval (congrArg Fin.val hk)
    unfold isBasePairValid at hval
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hval
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold evalTwoCNF
    rw [List.all_eq_true]
    intro c hc
    have hcl := hval.1 c hc
    dsimp only at hy hcl
    simp only [evalClause2, evalLit2]
    rw [hy] at hcl
    cases hb1 : c.1.2 <;> cases hb2 : c.2.2 <;>
      cases h1 : x c.1.1 <;> cases h2 : x c.2.1 <;>
      simp [hb1, hb2, h1, h2] at hcl ⊢
  · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hxeq
    dsimp only at hxeq; subst hxeq
    rw [Finset.mem_filter] at h1 h2
    have hy1 := hneg h1.2.1 (congrArg Fin.val h1.2.2)
    have hy2 := hneg h2.2.1 (congrArg Fin.val h2.2.2)
    dsimp only at hy1 hy2
    rw [hy1, hy2]
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨(a, fun i => !a i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, rfl⟩
    · unfold isBasePairValid
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun c hc => ?_, fun i _ => by dsimp only; cases a i <;> rfl⟩
      have hcl := (List.all_eq_true.mp ha.2) c hc
      simp only [evalClause2, evalLit2] at hcl
      cases hb1 : c.1.2 <;> cases hb2 : c.2.2 <;>
        cases h1 : a c.1.1 <;> cases h2 : a c.2.1 <;>
        simp [hb1, hb2, h1, h2] at hcl ⊢
    · ext; simp [bothTrueCount]

/-- **Exact `#MONOTONE-2SAT` Polynomial Identity (`countMon2SAT_mon2SATOfTwoCNF`):**
`#Mon2SAT(mon2SATOfTwoCNF Ψ r) = ∑_{k=0}^n monBucket Ψ k · (2^r)^k`, with constant term
`#2SAT(Ψ)`. -/
theorem countMon2SAT_mon2SATOfTwoCNF {n : ℕ} (Ψ : TwoCNF n) (r : ℕ) :
    (countMon2SAT (mon2SATOfTwoCNF Ψ r) : ℚ) =
      ∑ k : Fin (n + 1), (monBucket Ψ k : ℚ) * ((2 : ℚ) ^ r) ^ k.val := by
  unfold countMon2SAT
  rw [filter_allAssignments_eq_card]
  have hcard_bij :
      (Finset.univ.filter fun σ : Assignment (2 * n + n * r) =>
        evalMon2SAT (mon2SATOfTwoCNF Ψ r) σ = true).card =
      (Finset.univ.filter fun p : (Assignment n × Assignment n) × (Fin n → Fin r → Bool) =>
        isBasePairValid Ψ p.1.1 p.1.2 = true ∧
        ∀ i : Fin n, (p.1.1 i = false ∨ p.1.2 i = false) → ∀ t : Fin r, p.2 i t = true).card := by
    refine Finset.card_bij (fun p _ => join2ToMon p.1.1 p.1.2 p.2) ?_ ?_ ?_ |>.symm
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (evalMon2SAT_mon2SATOfTwoCNF_iff Ψ r p.1.1 p.1.2 p.2).mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      exact (join2ToMon_bijective n r).1 h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨p, hp⟩ := (join2ToMon_bijective n r).2 σ
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
      rw [← hp] at hσ
      exact (evalMon2SAT_mon2SATOfTwoCNF_iff Ψ r p.1.1 p.1.2 p.2).mp hσ.2
  rw [hcard_bij]
  let basePairs := Finset.univ.filter fun xy : Assignment n × Assignment n =>
    isBasePairValid Ψ xy.1 xy.2 = true
  have hsigma :
      (Finset.univ.filter fun p : (Assignment n × Assignment n) × (Fin n → Fin r → Bool) =>
        isBasePairValid Ψ p.1.1 p.1.2 = true ∧
        ∀ i : Fin n, (p.1.1 i = false ∨ p.1.2 i = false) → ∀ t : Fin r, p.2 i t = true).card =
      ∑ xy ∈ basePairs,
        (Finset.univ.filter fun u : Fin n → Fin r → Bool =>
          ∀ i : Fin n, (xy.1 i && xy.2 i) = false → ∀ t : Fin r, u i t = true).card := by
    have hiff : ∀ (xy : Assignment n × Assignment n) (i : Fin n),
        (xy.1 i = false ∨ xy.2 i = false) ↔ (xy.1 i && xy.2 i) = false := fun xy i =>
      Iff.of_eq (Bool.and_eq_false_eq_eq_false_or_eq_false (xy.1 i) (xy.2 i)).symm
    have hfilt :
        (Finset.univ.filter fun p : (Assignment n × Assignment n) × (Fin n → Fin r → Bool) =>
          isBasePairValid Ψ p.1.1 p.1.2 = true ∧
          ∀ i : Fin n, (p.1.1 i = false ∨ p.1.2 i = false) → ∀ t : Fin r, p.2 i t = true) =
        Finset.univ.filter fun p : (Assignment n × Assignment n) × (Fin n → Fin r → Bool) =>
          isBasePairValid Ψ p.1.1 p.1.2 = true ∧
          ∀ i : Fin n, (p.1.1 i && p.1.2 i) = false → ∀ t : Fin r, p.2 i t = true := by
      ext p; simp [hiff]
    rw [hfilt]
    exact card_filter_prod_sigma (fun xy : Assignment n × Assignment n => isBasePairValid Ψ xy.1 xy.2 = true)
      (fun xy (u : Fin n → Fin r → Bool) =>
        ∀ i : Fin n, (xy.1 i && xy.2 i) = false → ∀ t : Fin r, u i t = true)
  rw [hsigma]
  have hfiber : ∀ xy : Assignment n × Assignment n,
      (Finset.univ.filter fun u : Fin n → Fin r → Bool =>
        ∀ i : Fin n, (xy.1 i && xy.2 i) = false → ∀ t : Fin r, u i t = true).card =
      (2 ^ r) ^ bothTrueCount xy.1 xy.2 := fun xy =>
    penaltyBlock_card (fun i => xy.1 i && xy.2 i) true
  simp_rw [hfiber]
  let key : Assignment n × Assignment n → Fin (n + 1) := fun xy =>
    ⟨bothTrueCount xy.1 xy.2, Nat.lt_succ_of_le (bothTrueCount_le xy.1 xy.2)⟩
  rw [sum_filter_eq_fiber_sum basePairs key]
  have hnat_sum :
      (∑ k : Fin (n + 1),
        ∑ xy ∈ basePairs.filter (fun xy => key xy = k), (2 ^ r) ^ bothTrueCount xy.1 xy.2) =
      ∑ k : Fin (n + 1), monBucket Ψ k * (2 ^ r) ^ k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∑ xy ∈ basePairs.filter (fun xy => key xy = k), (2 ^ r) ^ bothTrueCount xy.1 xy.2 =
        ∑ _xy ∈ basePairs.filter (fun xy => key xy = k), (2 ^ r) ^ k.val := by
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hk := congrArg Fin.val (Finset.mem_filter.mp hxy).2
      dsimp [key] at hk
      rw [hk]
    have hfil : basePairs.filter (fun xy => key xy = k) =
        Finset.univ.filter fun p : Assignment n × Assignment n =>
          isBasePairValid Ψ p.1 p.2 = true ∧ key p = k := by
      ext xy; simp [basePairs]
    rw [hc, Finset.sum_const, smul_eq_mul, hfil]
    rfl
  rw [hnat_sum]
  push_cast
  rfl

/-- **Valiant (1979b) `#2SAT ≤_T^p #MONOTONE-2SAT` Reduction (`val79_2sat_to_monotone2sat`):**
Recovers `#2SAT(Ψ)` from `n + 1` queries `mon2SATOfTwoCNF Ψ r` (`r = 0, …, n`). -/
def val79_2sat_to_monotone2sat :
    CountTuringRed twoSATSize mon2SATSize probTwoSAT probMon2SAT where
  queries x := (List.finRange (x.1 + 1)).map fun r =>
    ⟨2 * x.1 + x.1 * r.val, mon2SATOfTwoCNF x.2 r.val⟩
  eval x o :=
    recoverNatCoeffRat x.1 (fun r => (2 : ℚ) ^ r.val)
      (fun r => o ⟨2 * x.1 + x.1 * r.val, mon2SATOfTwoCNF x.2 r.val⟩) 0
  local_eval x o₁ o₂ ho := by
    refine recoverNatCoeffRat_congr _ _ (fun r => ?_) 0
    exact ho _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  correct x := by
    have hpts : Function.Injective (fun r : Fin (x.1 + 1) => (2 : ℚ) ^ r.val) :=
      strictMono_fin_inj two_pow_rat_strictMono
    have hvals : ∀ r : Fin (x.1 + 1),
        (probMon2SAT ⟨2 * x.1 + x.1 * r.val, mon2SATOfTwoCNF x.2 r.val⟩ : ℚ) =
          ∑ k : Fin (x.1 + 1), (monBucket x.2 k : ℚ) * ((2 : ℚ) ^ r.val) ^ k.val := by
      intro r
      exact countMon2SAT_mon2SATOfTwoCNF x.2 r.val
    rw [recoverNatCoeffRat_eq hpts hvals 0]
    exact monBucket_zero_eq_satCount2 x.2
  qC := 1
  qK := 1
  queries_len_le x := by
    simp only [List.length_map, List.length_finRange, twoSATSize, one_mul, pow_one]
    omega
  sC := 4
  sK := 2
  query_size_le x q hq := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    have hr : r.val ≤ x.1 := Nat.le_of_lt_succ r.isLt
    dsimp only [mon2SATSize, twoSATSize]
    rw [mon2SATOfTwoCNF_length]
    have h1 : x.1 * r.val ≤ x.1 * x.1 := Nat.mul_le_mul_left _ hr
    have h2 : x.1 * x.1 ≤ (x.1 + x.2.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- **Valiant (1979b) `#3SAT ≤_T^p #MONOTONE-2SAT` Reduction (`val79_3sat_to_monotone2sat`):**
Composes `val79_3sat_to_2sat` and `val79_2sat_to_monotone2sat` via `countTuringRed_trans`. -/
def val79_3sat_to_monotone2sat :
    CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT :=
  countTuringRed_trans val79_3sat_to_2sat val79_2sat_to_monotone2sat

/-! ### Part 2C: Exact Parsimonious Equivalences `#MONOTONE-2SAT ≡_pars #VERTEX-COVER ≡_pars #INDEPENDENT-SET` -/

/-- Whether variable `u : Fin n` is forced to `true` by a unit clause `(u, u) ∈ F`. -/
def isForcedMonVar {n : ℕ} (F : Mon2SATFormula n) (u : Fin n) : Bool :=
  F.any fun c => decide (c.1 = u ∧ c.2 = u)

/-- Duplicate-free list of unforced variables in `F : Mon2SATFormula n`. -/
def freeMonVars {n : ℕ} (F : Mon2SATFormula n) : List (Fin n) :=
  (List.finRange n).filter fun u => !isForcedMonVar F u

/-- Simple undirected graph `mon2SATGraph F` over the unforced variables of `F`. -/
def mon2SATGraph {n : ℕ} (F : Mon2SATFormula n) : SimpleGraphSpec (freeMonVars F).length where
  adj i j :=
    let vs := freeMonVars F
    let u := vs[i.val]'i.isLt
    let v := vs[j.val]'j.isLt
    decide (i ≠ j) && F.any fun c => decide ((c.1 = u ∧ c.2 = v) ∨ (c.1 = v ∧ c.2 = u))
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, or_comm]
  irrefl i := by simp

private theorem mem_freeMonVars_iff {n : ℕ} (F : Mon2SATFormula n) (u : Fin n) :
    u ∈ freeMonVars F ↔ isForcedMonVar F u = false := by
  simp [freeMonVars, List.mem_filter, List.mem_finRange]

/-- Exact parsimonious reduction `#MONOTONE-2SAT ≤_pars^p #VERTEX-COVER`. -/
def mon2SAT_to_vertexCover_pars :
    ParsimoniousRed mon2SATSize graphSize probMon2SAT probVertexCover where
  map x := ⟨(freeMonVars x.2).length, mon2SATGraph x.2⟩
  count_eq x := by
    rcases x with ⟨n, F⟩
    change countMon2SAT F = countVertexCover (mon2SATGraph F)
    rw [countVertexCover_eq_filter_assignments]
    unfold countMon2SAT
    rw [filter_allAssignments_eq_card, filter_allAssignments_eq_card]
    let vs := freeMonVars F
    have hnd : vs.Nodup := (List.nodup_finRange n).filter _
    let restrict : Assignment n → Assignment vs.length := fun a i => a (vs[i.val]'i.isLt)
    let lift : Assignment vs.length → Assignment n := fun b u =>
      match vs.findIdx? (fun v => decide (v = u)) with
      | some idx => if h : idx < vs.length then b ⟨idx, h⟩ else true
      | none => true
    have hfind_spec : ∀ (i : Fin vs.length),
        vs.findIdx? (fun v => decide (v = vs[i.val]'i.isLt)) = some i.val := by
      intro i
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨i.isLt, by simp, fun j hj => ?_⟩
      simp only [decide_eq_true_eq]
      intro hdup
      have hij : j = i.val := (List.Nodup.getElem_inj_iff hnd).mp hdup
      omega
    have hfind_mem : ∀ u ∈ vs, ∃ i : Fin vs.length, vs[i.val]'i.isLt = u ∧
        vs.findIdx? (fun v => decide (v = u)) = some i.val := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨i, hi⟩, rfl, hfind_spec ⟨i, hi⟩⟩
    have hfind_not_mem : ∀ u, u ∉ vs → vs.findIdx? (fun v => decide (v = u)) = none := by
      intro u hu
      cases h : vs.findIdx? (fun v => decide (v = u)) with
      | none => rfl
      | some idx =>
          exfalso
          have hmem := (List.findIdx?_eq_some_iff_getElem.mp h)
          apply hu
          have hget : vs[idx]'hmem.1 = u := by simpa using hmem.2.1
          rw [← hget]
          exact List.getElem_mem _
    have hlift_get : ∀ (b : Assignment vs.length) (i : Fin vs.length),
        lift b (vs[i.val]'i.isLt) = b i := fun b i => by simp [lift, hfind_spec i, i.isLt]
    have hlift_not : ∀ (b : Assignment vs.length) (u : Fin n), u ∉ vs → lift b u = true :=
      fun b u hu => by simp [lift, hfind_not_mem u hu]
    have hforced : ∀ {a : Assignment n}, evalMon2SAT F a = true →
        ∀ u : Fin n, isForcedMonVar F u = true → a u = true := by
      intro a ha u hfu
      unfold isForcedMonVar at hfu
      rw [List.any_eq_true] at hfu
      obtain ⟨c, hc, hcu⟩ := hfu
      simp only [decide_eq_true_eq] at hcu
      have hcl := (List.all_eq_true.mp ha) c hc
      simp only [evalMonClause2, hcu.1, hcu.2, Bool.or_self] at hcl
      exact hcl
    refine Finset.card_bij (fun a _ => restrict a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, decide_eq_true ?_⟩
      intro i j hadj
      dsimp only [mon2SATGraph] at hadj
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hadj
      obtain ⟨_, c, hc, hce⟩ := hadj
      have hcl := (List.all_eq_true.mp ha.2) c hc
      simp only [evalMonClause2, Bool.or_eq_true] at hcl
      simp only [mem_assignToFinset, restrict]
      simp only [decide_eq_true_eq] at hce
      rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change a vs[i.val] = true ∨ a vs[j.val] = true
        rw [← h1, ← h2]
        exact hcl
      · change a vs[i.val] = true ∨ a vs[j.val] = true
        rw [← h1, ← h2]
        exact hcl.symm
    · intro a₁ ha1 a₂ ha2 hreq
      rw [Finset.mem_filter] at ha1 ha2
      funext u
      by_cases hu : u ∈ vs
      · obtain ⟨i, hi, _⟩ := hfind_mem u hu
        rw [← hi]
        exact congrFun hreq i
      · have hfu : isForcedMonVar F u = true := by
          by_contra hf
          exact hu ((mem_freeMonVars_iff F u).mpr (Bool.eq_false_iff.mpr hf))
        exact (hforced ha1.2 u hfu).trans (hforced ha2.2 u hfu).symm
    · intro b hb
      rw [Finset.mem_filter, decide_eq_true_eq] at hb
      refine ⟨lift b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold evalMon2SAT
        rw [List.all_eq_true]
        intro c hc
        simp only [evalMonClause2, Bool.or_eq_true]
        by_cases h1 : c.1 ∈ vs
        · by_cases h2 : c.2 ∈ vs
          · obtain ⟨i, hi, _⟩ := hfind_mem c.1 h1
            obtain ⟨j, hj, _⟩ := hfind_mem c.2 h2
            have hij : i ≠ j := by
              intro heq; subst heq
              have hsame : c.1 = c.2 := hi.symm.trans hj
              have hfu : isForcedMonVar F c.1 = true := by
                unfold isForcedMonVar
                rw [List.any_eq_true]
                exact ⟨c, hc, by simp [hsame]⟩
              have hnm := (mem_freeMonVars_iff F c.1).mp h1
              rw [hfu] at hnm; cases hnm
            have hadj : (mon2SATGraph F).adj i j = true := by
              dsimp [mon2SATGraph]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
              exact ⟨hij, c, hc, Or.inl ⟨hi.symm, hj.symm⟩⟩
            have hvc := hb.2 i j hadj
            simp only [mem_assignToFinset] at hvc
            rw [← hi, ← hj, hlift_get, hlift_get]
            exact hvc
          · exact Or.inr (hlift_not b c.2 h2)
        · exact Or.inl (hlift_not b c.1 h1)
      · funext i
        exact hlift_get b i
  c := 1
  k := 1
  size_le x := by
    have hlen : (freeMonVars x.2).length ≤ x.1 := by
      calc (freeMonVars x.2).length
          ≤ (List.finRange x.1).length := List.length_filter_le _ _
        _ = x.1 := @List.length_finRange x.1
    dsimp only [graphSize, mon2SATSize]
    simp only [one_mul, pow_one]
    omega

/-- Canonical monotone `2-CNF` formula `graphToMon2SAT G` encoding edges `{u, v}` of `G`. -/
def graphToMon2SAT {n : ℕ} (G : SimpleGraphSpec n) : Mon2SATFormula n :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => G.adj u v).map (u, ·)

/-- Exact parsimonious reduction `#VERTEX-COVER ≤_pars^p #MONOTONE-2SAT`. -/
def vertexCover_to_mon2SAT_pars :
    ParsimoniousRed graphSize mon2SATSize probVertexCover probMon2SAT where
  map x := ⟨x.1, graphToMon2SAT x.2⟩
  count_eq x := by
    rcases x with ⟨n, G⟩
    change countVertexCover G = countMon2SAT (graphToMon2SAT G)
    rw [countVertexCover_eq_filter_assignments]
    unfold countMon2SAT
    congr 1
    refine List.filter_congr fun a _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold evalMon2SAT graphToMon2SAT
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, evalMonClause2, Bool.or_eq_true]
    constructor
    · intro hvc c hc
      obtain ⟨u, v, huv, rfl⟩ := hc
      simpa [mem_assignToFinset] using hvc u v huv
    · intro h u v huv
      simpa [mem_assignToFinset] using h (u, v) ⟨u, v, huv, rfl⟩
  c := 1
  k := 2
  size_le x := by
    have hlen : (graphToMon2SAT x.2).length ≤ x.1 * x.1 := by
      simpa [graphToMon2SAT] using list_flatMap_length_le (List.finRange x.1)
        (fun u => ((List.finRange x.1).filter fun v => x.2.adj u v).map (u, ·)) x.1
        (fun u _ => by rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp))
    dsimp only [mon2SATSize, graphSize]
    rw [one_mul, Nat.pow_two]
    nlinarith

/-- Exact parsimonious equivalence `#MONOTONE-2SAT ≡_pars^p #VERTEX-COVER`. -/
def mon2SAT_equiv_vertexCover_pars :
    ParsimoniousEquiv mon2SATSize graphSize probMon2SAT probVertexCover where
  toFun := mon2SAT_to_vertexCover_pars
  invFun := vertexCover_to_mon2SAT_pars

/-- Exact parsimonious reduction `#MONOTONE-2SAT ≤_pars^p #INDEPENDENT-SET`. -/
def mon2SAT_to_indSet_pars :
    ParsimoniousRed mon2SATSize graphSize probMon2SAT probIndSet :=
  parsimoniousRed_trans mon2SAT_to_vertexCover_pars vertexCover_equiv_indSet_pars.toFun

/-- Exact parsimonious reduction `#INDEPENDENT-SET ≤_pars^p #MONOTONE-2SAT`. -/
def indSet_to_mon2SAT_pars :
    ParsimoniousRed graphSize mon2SATSize probIndSet probMon2SAT :=
  parsimoniousRed_trans vertexCover_equiv_indSet_pars.invFun vertexCover_to_mon2SAT_pars

end Reduction1

/-! ## Section 3: Valiant's `#PerfMatch ≤_T^p #AllMatchings` via Pendant-Leaf Interpolation -/

section Reduction2

/-- Vertex index of leaf `(v, t)` in `attachLeaves G r`. -/
def leafVertIdx (V r : ℕ) (v : Fin V) (t : Fin r) : Fin (V + V * r) :=
  ⟨V + v.val * r + t.val, by
    have hv := v.isLt; have ht := t.isLt
    calc V + v.val * r + t.val < V + v.val * r + r := by omega
      _ = V + (v.val + 1) * r := by ring
      _ ≤ V + V * r := Nat.add_le_add_left (Nat.mul_le_mul_right r hv) _⟩

/-- Graph `G^{(r)}` obtained by attaching `r` pendant degree-1 leaves to every vertex of `G`. -/
def attachLeaves {V : ℕ} (G : SimpleGraphSpec V) (r : ℕ) : SimpleGraphSpec (V + V * r) where
  adj x y :=
    if hx : x.val < V then
      if hy : y.val < V then G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else
        if hr : 0 < r then decide (x.val = (y.val - V) / r) else false
    else
      if hy : y.val < V then
        if hr : 0 < r then decide (y.val = (x.val - V) / r) else false
      else false
  symm x y := by
    by_cases hx : x.val < V <;> by_cases hy : y.val < V <;> simp [hx, hy, G.symm]
  irrefl x := by
    by_cases hx : x.val < V <;> simp [hx, G.irrefl]

private theorem attachLeaves_orig_lt {V r : ℕ} (G : SimpleGraphSpec V) {x y : Fin (V + V * r)}
    (hx : x.val < V) (hy : y.val < V) :
    (attachLeaves G r).adj x y = G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  simp [attachLeaves, hx, hy]

private theorem leafVertIdx_inj (V r : ℕ) {v₁ v₂ : Fin V} {t₁ t₂ : Fin r}
    (h : leafVertIdx V r v₁ t₁ = leafVertIdx V r v₂ t₂) : v₁ = v₂ ∧ t₁ = t₂ := by
  have hval := congrArg Fin.val h
  dsimp [leafVertIdx] at hval
  obtain ⟨hd, hm⟩ := nat_mul_add_div_mod v₁.val t₁.isLt
  obtain ⟨hd2, hm2⟩ := nat_mul_add_div_mod v₂.val t₂.isLt
  have h1 : v₁.val * r + t₁.val = v₂.val * r + t₂.val := by omega
  have hdiv := congrArg (· / r) h1; rw [hd, hd2] at hdiv
  have hmod := congrArg (· % r) h1; rw [hm, hm2] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private def origEdgeEmbed (V r : ℕ) (e : EdgePair V) : EdgePair (V + V * r) :=
  ⟨(⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩), e.2⟩

private def leafEdge (V r : ℕ) (v : Fin V) (t : Fin r) : EdgePair (V + V * r) :=
  ⟨(⟨v.val, by omega⟩, leafVertIdx V r v t), by
    change v.val < V + v.val * r + t.val; omega⟩

private theorem origEdgeEmbed_inj (V r : ℕ) : Function.Injective (origEdgeEmbed V r) := by
  intro e₁ e₂ h
  apply Subtype.ext; ext
  · exact congrArg (fun e : EdgePair (V + V * r) => e.1.1.val) h
  · exact congrArg (fun e : EdgePair (V + V * r) => e.1.2.val) h

private theorem leafEdge_inj (V r : ℕ) :
    Function.Injective (fun p : Fin V × Fin r => leafEdge V r p.1 p.2) := by
  rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ h
  have hv := congrArg (fun e : EdgePair (V + V * r) => e.1.2) h
  obtain ⟨rfl, rfl⟩ := leafVertIdx_inj V r hv
  rfl

private theorem origEdge_ne_leafEdge (V r : ℕ) (e : EdgePair V) (v : Fin V) (t : Fin r) :
    origEdgeEmbed V r e ≠ leafEdge V r v t := by
  intro h
  have h2 := congrArg (fun e' : EdgePair (V + V * r) => e'.1.2.val) h
  dsimp [origEdgeEmbed, leafEdge, leafVertIdx] at h2
  have := e.1.2.isLt
  omega

/-- Whether vertex `v : Fin V` is covered by an edge of matching `M`. -/
def isVertSaturated {V : ℕ} (M : Finset (EdgePair V)) (v : Fin V) : Bool :=
  decide (∃ e ∈ M, e.1.1 = v ∨ e.1.2 = v)

private theorem isVertSaturated_card {V : ℕ} {G : SimpleGraphSpec V}
    {M : Finset (EdgePair V)} (hM : isMatching G M) :
    (Finset.univ.filter fun v : Fin V => isVertSaturated M v = true).card = 2 * M.card := by
  let leftVert : EdgePair V → Fin V := fun e => e.1.1
  let rightVert : EdgePair V → Fin V := fun e => e.1.2
  have hinjL : Set.InjOn leftVert M := by
    intro e₁ he1 e₂ he2 h
    by_contra hne
    have hd := hM.2 e₁ he1 e₂ he2 hne
    simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
    exact hd.1 h
  have hinjR : Set.InjOn rightVert M := by
    intro e₁ he1 e₂ he2 h
    by_contra hne
    have hd := hM.2 e₁ he1 e₂ he2 hne
    simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
    exact hd.2.2.2 h
  have hdisj : Disjoint (M.image leftVert) (M.image rightVert) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨e₂, he2, heq⟩ := Finset.mem_image.mp hv2
    by_cases hne : e₁ = e₂
    · subst hne
      have hlt : e₁.1.1 < e₁.1.2 := e₁.2
      dsimp only [leftVert, rightVert] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · have hd := hM.2 e₁ he1 e₂ he2 hne
      simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
      exact hd.2.1 heq.symm
  have hunion : (Finset.univ.filter fun v : Fin V => isVertSaturated M v = true) =
      M.image leftVert ∪ M.image rightVert := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isVertSaturated, decide_eq_true_eq,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨e, he, Or.inl rfl⟩
      · exact ⟨e, he, Or.inr rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjL,
    Finset.card_image_of_injOn hinjR]
  ring

private def combineMatching {V r : ℕ} (M : Finset (EdgePair V)) (f : Fin V → Option (Fin r)) :
    Finset (EdgePair (V + V * r)) :=
  M.image (origEdgeEmbed V r) ∪
    (Finset.univ.filter fun v : Fin V => (f v).isSome).attach.image
      fun (v : { x : Fin V // x ∈ Finset.univ.filter fun v : Fin V => (f v).isSome }) =>
        let hv : (f v.1).isSome = true := (Finset.mem_filter.mp v.2).2
        leafEdge V r v.1 ((f v.1).get hv)

private theorem mem_combineMatching_iff {V r : ℕ} (M : Finset (EdgePair V))
    (f : Fin V → Option (Fin r)) (e : EdgePair (V + V * r)) :
    e ∈ combineMatching M f ↔
      (∃ e₀ ∈ M, origEdgeEmbed V r e₀ = e) ∨
      (∃ v : Fin V, ∃ t : Fin r, f v = some t ∧ leafEdge V r v t = e) := by
  unfold combineMatching
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩)
    · exact Or.inl ⟨e₀, he₀, rfl⟩
    · have hsome : (f v).isSome = true := (Finset.mem_filter.mp hv).2
      exact Or.inr ⟨v, (f v).get hsome, (Option.some_get hsome).symm, rfl⟩
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨v, t, hfv, rfl⟩)
    · exact Or.inl ⟨e₀, he₀, rfl⟩
    · refine Or.inr ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩⟩, ?_⟩
      simp [hfv]

private theorem attachLeaves_matching_iff {V r : ℕ} (G : SimpleGraphSpec V)
    (M : Finset (EdgePair V)) (f : Fin V → Option (Fin r)) :
    isMatching (attachLeaves G r) (combineMatching M f) ↔
      isMatching G M ∧ ∀ v : Fin V, isVertSaturated M v = true → f v = none := by
  constructor
  · intro hcm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      have hadj := hcm.1 (origEdgeEmbed V r e)
        ((mem_combineMatching_iff M f _).mpr (Or.inl ⟨e, he, rfl⟩))
      dsimp [origEdgeEmbed, attachLeaves] at hadj
      simpa [e.1.1.isLt, e.1.2.isLt] using hadj
    · intro e₁ he1 e₂ he2 hne
      have hd := hcm.2 (origEdgeEmbed V r e₁)
        ((mem_combineMatching_iff M f _).mpr (Or.inl ⟨e₁, he1, rfl⟩))
        (origEdgeEmbed V r e₂)
        ((mem_combineMatching_iff M f _).mpr (Or.inl ⟨e₂, he2, rfl⟩))
        (fun h => hne (origEdgeEmbed_inj V r h))
      rw [edgePairsDisjoint, decide_eq_true_eq] at hd ⊢
      exact ⟨fun h => hd.1 (Fin.ext (congrArg (Fin.val : Fin V → ℕ) h)),
        fun h => hd.2.1 (Fin.ext (congrArg (Fin.val : Fin V → ℕ) h)),
        fun h => hd.2.2.1 (Fin.ext (congrArg (Fin.val : Fin V → ℕ) h)),
        fun h => hd.2.2.2 (Fin.ext (congrArg (Fin.val : Fin V → ℕ) h))⟩
    · intro v hsat
      cases hfv : f v with
      | none => rfl
      | some t =>
          exfalso
          simp only [isVertSaturated, decide_eq_true_eq] at hsat
          obtain ⟨e, he, rfl | rfl⟩ := hsat
          · have hd := hcm.2 (origEdgeEmbed V r e)
              ((mem_combineMatching_iff M f _).mpr (Or.inl ⟨e, he, rfl⟩))
              (leafEdge V r e.1.1 t)
              ((mem_combineMatching_iff M f _).mpr (Or.inr ⟨e.1.1, t, hfv, rfl⟩))
              (origEdge_ne_leafEdge V r e e.1.1 t)
            rw [edgePairsDisjoint, decide_eq_true_eq] at hd
            exact hd.1 rfl
          · have hd := hcm.2 (origEdgeEmbed V r e)
              ((mem_combineMatching_iff M f _).mpr (Or.inl ⟨e, he, rfl⟩))
              (leafEdge V r e.1.2 t)
              ((mem_combineMatching_iff M f _).mpr (Or.inr ⟨e.1.2, t, hfv, rfl⟩))
              (origEdge_ne_leafEdge V r e e.1.2 t)
            rw [edgePairsDisjoint, decide_eq_true_eq] at hd
            exact hd.2.2.1 rfl
  · rintro ⟨hM, hsat⟩
    have hnot_sat : ∀ (a : EdgePair V) (v : Fin V), a ∈ M → (∃ t, f v = some t) →
        a.1.1 ≠ v ∧ a.1.2 ≠ v := by
      rintro a v ha ⟨t, ht⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hs := hsat v (decide_eq_true ⟨a, ha, Or.inl h⟩); rw [ht] at hs; cases hs
      · have hs := hsat v (decide_eq_true ⟨a, ha, Or.inr h⟩); rw [ht] at hs; cases hs
    refine ⟨?_, ?_⟩
    · intro e he
      rcases (mem_combineMatching_iff M f e).mp he with ⟨e₀, he₀, rfl⟩ | ⟨v, t, _, rfl⟩
      · dsimp [origEdgeEmbed, attachLeaves]
        simp [e₀.1.1.isLt, e₀.1.2.isLt, hM.1 e₀ he₀]
      · dsimp [leafEdge, attachLeaves, leafVertIdx]
        have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
        obtain ⟨hdiv, _⟩ := nat_mul_add_div_mod v.val t.isLt
        have h1 : ¬ (V + v.val * r + t.val < V) := by omega
        have hsub : V + v.val * r + t.val - V = v.val * r + t.val := by omega
        simp [v.isLt, h1, hr, hsub, hdiv]
    · have hdisj_sym : ∀ {e₁ e₂ : EdgePair (V + V * r)},
          edgePairsDisjoint e₁ e₂ = true → edgePairsDisjoint e₂ e₁ = true := by
        intro e₁ e₂ h; simp only [edgePairsDisjoint, decide_eq_true_eq] at h ⊢
        exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      have hdisj_ol : ∀ {a : EdgePair V} {v : Fin V} {t : Fin r}, a ∈ M → f v = some t →
          edgePairsDisjoint (origEdgeEmbed V r a) (leafEdge V r v t) = true := by
        intro a v t ha hfv
        obtain ⟨hnv1, hnv2⟩ := hnot_sat a v ha ⟨t, hfv⟩
        rw [edgePairsDisjoint, decide_eq_true_eq]
        exact ⟨fun h => hnv1 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => by have hv := congrArg (Fin.val : Fin (V + V * r) → ℕ) h
                      dsimp [origEdgeEmbed, leafEdge, leafVertIdx] at hv; have := a.1.1.isLt; omega,
          fun h => hnv2 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => by have hv := congrArg (Fin.val : Fin (V + V * r) → ℕ) h
                      dsimp [origEdgeEmbed, leafEdge, leafVertIdx] at hv; have := a.1.2.isLt; omega⟩
      intro e₁ he1 e₂ he2 hne
      rcases (mem_combineMatching_iff M f e₁).mp he1 with ⟨a₁, ha1, rfl⟩ | ⟨v₁, t₁, hf1, rfl⟩ <;>
        rcases (mem_combineMatching_iff M f e₂).mp he2 with ⟨a₂, ha2, rfl⟩ | ⟨v₂, t₂, hf2, rfl⟩
      · have hd := hM.2 a₁ ha1 a₂ ha2 (fun h => hne (by subst h; rfl))
        rw [edgePairsDisjoint, decide_eq_true_eq] at hd ⊢
        exact ⟨fun h => hd.1 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => hd.2.1 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => hd.2.2.1 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => hd.2.2.2 (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h))⟩
      · exact hdisj_ol ha1 hf2
      · exact hdisj_sym (hdisj_ol ha2 hf1)
      · have hvne : v₁ ≠ v₂ := fun heq => by subst heq; rw [hf1] at hf2; cases hf2; exact hne rfl
        rw [edgePairsDisjoint, decide_eq_true_eq]
        refine ⟨fun h => hvne (Fin.ext (congrArg (Fin.val : Fin (V + V * r) → ℕ) h)),
          fun h => by have hv := congrArg (Fin.val : Fin (V + V * r) → ℕ) h
                      dsimp [leafEdge, leafVertIdx] at hv; have := v₁.isLt; omega,
          fun h => by have hv := congrArg (Fin.val : Fin (V + V * r) → ℕ) h
                      dsimp [leafEdge, leafVertIdx] at hv; have := v₂.isLt; omega,
          fun h => hvne (leafVertIdx_inj V r h).1⟩

private theorem attachLeaves_matching_decompose {V r : ℕ} {G : SimpleGraphSpec V}
    {M' : Finset (EdgePair (V + V * r))} (hM' : isMatching (attachLeaves G r) M') :
    ∃ (M : Finset (EdgePair V)) (f : Fin V → Option (Fin r)),
      M' = combineMatching M f ∧ isMatching G M ∧
      (∀ v : Fin V, isVertSaturated M v = true → f v = none) := by
  let M : Finset (EdgePair V) :=
    Finset.univ.filter fun e => origEdgeEmbed V r e ∈ M'
  let f : Fin V → Option (Fin r) := fun v =>
    (List.finRange r).find? fun t => decide (leafEdge V r v t ∈ M')
  have huniq : ∀ v t₁ t₂, leafEdge V r v t₁ ∈ M' → leafEdge V r v t₂ ∈ M' → t₁ = t₂ := by
    intro v t₁ t₂ ht1 ht2
    by_contra hne
    have hne_e : leafEdge V r v t₁ ≠ leafEdge V r v t₂ := fun h =>
      hne (leafVertIdx_inj V r (congrArg (fun e => e.1.2) h)).2
    have hd := hM'.2 _ ht1 _ ht2 hne_e
    simp [edgePairsDisjoint, leafEdge] at hd
  have hf_iff : ∀ v t, f v = some t ↔ leafEdge V r v t ∈ M' := by
    intro v t
    constructor
    · intro h; simpa using List.find?_some h
    · intro hm
      cases hopt : f v with
      | some t' =>
          have hm' := List.find?_some hopt
          simp only [decide_eq_true_eq] at hm'
          rw [huniq v t' t hm' hm]
      | none =>
          exfalso
          have hf := List.find?_eq_none.mp hopt t (List.mem_finRange t)
          simp [hm] at hf
  have heq : M' = combineMatching M f := by
    ext e
    rw [mem_combineMatching_iff]
    constructor
    · intro he
      have hadj := hM'.1 e he
      dsimp [attachLeaves] at hadj
      by_cases h1 : e.1.1.val < V <;> by_cases h2 : e.1.2.val < V
      · let e₀ : EdgePair V := ⟨(⟨e.1.1.val, h1⟩, ⟨e.1.2.val, h2⟩), e.2⟩
        have he₀_eq : origEdgeEmbed V r e₀ = e := Subtype.ext (Prod.ext rfl rfl)
        exact Or.inl ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_eq ▸ he⟩, he₀_eq⟩
      · simp only [h1, ↓reduceDIte, h2] at hadj
        split_ifs at hadj with hr
        simp only [decide_eq_true_eq] at hadj
        let v : Fin V := ⟨e.1.1.val, h1⟩
        let t : Fin r := ⟨(e.1.2.val - V) % r, Nat.mod_lt _ hr⟩
        have he_leaf : leafEdge V r v t = e := by
          apply Subtype.ext; ext
          · rfl
          · dsimp [leafEdge, leafVertIdx, v, t]
            have hdm := Nat.div_add_mod (e.1.2.val - V) r
            rw [Nat.mul_comm, ← hadj] at hdm
            omega
        exact Or.inr ⟨v, t, (hf_iff v t).mpr (he_leaf ▸ he), he_leaf⟩
      · exfalso; have : e.1.1.val < e.1.2.val := e.2; omega
      · simp [h1, h2] at hadj
    · rintro (⟨e₀, he₀, rfl⟩ | ⟨v, t, hft, rfl⟩)
      · exact (Finset.mem_filter.mp he₀).2
      · exact (hf_iff v t).mp hft
  have hcm := (attachLeaves_matching_iff G M f).mp (heq ▸ hM')
  exact ⟨M, f, heq, hcm.1, hcm.2⟩

private theorem combineMatching_inj {V r : ℕ}
    {M₁ M₂ : Finset (EdgePair V)} {f₁ f₂ : Fin V → Option (Fin r)}
    (h : combineMatching M₁ f₁ = combineMatching M₂ f₂) : M₁ = M₂ ∧ f₁ = f₂ := by
  have hM : M₁ = M₂ := by
    ext e
    have hm := congrArg (fun S => origEdgeEmbed V r e ∈ S) h
    simp only [mem_combineMatching_iff] at hm
    have lhs : (∃ e₀ ∈ M₁, origEdgeEmbed V r e₀ = origEdgeEmbed V r e) ↔ e ∈ M₁ :=
      ⟨fun ⟨e₀, he₀, h⟩ => origEdgeEmbed_inj V r h ▸ he₀, fun he => ⟨e, he, rfl⟩⟩
    have rhs : (∃ e₀ ∈ M₂, origEdgeEmbed V r e₀ = origEdgeEmbed V r e) ↔ e ∈ M₂ :=
      ⟨fun ⟨e₀, he₀, h⟩ => origEdgeEmbed_inj V r h ▸ he₀, fun he => ⟨e, he, rfl⟩⟩
    have noL : ¬ ∃ v t, f₁ v = some t ∧ leafEdge V r v t = origEdgeEmbed V r e := by
      rintro ⟨v, t, _, heq⟩; exact origEdge_ne_leafEdge V r e v t heq.symm
    have noR : ¬ ∃ v t, f₂ v = some t ∧ leafEdge V r v t = origEdgeEmbed V r e := by
      rintro ⟨v, t, _, heq⟩; exact origEdge_ne_leafEdge V r e v t heq.symm
    simp only [lhs, rhs, noL, noR, or_false] at hm
    exact eq_iff_iff.mp hm
  refine ⟨hM, funext fun v => ?_⟩
  cases hf1 : f₁ v with
  | none =>
      cases hf2 : f₂ v with
      | none => rfl
      | some t₂ =>
          exfalso
          have hm := congrArg (fun S => leafEdge V r v t₂ ∈ S) h
          simp only [mem_combineMatching_iff] at hm
          have hmem2 : leafEdge V r v t₂ ∈ combineMatching M₂ f₂ :=
            (mem_combineMatching_iff M₂ f₂ _).mpr (Or.inr ⟨v, t₂, hf2, rfl⟩)
          rw [← h] at hmem2
          rcases (mem_combineMatching_iff M₁ f₁ _).mp hmem2 with ⟨e₀, _, heq⟩ | ⟨v', t', hft, heq⟩
          · exact origEdge_ne_leafEdge V r e₀ v t₂ heq
          · have hvt := leafVertIdx_inj V r (congrArg (fun e => e.1.2) heq)
            rw [hvt.1, hf1] at hft; cases hft
  | some t₁ =>
      have hmem1 : leafEdge V r v t₁ ∈ combineMatching M₁ f₁ :=
        (mem_combineMatching_iff M₁ f₁ _).mpr (Or.inr ⟨v, t₁, hf1, rfl⟩)
      rw [h] at hmem1
      rcases (mem_combineMatching_iff M₂ f₂ _).mp hmem1 with ⟨e₀, _, heq⟩ | ⟨v', t', hft, heq⟩
      · exact False.elim (origEdge_ne_leafEdge V r e₀ v t₁ heq)
      · have hvt := leafVertIdx_inj V r (congrArg (fun e => e.1.2) heq)
        rw [hvt.1, hvt.2] at hft
        exact hft.symm

/-- **Valiant (1979b) Matching-Polynomial Pendant-Leaf Identity (`countMatchings_attachLeaves_eq`):**
For every `2n`-vertex graph `G` and every `r : ℕ`,
`#Match(G^{(r)}) = ∑_{k=0}^n m_k(G) · (r + 1)^{2(n - k)}`. -/
theorem countMatchings_attachLeaves_eq {n : ℕ} (G : SimpleGraphSpec (2 * n)) (r : ℕ) :
    (countMatchings (attachLeaves G r) : ℚ) =
      ∑ j : Fin (2 * n + 1),
        ((if j.val % 2 = 0 then countMatchingsK G (n - j.val / 2) else 0 : ℕ) : ℚ) *
          ((r + 1 : ℕ) : ℚ) ^ j.val := by
  let validM := Finset.univ.filter fun M : Finset (EdgePair (2 * n)) => isMatching G M
  have hbij : countMatchings (attachLeaves G r) =
      ∑ M ∈ validM,
        (Finset.univ.filter fun f : Fin (2 * n) → Option (Fin r) =>
          ∀ v : Fin (2 * n), isVertSaturated M v = true → f v = none).card := by
    unfold countMatchings
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => combineMatching p.1 p.2) ?_ ?_ ?_ |>.symm
    · rintro ⟨M, f⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (attachLeaves_matching_iff G M f).mpr ⟨hp.1.2, hp.2.2⟩⟩
    · rintro ⟨M₁, f₁⟩ _ ⟨M₂, f₂⟩ _ h
      obtain ⟨rfl, rfl⟩ := combineMatching_inj h
      rfl
    · intro M' hM'
      rw [Finset.mem_filter] at hM'
      obtain ⟨M, f, rfl, hGm, hsat⟩ := attachLeaves_matching_decompose hM'.2
      refine ⟨⟨M, f⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat⟩⟩, rfl⟩
  have hcard_le : ∀ {M : Finset (EdgePair (2 * n))}, isMatching G M → M.card ≤ n := by
    intro M hM
    have hsat := isVertSaturated_card hM
    have hle : (Finset.univ.filter fun v : Fin (2 * n) => isVertSaturated M v = true).card ≤
        (Finset.univ : Finset (Fin (2 * n))).card := Finset.card_le_univ _
    rw [hsat, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hfiber : ∀ M ∈ validM,
      (Finset.univ.filter fun f : Fin (2 * n) → Option (Fin r) =>
        ∀ v : Fin (2 * n), isVertSaturated M v = true → f v = none).card =
      (r + 1) ^ (2 * (n - M.card)) := by
    intro M hM
    rw [Finset.mem_filter] at hM
    rw [finset_card_pi_filter (P := fun v x => isVertSaturated M v = true → x = none)]
    have hterm : ∀ v : Fin (2 * n),
        (Finset.univ.filter fun x : Option (Fin r) =>
          isVertSaturated M v = true → x = none).card =
        if !isVertSaturated M v then r + 1 else 1 := by
      intro v
      cases hs : isVertSaturated M v
      · simp [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_implies]
        have hu : (Finset.univ.filter fun x : Option (Fin r) => x = none) = {none} := by ext x; simp
        rw [hu, Finset.card_singleton]
    simp_rw [hterm, prod_ite_pow_card]
    congr 1
    have hsat_card := isVertSaturated_card hM.2
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (p := fun v => isVertSaturated M v = true)
    rw [Finset.card_univ, Fintype.card_fin, hsat_card] at hpart
    have hfeq : (Finset.univ.filter fun v : Fin (2 * n) => (!isVertSaturated M v) = true) =
        Finset.univ.filter fun v : Fin (2 * n) => ¬ (isVertSaturated M v = true) := by
      ext v; simp
    rw [hfeq]; omega
  rw [hbij, Finset.sum_congr rfl hfiber]
  let key : Finset (EdgePair (2 * n)) → Fin (2 * n + 1) := fun M =>
    ⟨2 * (n - M.card), by omega⟩
  rw [sum_filter_eq_fiber_sum validM key (fun M => (r + 1) ^ (2 * (n - M.card)))]
  have hnat :
      (∑ j : Fin (2 * n + 1),
        ∑ M ∈ validM.filter (fun M => key M = j), (r + 1) ^ (2 * (n - M.card))) =
      ∑ j : Fin (2 * n + 1),
        (if j.val % 2 = 0 then countMatchingsK G (n - j.val / 2) else 0) * (r + 1) ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hev : j.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hcard_eq :
          (validM.filter fun M => key M = j).card = countMatchingsK G (n - j.val / 2) := by
        unfold countMatchingsK; congr 1; ext M
        simp only [validM, Finset.mem_filter, Finset.mem_univ, true_and, key, Fin.ext_iff]
        exact ⟨fun ⟨hM, hk⟩ => ⟨hM, by have := hcard_le hM; omega⟩, fun ⟨hM, hc⟩ => ⟨hM, by omega⟩⟩
      have hsum_c :
          ∑ M ∈ validM.filter (fun M => key M = j), (r + 1) ^ (2 * (n - M.card)) =
          ∑ _M ∈ validM.filter (fun M => key M = j), (r + 1) ^ j.val := by
        refine Finset.sum_congr rfl fun M hM => ?_
        have hk := congrArg Fin.val (Finset.mem_filter.mp hM).2
        dsimp [key] at hk; rw [hk]
      rw [hsum_c, Finset.sum_const, smul_eq_mul, hcard_eq]
    · simp only [hev, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun M hM => ?_
      exfalso
      have hk := congrArg Fin.val (Finset.mem_filter.mp hM).2
      dsimp [key] at hk
      omega
  rw [hnat]
  push_cast
  rfl

/-- **Valiant (1979b) `#PerfMatch ≤_T^p #AllMatchings` Reduction (`val79_perfMatch_to_allMatchings`):**
Queries `#ALL-MATCHINGS(G^{(r)})` at `r = 0, …, 2n` and recovers `#PerfMatch(G) = m_n(G)` via
computable Vandermonde interpolation at `r + 1`. -/
def val79_perfMatch_to_allMatchings :
    CountTuringRed evenGraphSize graphSize probPerfMatch probAllMatchings where
  queries x := (List.finRange (2 * x.1 + 1)).map fun r =>
    ⟨2 * x.1 + (2 * x.1) * r.val, attachLeaves x.2 r.val⟩
  eval x o :=
    recoverNatCoeffRat (2 * x.1) (fun r => ((r.val + 1 : ℕ) : ℚ))
      (fun r => o ⟨2 * x.1 + (2 * x.1) * r.val, attachLeaves x.2 r.val⟩) 0
  local_eval x o₁ o₂ ho := by
    refine recoverNatCoeffRat_congr _ _ (fun r => ?_) 0
    exact ho _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  correct x := by
    have hpts : Function.Injective (fun r : Fin (2 * x.1 + 1) => ((r.val + 1 : ℕ) : ℚ)) :=
      strictMono_fin_inj nat_succ_rat_strictMono
    have hvals : ∀ r : Fin (2 * x.1 + 1),
        (probAllMatchings ⟨2 * x.1 + (2 * x.1) * r.val, attachLeaves x.2 r.val⟩ : ℚ) =
          ∑ j : Fin (2 * x.1 + 1),
            ((if j.val % 2 = 0 then countMatchingsK x.2 (x.1 - j.val / 2) else 0 : ℕ) : ℚ) *
              (((r.val + 1 : ℕ) : ℚ)) ^ j.val := by
      intro r
      exact countMatchings_attachLeaves_eq x.2 r.val
    rw [recoverNatCoeffRat_eq hpts hvals 0]
    simp [probPerfMatch, countPerfMatch]
  qC := 2
  qK := 1
  queries_len_le x := by
    simp only [List.length_map, List.length_finRange, evenGraphSize, pow_one]
    omega
  sC := 4
  sK := 2
  query_size_le x q hq := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    have hr : r.val ≤ 2 * x.1 := Nat.le_of_lt_succ r.isLt
    dsimp only [graphSize, evenGraphSize]
    have h1 : (2 * x.1) * r.val ≤ (2 * x.1) * (2 * x.1) := Nat.mul_le_mul_left _ hr
    have h2 : x.1 * x.1 ≤ (x.1 + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- **Valiant (1979b) `#01-PERMANENT ≤_T^p #ALL-MATCHINGS` (`val79_perm01_to_allMatchings`):**
Composes `perm01_to_perfMatch_pars` with `val79_perfMatch_to_allMatchings`. -/
def val79_perm01_to_allMatchings :
    CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed perm01_to_perfMatch_pars)
    val79_perfMatch_to_allMatchings

end Reduction2

/-! ## Section 4: Valiant–Provan–Ball `#2SAT ≤_T^p #BIP-VC ≤_T^p #ST-CONNECTEDNESS` -/

section Reduction3

/-! ### Part 4A: `#2SAT ≤_T^p #BIPARTITE-VERTEX-COVER` (`val79_2sat_to_bipVC`) -/

/-- Same-sign positive clauses `(x_u ∨ x_v)` in `Ψ : TwoCNF n`. -/
def posClauses2 {n : ℕ} (Ψ : TwoCNF n) : TwoCNF n :=
  Ψ.filter fun c => c.1.2 && c.2.2

/-- Same-sign negative clauses `(¬x_u ∨ ¬x_v)` in `Ψ : TwoCNF n`. -/
def negClauses2 {n : ℕ} (Ψ : TwoCNF n) : TwoCNF n :=
  Ψ.filter fun c => (!c.1.2) && (!c.2.2)

private def posCl {n : ℕ} (Ψ : TwoCNF n) (j : Fin (posClauses2 Ψ).length) : Clause2 n :=
  let L := posClauses2 Ψ; L[j.val]'j.isLt

private def negCl {n : ℕ} (Ψ : TwoCNF n) (j : Fin (negClauses2 Ψ).length) : Clause2 n :=
  let L := negClauses2 Ψ; L[j.val]'j.isLt

/-- Bipartite gadget graph `bipVCGraphOfTwoCNF Ψ r s` with `n + n * r + |posClauses| * s` left
vertices and `n + n * r + |negClauses| * s` right vertices. -/
def bipVCGraphOfTwoCNF {n : ℕ} (Ψ : TwoCNF n) (r s : ℕ) :
    BipGraph (n + n * r + (posClauses2 Ψ).length * s)
      (n + n * r + (negClauses2 Ψ).length * s) where
  adj x y :=
    if hx0 : x.val < n then
      let i : Fin n := ⟨x.val, hx0⟩
      if hy0 : y.val < n then
        let j : Fin n := ⟨y.val, hy0⟩
        decide (i = j) ||
          Ψ.any fun c => decide ((c.1 = (i, true) ∧ c.2 = (j, false)) ∨
            (c.2 = (i, true) ∧ c.1 = (j, false)))
      else if _hy1 : y.val < n + n * r then
        let off := y.val - n
        if _ : 0 < r then decide (i.val = off / r) else false
      else
        let off := y.val - (n + n * r)
        if _ : 0 < s then
          let j := off / s
          if hj : j < (negClauses2 Ψ).length then
            let c := negCl Ψ ⟨j, hj⟩
            decide (c.1.1 = i ∨ c.2.1 = i)
          else false
        else false
    else if _hx1 : x.val < n + n * r then
      let off := x.val - n
      if _ : 0 < r then
        let i := off / r
        let t := off % r
        if _hy0 : y.val < n then
          decide (y.val = i)
        else if _hy1 : y.val < n + n * r then
          let offy := y.val - n
          decide (offy / r = i ∧ offy % r = t)
        else false
      else false
    else
      let off := x.val - (n + n * r)
      if _ : 0 < s then
        let j := off / s
        if hj : j < (posClauses2 Ψ).length then
          if hy0 : y.val < n then
            let i : Fin n := ⟨y.val, hy0⟩
            let c := posCl Ψ ⟨j, hj⟩
            decide (c.1.1 = i ∨ c.2.1 = i)
          else false
        else false
      else false

private def bipJoinSide {n m r s : ℕ} (base : Assignment n) (g : Fin n → Fin r → Bool)
    (aux : Fin m → Fin s → Bool) : Assignment (n + n * r + m * s) := fun idx =>
  if h0 : idx.val < n then base ⟨idx.val, h0⟩
  else if h1 : idx.val < n + n * r then
    let off := idx.val - n
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0' => by
      subst h0'; have := h1; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
    have hlt : off < r * n := by rw [Nat.mul_comm]; dsimp [off]; omega
    g ⟨off / r, Nat.div_lt_of_lt_mul hlt⟩ ⟨off % r, Nat.mod_lt _ hr⟩
  else
    let off := idx.val - (n + n * r)
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0' => by
      subst h0'; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
    have hlt : off < s * m := by
      have := idx.isLt; rw [Nat.mul_comm s m]; dsimp [off]; omega
    aux ⟨off / s, Nat.div_lt_of_lt_mul hlt⟩ ⟨off % s, Nat.mod_lt _ hs⟩

private theorem bipJoinSide_bijective (n m r s : ℕ) :
    Function.Bijective
      (fun p : Assignment n × (Fin n → Fin r → Bool) × (Fin m → Fin s → Bool) =>
        bipJoinSide p.1 p.2.1 p.2.2) := by
  let split : Assignment (n + n * r + m * s) →
      Assignment n × (Fin n → Fin r → Bool) × (Fin m → Fin s → Bool) := fun f =>
    (fun i => f ⟨i.val, by omega⟩,
     fun i t => f ⟨n + i.val * r + t.val, by nlinarith [i.isLt, t.isLt]⟩,
     fun j q => f ⟨n + n * r + j.val * s + q.val, by nlinarith [j.isLt, q.isLt]⟩)
  have h1 : ∀ p, split (bipJoinSide p.1 p.2.1 p.2.2) = p := by
    rintro ⟨b, g, a⟩
    apply Prod.ext
    · funext i; simp [split, bipJoinSide, i.isLt]
    · apply Prod.ext
      · funext i t
        obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod i.val t.isLt
        have hn1 : ¬ (n + i.val * r + t.val < n) := by omega
        have hn2 : n + i.val * r + t.val < n + n * r := by nlinarith [i.isLt, t.isLt]
        have hsub : n + i.val * r + t.val - n = i.val * r + t.val := by omega
        dsimp [split, bipJoinSide]
        simp only [hn1, ↓reduceDIte, hn2]
        exact congrArg₂ g (Fin.ext (by dsimp; rw [hsub, hdiv]))
          (Fin.ext (by dsimp; rw [hsub, hmod]))
      · funext j q
        obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod j.val q.isLt
        have hn1 : ¬ (n + n * r + j.val * s + q.val < n) := by omega
        have hn2 : ¬ (n + n * r + j.val * s + q.val < n + n * r) := by omega
        have hsub : n + n * r + j.val * s + q.val - (n + n * r) = j.val * s + q.val := by omega
        dsimp [split, bipJoinSide]
        simp only [hn1, ↓reduceDIte, hn2]
        exact congrArg₂ a (Fin.ext (by dsimp; rw [hsub, hdiv]))
          (Fin.ext (by dsimp; rw [hsub, hmod]))
  refine ⟨fun p₁ p₂ h => by have := congrArg split h; rwa [h1, h1] at this, fun f => ⟨split f, ?_⟩⟩
  funext idx
  by_cases h0 : idx.val < n
  · simp [bipJoinSide, split, h0]
  · by_cases h1 : idx.val < n + n * r
    · have hr : 0 < r := Nat.pos_of_ne_zero fun h0' => by
        subst h0'; have := h1; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
      dsimp [bipJoinSide, split]; simp only [h0, ↓reduceDIte, h1]
      have hdm := Nat.div_add_mod (idx.val - n) r
      have hmul : ((idx.val - n) / r) * r = r * ((idx.val - n) / r) := Nat.mul_comm _ _
      exact congrArg f (Fin.ext (by dsimp; omega))
    · have hs : 0 < s := Nat.pos_of_ne_zero fun h0' => by
        subst h0'; have := idx.isLt; simp only [Nat.mul_zero, Nat.add_zero] at this; omega
      dsimp [bipJoinSide, split]; simp only [h0, ↓reduceDIte, h1]
      have hdm := Nat.div_add_mod (idx.val - (n + n * r)) s
      have hmul : ((idx.val - (n + n * r)) / s) * s = s * ((idx.val - (n + n * r)) / s) :=
        Nat.mul_comm _ _
      exact congrArg f (Fin.ext (by dsimp; omega))

/-- Base validity on `(x, y)` for the bipartite `2-SAT` reduction: `x i || y i = true` for all
`i`, and every mixed clause `(x_u ∨ ¬x_v)` satisfies `x u || y v = true`. -/
def isBipTwoSATBase {n : ℕ} (Ψ : TwoCNF n) (x y : Assignment n) : Bool :=
  ((List.finRange n).all fun i => x i || y i) &&
  (Ψ.all fun c =>
    if c.1.2 != c.2.2 then
      (if c.1.2 then x c.1.1 else y c.1.1) || (if c.2.2 then x c.2.1 else y c.2.1)
    else true)

/-- Count of failed positive clauses `(x_u ∨ x_v)` under `(y_u = y_v = true)` plus failed negative
clauses `(¬x_u ∨ ¬x_v)` under `(x_u = x_v = true)`. -/
def sameSignFailCount {n : ℕ} (Ψ : TwoCNF n) (x y : Assignment n) : ℕ :=
  (Finset.univ.filter fun j : Fin (posClauses2 Ψ).length =>
    let c := posCl Ψ j
    (y c.1.1 && y c.2.1) = true).card +
  (Finset.univ.filter fun j : Fin (negClauses2 Ψ).length =>
    let c := negCl Ψ j
    (x c.1.1 && x c.2.1) = true).card

private theorem sameSignFailCount_le {n : ℕ} (Ψ : TwoCNF n) (x y : Assignment n) :
    sameSignFailCount Ψ x y ≤ (posClauses2 Ψ).length + (negClauses2 Ψ).length := by
  unfold sameSignFailCount
  have h1 : (Finset.univ.filter fun j : Fin ((posClauses2 Ψ).length) =>
      (y (posCl Ψ j).1.1 && y (posCl Ψ j).2.1) = true).card ≤ (posClauses2 Ψ).length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter fun j : Fin ((posClauses2 Ψ).length) =>
        (y (posCl Ψ j).1.1 && y (posCl Ψ j).2.1) = true)
  have h2 : (Finset.univ.filter fun j : Fin ((negClauses2 Ψ).length) =>
      (x (negCl Ψ j).1.1 && x (negCl Ψ j).2.1) = true).card ≤ (negClauses2 Ψ).length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter fun j : Fin ((negClauses2 Ψ).length) =>
        (x (negCl Ψ j).1.1 && x (negCl Ψ j).2.1) = true)
  exact Nat.add_le_add h1 h2

/-- 2D bucket count for `(bothTrueCount = k₁, sameSignFailCount = k₂)`. -/
def bipTwoSATBucket {n : ℕ} (Ψ : TwoCNF n) (k₁ : Fin (n + 1))
    (k₂ : Fin ((posClauses2 Ψ).length + (negClauses2 Ψ).length + 1)) : ℕ :=
  (Finset.univ.filter fun p : Assignment n × Assignment n =>
    isBipTwoSATBase Ψ p.1 p.2 = true ∧
    (⟨bothTrueCount p.1 p.2, Nat.lt_succ_of_le (bothTrueCount_le p.1 p.2)⟩ : Fin (n + 1)) = k₁ ∧
    (⟨sameSignFailCount Ψ p.1 p.2,
      Nat.lt_succ_of_le (sameSignFailCount_le Ψ p.1 p.2)⟩ :
        Fin ((posClauses2 Ψ).length + (negClauses2 Ψ).length + 1)) = k₂).card

private theorem bipTwoSATBucket_zero_zero_eq_satCount2 {n : ℕ} (Ψ : TwoCNF n) :
    bipTwoSATBucket Ψ 0 0 = satCount2 Ψ := by
  unfold bipTwoSATBucket satCount2
  rw [filter_allAssignments_eq_card]
  have hneg : ∀ {x y : Assignment n},
      isBipTwoSATBase Ψ x y = true → bothTrueCount x y = 0 → y = fun i => !x i := by
    intro x y hv hb
    unfold bothTrueCount at hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
    unfold isBipTwoSATBase at hv
    rw [Bool.and_eq_true, List.all_eq_true] at hv
    funext i
    have hor := hv.1 i (List.mem_finRange i)
    have hand := hb (Finset.mem_univ i)
    cases hx : x i <;> cases hy' : y i <;> simp_all
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨_, hb, hk1, hk2⟩ := hp
    dsimp only at hb hk1 hk2
    have hk1' : bothTrueCount x y = 0 := by simpa [Fin.ext_iff] using hk1
    have hy := hneg hb hk1'
    have hs0 : sameSignFailCount Ψ x y = 0 := by simpa [Fin.ext_iff] using hk2
    dsimp only [sameSignFailCount] at hs0
    have hp0 : (Finset.univ.filter fun j : Fin ((posClauses2 Ψ).length) =>
        (y (posCl Ψ j).1.1 && y (posCl Ψ j).2.1) = true).card = 0 := by omega
    have hn0 : (Finset.univ.filter fun j : Fin ((negClauses2 Ψ).length) =>
        (x (negCl Ψ j).1.1 && x (negCl Ψ j).2.1) = true).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp0 hn0
    unfold isBipTwoSATBase at hb
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hb
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold evalTwoCNF; rw [List.all_eq_true]
    intro c hc
    simp only [evalClause2, evalLit2]
    cases b1 : c.1.2 <;> cases b2 : c.2.2
    · have hmem : c ∈ negClauses2 Ψ := by simp [negClauses2, hc, b1, b2]
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hmem
      have hcj' : negCl Ψ ⟨j, hj⟩ = c := hcj
      have hf : (x (negCl Ψ ⟨j, hj⟩).1.1 && x (negCl Ψ ⟨j, hj⟩).2.1) = true → False :=
        fun hx => absurd hx (hn0 (Finset.mem_univ (⟨j, hj⟩ : Fin (negClauses2 Ψ).length)))
      rw [hcj'] at hf
      cases h1 : x c.1.1 <;> cases h2 : x c.2.1 <;> simp [h1, h2] at hf ⊢
    · have hm := hb.2 c hc; rw [hy] at hm
      cases h1 : x c.1.1 <;> cases h2 : x c.2.1 <;> simp [b1, b2, h1, h2] at hm ⊢
    · have hm := hb.2 c hc; rw [hy] at hm
      cases h1 : x c.1.1 <;> cases h2 : x c.2.1 <;> simp [b1, b2, h1, h2] at hm ⊢
    · have hmem : c ∈ posClauses2 Ψ := by simp [posClauses2, hc, b1, b2]
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hmem
      have hcj' : posCl Ψ ⟨j, hj⟩ = c := hcj
      have hf : (y (posCl Ψ ⟨j, hj⟩).1.1 && y (posCl Ψ ⟨j, hj⟩).2.1) = true → False :=
        fun hy' => absurd hy' (hp0 (Finset.mem_univ (⟨j, hj⟩ : Fin (posClauses2 Ψ).length)))
      rw [hcj', hy] at hf
      cases h1 : x c.1.1 <;> cases h2 : x c.2.1 <;> simp [h1, h2] at hf ⊢
  · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hxeq
    dsimp only at hxeq; subst hxeq
    rw [Finset.mem_filter] at h1 h2
    have hy1 := hneg h1.2.1 (congrArg Fin.val h1.2.2.1)
    have hy2 := hneg h2.2.1 (congrArg Fin.val h2.2.2.1)
    dsimp only at hy1 hy2; rw [hy1, hy2]
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨(a, fun i => !a i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · unfold isBipTwoSATBase
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun i _ => by cases h : a i <;> simp [h], fun c hc => ?_⟩
      have hcl := (List.all_eq_true.mp ha.2) c hc
      simp only [evalClause2, evalLit2] at hcl
      cases b1 : c.1.2 <;> cases b2 : c.2.2 <;>
        cases h1 : a c.1.1 <;> cases h2 : a c.2.1 <;>
        simp [b1, b2, h1, h2] at hcl ⊢
    · ext; simp [bothTrueCount]
    · ext
      simp only [Fin.val_zero, sameSignFailCount, Nat.add_eq_zero_iff, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have hmem : posCl Ψ j ∈ posClauses2 Ψ := List.getElem_mem j.isLt
        unfold posClauses2 at hmem; rw [List.mem_filter, Bool.and_eq_true] at hmem
        have hcl := (List.all_eq_true.mp ha.2) _ hmem.1
        simp only [evalClause2, evalLit2] at hcl
        rw [hmem.2.1, hmem.2.2] at hcl
        cases hx1 : a (posCl Ψ j).1.1 <;> cases hx2 : a (posCl Ψ j).2.1 <;>
          simp [hx1, hx2] at hcl ⊢
      · have hmem : negCl Ψ j ∈ negClauses2 Ψ := List.getElem_mem j.isLt
        unfold negClauses2 at hmem
        rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hmem
        have hcl := (List.all_eq_true.mp ha.2) _ hmem.1
        simp only [evalClause2, evalLit2] at hcl
        rw [hmem.2.1, hmem.2.2] at hcl
        cases hx1 : a (negCl Ψ j).1.1 <;> cases hx2 : a (negCl Ψ j).2.1 <;>
          simp [hx1, hx2] at hcl ⊢

private theorem bipJoinSide_orig {n m r s : ℕ} (b : Assignment n) (g : Fin n → Fin r → Bool)
    (aux : Fin m → Fin s → Bool) (i : Fin n) :
    bipJoinSide b g aux ⟨i.val, by omega⟩ = b i := by
  simp [bipJoinSide, i.isLt]

private theorem bipJoinSide_gadget {n m r s : ℕ} (b : Assignment n) (g : Fin n → Fin r → Bool)
    (aux : Fin m → Fin s → Bool) (i : Fin n) (t : Fin r)
    (hlt : n + i.val * r + t.val < n + n * r + m * s) :
    bipJoinSide b g aux ⟨n + i.val * r + t.val, hlt⟩ = g i t := by
  obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod i.val t.isLt
  have hn1 : ¬ (n + i.val * r + t.val < n) := by omega
  have hn2 : n + i.val * r + t.val < n + n * r := by nlinarith [i.isLt, t.isLt]
  have hsub : n + i.val * r + t.val - n = i.val * r + t.val := by omega
  dsimp [bipJoinSide]
  simp only [hn1, ↓reduceDIte, hn2]
  exact congrArg₂ g (Fin.ext (by dsimp; rw [hsub, hdiv])) (Fin.ext (by dsimp; rw [hsub, hmod]))

private theorem bipJoinSide_aux {n m r s : ℕ} (b : Assignment n) (g : Fin n → Fin r → Bool)
    (aux : Fin m → Fin s → Bool) (j : Fin m) (q : Fin s)
    (hlt : n + n * r + j.val * s + q.val < n + n * r + m * s) :
    bipJoinSide b g aux ⟨n + n * r + j.val * s + q.val, hlt⟩ = aux j q := by
  obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod j.val q.isLt
  have hn1 : ¬ (n + n * r + j.val * s + q.val < n) := by omega
  have hn2 : ¬ (n + n * r + j.val * s + q.val < n + n * r) := by omega
  have hsub : n + n * r + j.val * s + q.val - (n + n * r) = j.val * s + q.val := by omega
  dsimp [bipJoinSide]
  simp only [hn1, ↓reduceDIte, hn2]
  exact congrArg₂ aux (Fin.ext (by dsimp; rw [hsub, hdiv])) (Fin.ext (by dsimp; rw [hsub, hmod]))

private theorem isBipVC_bipVCGraphOfTwoCNF_iff {n : ℕ} (Ψ : TwoCNF n) (r s : ℕ)
    (x : Assignment n) (gL : Fin n → Fin r → Bool)
    (auxP : Fin (posClauses2 Ψ).length → Fin s → Bool)
    (y : Assignment n) (gR : Fin n → Fin r → Bool)
    (auxN : Fin (negClauses2 Ψ).length → Fin s → Bool) :
    isBipVC (bipVCGraphOfTwoCNF Ψ r s) (bipJoinSide x gL auxP) (bipJoinSide y gR auxN) = true ↔
      isBipTwoSATBase Ψ x y = true ∧
      (∀ i : Fin n, ∀ t : Fin r,
        (x i || gR i t) = true ∧ (gL i t || gR i t) = true ∧ (gL i t || y i) = true) ∧
      (∀ j : Fin (posClauses2 Ψ).length,
        (y (posCl Ψ j).1.1 && y (posCl Ψ j).2.1) = false → ∀ q : Fin s, auxP j q = true) ∧
      (∀ j : Fin (negClauses2 Ψ).length,
        (x (negCl Ψ j).1.1 && x (negCl Ψ j).2.1) = false → ∀ q : Fin s, auxN j q = true) := by
  let mP := (posClauses2 Ψ).length
  let mN := (negClauses2 Ψ).length
  rw [isBipVC_eq_true_iff]
  constructor
  · intro hadj
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold isBipTwoSATBase
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun i _ => ?_, fun c hc => ?_⟩
      · have h := hadj ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ (by simp [bipVCGraphOfTwoCNF, i.isLt])
        simpa [bipJoinSide_orig] using h
      · cases b1 : c.1.2 <;> cases b2 : c.2.2
        · simp
        · have h := hadj ⟨c.2.1.val, by omega⟩ ⟨c.1.1.val, by omega⟩ (by
            simp only [bipVCGraphOfTwoCNF, c.2.1.isLt, ↓reduceDIte, c.1.1.isLt,
              Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            exact Or.inr ⟨c, hc, Or.inr ⟨Prod.ext rfl b2, Prod.ext rfl b1⟩⟩)
          simp only [bipJoinSide_orig] at h
          simpa [b1, b2, or_comm] using h
        · have h := hadj ⟨c.1.1.val, by omega⟩ ⟨c.2.1.val, by omega⟩ (by
            simp only [bipVCGraphOfTwoCNF, c.1.1.isLt, ↓reduceDIte, c.2.1.isLt,
              Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            exact Or.inr ⟨c, hc, Or.inl ⟨Prod.ext rfl b1, Prod.ext rfl b2⟩⟩)
          simp only [bipJoinSide_orig] at h
          simpa [b1, b2] using h
        · simp
    · intro i t
      have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
      obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod i.val t.isLt
      have hn1 : ¬ (n + i.val * r + t.val < n) := by omega
      have hn2 : n + i.val * r + t.val < n + n * r := by nlinarith [i.isLt, t.isLt]
      have hsub : n + i.val * r + t.val - n = i.val * r + t.val := by omega
      have h1 := hadj ⟨i.val, by omega⟩ ⟨n + i.val * r + t.val, by omega⟩ (by
        simp [bipVCGraphOfTwoCNF, i.isLt, hn1, hn2, hr, hsub, hdiv])
      have h2 := hadj ⟨n + i.val * r + t.val, by omega⟩ ⟨n + i.val * r + t.val, by omega⟩ (by
        simp [bipVCGraphOfTwoCNF, hn1, hn2, hr, hsub, hdiv, hmod])
      have h3 := hadj ⟨n + i.val * r + t.val, by omega⟩ ⟨i.val, by omega⟩ (by
        simp [bipVCGraphOfTwoCNF, hn1, hn2, hr, hsub, hdiv, i.isLt])
      simp only [bipJoinSide_orig, bipJoinSide_gadget] at h1 h2 h3
      exact ⟨(Bool.or_eq_true _ _).mpr h1, (Bool.or_eq_true _ _).mpr h2,
        (Bool.or_eq_true _ _).mpr h3⟩
    · intro j hf q
      have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
      obtain ⟨hdiv, _⟩ := nat_mul_add_div_mod j.val q.isLt
      have hn1 : ¬ (n + n * r + j.val * s + q.val < n) := by omega
      have hn2 : ¬ (n + n * r + j.val * s + q.val < n + n * r) := by omega
      have hsub : n + n * r + j.val * s + q.val - (n + n * r) = j.val * s + q.val := by omega
      have hltX : n + n * r + j.val * s + q.val < n + n * r + mP * s := by nlinarith [j.isLt, q.isLt]
      let c := posCl Ψ j
      have hc1 := hadj ⟨n + n * r + j.val * s + q.val, hltX⟩ ⟨c.1.1.val, by omega⟩ (by
        simp only [bipVCGraphOfTwoCNF, hn1, ↓reduceDIte, hn2, hs, c.1.1.isLt, hsub, hdiv,
          j.isLt, decide_eq_true_eq]
        exact Or.inl rfl)
      have hc2 := hadj ⟨n + n * r + j.val * s + q.val, hltX⟩ ⟨c.2.1.val, by omega⟩ (by
        simp only [bipVCGraphOfTwoCNF, hn1, ↓reduceDIte, hn2, hs, c.2.1.isLt, hsub, hdiv,
          j.isLt, decide_eq_true_eq]
        exact Or.inr rfl)
      simp only [bipJoinSide_aux, bipJoinSide_orig] at hc1 hc2
      cases hy1 : y c.1.1 <;> cases hy2 : y c.2.1 <;> simp [c, hy1, hy2] at hf hc1 hc2 ⊢
      · exact hc1
      · exact hc1
      · exact hc2
    · intro j hf q
      have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
      obtain ⟨hdiv, _⟩ := nat_mul_add_div_mod j.val q.isLt
      have hn1 : ¬ (n + n * r + j.val * s + q.val < n) := by omega
      have hn2 : ¬ (n + n * r + j.val * s + q.val < n + n * r) := by omega
      have hsub : n + n * r + j.val * s + q.val - (n + n * r) = j.val * s + q.val := by omega
      have hltY : n + n * r + j.val * s + q.val < n + n * r + mN * s := by nlinarith [j.isLt, q.isLt]
      let c := negCl Ψ j
      have hc1 := hadj ⟨c.1.1.val, by omega⟩ ⟨n + n * r + j.val * s + q.val, hltY⟩ (by
        simp only [bipVCGraphOfTwoCNF, c.1.1.isLt, ↓reduceDIte, hn1, hn2, hs, hsub, hdiv,
          j.isLt, decide_eq_true_eq]
        exact Or.inl rfl)
      have hc2 := hadj ⟨c.2.1.val, by omega⟩ ⟨n + n * r + j.val * s + q.val, hltY⟩ (by
        simp only [bipVCGraphOfTwoCNF, c.2.1.isLt, ↓reduceDIte, hn1, hn2, hs, hsub, hdiv,
          j.isLt, decide_eq_true_eq]
        exact Or.inr rfl)
      simp only [bipJoinSide_orig, bipJoinSide_aux] at hc1 hc2
      cases hx1 : x c.1.1 <;> cases hx2 : x c.2.1 <;> simp [c, hx1, hx2] at hf hc1 hc2 ⊢
      · exact hc1
      · exact hc1
      · exact hc2
  · rintro ⟨hbase, hgad, hp, hn⟩ u v huv
    dsimp [bipVCGraphOfTwoCNF] at huv
    by_cases hx0 : u.val < n
    · simp only [hx0, ↓reduceDIte] at huv
      by_cases hy0 : v.val < n
      · simp only [hy0, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at huv
        have hu_b : bipJoinSide x gL auxP u = x ⟨u.val, hx0⟩ := by
          dsimp [bipJoinSide]; simp [hx0]
        have hv_b : bipJoinSide y gR auxN v = y ⟨v.val, hy0⟩ := by
          dsimp [bipJoinSide]; simp [hy0]
        rw [hu_b, hv_b]
        unfold isBipTwoSATBase at hbase
        rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbase
        rcases huv with heq | ⟨c, hc, hce⟩
        · have heq' : (⟨u.val, hx0⟩ : Fin n) = ⟨v.val, hy0⟩ := heq
          rw [heq']
          exact (Bool.or_eq_true _ _).mp (hbase.1 ⟨v.val, hy0⟩ (List.mem_finRange _))
        · have hm := hbase.2 c hc
          rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2] at hm; exact hm
          · simp [h1, h2] at hm; exact hm.symm
      · by_cases hy1 : v.val < n + n * r
        · by_cases hr : 0 < r
          · simp only [hy0, hy1, hr, reduceDIte, reduceIte, decide_eq_true_eq] at huv
            let i : Fin n := ⟨u.val, hx0⟩
            let t : Fin r := ⟨(v.val - n) % r, Nat.mod_lt _ hr⟩
            have hdecomp := base_mul_div_mod_eq (r := r) (by omega : n ≤ v.val)
            have hi_mul : i.val * r = ((v.val - n) / r) * r := congrArg (· * r) huv
            have hv_lt : n + i.val * r + t.val = v.val := by dsimp [t]; omega
            have hv_eq : v = ⟨n + i.val * r + t.val, hv_lt ▸ v.isLt⟩ := Fin.ext hv_lt.symm
            rw [show bipJoinSide x gL auxP u = x i from by dsimp [bipJoinSide, i]; simp [hx0],
              show bipJoinSide y gR auxN v = gR i t from by rw [hv_eq, bipJoinSide_gadget]]
            exact (Bool.or_eq_true _ _).mp (hgad i t).1
          · simp only [hy0, hy1, hr, reduceDIte, reduceIte, Bool.false_eq_true] at huv
        · by_cases hs : 0 < s
          · by_cases hj : (v.val - (n + n * r)) / s < (negClauses2 Ψ).length
            · simp only [hy0, hy1, hs, hj, reduceDIte, reduceIte, decide_eq_true_eq] at huv
              let j : Fin mN := ⟨(v.val - (n + n * r)) / s, hj⟩
              let q : Fin s := ⟨(v.val - (n + n * r)) % s, Nat.mod_lt _ hs⟩
              have hdecomp := base_mul_div_mod_eq (r := s) (by omega : n + n * r ≤ v.val)
              have hv_lt : n + n * r + j.val * s + q.val = v.val := by dsimp [j, q]; omega
              have hv_eq : v = ⟨n + n * r + j.val * s + q.val, hv_lt ▸ v.isLt⟩ := Fin.ext hv_lt.symm
              rw [show bipJoinSide x gL auxP u = x ⟨u.val, hx0⟩ from by dsimp [bipJoinSide]; simp [hx0],
                show bipJoinSide y gR auxN v = auxN j q from by rw [hv_eq, bipJoinSide_aux]]
              cases hxu : x ⟨u.val, hx0⟩
              · right; refine hn j ?_ q
                cases huv with
                | inl h => change (negCl Ψ j).1.1 = ⟨u.val, hx0⟩ at h; rw [h, hxu]; simp
                | inr h => change (negCl Ψ j).2.1 = ⟨u.val, hx0⟩ at h; rw [h, hxu]; simp
              · left; rfl
            · simp only [hy0, hy1, hs, hj, reduceDIte, reduceIte, Bool.false_eq_true] at huv
          · simp only [hy0, hy1, hs, reduceDIte, reduceIte, Bool.false_eq_true] at huv
    · by_cases hx1 : u.val < n + n * r
      · simp only [hx0, hx1, reduceDIte, reduceIte] at huv
        by_cases hr : 0 < r
        · by_cases hy0 : v.val < n
          · simp only [hr, hy0, reduceIte, decide_eq_true_eq] at huv
            let i : Fin n := ⟨v.val, hy0⟩
            let t : Fin r := ⟨(u.val - n) % r, Nat.mod_lt _ hr⟩
            have hdecomp := base_mul_div_mod_eq (r := r) (by omega : n ≤ u.val)
            have hi_mul : i.val * r = ((u.val - n) / r) * r := congrArg (· * r) huv
            have hu_lt : n + i.val * r + t.val = u.val := by dsimp [t]; omega
            have hu_eq : u = ⟨n + i.val * r + t.val, hu_lt ▸ u.isLt⟩ := Fin.ext hu_lt.symm
            rw [show bipJoinSide x gL auxP u = gL i t from by rw [hu_eq, bipJoinSide_gadget],
              show bipJoinSide y gR auxN v = y i from by dsimp [bipJoinSide, i]; simp [hy0]]
            exact (Bool.or_eq_true _ _).mp (hgad i t).2.2
          · by_cases hy1 : v.val < n + n * r
            · simp only [hr, hy0, hy1, reduceIte, decide_eq_true_eq] at huv
              have hlt_n : (u.val - n) / r < n := by
                have hmul : n * r = r * n := Nat.mul_comm n r
                exact Nat.div_lt_of_lt_mul (by omega)
              let i : Fin n := ⟨(u.val - n) / r, hlt_n⟩
              let t : Fin r := ⟨(u.val - n) % r, Nat.mod_lt _ hr⟩
              have hdu := base_mul_div_mod_eq (r := r) (by omega : n ≤ u.val)
              have hdv := base_mul_div_mod_eq (r := r) (by omega : n ≤ v.val)
              have hm1 : i.val * r = ((v.val - n) / r) * r := congrArg (· * r) huv.1.symm
              have hu_lt : n + i.val * r + t.val = u.val := by dsimp [i, t]; omega
              have hv_lt : n + i.val * r + t.val = v.val := by
                dsimp only [t]
                rw [hm1, ← huv.2]
                exact hdv
              have hu_eq : u = ⟨n + i.val * r + t.val, hu_lt ▸ u.isLt⟩ := Fin.ext hu_lt.symm
              have hv_eq : v = ⟨n + i.val * r + t.val, hv_lt ▸ v.isLt⟩ := Fin.ext hv_lt.symm
              rw [show bipJoinSide x gL auxP u = gL i t from by rw [hu_eq, bipJoinSide_gadget],
                show bipJoinSide y gR auxN v = gR i t from by rw [hv_eq, bipJoinSide_gadget]]
              exact (Bool.or_eq_true _ _).mp (hgad i t).2.1
            · simp only [hr, hy0, hy1, reduceIte, Bool.false_eq_true] at huv
        · simp only [hr, reduceIte, Bool.false_eq_true] at huv
      · simp only [hx0, hx1, reduceDIte, reduceIte] at huv
        by_cases hs : 0 < s
        · by_cases hj : (u.val - (n + n * r)) / s < (posClauses2 Ψ).length
          · by_cases hy0 : v.val < n
            · simp only [hs, hj, hy0, reduceDIte, reduceIte, decide_eq_true_eq] at huv
              let j : Fin mP := ⟨(u.val - (n + n * r)) / s, hj⟩
              let q : Fin s := ⟨(u.val - (n + n * r)) % s, Nat.mod_lt _ hs⟩
              have hdecomp := base_mul_div_mod_eq (r := s) (by omega : n + n * r ≤ u.val)
              have hu_lt : n + n * r + j.val * s + q.val = u.val := by dsimp [j, q]; omega
              have hu_eq : u = ⟨n + n * r + j.val * s + q.val, hu_lt ▸ u.isLt⟩ := Fin.ext hu_lt.symm
              rw [show bipJoinSide x gL auxP u = auxP j q from by rw [hu_eq, bipJoinSide_aux],
                show bipJoinSide y gR auxN v = y ⟨v.val, hy0⟩ from by dsimp [bipJoinSide]; simp [hy0]]
              cases hyv : y ⟨v.val, hy0⟩
              · left; refine hp j ?_ q
                cases huv with
                | inl h => change (posCl Ψ j).1.1 = ⟨v.val, hy0⟩ at h; rw [h, hyv]; simp
                | inr h => change (posCl Ψ j).2.1 = ⟨v.val, hy0⟩ at h; rw [h, hyv]; simp
              · right; rfl
            · simp only [hs, hj, hy0, reduceDIte, reduceIte, Bool.false_eq_true] at huv
          · simp only [hs, hj, reduceDIte, reduceIte, Bool.false_eq_true] at huv
        · simp only [hs, reduceIte, Bool.false_eq_true] at huv

private theorem countBipVC_eq_card_filter {nL nR : ℕ} (B : BipGraph nL nR) :
    countBipVC B =
      (Finset.univ.filter fun p : Assignment nL × Assignment nR =>
        isBipVC B p.1 p.2 = true).card := by
  unfold countBipVC
  have hmaps : ∀ aL,
      ((PNP.IdealProofSystem.allAssignments nR).filter fun aR => isBipVC B aL aR).length =
      (Finset.univ.filter fun aR : Assignment nR => isBipVC B aL aR = true).card := fun aL =>
    filter_allAssignments_eq_card _
  have hset : (PNP.IdealProofSystem.allAssignments nL).toFinset = Finset.univ := by
    ext a; simp [(mem_and_nodup_allAssignments nL).1 a]
  simp_rw [hmaps]
  rw [← List.sum_toFinset _ (mem_and_nodup_allAssignments nL).2, hset, ← Finset.card_sigma]
  refine Finset.card_bij (fun q _ => (q.1, q.2)) ?_ ?_ ?_
  · intro q hq; simpa using hq
  · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; cases h; rfl
  · rintro ⟨a, b⟩ h; exact ⟨⟨a, b⟩, by simpa using h, rfl⟩

/-- Exact bivariate polynomial identity for `countBipVC (bipVCGraphOfTwoCNF Ψ r s)`. -/
theorem countBipVC_bipVCGraphOfTwoCNF {n : ℕ} (Ψ : TwoCNF n) (r s : ℕ) :
    (countBipVC (bipVCGraphOfTwoCNF Ψ r s) : ℚ) / (2 : ℚ) ^ (r * n) =
      ∑ k₁ : Fin (n + 1),
        (∑ k₂ : Fin ((posClauses2 Ψ).length + (negClauses2 Ψ).length + 1),
          (bipTwoSATBucket Ψ k₁ k₂ : ℚ) * ((2 : ℚ) ^ s) ^ k₂.val) *
        ((3 / 2 : ℚ) ^ r) ^ k₁.val := by
  let mP := (posClauses2 Ψ).length
  let mN := (negClauses2 Ψ).length
  let NL := n + n * r + mP * s
  let NR := n + n * r + mN * s
  rw [countBipVC_eq_card_filter]
  let joinPair :
      ((Assignment n × Assignment n) ×
        ((Fin n → Fin r → Bool × Bool) ×
         (Fin mP → Fin s → Bool) × (Fin mN → Fin s → Bool))) →
      Assignment NL × Assignment NR := fun q =>
    (bipJoinSide q.1.1 (fun i t => (q.2.1 i t).1) q.2.2.1,
     bipJoinSide q.1.2 (fun i t => (q.2.1 i t).2) q.2.2.2)
  have hbijPair : Function.Bijective joinPair := by
    have hL := bipJoinSide_bijective n mP r s
    have hR := bipJoinSide_bijective n mN r s
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x1, y1⟩, g1, p1, n1⟩ ⟨⟨x2, y2⟩, g2, p2, n2⟩ h
      have h1 := @hL.1 (x1, (fun i t => (g1 i t).1), p1)
        (x2, (fun i t => (g2 i t).1), p2) (congrArg Prod.fst h)
      have h2 := @hR.1 (y1, (fun i t => (g1 i t).2), n1)
        (y2, (fun i t => (g2 i t).2), n2) (congrArg Prod.snd h)
      have h1x := congrArg Prod.fst h1; have h1r := congrArg Prod.snd h1
      have h2y := congrArg Prod.fst h2; have h2r := congrArg Prod.snd h2
      subst h1x; subst h2y
      have hg1 := congrArg Prod.fst h1r; have hp := congrArg Prod.snd h1r
      have hg2 := congrArg Prod.fst h2r; have hn := congrArg Prod.snd h2r
      subst hp; subst hn
      congr 1; apply Prod.ext
      · funext i t; exact Prod.ext (congrFun (congrFun hg1 i) t) (congrFun (congrFun hg2 i) t)
      · rfl
    · rintro ⟨aL, aR⟩
      obtain ⟨⟨x, gL, auxP⟩, hx⟩ := hL.2 aL
      obtain ⟨⟨y, gR, auxN⟩, hy⟩ := hR.2 aR
      exact ⟨((x, y), (fun i t => (gL i t, gR i t), auxP, auxN)), Prod.ext hx hy⟩
  let basePairs := Finset.univ.filter fun xy : Assignment n × Assignment n =>
    isBipTwoSATBase Ψ xy.1 xy.2 = true
  have hcard_eq :
      (Finset.univ.filter fun p : Assignment NL × Assignment NR =>
        isBipVC (bipVCGraphOfTwoCNF Ψ r s) p.1 p.2 = true).card =
      ∑ xy ∈ basePairs,
        ((Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
            ∀ i : Fin n, ∀ t : Fin r,
              (xy.1 i || (g i t).2) = true ∧ ((g i t).1 || (g i t).2) = true ∧
              ((g i t).1 || xy.2 i) = true).card *
         (Finset.univ.filter fun auxP : Fin mP → Fin s → Bool =>
            ∀ j : Fin mP,
              (xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) = false →
              ∀ q : Fin s, auxP j q = true).card *
         (Finset.univ.filter fun auxN : Fin mN → Fin s → Bool =>
            ∀ j : Fin mN,
              (xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) = false →
              ∀ q : Fin s, auxN j q = true).card) := by
    have h1 :
        (Finset.univ.filter fun p : Assignment NL × Assignment NR =>
          isBipVC (bipVCGraphOfTwoCNF Ψ r s) p.1 p.2 = true).card =
        ∑ xy ∈ basePairs,
          ((Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
              ∀ i : Fin n, ∀ t : Fin r,
                (xy.1 i || (g i t).2) = true ∧ ((g i t).1 || (g i t).2) = true ∧
                ((g i t).1 || xy.2 i) = true) ×ˢ
           ((Finset.univ.filter fun auxP : Fin mP → Fin s → Bool =>
              ∀ j : Fin mP,
                (xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) = false →
                ∀ q : Fin s, auxP j q = true) ×ˢ
            (Finset.univ.filter fun auxN : Fin mN → Fin s → Bool =>
              ∀ j : Fin mN,
                (xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) = false →
                ∀ q : Fin s, auxN j q = true))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => joinPair ⟨q.1, q.2⟩) ?_ ?_ ?_ |>.symm
      · rintro ⟨xy, g, auxP, auxN⟩ hq
        rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_product,
          Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (isBipVC_bipVCGraphOfTwoCNF_iff Ψ r s xy.1 (fun i t => (g i t).1) auxP
          xy.2 (fun i t => (g i t).2) auxN).mpr ⟨hq.1.2, hq.2.1.2, hq.2.2.1.2, hq.2.2.2.2⟩
      · intro q₁ _ q₂ _ h
        have h' := hbijPair.1 h
        exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h'))
      · rintro ⟨aL, aR⟩ ha
        rw [Finset.mem_filter] at ha
        obtain ⟨⟨xy, g, auxP, auxN⟩, hjp⟩ := hbijPair.2 (aL, aR)
        rw [← hjp] at ha
        have hspec := (isBipVC_bipVCGraphOfTwoCNF_iff Ψ r s xy.1 (fun i t => (g i t).1) auxP
          xy.2 (fun i t => (g i t).2) auxN).mp ha.2
        refine ⟨⟨xy, g, auxP, auxN⟩, ?_, hjp⟩
        simp only [basePairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
    rw [h1]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.card_product, Finset.card_product, mul_assoc]
  rw [hcard_eq]
  have hprod_xy : ∀ xy ∈ basePairs,
      ((Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
          ∀ i : Fin n, ∀ t : Fin r,
            (xy.1 i || (g i t).2) = true ∧ ((g i t).1 || (g i t).2) = true ∧
            ((g i t).1 || xy.2 i) = true).card *
       (Finset.univ.filter fun auxP : Fin mP → Fin s → Bool =>
          ∀ j : Fin mP,
            (xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) = false →
            ∀ q : Fin s, auxP j q = true).card *
       (Finset.univ.filter fun auxN : Fin mN → Fin s → Bool =>
          ∀ j : Fin mN,
            (xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) = false →
            ∀ q : Fin s, auxN j q = true).card) =
      3 ^ (r * bothTrueCount xy.1 xy.2) * 2 ^ (r * (n - bothTrueCount xy.1 xy.2)) *
        (2 ^ s) ^ sameSignFailCount Ψ xy.1 xy.2 := by
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    have hbase1 : ∀ i : Fin n, xy.1 i = true ∨ xy.2 i = true := by
      intro i
      have h1 := hxy.2
      unfold isBipTwoSATBase at h1
      rw [Bool.and_eq_true, List.all_eq_true] at h1
      exact (Bool.or_eq_true _ _).mp (h1.1 i (List.mem_finRange i))
    have hg_card :
        (Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
          ∀ i : Fin n, ∀ t : Fin r,
            (xy.1 i || (g i t).2) = true ∧ ((g i t).1 || (g i t).2) = true ∧
            ((g i t).1 || xy.2 i) = true).card =
        3 ^ (r * bothTrueCount xy.1 xy.2) * 2 ^ (r * (n - bothTrueCount xy.1 xy.2)) := by
      have hpi := finset_card_pi_filter (m := n) (α := Fin r → Bool × Bool)
        (P := fun i gt =>
          ∀ t : Fin r, (xy.1 i || (gt t).2) = true ∧ ((gt t).1 || (gt t).2) = true ∧
            ((gt t).1 || xy.2 i) = true)
      have heq_f : (Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
            ∀ i : Fin n, ∀ t : Fin r, (xy.1 i || (g i t).2) = true ∧
              ((g i t).1 || (g i t).2) = true ∧ ((g i t).1 || xy.2 i) = true) =
          Finset.univ.filter fun g : Fin n → Fin r → Bool × Bool =>
            ∀ i : Fin n, ∀ t : Fin r, (xy.1 i || (g i t).2) = true ∧
              ((g i t).1 || (g i t).2) = true ∧ ((g i t).1 || xy.2 i) = true := by
        ext g; simp only [Finset.mem_filter]
      rw [heq_f, hpi]
      have hper_i : ∀ i : Fin n,
          (Finset.univ.filter fun gt : Fin r → Bool × Bool =>
            ∀ t : Fin r, (xy.1 i || (gt t).2) = true ∧ ((gt t).1 || (gt t).2) = true ∧
              ((gt t).1 || xy.2 i) = true).card =
          (if xy.1 i && xy.2 i then 3 else 2) ^ r := by
        intro i
        have hpi2 := finset_card_pi_filter (m := r) (α := Bool × Bool) (P := fun _ p =>
          (xy.1 i || p.2) = true ∧ (p.1 || p.2) = true ∧ (p.1 || xy.2 i) = true)
        have heq_f2 : (Finset.univ.filter fun gt : Fin r → Bool × Bool =>
              ∀ t : Fin r, (xy.1 i || (gt t).2) = true ∧ ((gt t).1 || (gt t).2) = true ∧
                ((gt t).1 || xy.2 i) = true) =
            Finset.univ.filter fun gt : Fin r → Bool × Bool =>
              ∀ t : Fin r, (xy.1 i || (gt t).2) = true ∧ ((gt t).1 || (gt t).2) = true ∧
                ((gt t).1 || xy.2 i) = true := by
          ext gt; simp only [Finset.mem_filter]
        rw [heq_f2, hpi2]
        have hc1 :
            (Finset.univ.filter fun p : Bool × Bool =>
              (xy.1 i || p.2) = true ∧ (p.1 || p.2) = true ∧ (p.1 || xy.2 i) = true).card =
            if xy.1 i && xy.2 i then 3 else 2 := by
          rcases hbase1 i with h | h <;> cases h1 : xy.1 i <;> cases h2 : xy.2 i <;>
            simp [h1, h2] at h ⊢ <;> decide
        simp_rw [hc1]
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hper_i, Finset.prod_pow]
      have hprod_t := prod_ite_two_pow_card (fun i => xy.1 i && xy.2 i) 3 2
      calc (∏ i : Fin n, (if xy.1 i && xy.2 i then 3 else 2)) ^ r
          = (3 ^ bothTrueCount xy.1 xy.2 * 2 ^ (n - bothTrueCount xy.1 xy.2)) ^ r := by
              rw [hprod_t]; rfl
        _ = 3 ^ (r * bothTrueCount xy.1 xy.2) * 2 ^ (r * (n - bothTrueCount xy.1 xy.2)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ r, mul_comm _ r]
    have hp_card :
        (Finset.univ.filter fun auxP : Fin mP → Fin s → Bool =>
          ∀ j : Fin mP,
            (xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) = false →
            ∀ q : Fin s, auxP j q = true).card =
        (2 ^ s) ^ (Finset.univ.filter fun j : Fin mP =>
          (xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) = true).card :=
      penaltyBlock_card (fun j => xy.2 (posCl Ψ j).1.1 && xy.2 (posCl Ψ j).2.1) true
    have hn_card :
        (Finset.univ.filter fun auxN : Fin mN → Fin s → Bool =>
          ∀ j : Fin mN,
            (xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) = false →
            ∀ q : Fin s, auxN j q = true).card =
        (2 ^ s) ^ (Finset.univ.filter fun j : Fin mN =>
          (xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) = true).card :=
      penaltyBlock_card (fun j => xy.1 (negCl Ψ j).1.1 && xy.1 (negCl Ψ j).2.1) true
    rw [hg_card, hp_card, hn_card, mul_assoc, ← pow_add]
    rfl
  rw [Finset.sum_congr rfl hprod_xy]
  push_cast
  have hdiv2 : ∀ xy : Assignment n × Assignment n,
      ((3 : ℚ) ^ (r * bothTrueCount xy.1 xy.2) *
        (2 : ℚ) ^ (r * (n - bothTrueCount xy.1 xy.2)) *
        ((2 : ℚ) ^ s) ^ sameSignFailCount Ψ xy.1 xy.2) / (2 : ℚ) ^ (r * n) =
      ((2 : ℚ) ^ s) ^ sameSignFailCount Ψ xy.1 xy.2 *
        ((3 / 2 : ℚ) ^ r) ^ bothTrueCount xy.1 xy.2 := by
    intro xy
    have hle := bothTrueCount_le xy.1 xy.2
    have hsplit : (2 : ℚ) ^ (r * n) =
        (2 : ℚ) ^ (r * (n - bothTrueCount xy.1 xy.2)) *
          (2 : ℚ) ^ (r * bothTrueCount xy.1 xy.2) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
    have hne : (2 : ℚ) ^ (r * (n - bothTrueCount xy.1 xy.2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℚ) ^ (r * bothTrueCount xy.1 xy.2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsplit]
    have hdiv_32 : (3 : ℚ) ^ (r * bothTrueCount xy.1 xy.2) /
        (2 : ℚ) ^ (r * bothTrueCount xy.1 xy.2) =
        ((3 / 2 : ℚ) ^ r) ^ bothTrueCount xy.1 xy.2 := by
      rw [← div_pow, pow_mul]
    rw [← hdiv_32]
    field_simp
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  simp_rw [Finset.sum_congr rfl fun xy _ => hdiv2 xy]
  let k1 : Assignment n × Assignment n → Fin (n + 1) := fun xy =>
    ⟨bothTrueCount xy.1 xy.2, Nat.lt_succ_of_le (bothTrueCount_le xy.1 xy.2)⟩
  let k2 : Assignment n × Assignment n → Fin (mP + mN + 1) := fun xy =>
    ⟨sameSignFailCount Ψ xy.1 xy.2, Nat.lt_succ_of_le (sameSignFailCount_le Ψ xy.1 xy.2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := basePairs) (t := Finset.univ) (g := k1)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := basePairs.filter fun xy => k1 xy = a)
    (t := Finset.univ) (g := k2) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hterm : ∑ xy ∈ (basePairs.filter fun xy => k1 xy = a).filter (fun xy => k2 xy = b),
      ((2 : ℚ) ^ s) ^ sameSignFailCount Ψ xy.1 xy.2 *
        ((3 / 2 : ℚ) ^ r) ^ bothTrueCount xy.1 xy.2 =
      ∑ _xy ∈ (basePairs.filter fun xy => k1 xy = a).filter (fun xy => k2 xy = b),
        ((2 : ℚ) ^ s) ^ b.val * ((3 / 2 : ℚ) ^ r) ^ a.val := by
    refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hxy
    have ha := congrArg Fin.val hxy.1.2
    have hb := congrArg Fin.val hxy.2
    dsimp [k1, k2] at ha hb
    rw [ha, hb]
  rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hbuck : ((basePairs.filter fun xy => k1 xy = a).filter (fun xy => k2 xy = b)).card =
      bipTwoSATBucket Ψ a b := by
    unfold bipTwoSATBucket; congr 1; ext xy
    simp only [basePairs, k1, k2, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [hbuck]
  ring

/-- **Valiant (1979b) / Provan–Ball (1983) `#2SAT ≤_T^p #BIPARTITE-VERTEX-COVER` Reduction
(`val79_2sat_to_bipVC`):** uses `(n + 1) * (m + 1)` bipartite queries and nested computable
Vandermonde interpolation at `((3/2)^r, 2^s)`. -/
def val79_2sat_to_bipVC :
    CountTuringRed twoSATSize bipGraphSize probTwoSAT probBipVC where
  queries x := (List.finRange (x.1 + 1)).flatMap fun r =>
    (List.finRange ((posClauses2 x.2).length + (negClauses2 x.2).length + 1)).map fun s =>
      ⟨x.1 + x.1 * r.val + (posClauses2 x.2).length * s.val,
       x.1 + x.1 * r.val + (negClauses2 x.2).length * s.val,
       bipVCGraphOfTwoCNF x.2 r.val s.val⟩
  eval x o :=
    let qS : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1) → ℚ := fun s =>
      solveInterpCoeffRat (fun r : Fin (x.1 + 1) => (3 / 2 : ℚ) ^ r.val)
        (fun r => (o ⟨x.1 + x.1 * r.val + (posClauses2 x.2).length * s.val,
                      x.1 + x.1 * r.val + (negClauses2 x.2).length * s.val,
                      bipVCGraphOfTwoCNF x.2 r.val s.val⟩ : ℚ) / (2 : ℚ) ^ (r.val * x.1))
        0
    (solveInterpCoeffRat
      (fun s : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1) => (2 : ℚ) ^ s.val)
      qS 0).num.toNat
  local_eval x o₁ o₂ ho := by
    dsimp only
    refine congrArg (fun f => (solveInterpCoeffRat _ f 0).num.toNat) (funext fun s => ?_)
    refine congrArg (fun g => solveInterpCoeffRat _ g 0) (funext fun r => ?_)
    rw [ho _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
      List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩)]
  correct x := by
    dsimp only
    have hpts1 : Function.Injective (fun r : Fin (x.1 + 1) => (3 / 2 : ℚ) ^ r.val) :=
      strictMono_fin_inj three_halves_pow_strictMono
    have hpts2 : Function.Injective
        (fun s : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1) => (2 : ℚ) ^ s.val) :=
      strictMono_fin_inj two_pow_rat_strictMono
    have hinner : ∀ s : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1),
        solveInterpCoeffRat (fun r : Fin (x.1 + 1) => (3 / 2 : ℚ) ^ r.val)
          (fun r => (probBipVC ⟨_, _, bipVCGraphOfTwoCNF x.2 r.val s.val⟩ : ℚ) /
            (2 : ℚ) ^ (r.val * x.1)) 0 =
        ∑ k₂ : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1),
          (bipTwoSATBucket x.2 0 k₂ : ℚ) * ((2 : ℚ) ^ s.val) ^ k₂.val := by
      intro s
      have heq := solveInterpCoeffRat_eq hpts1
        (c := fun k₁ => ∑ k₂ : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1),
          (bipTwoSATBucket x.2 k₁ k₂ : ℚ) * ((2 : ℚ) ^ s.val) ^ k₂.val)
        (fun r => countBipVC_bipVCGraphOfTwoCNF x.2 r.val s.val) 0
      simpa [probBipVC] using heq
    have hqS : (fun s : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1) =>
        solveInterpCoeffRat (fun r : Fin (x.1 + 1) => (3 / 2 : ℚ) ^ r.val)
          (fun r => (probBipVC ⟨_, _, bipVCGraphOfTwoCNF x.2 r.val s.val⟩ : ℚ) /
            (2 : ℚ) ^ (r.val * x.1)) 0) =
        fun s => ∑ k₂ : Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1),
          (bipTwoSATBucket x.2 0 k₂ : ℚ) * ((2 : ℚ) ^ s.val) ^ k₂.val :=
      funext hinner
    rw [hqS]
    have houter := solveInterpCoeffRat_eq hpts2
      (c := fun k₂ => (bipTwoSATBucket x.2 0 k₂ : ℚ))
      (vals := fun s => ∑ k₂, (bipTwoSATBucket x.2 0 k₂ : ℚ) * ((2 : ℚ) ^ s.val) ^ k₂.val)
      (fun _ => rfl) ⟨0, Nat.zero_lt_succ _⟩
    dsimp only [Fin.val_zero] at houter
    rw [houter, show (⟨0, Nat.zero_lt_succ _⟩ :
        Fin ((posClauses2 x.2).length + (negClauses2 x.2).length + 1)) = 0 from rfl,
      bipTwoSATBucket_zero_zero_eq_satCount2]
    rfl
  qC := 2
  qK := 2
  queries_len_le x := by
    have hflat : ∀ (a b : ℕ) (f : Fin a → Fin b → BipGraphInst),
        ((List.finRange a).flatMap fun r => (List.finRange b).map (f r)).length = a * b :=
      fun a b f => by rw [list_flatMap_length_const _ _ b fun r _ => by simp, List.length_finRange]
    have hp : (posClauses2 x.2).length ≤ x.2.length := List.length_filter_le _ _
    have hn : (negClauses2 x.2).length ≤ x.2.length := List.length_filter_le _ _
    dsimp only [twoSATSize]
    rw [hflat, Nat.pow_two]
    nlinarith
  sC := 8
  sK := 2
  query_size_le x q hq := by
    obtain ⟨r, _, hqr⟩ := List.mem_flatMap.mp hq
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hqr
    have hr : r.val ≤ x.1 := Nat.le_of_lt_succ r.isLt
    have hp : (posClauses2 x.2).length ≤ x.2.length := List.length_filter_le _ _
    have hn : (negClauses2 x.2).length ≤ x.2.length := List.length_filter_le _ _
    have hs : s.val ≤ 2 * x.2.length := by
      have := s.isLt; omega
    dsimp only [bipGraphSize, twoSATSize]
    nlinarith [sq_nonneg ((x.1 + x.2.length + 2 : ℤ))]

/-! ### Part 4B: `#BIPARTITE-VERTEX-COVER ≤_T^p #ST-CONNECTEDNESS` (`val79_bipVC_to_stReliability`) -/

/-- Explicit list of bipartite edges `(u, v) : Fin nL × Fin nR` in `B : BipGraph nL nR`. -/
def bipEdges {nL nR : ℕ} (B : BipGraph nL nR) : List (Fin nL × Fin nR) :=
  (List.finRange nL).flatMap fun u =>
    ((List.finRange nR).filter fun v => B.adj u v).map (u, ·)

private def bipEdgeAt {nL nR : ℕ} (B : BipGraph nL nR) (j : Fin (bipEdges B).length) :
    Fin nL × Fin nR :=
  let L := bipEdges B; L[j.val]'j.isLt

private theorem mem_bipEdges_iff {nL nR : ℕ} (B : BipGraph nL nR) (u : Fin nL) (v : Fin nR) :
    (u, v) ∈ bipEdges B ↔ B.adj u v = true := by
  simp [bipEdges]

private theorem bipEdgeAt_adj {nL nR : ℕ} (B : BipGraph nL nR) (j : Fin (bipEdges B).length) :
    B.adj (bipEdgeAt B j).1 (bipEdgeAt B j).2 = true :=
  (mem_bipEdges_iff B _ _).mp (List.getElem_mem j.isLt)

private theorem bipEdges_length_le {nL nR : ℕ} (B : BipGraph nL nR) :
    (bipEdges B).length ≤ nL * nR := by
  simpa [bipEdges] using list_flatMap_length_le (List.finRange nL)
    (fun u => ((List.finRange nR).filter fun v => B.adj u v).map (u, ·)) nR
    (fun u _ => by rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp))

/-- Endpoints `(a, b)` (`a < b < 2 + nL + nR`) of slot `(j, k)` in the `3m`-edge base network
for `B : BipGraph nL nR`. -/
def bipSlotEnds {nL nR : ℕ} (B : BipGraph nL nR) (j : Fin (bipEdges B).length) (k : Fin 3) :
    Fin (2 + nL + nR) × Fin (2 + nL + nR) :=
  let e := bipEdgeAt B j
  match k with
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨2 + e.1.val, by omega⟩)
  | ⟨1, _⟩ => (⟨2 + e.1.val, by omega⟩, ⟨2 + nL + e.2.val, by omega⟩)
  | ⟨2, _⟩ => (⟨2 + nL + e.2.val, by omega⟩, ⟨1, by omega⟩)

/-- Subdivision midpoint vertex index `mid(j, k, l)` in `stSimpleNet B r`. -/
def stMidVert (V₀ m r : ℕ) (j : Fin m) (k : Fin 3) (l : Fin r) : Fin (V₀ + 3 * m * r) :=
  ⟨V₀ + (3 * j.val + k.val) * r + l.val, by
    have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
    calc V₀ + (3 * j.val + k.val) * r + l.val
        < V₀ + (3 * j.val + k.val) * r + r := by omega
      _ = V₀ + (3 * j.val + k.val + 1) * r := by ring
      _ ≤ V₀ + (3 * m) * r := Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) _
      _ = V₀ + 3 * m * r := by ring⟩

/-- Simple undirected network `stSimpleNet B r` replacing each of the `3m` base edges by `r`
parallel 2-edge subdivided paths. -/
def stSimpleNet {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ) :
    SimpleGraphSpec (2 + nL + nR + 3 * (bipEdges B).length * r) where
  adj x y :=
    let V₀ := 2 + nL + nR
    let m := (bipEdges B).length
    if hx : x.val < V₀ then
      if hy : y.val < V₀ then false
      else if hr : 0 < r then
        let off := y.val - V₀
        let slot := off / r
        let j := slot / 3
        let k := slot % 3
        if hj : j < m then
          let ends := bipSlotEnds B ⟨j, hj⟩ ⟨k, Nat.mod_lt _ (by decide)⟩
          decide (x.val = ends.1.val ∨ x.val = ends.2.val)
        else false
      else false
    else
      if hy : y.val < V₀ then
        if hr : 0 < r then
          let off := x.val - V₀
          let slot := off / r
          let j := slot / 3
          let k := slot % 3
          if hj : j < m then
            let ends := bipSlotEnds B ⟨j, hj⟩ ⟨k, Nat.mod_lt _ (by decide)⟩
            decide (y.val = ends.1.val ∨ y.val = ends.2.val)
          else false
        else false
      else false
  symm x y := by
    by_cases hx : x.val < 2 + nL + nR <;> by_cases hy : y.val < 2 + nL + nR <;> simp [hx, hy]
  irrefl x := by
    by_cases hx : x.val < 2 + nL + nR <;> simp [hx]

/-- Number of isolated vertices in `B : BipGraph nL nR`. -/
def bipIsoCount {nL nR : ℕ} (B : BipGraph nL nR) : ℕ :=
  (Finset.univ.filter fun u : Fin nL => (List.finRange nR).all fun v => !B.adj u v).card +
  (Finset.univ.filter fun v : Fin nR => (List.finRange nL).all fun u => !B.adj u v).card

/-- Base reachability in `Fin (2 + nL + nR)` along open base slots `A : Finset (Fin m × Fin 3)`. -/
def bipBaseReach {nL nR : ℕ} (B : BipGraph nL nR) (A : Finset (Fin (bipEdges B).length × Fin 3)) :
    Prop :=
  Relation.ReflTransGen
    (fun a b : Fin (2 + nL + nR) =>
      ∃ jk ∈ A,
        ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
        ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a))
    ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Decidability of `bipBaseReach B A`. -/
instance instDecidableBipBaseReach {nL nR : ℕ} (B : BipGraph nL nR)
    (A : Finset (Fin (bipEdges B).length × Fin 3)) : Decidable (bipBaseReach B A) := by
  let adj : Fin (2 + nL + nR) → Fin (2 + nL + nR) → Bool := fun a b =>
    decide (∃ jk ∈ A,
      ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
      ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a))
  have hiff : bipBaseReach B A ↔ bfsReach adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by
    rw [bfsReach_iff_reflTransGen]
    have hrel : (fun u v => adj u v = true) =
        (fun a b : Fin (2 + nL + nR) =>
          ∃ jk ∈ A,
            ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
            ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a)) := by
      funext u v; simp [adj]
    dsimp only [bipBaseReach]
    rw [hrel]
  exact decidable_of_iff _ hiff.symm

/-- Bucket count of base `s-t` edge cutsets `F` with `3m - |F| = k`. -/
def bipBaseCutBucket {nL nR : ℕ} (B : BipGraph nL nR)
    (k : Fin (2 * (bipEdges B).length + 1)) : ℕ :=
  (Finset.univ.filter fun F : Finset (Fin (bipEdges B).length × Fin 3) =>
    ¬ bipBaseReach B (Finset.univ \ F) ∧ 3 * (bipEdges B).length - F.card = k.val).card

private theorem bipBaseReach_of_edge_uncut {nL nR : ℕ} (B : BipGraph nL nR)
    {F : Finset (Fin (bipEdges B).length × Fin 3)} (j : Fin (bipEdges B).length)
    (h0 : (j, (0 : Fin 3)) ∉ F) (h1 : (j, (1 : Fin 3)) ∉ F) (h2 : (j, (2 : Fin 3)) ∉ F) :
    bipBaseReach B (Finset.univ \ F) := by
  let adj : Fin (2 + nL + nR) → Fin (2 + nL + nR) → Prop := fun a b =>
    ∃ jk ∈ Finset.univ \ F,
      ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
      ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a)
  have m0 : (j, (0 : Fin 3)) ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
  have m1 : (j, (1 : Fin 3)) ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
  have m2 : (j, (2 : Fin 3)) ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩
  have s1 : Relation.ReflTransGen adj ⟨0, by omega⟩ (bipSlotEnds B j 0).2 :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨(j, 0), m0, Or.inl ⟨rfl, rfl⟩⟩
  have s2 : Relation.ReflTransGen adj ⟨0, by omega⟩ (bipSlotEnds B j 1).2 :=
    Relation.ReflTransGen.tail s1 ⟨(j, 1), m1, Or.inl ⟨rfl, rfl⟩⟩
  exact Relation.ReflTransGen.tail s2 ⟨(j, 2), m2, Or.inl ⟨rfl, rfl⟩⟩

private theorem bipBaseReach_cut_min_card {nL nR : ℕ} (B : BipGraph nL nR)
    {F : Finset (Fin (bipEdges B).length × Fin 3)}
    (hcut : ¬ bipBaseReach B (Finset.univ \ F)) :
    (bipEdges B).length ≤ F.card := by
  let m := (bipEdges B).length
  have hj_hit : ∀ j : Fin m, ∃ k : Fin 3, (j, k) ∈ F := by
    intro j; by_contra hnone; push Not at hnone
    exact hcut (bipBaseReach_of_edge_uncut B j (hnone 0) (hnone 1) (hnone 2))
  let pick : Fin m → Fin m × Fin 3 := fun j =>
    (j, if (j, (0 : Fin 3)) ∈ F then 0 else if (j, (1 : Fin 3)) ∈ F then 1 else 2)
  have hinj : Function.Injective pick := fun j₁ j₂ h => (Prod.mk.inj h).1
  have hsub : (Finset.univ : Finset (Fin m)).image pick ⊆ F := by
    intro jk hjk; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hjk
    dsimp [pick]; split_ifs with h0 h1
    · exact h0
    · exact h1
    · obtain ⟨k, hk⟩ := hj_hit j; fin_cases k <;> simp_all
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = ((Finset.univ : Finset (Fin m)).image pick).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ F.card := Finset.card_le_card hsub

private theorem isoMask_card {k : ℕ} (mask : Fin k → Bool) (f₀ : Fin k → Bool) :
    (Finset.univ.filter fun f : Fin k → Bool =>
      ∀ i : Fin k, mask i = true → f i = f₀ i).card =
    2 ^ (Finset.univ.filter fun i : Fin k => mask i = false).card := by
  rw [finset_card_pi_filter (P := fun i b => mask i = true → b = f₀ i)]
  have hterm : ∀ i : Fin k,
      (Finset.univ.filter fun b : Bool => mask i = true → b = f₀ i).card =
      if !mask i then 2 else 1 := by
    intro i; cases hm : mask i
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_implies]
      have hs : (Finset.univ.filter fun b : Bool => b = f₀ i) = {f₀ i} := by ext b; simp
      rw [hs, Finset.card_singleton]
  simp_rw [hterm, prod_ite_pow_card]
  congr 2; ext i; simp

/-- Exact correspondence between non-isolated bipartite vertex covers (`2^{iso} * #minCut = #VC(B)`)
and minimum `s-t` cutsets of size `m` (`k = 2m`). -/
theorem countBipVC_eq_two_pow_iso_mul_minCut {nL nR : ℕ} (B : BipGraph nL nR) :
    countBipVC B =
      2 ^ bipIsoCount B * bipBaseCutBucket B ⟨2 * (bipEdges B).length, by omega⟩ := by
  let m := (bipEdges B).length
  let nonIsoL : Fin nL → Bool := fun u => (List.finRange nR).any fun v => B.adj u v
  let nonIsoR : Fin nR → Bool := fun v => (List.finRange nL).any fun u => B.adj u v
  let isNonIsoVC : Assignment nL × Assignment nR → Prop := fun ab =>
    isBipVC B ab.1 ab.2 = true ∧
    (∀ u : Fin nL, nonIsoL u = false → ab.1 u = true) ∧
    (∀ v : Fin nR, nonIsoR v = false → ab.2 v = true)
  have hsplit_iso : countBipVC B = 2 ^ bipIsoCount B * (Finset.univ.filter isNonIsoVC).card := by
    rw [countBipVC_eq_card_filter]
    let proj : Assignment nL × Assignment nR → Assignment nL × Assignment nR := fun ab =>
      (fun u => if nonIsoL u then ab.1 u else true,
       fun v => if nonIsoR v then ab.2 v else true)
    have hproj_mem : ∀ ab, isBipVC B ab.1 ab.2 = true → isNonIsoVC (proj ab) := by
      rintro ⟨aL, aR⟩ hvc
      refine ⟨?_, fun u hu => by simp [proj, hu], fun v hv => by simp [proj, hv]⟩
      rw [isBipVC_eq_true_iff] at hvc ⊢
      intro u v huv
      have hu : nonIsoL u = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, huv⟩
      have hv : nonIsoR v = true := List.any_eq_true.mpr ⟨u, List.mem_finRange u, huv⟩
      simpa [proj, hu, hv] using hvc u v huv
    have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun ab : Assignment nL × Assignment nR => isBipVC B ab.1 ab.2 = true)
      (Finset.univ.filter isNonIsoVC) proj
    have hall_in : (Finset.univ.filter fun ab : Assignment nL × Assignment nR =>
        isBipVC B ab.1 ab.2 = true).filter (fun ab => proj ab ∈ Finset.univ.filter isNonIsoVC) =
        Finset.univ.filter fun ab : Assignment nL × Assignment nR => isBipVC B ab.1 ab.2 = true := by
      ext ab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun h => hproj_mem ab h
    rw [hall_in] at hfib_sum
    rw [← hfib_sum]
    have hfib : ∀ ab₀ ∈ Finset.univ.filter isNonIsoVC,
        ((Finset.univ.filter fun ab : Assignment nL × Assignment nR =>
          isBipVC B ab.1 ab.2 = true).filter (fun ab => proj ab = ab₀)).card = 2 ^ bipIsoCount B := by
      intro ab₀ hab₀
      rw [Finset.mem_filter] at hab₀
      obtain ⟨_, hvc0, hL0, hR0⟩ := hab₀
      let isoAss := (Finset.univ.filter fun f : Fin nL → Bool =>
          ∀ u : Fin nL, nonIsoL u = true → f u = ab₀.1 u) ×ˢ
        (Finset.univ.filter fun g : Fin nR → Bool =>
          ∀ v : Fin nR, nonIsoR v = true → g v = ab₀.2 v)
      have hbeq :
          ((Finset.univ.filter fun ab : Assignment nL × Assignment nR =>
            isBipVC B ab.1 ab.2 = true).filter (fun ab => proj ab = ab₀)) = isoAss := by
        ext ⟨aL, aR⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, isoAss]
        constructor
        · rintro ⟨_, hp⟩
          have hp1 := congrArg Prod.fst hp
          have hp2 := congrArg Prod.snd hp
          refine ⟨fun u hu => ?_, fun v hv => ?_⟩
          · have := congrFun hp1 u; simpa [proj, hu] using this
          · have := congrFun hp2 v; simpa [proj, hv] using this
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rw [isBipVC_eq_true_iff] at hvc0 ⊢
            intro u v huv
            have hu : nonIsoL u = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, huv⟩
            have hv : nonIsoR v = true := List.any_eq_true.mpr ⟨u, List.mem_finRange u, huv⟩
            rw [h1 u hu, h2 v hv]; exact hvc0 u v huv
          · apply Prod.ext
            · funext u
              by_cases hu : nonIsoL u = true
              · simp [proj, hu, h1 u hu]
              · have hu' : nonIsoL u = false := Bool.eq_false_iff.mpr hu
                simp [proj, hu', (hL0 u hu').symm]
            · funext v
              by_cases hv : nonIsoR v = true
              · simp [proj, hv, h2 v hv]
              · have hv' : nonIsoR v = false := Bool.eq_false_iff.mpr hv
                simp [proj, hv', (hR0 v hv').symm]
      rw [hbeq, Finset.card_product, isoMask_card nonIsoL ab₀.1, isoMask_card nonIsoR ab₀.2, ← pow_add]
      congr 1; unfold bipIsoCount
      congr 1 <;> [congr 1; congr 1] <;> ext w <;> simp [nonIsoL, nonIsoR]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsplit_iso]
  congr 1
  let cutOfVC : Assignment nL × Assignment nR → Finset (Fin m × Fin 3) := fun ab =>
    Finset.univ.filter fun jk : Fin m × Fin 3 =>
      let e := bipEdgeAt B jk.1
      if jk.2 = 0 then ab.1 e.1 = false
      else if jk.2 = 1 then ab.1 e.1 = true ∧ ab.2 e.2 = true
      else ab.1 e.1 = true ∧ ab.2 e.2 = false
  have hcut0 : ∀ aL aR j, (j, (0 : Fin 3)) ∈ cutOfVC (aL, aR) ↔ aL (bipEdgeAt B j).1 = false :=
    fun aL aR j => by simp [cutOfVC]
  have hcut1 : ∀ aL aR j, (j, (1 : Fin 3)) ∈ cutOfVC (aL, aR) ↔
      aL (bipEdgeAt B j).1 = true ∧ aR (bipEdgeAt B j).2 = true := fun aL aR j => by simp [cutOfVC]
  have hcut2 : ∀ aL aR j, (j, (2 : Fin 3)) ∈ cutOfVC (aL, aR) ↔
      aL (bipEdgeAt B j).1 = true ∧ aR (bipEdgeAt B j).2 = false := fun aL aR j => by simp [cutOfVC]
  refine Finset.card_bij (fun ab _ => cutOfVC ab) ?_ ?_ ?_
  · rintro ⟨aL, aR⟩ hab
    rw [Finset.mem_filter] at hab ⊢
    obtain ⟨_, hvc, _, _⟩ := hab
    dsimp only at hvc
    rw [isBipVC_eq_true_iff] at hvc
    have huniq_k : ∀ j : Fin m, ∃! k : Fin 3, (j, k) ∈ cutOfVC (aL, aR) := by
      intro j
      rcases hvc (bipEdgeAt B j).1 (bipEdgeAt B j).2 (bipEdgeAt_adj B j) with ha | hb
      · cases hb' : aR (bipEdgeAt B j).2
        · refine ⟨2, (hcut2 aL aR j).mpr ⟨ha, hb'⟩, fun k hk => ?_⟩
          fin_cases k
          · change (j, (0 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut0, ha] at hk; cases hk
          · change (j, (1 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut1, hb'] at hk; cases hk.2
          · rfl
        · refine ⟨1, (hcut1 aL aR j).mpr ⟨ha, hb'⟩, fun k hk => ?_⟩
          fin_cases k
          · change (j, (0 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut0, ha] at hk; cases hk
          · rfl
          · change (j, (2 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut2, hb'] at hk; cases hk.2
      · cases ha' : aL (bipEdgeAt B j).1
        · refine ⟨0, (hcut0 aL aR j).mpr ha', fun k hk => ?_⟩
          fin_cases k
          · rfl
          · change (j, (1 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut1, ha'] at hk; cases hk.1
          · change (j, (2 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut2, ha'] at hk; cases hk.1
        · refine ⟨1, (hcut1 aL aR j).mpr ⟨ha', hb⟩, fun k hk => ?_⟩
          fin_cases k
          · change (j, (0 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut0, ha'] at hk; cases hk
          · rfl
          · change (j, (2 : Fin 3)) ∈ cutOfVC (aL, aR) at hk; rw [hcut2, hb] at hk; cases hk.2
    have hcardF : (cutOfVC (aL, aR)).card = m := by
      have hbijF : (cutOfVC (aL, aR)).card = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun jk _ => jk.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · rintro ⟨j1, k1⟩ h1 ⟨j2, k2⟩ h2 hjeq; dsimp only at hjeq; subst hjeq
          obtain ⟨_, _, huniq⟩ := huniq_k j1; rw [huniq k1 h1, huniq k2 h2]
        · intro j _; obtain ⟨k, hk, _⟩ := huniq_k j; exact ⟨(j, k), hk, rfl⟩
      simpa using hbijF
    have hcut_not : ¬ bipBaseReach B (Finset.univ \ cutOfVC (aL, aR)) := by
      let inS0 : Fin (2 + nL + nR) → Prop := fun w =>
        w.val = 0 ∨ (∃ u : Fin nL, w.val = 2 + u.val ∧ aL u = true) ∨
        (∃ v : Fin nR, w.val = 2 + nL + v.val ∧ aR v = false)
      have h0S : inS0 ⟨0, by omega⟩ := Or.inl rfl
      have h1S : ¬ inS0 ⟨1, by omega⟩ := by
        rintro (h | ⟨u, hu, _⟩ | ⟨v, hv, _⟩) <;> dsimp at * <;> omega
      have hLS : ∀ u : Fin nL, inS0 ⟨2 + u.val, by omega⟩ ↔ aL u = true := fun u => by
        refine ⟨?_, fun ha => Or.inr (Or.inl ⟨u, rfl, ha⟩)⟩
        rintro (h | ⟨u', hu, ha⟩ | ⟨v, hv, _⟩)
        · dsimp at h; omega
        · have : u = u' := Fin.ext (by dsimp at hu; omega); rwa [this]
        · have := u.isLt; dsimp at hv; omega
      have hRS : ∀ v : Fin nR, inS0 ⟨2 + nL + v.val, by omega⟩ ↔ aR v = false := fun v => by
        refine ⟨?_, fun ha => Or.inr (Or.inr ⟨v, rfl, ha⟩)⟩
        rintro (h | ⟨u, hu, _⟩ | ⟨v', hv, ha⟩)
        · dsimp at h; omega
        · have := u.isLt; dsimp at hu; omega
        · have : v = v' := Fin.ext (by dsimp at hv; omega); rwa [this]
      intro hreach
      have hinv : ∀ w : Fin (2 + nL + nR),
          Relation.ReflTransGen
            (fun a b : Fin (2 + nL + nR) =>
              ∃ jk ∈ Finset.univ \ cutOfVC (aL, aR),
                ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
                ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a))
            ⟨0, by omega⟩ w → inS0 w := by
        intro w hw
        induction hw with
        | refl => exact h0S
        | @tail a b _ hstep iha =>
            obtain ⟨⟨j, k⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
            · have hk := (Finset.mem_sdiff.mp hmem).2
              fin_cases k <;> dsimp only [bipSlotEnds] at iha ⊢
              · rw [hLS]; cases haL : aL (bipEdgeAt B j).1
                · exact absurd ((hcut0 aL aR j).mpr haL) hk
                · rfl
              · have haL := (hLS _).mp iha
                rw [hRS]; cases haR : aR (bipEdgeAt B j).2
                · rfl
                · exact absurd ((hcut1 aL aR j).mpr ⟨haL, haR⟩) hk
              · have haR := (hRS _).mp iha
                rcases hvc _ _ (bipEdgeAt_adj B j) with haL | haR'
                · exact absurd ((hcut2 aL aR j).mpr ⟨haL, haR⟩) hk
                · rw [haR] at haR'; cases haR'
            · have hk := (Finset.mem_sdiff.mp hmem).2
              fin_cases k <;> dsimp only [bipSlotEnds] at iha ⊢
              · exact h0S
              · have haR := (hRS _).mp iha
                rw [hLS]
                rcases hvc _ _ (bipEdgeAt_adj B j) with haL | haR'
                · exact haL
                · rw [haR] at haR'; cases haR'
              · exact absurd iha h1S
      exact h1S (hinv ⟨1, by omega⟩ hreach)
    refine ⟨Finset.mem_univ _, hcut_not, ?_⟩
    dsimp [Fin.val]; omega
  · rintro ⟨aL1, aR1⟩ h1 ⟨aL2, aR2⟩ h2 hceq
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨_, hvc1, hL1, hR1⟩ := h1
    obtain ⟨_, hvc2, hL2, hR2⟩ := h2
    dsimp only at hvc1 hL1 hR1 hvc2 hL2 hR2
    apply Prod.ext
    · funext u
      by_cases hu : nonIsoL u = true
      · simp only [nonIsoL, List.any_eq_true, List.mem_finRange, true_and] at hu
        obtain ⟨v, huv⟩ := hu
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem ((mem_bipEdges_iff B u v).mpr huv)
        have hje' : bipEdgeAt B ⟨j, hj⟩ = (u, v) := hje
        have hm := congrArg (fun F => (⟨j, hj⟩, (0 : Fin 3)) ∈ F) hceq
        simp only [cutOfVC, Finset.mem_filter, Finset.mem_univ, true_and, hje'] at hm
        cases h1 : aL1 u <;> cases h2 : aL2 u <;> simp_all
      · have hu' : nonIsoL u = false := Bool.eq_false_iff.mpr hu
        dsimp only; rw [hL1 u hu', hL2 u hu']
    · funext v
      by_cases hv : nonIsoR v = true
      · simp only [nonIsoR, List.any_eq_true, List.mem_finRange, true_and] at hv
        obtain ⟨u, huv⟩ := hv
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem ((mem_bipEdges_iff B u v).mpr huv)
        have hje' : bipEdgeAt B ⟨j, hj⟩ = (u, v) := hje
        have hm := congrArg (fun F => (⟨j, hj⟩, (2 : Fin 3)) ∈ F) hceq
        simp only [cutOfVC, Finset.mem_filter, Finset.mem_univ, true_and, hje'] at hm
        have hvc1' := (isBipVC_eq_true_iff B aL1 aR1).mp hvc1 u v huv
        have hvc2' := (isBipVC_eq_true_iff B aL2 aR2).mp hvc2 u v huv
        cases hr1 : aR1 v <;> cases hr2 : aR2 v <;> simp_all
      · have hv' : nonIsoR v = false := Bool.eq_false_iff.mpr hv
        dsimp only; rw [hR1 v hv', hR2 v hv']
  · intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨_, hcut, hcard_sub⟩ := hF
    have hF_le : m ≤ F.card := bipBaseReach_cut_min_card B hcut
    have hF_le_3m : F.card ≤ 3 * m := by
      simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using Finset.card_le_univ F
    have hcard_eq : 3 * m - F.card = 2 * m := hcard_sub
    have hF_eq : F.card = m := by omega
    have hj_hit : ∀ j : Fin m, ∃ k : Fin 3, (j, k) ∈ F := by
      intro j; by_contra hnone; push Not at hnone
      exact hcut (bipBaseReach_of_edge_uncut B j (hnone 0) (hnone 1) (hnone 2))
    have hj_uniq : ∀ (j : Fin m) (k₁ k₂ : Fin 3), (j, k₁) ∈ F → (j, k₂) ∈ F → k₁ = k₂ := by
      intro j k₁ k₂ hk1 hk2; by_contra hne
      have hF_gt : m < F.card := by
        let f : Fin m → Fin m × Fin 3 := fun j' =>
          (j', if (j', (0 : Fin 3)) ∈ F then 0 else if (j', (1 : Fin 3)) ∈ F then 1 else 2)
        have hsub : (Finset.univ : Finset (Fin m)).image f ⊆ F := by
          intro jk hjk; obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hjk
          dsimp [f]; split_ifs with ha hb
          · exact ha
          · exact hb
          · obtain ⟨k, hk⟩ := hj_hit j'; fin_cases k <;> simp_all
        have hinj : Function.Injective f := fun a b h => (Prod.mk.inj h).1
        have hnot : (j, k₁) ∉ (Finset.univ : Finset (Fin m)).image f ∨
            (j, k₂) ∉ (Finset.univ : Finset (Fin m)).image f := by
          by_cases hmem1 : (j, k₁) ∈ (Finset.univ : Finset (Fin m)).image f
          · right; intro hmem2
            obtain ⟨j1, _, he1⟩ := Finset.mem_image.mp hmem1
            obtain ⟨j2, _, he2⟩ := Finset.mem_image.mp hmem2
            have hj1 : j1 = j := (Prod.mk.inj he1).1
            have hj2 : j2 = j := (Prod.mk.inj he2).1
            subst hj1; subst hj2
            exact hne ((Prod.mk.inj he1).2.symm.trans (Prod.mk.inj he2).2)
          · exact Or.inl hmem1
        have hcard_img : ((Finset.univ : Finset (Fin m)).image f).card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        rw [← hcard_img]
        rcases hnot with hn | hn
        · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hn (h ▸ hk1)⟩)
        · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hn (h ▸ hk2)⟩)
      omega
    let aL : Assignment nL := fun u => !decide (∃ j : Fin m, (bipEdgeAt B j).1 = u ∧ (j, (0 : Fin 3)) ∈ F)
    let aR : Assignment nR := fun v => !decide (∃ j : Fin m, (bipEdgeAt B j).2 = v ∧ (j, (2 : Fin 3)) ∈ F)
    have haL_noniso : ∀ u, nonIsoL u = false → aL u = true := by
      intro u hu; dsimp [aL]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
      intro j hj _
      have hadj := bipEdgeAt_adj B j; rw [hj] at hadj
      have hnon : nonIsoL u = true := List.any_eq_true.mpr ⟨_, List.mem_finRange _, hadj⟩
      rw [hu] at hnon; cases hnon
    have haR_noniso : ∀ v, nonIsoR v = false → aR v = true := by
      intro v hv; dsimp [aR]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
      intro j hj _
      have hadj := bipEdgeAt_adj B j; rw [hj] at hadj
      have hnon : nonIsoR v = true := List.any_eq_true.mpr ⟨_, List.mem_finRange _, hadj⟩
      rw [hv] at hnon; cases hnon
    let baseAdj : Fin (2 + nL + nR) → Fin (2 + nL + nR) → Prop := fun a b =>
      ∃ jk ∈ Finset.univ \ F,
        ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
        ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a)
    have hno_both : ∀ (j₁ j₂ : Fin m),
        (bipEdgeAt B j₁).1 = (bipEdgeAt B j₂).1 → (j₁, (0 : Fin 3)) ∈ F → (j₂, (0 : Fin 3)) ∈ F := by
      intro j₁ j₂ hu hj1; by_contra hj2
      have hk1_1 : (j₁, (1 : Fin 3)) ∉ F := fun h => by cases hj_uniq j₁ 0 1 hj1 h
      have hk1_2 : (j₁, (2 : Fin 3)) ∉ F := fun h => by cases hj_uniq j₁ 0 2 hj1 h
      apply hcut
      have s1 : Relation.ReflTransGen baseAdj ⟨0, by omega⟩ (bipSlotEnds B j₁ 1).1 := by
        simpa [bipSlotEnds, hu] using Relation.ReflTransGen.tail Relation.ReflTransGen.refl
          ⟨(j₂, 0), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj2⟩, Or.inl ⟨rfl, rfl⟩⟩
      have s2 : Relation.ReflTransGen baseAdj ⟨0, by omega⟩ (bipSlotEnds B j₁ 1).2 :=
        Relation.ReflTransGen.tail s1
          ⟨(j₁, 1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1_1⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact Relation.ReflTransGen.tail s2
        ⟨(j₁, 2), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1_2⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hno_bothR : ∀ (j₁ j₂ : Fin m),
        (bipEdgeAt B j₁).2 = (bipEdgeAt B j₂).2 → (j₁, (2 : Fin 3)) ∈ F → (j₂, (2 : Fin 3)) ∈ F := by
      intro j₁ j₂ hv hj1; by_contra hj2
      have hk1_0 : (j₁, (0 : Fin 3)) ∉ F := fun h => by cases hj_uniq j₁ 2 0 hj1 h
      have hk1_1 : (j₁, (1 : Fin 3)) ∉ F := fun h => by cases hj_uniq j₁ 2 1 hj1 h
      apply hcut
      have s1 : Relation.ReflTransGen baseAdj ⟨0, by omega⟩ (bipSlotEnds B j₁ 0).2 :=
        Relation.ReflTransGen.tail Relation.ReflTransGen.refl
          ⟨(j₁, 0), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1_0⟩, Or.inl ⟨rfl, rfl⟩⟩
      have s2 : Relation.ReflTransGen baseAdj ⟨0, by omega⟩ (bipSlotEnds B j₂ 2).1 := by
        simpa [bipSlotEnds, hv] using Relation.ReflTransGen.tail s1
          ⟨(j₁, 1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1_1⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact Relation.ReflTransGen.tail s2
        ⟨(j₂, 2), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj2⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hvc_ab : isBipVC B aL aR = true := by
      rw [isBipVC_eq_true_iff]
      intro u v huv
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem ((mem_bipEdges_iff B u v).mpr huv)
      have hu1 : (bipEdgeAt B ⟨j, hj⟩).1 = u := congrArg Prod.fst hje
      have hv2 : (bipEdgeAt B ⟨j, hj⟩).2 = v := congrArg Prod.snd hje
      obtain ⟨k, hk⟩ := hj_hit ⟨j, hj⟩
      by_cases h0 : k = 0
      · subst h0; right; dsimp [aR]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
        intro j₂ hj2 hk2
        cases hj_uniq ⟨j, hj⟩ 0 2 hk (hno_bothR j₂ ⟨j, hj⟩ (by rw [hv2, hj2]) hk2)
      · left; dsimp [aL]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
        intro j₂ hj2 hk0
        exact h0 (hj_uniq ⟨j, hj⟩ k 0 hk (hno_both j₂ ⟨j, hj⟩ (by rw [hu1, hj2]) hk0))
    refine ⟨(aL, aR), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc_ab, haL_noniso, haR_noniso⟩, ?_⟩
    ext ⟨j, k⟩
    fin_cases k
    · change (j, (0 : Fin 3)) ∈ cutOfVC (aL, aR) ↔ (j, (0 : Fin 3)) ∈ F
      rw [hcut0]
      constructor
      · intro ha0; dsimp [aL] at ha0; simp only [Bool.not_eq_false', decide_eq_true_eq] at ha0
        obtain ⟨j₂, hu, hj2⟩ := ha0; exact hno_both j₂ j hu hj2
      · intro h0; dsimp [aL]; simp only [Bool.not_eq_false', decide_eq_true_eq]; exact ⟨j, rfl, h0⟩
    · change (j, (1 : Fin 3)) ∈ cutOfVC (aL, aR) ↔ (j, (1 : Fin 3)) ∈ F
      rw [hcut1]
      constructor
      · rintro ⟨haL, haR⟩
        have h0 : (j, (0 : Fin 3)) ∉ F := fun h => by
          dsimp [aL] at haL
          have ht : decide (∃ j' : Fin m, (bipEdgeAt B j').1 = (bipEdgeAt B j).1 ∧
              (j', (0 : Fin 3)) ∈ F) = true := decide_eq_true ⟨j, rfl, h⟩
          rw [ht] at haL; cases haL
        have h2 : (j, (2 : Fin 3)) ∉ F := fun h => by
          dsimp [aR] at haR
          have ht : decide (∃ j' : Fin m, (bipEdgeAt B j').2 = (bipEdgeAt B j).2 ∧
              (j', (2 : Fin 3)) ∈ F) = true := decide_eq_true ⟨j, rfl, h⟩
          rw [ht] at haR; cases haR
        obtain ⟨k', hk'⟩ := hj_hit j; fin_cases k'
        · exact absurd hk' h0
        · exact hk'
        · exact absurd hk' h2
      · intro h1; refine ⟨?_, ?_⟩
        · dsimp [aL]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
          intro j₂ hu hj2; cases hj_uniq j 1 0 h1 (hno_both j₂ j hu hj2)
        · dsimp [aR]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
          intro j₂ hv hj2; cases hj_uniq j 1 2 h1 (hno_bothR j₂ j hv hj2)
    · change (j, (2 : Fin 3)) ∈ cutOfVC (aL, aR) ↔ (j, (2 : Fin 3)) ∈ F
      rw [hcut2]
      constructor
      · rintro ⟨_, haR⟩; dsimp [aR] at haR; simp only [Bool.not_eq_false', decide_eq_true_eq] at haR
        obtain ⟨j₂, hv, hj2⟩ := haR; exact hno_bothR j₂ j hv hj2
      · intro h2; refine ⟨?_, ?_⟩
        · dsimp [aL]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
          intro j₂ hu hj2; cases hj_uniq j 2 0 h2 (hno_both j₂ j hu hj2)
        · dsimp [aR]; simp only [Bool.not_eq_false', decide_eq_true_eq]; exact ⟨j, rfl, h2⟩

private def stEdgeOf {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ)
    (jk : Fin (bipEdges B).length × Fin 3) (l : Fin r) (b : Bool) :
    EdgePair (2 + nL + nR + 3 * (bipEdges B).length * r) :=
  let ends := bipSlotEnds B jk.1 jk.2
  let vBase := if b then ends.2 else ends.1
  ⟨(⟨vBase.val, by omega⟩, stMidVert (2 + nL + nR) (bipEdges B).length r jk.1 jk.2 l), by
    have := vBase.isLt
    change vBase.val < (2 + nL + nR) + (3 * jk.1.val + jk.2.val) * r + l.val
    omega⟩

private theorem stEdgeOf_inj {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ) :
    Function.Injective (fun p : (Fin (bipEdges B).length × Fin 3) × Fin r × Bool =>
      stEdgeOf B r p.1 p.2.1 p.2.2) := by
  rintro ⟨⟨j1, k1⟩, l1, b1⟩ ⟨⟨j2, k2⟩, l2, b2⟩ h
  have hm := congrArg (fun e : EdgePair (2 + nL + nR + 3 * (bipEdges B).length * r) => e.1.2.val) h
  have hb := congrArg (fun e : EdgePair (2 + nL + nR + 3 * (bipEdges B).length * r) => e.1.1.val) h
  dsimp [stEdgeOf, stMidVert] at hm hb
  have h1 : (3 * j1.val + k1.val) * r + l1.val = (3 * j2.val + k2.val) * r + l2.val := by omega
  obtain ⟨hd1, hm1⟩ := nat_mul_add_div_mod (3 * j1.val + k1.val) l1.isLt
  obtain ⟨hd2, hm2⟩ := nat_mul_add_div_mod (3 * j2.val + k2.val) l2.isLt
  have hdiv := congrArg (· / r) h1; rw [hd1, hd2] at hdiv
  have hmod := congrArg (· % r) h1; rw [hm1, hm2] at hmod
  have hj : j1 = j2 := Fin.ext (by omega)
  have hk : k1 = k2 := Fin.ext (by omega)
  have hl : l1 = l2 := Fin.ext hmod
  subst hj; subst hk; subst hl
  have hne : (bipSlotEnds B j1 k1).1.val ≠ (bipSlotEnds B j1 k1).2.val := by
    fin_cases k1 <;> simp [bipSlotEnds] <;> omega
  have hbeq : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
  subst hbeq; rfl

private theorem mem_activeEdges_stSimpleNet_iff {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ)
    (e : EdgePair (2 + nL + nR + 3 * (bipEdges B).length * r)) :
    e ∈ activeEdges (stSimpleNet B r) ↔
      ∃ p : (Fin (bipEdges B).length × Fin 3) × Fin r × Bool,
        e = stEdgeOf B r p.1 p.2.1 p.2.2 := by
  let V₀ := 2 + nL + nR
  let m := (bipEdges B).length
  rw [activeEdges, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]
  constructor
  · intro hadj
    dsimp [stSimpleNet] at hadj
    by_cases hx : e.1.1.val < 2 + nL + nR
    · simp only [hx, reduceIte] at hadj
      by_cases hy : e.1.2.val < 2 + nL + nR
      · simp only [hy, reduceIte, Bool.false_eq_true] at hadj
      · by_cases hr : 0 < r
        · by_cases hj : ((e.1.2.val - (2 + nL + nR)) / r) / 3 < (bipEdges B).length
          · simp only [hy, hr, hj, reduceIte, reduceDIte, decide_eq_true_eq] at hadj
            let off := e.1.2.val - (2 + nL + nR)
            let j : Fin m := ⟨(off / r) / 3, hj⟩
            let k : Fin 3 := ⟨(off / r) % 3, Nat.mod_lt _ (by decide)⟩
            let l : Fin r := ⟨off % r, Nat.mod_lt _ hr⟩
            have hmid_eq : (stMidVert V₀ m r j k l).val = e.1.2.val := by
              have hdm1 := Nat.div_add_mod (e.1.2.val - (2 + nL + nR)) r
              have hdm2 := Nat.div_add_mod ((e.1.2.val - (2 + nL + nR)) / r) 3
              dsimp [stMidVert, V₀, j, k, l, off]
              have hq : (3 * ((e.1.2.val - (2 + nL + nR)) / r / 3) +
                  (e.1.2.val - (2 + nL + nR)) / r % 3) * r =
                  r * ((e.1.2.val - (2 + nL + nR)) / r) := by
                rw [hdm2, Nat.mul_comm]
              have hle : 2 + nL + nR ≤ e.1.2.val := Nat.le_of_not_lt hy
              omega
            rcases hadj with h1 | h2
            · exact ⟨((j, k), l, false), Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext hmid_eq.symm))⟩
            · exact ⟨((j, k), l, true), Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext hmid_eq.symm))⟩
          · simp only [hy, hr, hj, reduceIte, reduceDIte, Bool.false_eq_true] at hadj
        · simp only [hy, hr, reduceIte, Bool.false_eq_true] at hadj
    · exfalso
      by_cases hy : e.1.2.val < 2 + nL + nR
      · have : e.1.1.val < e.1.2.val := e.2; omega
      · simp only [hx, hy, reduceIte, Bool.false_eq_true] at hadj
  · rintro ⟨⟨⟨j, k⟩, l, b⟩, rfl⟩
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
    obtain ⟨hdiv, _⟩ := nat_mul_add_div_mod (3 * j.val + k.val) l.isLt
    dsimp [stEdgeOf, stSimpleNet, stMidVert]
    have hv : (if b then (bipSlotEnds B j k).2 else (bipSlotEnds B j k).1).val < 2 + nL + nR :=
      (if b then (bipSlotEnds B j k).2 else (bipSlotEnds B j k).1).isLt
    have hmid_ge : ¬ (2 + nL + nR + (3 * j.val + k.val) * r + l.val < 2 + nL + nR) := by omega
    have hsub : 2 + nL + nR + (3 * j.val + k.val) * r + l.val - (2 + nL + nR) =
        (3 * j.val + k.val) * r + l.val := by omega
    have hjk1 : (3 * j.val + k.val) / 3 = j.val := by omega
    have hjk2 : (3 * j.val + k.val) % 3 = k.val := by omega
    simp only [hv, hmid_ge, hr, hsub, hdiv, hjk1, hjk2, j.isLt, reduceIte, reduceDIte]
    cases b <;> simp

private theorem stSimpleNet_activeEdges_card {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ) :
    (activeEdges (stSimpleNet B r)).card = 6 * (bipEdges B).length * r := by
  have himg : (Finset.univ : Finset ((Fin (bipEdges B).length × Fin 3) × Fin r × Bool)).image
      (fun p => stEdgeOf B r p.1 p.2.1 p.2.2) = activeEdges (stSimpleNet B r) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_activeEdges_stSimpleNet_iff]
    exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (stEdgeOf_inj B r)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **Exact `#ST-DISCONNECTEDNESS` Polynomial Identity (`countSTDisconn_stSimpleNet_eq`):**
For every bipartite graph `B : BipGraph nL nR` (`m = |E(B)|`) and `r : ℕ`,
`#STDisconn(stSimpleNet B r) / 3^{3mr} = ∑_{k=0}^{2m} bipBaseCutBucket B k · ((4/3)^r - 1)^k`. -/
theorem countSTDisconn_stSimpleNet_eq {nL nR : ℕ} (B : BipGraph nL nR) (r : ℕ) :
    (countSTDisconn (stSimpleNet B r) ⟨0, by omega⟩ ⟨1, by omega⟩ : ℚ) /
      (3 : ℚ) ^ (3 * (bipEdges B).length * r) =
    ∑ k : Fin (2 * (bipEdges B).length + 1),
      (bipBaseCutBucket B k : ℚ) * ((4 / 3 : ℚ) ^ r - 1) ^ k.val := by
  let m := (bipEdges B).length
  let V₀ := 2 + nL + nR
  let N := V₀ + 3 * m * r
  let EOf : (Fin m × Fin 3 → Fin r → Bool × Bool) → Finset (EdgePair N) := fun g =>
    ((Finset.univ : Finset ((Fin m × Fin 3) × Fin r × Bool)).filter fun p =>
      if p.2.2 then (g p.1 p.2.1).2 else (g p.1 p.2.1).1).image
      (fun p => stEdgeOf B r p.1 p.2.1 p.2.2)
  have hEOf_sub : ∀ g, EOf g ⊆ activeEdges (stSimpleNet B r) := by
    intro g e he
    simp only [EOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨p, _, rfl⟩ := he
    exact (mem_activeEdges_stSimpleNet_iff B r _).mpr ⟨p, rfl⟩
  have hmem_EOf : ∀ g jk l b,
      stEdgeOf B r jk l b ∈ EOf g ↔ (if b then (g jk l).2 else (g jk l).1) = true := by
    intro g jk l b
    simp only [EOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, heq⟩
      have hpeq := stEdgeOf_inj B r (a₁ := p) (a₂ := (jk, l, b)) heq
      subst hpeq; exact hp
    · intro h
      exact ⟨(jk, l, b), h, rfl⟩
  have hEOf_bij : Function.Bijective (fun g => (⟨EOf g, Finset.mem_powerset.mpr (hEOf_sub g)⟩ :
      (activeEdges (stSimpleNet B r)).powerset)) := by
    refine ⟨fun g1 g2 h => ?_, fun ⟨E, hE⟩ => ?_⟩
    · have hset : EOf g1 = EOf g2 := congrArg Subtype.val h
      ext jk l
      · have hF := congrArg (fun S => stEdgeOf B r jk l false ∈ S) hset
        simpa [hmem_EOf] using hF
      · have hT := congrArg (fun S => stEdgeOf B r jk l true ∈ S) hset
        simpa [hmem_EOf] using hT
    · let g : Fin m × Fin 3 → Fin r → Bool × Bool := fun jk l =>
        (decide (stEdgeOf B r jk l false ∈ E), decide (stEdgeOf B r jk l true ∈ E))
      refine ⟨g, Subtype.ext ?_⟩
      ext e
      constructor
      · intro he
        simp only [EOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨⟨jk, l, b⟩, hgb, rfl⟩ := he
        cases b <;> simpa [g] using hgb
      · intro he
        obtain ⟨⟨jk, l, b⟩, rfl⟩ :=
          (mem_activeEdges_stSimpleNet_iff B r e).mp (Finset.mem_powerset.mp hE he)
        rw [hmem_EOf]
        cases b <;> simpa [g] using he
  let openSlots : (Fin m × Fin 3 → Fin r → Bool × Bool) → Finset (Fin m × Fin 3) := fun g =>
    Finset.univ.filter fun jk => ∃ l : Fin r, g jk l = (true, true)
  have hreach_iff : ∀ g,
      SubgraphReach (EOf g) ⟨0, by omega⟩ ⟨1, by omega⟩ ↔ bipBaseReach B (openSlots g) := by
    intro g
    constructor
    · intro hr
      by_contra hcut
      let adj₀ : Fin V₀ → Fin V₀ → Bool := fun a b =>
        decide (∃ jk ∈ openSlots g,
          ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
          ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a))
      let S₀ : Finset (Fin V₀) :=
        Finset.univ.filter fun w : Fin V₀ => bfsReach adj₀ ⟨0, by omega⟩ w = true
      have hS₀_iff : ∀ w : Fin V₀, w ∈ S₀ ↔
          Relation.ReflTransGen (fun u v => adj₀ u v = true) ⟨0, by omega⟩ w := fun w => by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact bfsReach_iff_reflTransGen adj₀ ⟨0, by omega⟩ w
      have hs0 : ⟨0, by omega⟩ ∈ S₀ := (hS₀_iff _).mpr Relation.ReflTransGen.refl
      have ht0 : ⟨1, by omega⟩ ∉ S₀ := fun hmem => hcut (by
        have hbfs := (hS₀_iff _).mp hmem
        have hrel : (fun u v => adj₀ u v = true) =
            (fun a b : Fin V₀ =>
              ∃ jk ∈ openSlots g,
                ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
                ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a)) := by
          funext u v; simp [adj₀]
        dsimp only [bipBaseReach]; rwa [← hrel])
      have hstep0 : ∀ {u v : Fin V₀}, u ∈ S₀ → adj₀ u v = true → v ∈ S₀ := fun hu huv =>
        (hS₀_iff _).mpr (Relation.ReflTransGen.tail ((hS₀_iff _).mp hu) huv)
      let S : Finset (Fin N) := Finset.univ.filter fun v : Fin N =>
        if hv : v.val < V₀ then ⟨v.val, hv⟩ ∈ S₀
        else if hr0 : 0 < r then
          let off := v.val - V₀
          let j : Fin m := ⟨(off / r) / 3, by
            have hvlt := v.isLt
            have hlt1 : off < r * (3 * m) := by rw [Nat.mul_comm r (3 * m)]; omega
            have hlt2 : off / r < 3 * m := Nat.div_lt_of_lt_mul hlt1
            omega⟩
          let k : Fin 3 := ⟨(off / r) % 3, Nat.mod_lt _ (by decide)⟩
          let l : Fin r := ⟨off % r, Nat.mod_lt _ hr0⟩
          ((bipSlotEnds B j k).1 ∈ S₀ ∧ (g (j, k) l).1 = true) ∨
          ((bipSlotEnds B j k).2 ∈ S₀ ∧ (g (j, k) l).2 = true)
        else False
      have hmid_S : ∀ jk l,
          stMidVert V₀ m r jk.1 jk.2 l ∈ S ↔
            ((bipSlotEnds B jk.1 jk.2).1 ∈ S₀ ∧ (g jk l).1 = true) ∨
            ((bipSlotEnds B jk.1 jk.2).2 ∈ S₀ ∧ (g jk l).2 = true) := by
        intro ⟨j, k⟩ l
        have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
        obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod (3 * j.val + k.val) l.isLt
        have hnv : ¬ (stMidVert V₀ m r j k l).val < V₀ := by
          dsimp [stMidVert]; omega
        have hsub : (stMidVert V₀ m r j k l).val - V₀ = (3 * j.val + k.val) * r + l.val := by
          dsimp [stMidVert]; omega
        have hjk1 : ((3 * j.val + k.val) * r + l.val) / r / 3 = j.val := by
          rw [hdiv]; omega
        have hjk2 : ((3 * j.val + k.val) * r + l.val) / r % 3 = k.val := by
          rw [hdiv]; omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hnv, hr0, hsub, reduceDIte]
        have hj_eq : (⟨((3 * j.val + k.val) * r + l.val) / r / 3, by
            have := (stMidVert V₀ m r j k l).isLt
            have hlt1 : (3 * j.val + k.val) * r + l.val < r * (3 * m) := by
              rw [Nat.mul_comm r (3 * m)]; dsimp [stMidVert] at this; omega
            have hlt2 : ((3 * j.val + k.val) * r + l.val) / r < 3 * m :=
              Nat.div_lt_of_lt_mul hlt1
            omega⟩ : Fin m) = j := Fin.ext hjk1
        have hk_eq : (⟨((3 * j.val + k.val) * r + l.val) / r % 3, Nat.mod_lt _ (by decide)⟩ :
            Fin 3) = k := Fin.ext hjk2
        have hl_eq : (⟨((3 * j.val + k.val) * r + l.val) % r, Nat.mod_lt _ hr0⟩ : Fin r) = l :=
          Fin.ext hmod
        rw [hj_eq, hk_eq, hl_eq]
      refine absurd hr ((not_subgraphReach_iff_exists_cut (EOf g) ⟨0, by omega⟩ ⟨1, by omega⟩).mpr ?_)
      have h0lt : 0 < V₀ := by dsimp [V₀]; omega
      have h1lt : 1 < V₀ := by dsimp [V₀]; omega
      refine ⟨S, by simpa [S, h0lt] using hs0, by simpa [S, h1lt] using ht0, fun e he => ?_⟩
      simp only [EOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨⟨jk, l, b⟩, hgb, rfl⟩ := he
      have hno_cross : (stEdgeOf B r jk l b).1.1 ∈ S ↔ (stEdgeOf B r jk l b).1.2 ∈ S := by
        have hv1 : (stEdgeOf B r jk l b).1.1 ∈ S ↔
            (if b then (bipSlotEnds B jk.1 jk.2).2 else (bipSlotEnds B jk.1 jk.2).1) ∈ S₀ := by
          have hlt : (if b then (bipSlotEnds B jk.1 jk.2).2 else (bipSlotEnds B jk.1 jk.2).1).val < V₀ :=
            (if b then (bipSlotEnds B jk.1 jk.2).2 else (bipSlotEnds B jk.1 jk.2).1).isLt
          simp only [S, stEdgeOf, hlt, Finset.mem_filter, Finset.mem_univ, true_and, reduceDIte,
            Fin.eta]
        have hv2 : (stEdgeOf B r jk l b).1.2 ∈ S ↔
            ((bipSlotEnds B jk.1 jk.2).1 ∈ S₀ ∧ (g jk l).1 = true) ∨
            ((bipSlotEnds B jk.1 jk.2).2 ∈ S₀ ∧ (g jk l).2 = true) :=
          hmid_S jk l
        rw [hv1, hv2]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgb ⊢
          constructor
          · intro h1; exact Or.inl ⟨h1, hgb⟩
          · rintro (⟨h1, _⟩ | ⟨h2, hg2⟩)
            · exact h1
            · apply hstep0 h2
              rw [decide_eq_true_eq]
              exact ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, Prod.ext hgb hg2⟩⟩,
                Or.inr ⟨rfl, rfl⟩⟩
        · simp only [↓reduceIte] at hgb ⊢
          constructor
          · intro h2; exact Or.inr ⟨h2, hgb⟩
          · rintro (⟨h1, hg1⟩ | ⟨h2, _⟩)
            · apply hstep0 h1
              rw [decide_eq_true_eq]
              exact ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, Prod.ext hg1 hgb⟩⟩,
                Or.inl ⟨rfl, rfl⟩⟩
            · exact h2
      exact ⟨fun ⟨h1, h2⟩ => h2 (hno_cross.mp h1), fun ⟨h2, h1⟩ => h1 (hno_cross.mpr h2)⟩
    · intro hbase
      have hbase_step : ∀ w : Fin V₀,
          Relation.ReflTransGen
            (fun a b : Fin V₀ =>
              ∃ jk ∈ openSlots g,
                ((bipSlotEnds B jk.1 jk.2).1 = a ∧ (bipSlotEnds B jk.1 jk.2).2 = b) ∨
                ((bipSlotEnds B jk.1 jk.2).1 = b ∧ (bipSlotEnds B jk.1 jk.2).2 = a))
            ⟨0, by omega⟩ w →
          SubgraphReach (EOf g) ⟨0, by omega⟩ ⟨w.val, by omega⟩ := by
        intro w hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hstep ih =>
            obtain ⟨jk, hjk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep <;>
              obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hjk).2 <;>
              have h1 : stEdgeOf B r jk l false ∈ EOf g :=
                (hmem_EOf g jk l false).mpr (congrArg Prod.fst hl) <;>
              have h2 : stEdgeOf B r jk l true ∈ EOf g :=
                (hmem_EOf g jk l true).mpr (congrArg Prod.snd hl)
            · exact Relation.ReflTransGen.tail
                (Relation.ReflTransGen.tail ih ⟨stEdgeOf B r jk l false, h1, Or.inl ⟨rfl, rfl⟩⟩)
                ⟨stEdgeOf B r jk l true, h2, Or.inr ⟨rfl, rfl⟩⟩
            · exact Relation.ReflTransGen.tail
                (Relation.ReflTransGen.tail ih ⟨stEdgeOf B r jk l true, h2, Or.inl ⟨rfl, rfl⟩⟩)
                ⟨stEdgeOf B r jk l false, h1, Or.inr ⟨rfl, rfl⟩⟩
      exact hbase_step ⟨1, by omega⟩ hbase
  have hcard_disconn :
      countSTDisconn (stSimpleNet B r) ⟨0, by omega⟩ ⟨1, by omega⟩ =
        (Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ¬ bipBaseReach B (openSlots g)).card := by
    unfold countSTDisconn
    refine Finset.card_bij (fun g _ => EOf g) ?_ ?_ ?_ |>.symm
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_powerset.mpr (hEOf_sub g), ?_⟩
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hst =>
        hg.2 ((hreach_iff g).mp ((stReachable_iff_subgraphReach _ _ _).mp hst))
    · intro g1 _ g2 _ h
      have h' := hEOf_bij.1 (Subtype.ext h)
      exact h'
    · intro E hE
      rw [Finset.mem_filter] at hE
      obtain ⟨g, hg⟩ := hEOf_bij.2 ⟨E, hE.1⟩
      have hnot := hE.2
      have hE_eq : EOf g = E := congrArg Subtype.val hg
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hE_eq⟩
      intro hb
      simp only [Bool.not_eq_true'] at hnot
      have hst : stReachable E ⟨0, by omega⟩ ⟨1, by omega⟩ = true :=
        (stReachable_iff_subgraphReach _ _ _).mpr (hE_eq ▸ (hreach_iff g).mpr hb)
      rw [hnot] at hst; cases hst
  let cutF := Finset.univ.filter fun F : Finset (Fin m × Fin 3) => ¬ bipBaseReach B (Finset.univ \ F)
  have hfiber_sum :
      (Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
        ¬ bipBaseReach B (openSlots g)).card =
      ∑ F ∈ cutF, (3 ^ r) ^ F.card * (4 ^ r - 3 ^ r) ^ (3 * m - F.card) := by
    have hcomp_open : ∀ g, Finset.univ \ (Finset.univ \ openSlots g) = openSlots g := by
      intro g; ext jk; simp
    have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
        ¬ bipBaseReach B (openSlots g))
      cutF (fun g => Finset.univ \ openSlots g)
    have hall_in : (Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ¬ bipBaseReach B (openSlots g)).filter
        (fun g => Finset.univ \ openSlots g ∈ cutF) =
        Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ¬ bipBaseReach B (openSlots g) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cutF, and_iff_left_iff_imp]
      intro hg; rwa [hcomp_open]
    rw [hall_in] at hfib_sum
    rw [← hfib_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hF_cut : ¬ bipBaseReach B (Finset.univ \ F) := (Finset.mem_filter.mp hF).2
    have hset_eq :
        ((Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ¬ bipBaseReach B (openSlots g)).filter fun g => Finset.univ \ openSlots g = F) =
        Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ∀ jk : Fin m × Fin 3,
            if jk ∈ F then (∀ l : Fin r, g jk l ≠ (true, true))
            else (∃ l : Fin r, g jk l = (true, true)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl⟩ jk
        by_cases hjk : jk ∈ Finset.univ \ openSlots g
        · simp [hjk]; simpa [openSlots] using hjk
        · simp [hjk]; simpa [openSlots] using hjk
      · intro hcond
        have hsdiff : Finset.univ \ openSlots g = F := by
          ext jk; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, openSlots, Finset.mem_filter]
          have hc := hcond jk; by_cases hjk : jk ∈ F <;> simp_all
        exact ⟨by rwa [← hsdiff, hcomp_open] at hF_cut, hsdiff⟩
    have hpi := fintype_card_pi_filter (ι := Fin m × Fin 3) (α := Fin r → Bool × Bool)
      (P := fun jk gr =>
        if jk ∈ F then (∀ l : Fin r, gr l ≠ (true, true)) else (∃ l : Fin r, gr l = (true, true)))
    have heq_pi : (Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ∀ jk : Fin m × Fin 3, if jk ∈ F then (∀ l : Fin r, g jk l ≠ (true, true))
            else (∃ l : Fin r, g jk l = (true, true))) =
        Finset.univ.filter fun g : Fin m × Fin 3 → Fin r → Bool × Bool =>
          ∀ jk : Fin m × Fin 3, if jk ∈ F then (∀ l : Fin r, g jk l ≠ (true, true))
            else (∃ l : Fin r, g jk l = (true, true)) := by ext g; simp only [Finset.mem_filter]
    rw [hset_eq, heq_pi, hpi]
    have hclosed : (Finset.univ.filter fun gr : Fin r → Bool × Bool =>
        ∀ l : Fin r, gr l ≠ (true, true)).card = 3 ^ r := by
      have hpi2 := finset_card_pi_filter (m := r) (α := Bool × Bool) (P := fun _ p => p ≠ (true, true))
      have heq2 : (Finset.univ.filter fun gr : Fin r → Bool × Bool => ∀ l : Fin r, gr l ≠ (true, true)) =
          Finset.univ.filter fun gr : Fin r → Bool × Bool => ∀ l : Fin r, gr l ≠ (true, true) := by
        ext gr; simp only [Finset.mem_filter]
      rw [heq2, hpi2]
      have hc0 : (Finset.univ.filter fun p : Bool × Bool => p ≠ (true, true)).card = 3 := by decide
      simp_rw [hc0]; simp [Finset.prod_const, Fintype.card_fin]
    have hopen : (Finset.univ.filter fun gr : Fin r → Bool × Bool =>
        ∃ l : Fin r, gr l = (true, true)).card = 4 ^ r - 3 ^ r := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Bool × Bool)))
        (p := fun gr => ∃ l : Fin r, gr l = (true, true))
      have htot_card : (Finset.univ : Finset (Fin r → Bool × Bool)).card = 4 ^ r := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hnot_eq : (Finset.univ.filter fun gr : Fin r → Bool × Bool => ¬ ∃ l : Fin r, gr l = (true, true)) =
          Finset.univ.filter fun gr : Fin r → Bool × Bool => ∀ l : Fin r, gr l ≠ (true, true) := by ext gr; simp
      rw [htot_card, hnot_eq, hclosed] at htot; omega
    have hterm : ∀ jk : Fin m × Fin 3,
        (Finset.univ.filter fun gr : Fin r → Bool × Bool =>
          if jk ∈ F then ∀ l : Fin r, gr l ≠ (true, true) else ∃ l : Fin r, gr l = (true, true)).card =
        if jk ∈ F then 3 ^ r else 4 ^ r - 3 ^ r := fun jk => by split_ifs <;> [exact hclosed; exact hopen]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
    have hf : (Finset.univ.filter fun jk : Fin m × Fin 3 => jk ∈ F) = F := by ext jk; simp
    have hcard_c : (Finset.univ.filter fun jk : Fin m × Fin 3 => jk ∉ F).card = 3 * m - F.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m × Fin 3)))
        (p := fun jk => jk ∈ F)
      have hu : (Finset.univ : Finset (Fin m × Fin 3)).card = 3 * m := by
        simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
      rw [hu, hf] at htot; omega
    rw [hf, hcard_c]
  rw [hcard_disconn, hfiber_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hterm_rat : ∀ F ∈ cutF,
      (((3 ^ r) ^ F.card * (4 ^ r - 3 ^ r) ^ (3 * m - F.card) : ℕ) : ℚ) /
        (3 : ℚ) ^ (3 * m * r) =
      ((4 / 3 : ℚ) ^ r - 1) ^ (3 * m - F.card) := by
    intro F _
    have hle_m : F.card ≤ 3 * m := by
      calc F.card ≤ (Finset.univ : Finset (Fin m × Fin 3)).card := Finset.card_le_univ F
        _ = 3 * m := by simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    have hle_pow : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
    have hne3 : (3 : ℚ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast [hle_pow]
    have hsplit : (3 : ℚ) ^ (3 * m * r) =
        ((3 : ℚ) ^ r) ^ F.card * ((3 : ℚ) ^ r) ^ (3 * m - F.card) := by
      have hexp : r * F.card + r * (3 * m - F.card) = 3 * m * r := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle_m, mul_comm]
      rw [← hexp, pow_add, pow_mul, pow_mul]
    have hdiv3 : ((4 : ℚ) ^ r - (3 : ℚ) ^ r) / (3 : ℚ) ^ r = (4 / 3 : ℚ) ^ r - 1 := by
      rw [sub_div, div_pow, div_self hne3]
    rw [hsplit]
    calc (((3 : ℚ) ^ r) ^ F.card * ((4 : ℚ) ^ r - (3 : ℚ) ^ r) ^ (3 * m - F.card)) /
          (((3 : ℚ) ^ r) ^ F.card * ((3 : ℚ) ^ r) ^ (3 * m - F.card))
        = (((4 : ℚ) ^ r - (3 : ℚ) ^ r) / (3 : ℚ) ^ r) ^ (3 * m - F.card) := by
            rw [div_pow]; field_simp [hne3]
      _ = ((4 / 3 : ℚ) ^ r - 1) ^ (3 * m - F.card) := by rw [hdiv3]
  rw [Finset.sum_congr rfl hterm_rat]
  let key : Finset (Fin m × Fin 3) → Fin (2 * m + 1) := fun F =>
    if hcut : ¬ bipBaseReach B (Finset.univ \ F) then
      ⟨3 * m - F.card, by have hle := bipBaseReach_cut_min_card B hcut; omega⟩
    else 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := cutF) (t := Finset.univ) (g := key)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ F ∈ cutF.filter (fun F => key F = k), ((4 / 3 : ℚ) ^ r - 1) ^ (3 * m - F.card) =
      ∑ _F ∈ cutF.filter (fun F => key F = k), ((4 / 3 : ℚ) ^ r - 1) ^ k.val := by
    refine Finset.sum_congr rfl fun F hF => ?_
    have hmem := Finset.mem_filter.mp hF
    have hcut : ¬ bipBaseReach B (Finset.univ \ F) := (Finset.mem_filter.mp hmem.1).2
    have hk := congrArg Fin.val hmem.2
    dsimp only [key] at hk; rw [dite_eq_left hcut] at hk
    change 3 * m - F.card = k.val at hk; rw [hk]
  have hbuck : (cutF.filter fun F => key F = k).card = bipBaseCutBucket B k := by
    unfold bipBaseCutBucket
    congr 1; ext F
    simp only [cutF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcut, hk⟩
      dsimp only [key] at hk; rw [dite_eq_left hcut] at hk
      exact ⟨hcut, congrArg Fin.val hk⟩
    · rintro ⟨hcut, hk⟩
      refine ⟨hcut, Fin.ext ?_⟩
      dsimp only [key, m]; rw [dite_eq_left hcut]; exact hk
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hbuck]

/-- **Valiant (1979b) / Provan–Ball (1983) `#BIPARTITE-VERTEX-COVER ≤_T^p #ST-CONNECTEDNESS`
(`val79_bipVC_to_stReliability`).** -/
def val79_bipVC_to_stReliability :
    CountTuringRed bipGraphSize stGraphSize probBipVC probSTConn where
  queries x := (List.finRange (2 * (bipEdges x.2.2).length + 1)).map fun r =>
    ⟨2 + x.1 + x.2.1 + 3 * (bipEdges x.2.2).length * r.val,
     stSimpleNet x.2.2 r.val, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
  eval x o :=
    let m := (bipEdges x.2.2).length
    let d := 2 * m
    let qD : Fin (d + 1) → ℚ := fun r =>
      let conn := o ⟨2 + x.1 + x.2.1 + 3 * m * r.val,
        stSimpleNet x.2.2 r.val, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      (((2 ^ (6 * m * r.val) - conn : ℕ) : ℚ) / (3 : ℚ) ^ (3 * m * r.val))
    let minCut := (solveInterpCoeffRat (fun r : Fin (d + 1) => (4 / 3 : ℚ) ^ r.val - 1) qD d).num.toNat
    2 ^ bipIsoCount x.2.2 * minCut
  local_eval x o₁ o₂ ho := by
    dsimp only
    refine congrArg (fun qD => 2 ^ bipIsoCount x.2.2 *
      (solveInterpCoeffRat (fun r : Fin (2 * (bipEdges x.2.2).length + 1) =>
        (4 / 3 : ℚ) ^ r.val - 1) qD (2 * (bipEdges x.2.2).length)).num.toNat)
      (funext fun r => ?_)
    congr 3
    exact ho _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  correct x := by
    rcases x with ⟨nL, nR, B⟩
    let m := (bipEdges B).length
    let d := 2 * m
    have hpts : Function.Injective (fun r : Fin (d + 1) => (4 / 3 : ℚ) ^ r.val - 1) :=
      strictMono_fin_inj four_thirds_pow_sub_one_strictMono
    have hvals : ∀ r : Fin (d + 1),
        (((2 ^ (6 * m * r.val) - countSTConn (stSimpleNet B r.val) ⟨0, by omega⟩ ⟨1, by omega⟩ : ℕ) : ℚ) /
          (3 : ℚ) ^ (3 * m * r.val)) =
        ∑ k : Fin (d + 1), (bipBaseCutBucket B k : ℚ) * ((4 / 3 : ℚ) ^ r.val - 1) ^ k.val := by
      intro r
      have hsum := countSTConn_add_countSTDisconn (stSimpleNet B r.val) ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [stSimpleNet_activeEdges_card] at hsum
      have hdis : 2 ^ (6 * m * r.val) -
          countSTConn (stSimpleNet B r.val) ⟨0, by omega⟩ ⟨1, by omega⟩ =
          countSTDisconn (stSimpleNet B r.val) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        dsimp only [m] at hsum ⊢; omega
      rw [hdis]
      exact countSTDisconn_stSimpleNet_eq B r.val
    have hsolve := solveInterpCoeffRat_eq hpts hvals ⟨d, Nat.lt_succ_self d⟩
    change 2 ^ bipIsoCount B *
      (solveInterpCoeffRat (fun r : Fin (d + 1) => (4 / 3 : ℚ) ^ r.val - 1)
        (fun r => (((2 ^ (6 * m * r.val) -
          countSTConn (stSimpleNet B r.val) ⟨0, by omega⟩ ⟨1, by omega⟩ : ℕ) : ℚ) /
          (3 : ℚ) ^ (3 * m * r.val))) d).num.toNat =
      countBipVC B
    rw [hsolve]
    simpa [Int.toNat_natCast] using (countBipVC_eq_two_pow_iso_mul_minCut B).symm
  qC := 2
  qK := 2
  queries_len_le x := by
    have hm := bipEdges_length_le x.2.2
    dsimp only [bipGraphSize]
    simp only [List.length_map, List.length_finRange]
    rw [Nat.pow_two]
    nlinarith
  sC := 7
  sK := 4
  query_size_le x q hq := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    have hm := bipEdges_length_le x.2.2
    have hr : r.val ≤ 2 * (bipEdges x.2.2).length := Nat.le_of_lt_succ r.isLt
    dsimp only [stGraphSize, bipGraphSize]
    have h4 : (x.1 + x.2.1 + 2) ^ 4 = ((x.1 + x.2.1 + 2) ^ 2) ^ 2 := by ring
    have h2 : x.1 * x.2.1 ≤ (x.1 + x.2.1 + 2) ^ 2 := by
      rw [Nat.pow_two]; nlinarith
    have hm2 : (bipEdges x.2.2).length * r.val ≤ 2 * ((x.1 + x.2.1 + 2) ^ 2) ^ 2 := by
      nlinarith
    have hX2 : x.1 + x.2.1 + 2 ≤ (x.1 + x.2.1 + 2) ^ 2 := by nlinarith
    have h1 : 2 + x.1 + x.2.1 ≤ ((x.1 + x.2.1 + 2) ^ 2) ^ 2 := by nlinarith [hX2]
    rw [h4]
    nlinarith

/-- **Valiant (1979b) `#MONOTONE-2SAT ≤_T^p #ST-CONNECTEDNESS` (`val79_mon2sat_to_stReliability`):**
Composes `#MONOTONE-2SAT ≤_pars^p #2SAT`, `val79_2sat_to_bipVC`, and
`val79_bipVC_to_stReliability`. -/
def val79_mon2sat_to_stReliability :
    CountTuringRed mon2SATSize stGraphSize probMon2SAT probSTConn :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed mon2SAT_to_twoSAT_pars)
    (countTuringRed_trans val79_2sat_to_bipVC val79_bipVC_to_stReliability)

/-- **Valiant (1979b) `#VERTEX-COVER ≤_T^p #ST-CONNECTEDNESS` (`val79_vertexCover_to_stReliability`):**
Composes `#VERTEX-COVER ≤_pars^p #MONOTONE-2SAT` with `val79_mon2sat_to_stReliability`. -/
def val79_vertexCover_to_stReliability :
    CountTuringRed graphSize stGraphSize probVertexCover probSTConn :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed vertexCover_to_mon2SAT_pars)
    val79_mon2sat_to_stReliability

/-- **Valiant (1979b) `#3SAT ≤_T^p #ST-CONNECTEDNESS` (`val79_3sat_to_stReliability`):**
Composes `val79_3sat_to_2sat`, `val79_2sat_to_bipVC`, and `val79_bipVC_to_stReliability`. -/
def val79_3sat_to_stReliability :
    CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn :=
  countTuringRed_trans val79_3sat_to_2sat
    (countTuringRed_trans val79_2sat_to_bipVC val79_bipVC_to_stReliability)

end Reduction3

end PNP.Val79Monotone2SATAndMatchingsCore
