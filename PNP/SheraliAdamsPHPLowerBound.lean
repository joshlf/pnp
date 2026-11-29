/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SheraliAdamsCore
import PNP.PudlakCuttingPlanesLowerBound

/-!
# Linear `Ω(n)` Sherali–Adams Degree Lower Bound on `PHP_n`, Tree-Like `SA^*`, & `CP` Separation

This module establishes the unconditional linear degree lower bound `deg ≥ n` (and `≥ n - 1`
Lovász–Schrijver rounds) for the propositional Pigeonhole Principle `PHP(n + 1, n)` (`phpCNF n`)
following Dantchev, Martin & Rhodes (2009), together with the matching constructive degree-`n`
upper bound, the unconditional `2 ^ (n - 1)` exponential size lower bound for Tree-Like
Sherali–Adams (`TreeSAProof`, LP branch-and-bound), and the sharp polyhedral separation showing
that degree-`1` Cutting Planes (`CP`) refutes `PHP_n` in `O(n^3)` steps while bounded-degree
Sherali–Adams fails completely and Tree-Like `SA^*` requires exponential size:

1. **Falling Factorials, Partial Injections, & Exact Marginal Counting (Section 1):**
   - Defines `fallingFact m k = m · (m - 1) ⋯ (m - k + 1)` with positivity (`fallingFact_pos`)
     and multiplicative splitting (`fallingFact_split`).
   - Enumerates all injective assignments `allInjections P holes` from duplicate-free pigeon subsets
     `P` (`|P| ≤ n`) into `holes`, proving exact cardinality `fallingFact holes.length P.length`
     and exact superset marginal counting (`count_allInjections_superset`): for `P.Nodup`,
     `holes.Nodup`, and any duplicate-free constraint list `req` with `req.map Prod.fst ⊆ P`,
     the number of partial injections extending `req` equals
     `fallingFact (holes.length - req.length) (P.length - req.length)` when `req` is a partial
     matching inside `holes` and `0` otherwise.

2. **Theorem 2 — Unconditional `Ω(n)` Sherali–Adams Degree & Lovász–Schrijver Round Bounds on `PHP_n` (Section 2):**
   - Constructs the symmetric partial-injection moment functional `phpMonoMoment n` assigning
     `1 / fallingFact n m.deg` (`= (n - k)! / n!`) to partial-matching monomials of degree `k ≤ n`
     and `0` to monomials with pigeon or hole collisions.
   - Packages `phpBlockLocalDist n` (`BlockConsistentLocalDist` partitioned by the `n + 1` pigeons)
     and applies `blockLocalDist_gives_sa_pseudoExpectation` to construct
     `phpPseudoExpectation {n d} (hn : 1 ≤ n) (hd : d ≤ n - 1) : SAPseudoExpectation d (phpCNF n)`.
   - Deduces `php_sherali_adams_degree_lower_bound : ∀ n (π : SAProof (phpCNF n)), n ≤ π.degree`,
     `php_lovasz_schrijver_rounds_lower_bound : ∀ n (π : LSProof (phpCNF n)), n - 1 ≤ π.rounds ∧ n ≤ π.rounds + 1`,
     and the matching constructive `O(n^3)`-term exact bound `php_sherali_adams_exact_degree`
     (`∃ π : SAProof (phpCNF n), π.degree = n ∧ π.denom = 1`).

3. **Tree-Like Sherali–Adams (`TreeSAProof`) & `2 ^ (n - 1)` Exponential Lower Bound on `PHP_n` (Section 3):**
   - Formalizes LP branch-and-bound refutations `TreeSAProof cnf`, proving soundness (`treeSA_sound`),
     compilation into static `SAProof` (`treeSA_to_sa`), and leaf-preserving simulation of
     `DPLLRefutation` and `TreeResProof` (`dpll_to_treeSA`, `treeRes_to_treeSA`).
   - Proves `php_tree_sa_exp_lower_bound` (`2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size` on `phpCNF n`)
     by combining Pudlák–Impagliazzo's `phpDelayer` with an explicit rational LP point `x* ∈ [0, 1]^N`
     refuting leaf LP infeasibility whenever `≤ n - 2` splits have occurred.

4. **Theorem 3 — Cutting Planes Beats Sherali–Adams on `PHP_n` & Polyhedral Synthesis (Section 4):**
   - Proves `cp_strictly_beats_bounded_degree_sa_on_php` and `polyhedral_proof_complexity_synthesis`.

## References

- Stefan S. Dantchev, Barnaby Martin, and Mark N. C. Rhodes (2009), *Tight rank lower bounds for
  the Sherali–Adams proof system*, Theor. Comput. Sci. 410(21–23), 2054–2063.
- Hanif D. Sherali and Warren P. Adams (1990), *A hierarchy of relaxations between the continuous
  and convex hull representations for zero-one programming problems*, SIAM J. Discrete Math. 3(3),
  411–430.
- László Lovász and Alexander Schrijver (1991), *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2), 166–190.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*, Inform. and Comput.
  171(1), 84–97.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SheraliAdamsPHPLowerBound

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.SheraliAdamsCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Falling Factorials, Partial Injections, & Exact Marginal Counting -/

/-- Decoding an encoded pigeonhole variable `phpVar n i j` recovers `(i, j)`. -/
@[simp] theorem decodePhpVar_phpVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have heq := phpVar_decodePhpVar n (phpVar n i j)
  obtain ⟨hi, hj⟩ := phpVar_inj heq
  exact Prod.ext hi hj

/-- Injectivity of `decodePhpVar n` on `Fin ((n + 1) * n)`. -/
theorem decodePhpVar_inj {n : Nat} {u v : Fin ((n + 1) * n)}
    (h : decodePhpVar n u = decodePhpVar n v) : u = v := by
  rw [← phpVar_decodePhpVar n u, ← phpVar_decodePhpVar n v, h]

/-- Falling factorial `m · (m - 1) ⋯ (m - k + 1)` (`= m! / (m - k)!` for `k ≤ m`, `0` for `k > m`). -/
def fallingFact (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
      match m with
      | 0 => 0
      | m' + 1 => (m' + 1) * fallingFact m' k

/-- `fallingFact m 0 = 1`. -/
@[simp] theorem fallingFact_zero (m : Nat) : fallingFact m 0 = 1 := by
  cases m <;> rfl

/-- `fallingFact 0 (k + 1) = 0`. -/
@[simp] theorem fallingFact_zero_succ (k : Nat) : fallingFact 0 (k + 1) = 0 := rfl

/-- `fallingFact (m + 1) (k + 1) = (m + 1) * fallingFact m k`. -/
@[simp] theorem fallingFact_succ_succ (m k : Nat) :
    fallingFact (m + 1) (k + 1) = (m + 1) * fallingFact m k := rfl

/-- `fallingFact m 1 = m`. -/
@[simp] theorem fallingFact_one (m : Nat) : fallingFact m 1 = m := by
  cases m with
  | zero => rfl
  | succ m' => simp only [fallingFact_succ_succ, fallingFact_zero, Nat.mul_one]

/-- Positivity `0 < fallingFact m k` whenever `k ≤ m`. -/
theorem fallingFact_pos {m k : Nat} (hk : k ≤ m) : 0 < fallingFact m k := by
  induction k generalizing m with
  | zero => rw [fallingFact_zero]; exact Nat.zero_lt_one
  | succ k' ih =>
      cases m with
      | zero => omega
      | succ m' =>
          rw [fallingFact_succ_succ]
          exact Nat.mul_pos (Nat.succ_pos m') (ih (Nat.le_of_succ_le_succ hk))

/-- Multiplicative telescope `fallingFact m (a + b) = fallingFact m a * fallingFact (m - a) b`. -/
theorem fallingFact_split (m a b : Nat) :
    fallingFact m (a + b) = fallingFact m a * fallingFact (m - a) b := by
  induction a generalizing m with
  | zero => simp only [Nat.zero_add, fallingFact_zero, Nat.sub_zero, Nat.one_mul]
  | succ a' ih =>
      cases m with
      | zero =>
          rw [Nat.succ_add]
          simp only [fallingFact_zero_succ, Nat.zero_mul]
      | succ m' =>
          rw [Nat.succ_add, fallingFact_succ_succ, fallingFact_succ_succ,
            Nat.succ_sub_succ_eq_sub, ih m', Nat.mul_assoc]

private def natSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + natSum xs f

private theorem natSum_nil {α : Type} (f : α → Nat) : natSum [] f = 0 := rfl
private theorem natSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    natSum (x :: xs) f = f x + natSum xs f := rfl

private theorem natSum_append {α : Type} (xs ys : List α) (f : α → Nat) :
    natSum (xs ++ ys) f = natSum xs f + natSum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, natSum_nil, Nat.zero_add]
  | cons x rest ih => simp only [List.cons_append, natSum_cons, ih, Nat.add_assoc]

private theorem natSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    natSum (xs.map g) f = natSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, natSum_cons, ih]

private theorem natSum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    natSum (xs.flatMap g) f = natSum xs (fun x => natSum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.flatMap_cons, natSum_append, natSum_cons, ih]

private theorem natSum_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : natSum xs f = natSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [natSum_cons, natSum_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem natSum_const {α : Type} (xs : List α) (c : Nat) :
    natSum xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp only [natSum_nil, List.length_nil, Nat.zero_mul]
  | cons x rest ih => rw [natSum_cons, List.length_cons, Nat.succ_mul, ih, Nat.add_comm]

private theorem natSum_zero_of_all {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : natSum xs f = 0 := by
  rw [natSum_congr (g := fun _ => 0) h, natSum_const, Nat.mul_zero]

private theorem natSum_single_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → Nat} (hz : ∀ w ∈ xs, w ≠ a → f w = 0) :
    natSum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rw [natSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [natSum_zero_of_all fun w hw =>
          hz w (List.mem_cons_of_mem _ hw) (fun heq => hx_nin (heq ▸ hw)), Nat.add_zero]
      · rw [hz x List.mem_cons_self (fun heq => hx_nin (heq ▸ hmem)), Nat.zero_add,
          ih hrest_nd hmem fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne]

private theorem ratSum_ite_const {α : Type} (xs : List α) (p : α → Bool) (w : ℚ) :
    ratSum xs (fun x => if p x then w else 0) =
      (natSum xs (fun x => if p x then 1 else 0) : ℚ) * w := by
  induction xs with
  | nil => simp only [ratSum_nil, natSum_nil, Nat.cast_zero, zero_mul]
  | cons x rest ih =>
      rw [ratSum_cons, natSum_cons, Nat.cast_add, add_mul, ih]
      cases p x <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]

private theorem ratSum_const {α : Type} (xs : List α) (w : ℚ) :
    ratSum xs (fun _ => w) = (xs.length : ℚ) * w := by
  have h := ratSum_ite_const xs (fun _ => true) w
  simp only [↓reduceIte] at h
  rw [h, natSum_const, Nat.mul_one]

private theorem length_filter_ne_of_nodup {β : Type} [DecidableEq β] :
    ∀ {holes : List β}, holes.Nodup → ∀ {h : β}, h ∈ holes →
      (holes.filter (fun b => decide (b ≠ h))).length + 1 = holes.length
  | [], _, _, hh => nomatch hh
  | x :: xs, hnd, h, hh => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hh with rfl | hmem
      · have hfilt : (h :: xs).filter (fun b => decide (b ≠ h)) = xs := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact List.filter_eq_self.mpr fun b hb => decide_eq_true fun heq => hx_nin (heq ▸ hb)
        rw [hfilt, List.length_cons]
      · have hne : x ≠ h := fun heq => hx_nin (heq ▸ hmem)
        simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
        have hrec := length_filter_ne_of_nodup hxs_nd hmem
        omega

private theorem count_outside_nodup_subset {β : Type} [DecidableEq β] :
    ∀ (holes bad : List β), holes.Nodup → bad.Nodup → (∀ b ∈ bad, b ∈ holes) →
      natSum holes (fun h => if h ∈ bad then 0 else 1) + bad.length = holes.length
  | [], bad, _, _, hsub => by
      cases bad with
      | nil => rfl
      | cons b _ => exact False.elim (List.not_mem_nil (hsub b List.mem_cons_self))
  | h :: hs, bad, hndH, hndB, hsub => by
      obtain ⟨hh_nhs, hhs_nd⟩ := List.nodup_cons.mp hndH
      rw [natSum_cons, List.length_cons]
      by_cases hmem : h ∈ bad
      · let bad' := bad.filter (fun b => decide (b ≠ h))
        have hbad'_nd : bad'.Nodup := hndB.filter _
        have hbad'_len : bad'.length + 1 = bad.length := length_filter_ne_of_nodup hndB hmem
        have hbad'_sub : ∀ b ∈ bad', b ∈ hs := by
          intro b hb
          obtain ⟨hb_in, hb_ne⟩ := List.mem_filter.mp hb
          rcases List.mem_cons.mp (hsub b hb_in) with rfl | hbs
          · exact False.elim (of_decide_eq_true hb_ne rfl)
          · exact hbs
        have hsum_eq : natSum hs (fun x => if x ∈ bad then 0 else 1) =
            natSum hs (fun x => if x ∈ bad' then 0 else 1) := by
          refine natSum_congr fun x hx => ?_
          have hxh : x ≠ h := fun heq => hh_nhs (heq ▸ hx)
          have hiff : x ∈ bad ↔ x ∈ bad' :=
            ⟨fun hxb => List.mem_filter.mpr ⟨hxb, decide_eq_true hxh⟩,
             fun hxb' => (List.mem_filter.mp hxb').1⟩
          by_cases hxb : x ∈ bad
          · simp only [hxb, hiff.mp hxb, ↓reduceIte]
          · have hxb' : x ∉ bad' := fun h' => hxb (hiff.mpr h')
            simp only [hxb, hxb', ↓reduceIte]
        simp only [hmem, ↓reduceIte, Nat.zero_add, hsum_eq]
        have hrec := count_outside_nodup_subset hs bad' hhs_nd hbad'_nd hbad'_sub
        omega
      · have hbad_sub : ∀ b ∈ bad, b ∈ hs := by
          intro b hb
          rcases List.mem_cons.mp (hsub b hb) with rfl | hbs
          · exact False.elim (hmem hb)
          · exact hbs
        simp only [hmem, ↓reduceIte]
        have hrec := count_outside_nodup_subset hs bad hhs_nd hndB hbad_sub
        omega

private theorem natSum_outside_nodup_subset_const {β : Type} [DecidableEq β]
    {holes bad : List β} (hndH : holes.Nodup) (hndB : bad.Nodup)
    (hsub : ∀ b ∈ bad, b ∈ holes) (c : Nat) :
    natSum holes (fun h => if h ∈ bad then 0 else c) = (holes.length - bad.length) * c := by
  have h1 : natSum holes (fun h => if h ∈ bad then 0 else c) =
      natSum holes (fun h => if h ∈ bad then 0 else 1) * c := by
    clear hndH hndB hsub
    induction holes with
    | nil => simp only [natSum_nil, Nat.zero_mul]
    | cons x rest ih =>
        rw [natSum_cons, natSum_cons, Nat.add_mul, ih]
        split_ifs <;> simp only [Nat.zero_mul, Nat.one_mul]
  have hcnt := count_outside_nodup_subset holes bad hndH hndB hsub
  have hdiff : natSum holes (fun h => if h ∈ bad then 0 else 1) = holes.length - bad.length := by
    omega
  rw [h1, hdiff]

/-- Enumerate all injective partial assignments `(pigeon, hole)` mapping each element of `P`
to a distinct element of `holes`. -/
def allInjections {α β : Type} [DecidableEq β] : List α → List β → List (List (α × β))
  | [], _ => [[]]
  | p :: ps, holes =>
      holes.flatMap fun h =>
        (allInjections ps (holes.filter (fun b => decide (b ≠ h)))).map (fun σ => (p, h) :: σ)

/-- Exact cardinality `(allInjections P holes).length = fallingFact holes.length P.length`
for any duplicate-free `holes`. -/
theorem allInjections_length {α β : Type} [DecidableEq β] (P : List α) {holes : List β}
    (hnd : holes.Nodup) :
    (allInjections P holes).length = fallingFact holes.length P.length := by
  induction P generalizing holes with
  | nil => simp only [allInjections, List.length_singleton, List.length_nil, fallingFact_zero]
  | cons p ps ih =>
      cases holes with
      | nil => rfl
      | cons h₀ hs =>
          have hlen_flat : ∀ (xs : List β) (g : β → List (List (α × β))),
              (xs.flatMap g).length = natSum xs (fun x => (g x).length) := by
            intro xs g
            induction xs with
            | nil => rfl
            | cons x rest ihr => rw [List.flatMap_cons, List.length_append, natSum_cons, ihr]
          dsimp only [allInjections]
          rw [hlen_flat]
          have hconst : ∀ h ∈ (h₀ :: hs),
              ((allInjections ps ((h₀ :: hs).filter (fun b => decide (b ≠ h)))).map
                (fun σ => (p, h) :: σ)).length =
              fallingFact hs.length ps.length := by
            intro h hh
            rw [List.length_map, ih (hnd.filter _)]
            have hfl := length_filter_ne_of_nodup hnd hh
            simp only [List.length_cons] at hfl
            have heq : ((h₀ :: hs).filter (fun b => decide (b ≠ h))).length = hs.length := by omega
            rw [heq]
          rw [natSum_congr hconst, natSum_const, List.length_cons, List.length_cons,
            fallingFact_succ_succ]

private theorem mem_allInjections_dom {α β : Type} [DecidableEq β] :
    ∀ {P : List α} {holes : List β} {σ : List (α × β)},
      σ ∈ allInjections P holes → ∀ {q : α × β}, q ∈ σ → q.1 ∈ P ∧ q.2 ∈ holes
  | [], _, σ, hσ, q, hq => by
      obtain rfl := List.mem_singleton.mp hσ
      cases hq
  | p :: ps, holes, σ, hσ, q, hq => by
      dsimp only [allInjections] at hσ
      obtain ⟨h, hh, hmap⟩ := List.mem_flatMap.mp hσ
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨List.mem_cons_self, hh⟩
      · obtain ⟨hp', hh'⟩ := mem_allInjections_dom hσ' hq'
        exact ⟨List.mem_cons_of_mem _ hp', (List.mem_filter.mp hh').1⟩

private theorem mem_allInjections_tot {α β : Type} [DecidableEq β] :
    ∀ {P : List α} {holes : List β} {σ : List (α × β)},
      σ ∈ allInjections P holes → ∀ i ∈ P, ∃ j ∈ holes, (i, j) ∈ σ
  | [], _, _, _, _, hi => nomatch hi
  | p :: ps, holes, σ, hσ, i, hi => by
      dsimp only [allInjections] at hσ
      obtain ⟨h, hh, hmap⟩ := List.mem_flatMap.mp hσ
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨h, hh, List.mem_cons_self⟩
      · obtain ⟨j, hj, hmem⟩ := mem_allInjections_tot hσ' i hi'
        exact ⟨j, (List.mem_filter.mp hj).1, List.mem_cons_of_mem _ hmem⟩

private theorem mem_allInjections_col_inj {α β : Type} [DecidableEq β] :
    ∀ {P : List α} {holes : List β} {σ : List (α × β)},
      σ ∈ allInjections P holes →
      ∀ {i₁ i₂ : α} {j : β}, (i₁, j) ∈ σ → (i₂, j) ∈ σ → i₁ = i₂
  | [], _, σ, hσ, _, _, _, h1, _ => by
      obtain rfl := List.mem_singleton.mp hσ; cases h1
  | p :: ps, holes, σ, hσ, i₁, i₂, j, h1, h2 => by
      dsimp only [allInjections] at hσ
      obtain ⟨h, _, hmap⟩ := List.mem_flatMap.mp hσ
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp h1 with h1_eq | h1_in
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1_eq
        rcases List.mem_cons.mp h2 with h2_eq | h2_in
        · exact (Prod.mk.inj h2_eq).1.symm
        · have hj_filt := (mem_allInjections_dom hσ' h2_in).2
          exact False.elim (of_decide_eq_true (List.mem_filter.mp hj_filt).2 rfl)
      · rcases List.mem_cons.mp h2 with h2_eq | h2_in
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2_eq
          have hj_filt := (mem_allInjections_dom hσ' h1_in).2
          exact False.elim (of_decide_eq_true (List.mem_filter.mp hj_filt).2 rfl)
        · exact mem_allInjections_col_inj hσ' h1_in h2_in

/-- Boolean test checking whether partial assignment `σ` contains every pair in `req`. -/
def coversReq {α β : Type} [DecidableEq α] [DecidableEq β] (req σ : List (α × β)) : Bool :=
  req.all (fun q => decide (q ∈ σ))

/-- Predicate asserting that `req` is a valid partial matching (distinct pigeons, distinct holes)
whose holes all belong to `holes`. -/
abbrev ValidMatchingIn {α β : Type} (holes : List β) (req : List (α × β)) : Prop :=
  (req.map Prod.fst).Nodup ∧ (req.map Prod.snd).Nodup ∧ ∀ q ∈ req, q.2 ∈ holes

private theorem length_filter_fst_le_one_of_nodup {α β : Type} [DecidableEq α] :
    ∀ {req : List (α × β)}, (req.map Prod.fst).Nodup →
      ∀ p : α, (req.filter (fun q => decide (q.1 = p))).length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | q :: qs, hnd, p => by
      obtain ⟨hq_nin, hqs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hqp : q.1 = p
      · subst hqp
        have hfilt_nil : qs.filter (fun x => decide (x.1 = q.1)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun x hx hdec => ?_
          exact hq_nin ((of_decide_eq_true hdec) ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [List.filter_cons, decide_true, ↓reduceIte, hfilt_nil, List.length_singleton,
          Nat.le_refl]
      · simp only [List.filter_cons, decide_eq_false hqp, Bool.false_eq_true, ↓reduceIte]
        exact length_filter_fst_le_one_of_nodup hqs_nd p

private theorem nodup_snd_iff_with_unique {α β : Type} [DecidableEq α] [DecidableEq β] :
    ∀ {req : List (α × β)} {q₀ : α × β},
      req.Nodup →
      req.filter (fun q => decide (q.1 = q₀.1)) = [q₀] →
      ((req.map Prod.snd).Nodup ↔
        ((req.filter (fun q => decide (q.1 ≠ q₀.1))).map Prod.snd).Nodup ∧
        q₀.2 ∉ (req.filter (fun q => decide (q.1 ≠ q₀.1))).map Prod.snd)
  | [], q₀, _, hfilt => by cases hfilt
  | q :: qs, q₀, hnd, hfilt => by
      obtain ⟨hq_nin, hqs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hqq : q.1 = q₀.1
      · simp only [List.filter_cons, decide_eq_true hqq, ↓reduceIte, List.cons.injEq] at hfilt
        obtain ⟨rfl, hqs_nil⟩ := hfilt
        have hrest_eq : (q :: qs).filter (fun x => decide (x.1 ≠ q.1)) = qs := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => ?_
          have hmem_f : x ∈ qs.filter (fun y => decide (y.1 = q.1)) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
          rw [hqs_nil] at hmem_f; cases hmem_f
        rw [hrest_eq, List.map_cons, List.nodup_cons]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      · simp only [List.filter_cons, decide_eq_false hqq, Bool.false_eq_true, ↓reduceIte] at hfilt
        have hih := nodup_snd_iff_with_unique hqs_nd hfilt
        have hq0_in_qs : q₀ ∈ qs := (List.mem_filter.mp (hfilt ▸ List.mem_singleton_self q₀)).1
        simp only [List.filter_cons, decide_eq_true hqq, ↓reduceIte, List.map_cons,
          List.nodup_cons, List.mem_cons]
        constructor
        · rintro ⟨hq_nsnd, hqs_snd⟩
          obtain ⟨hr_nd, hq0_nr⟩ := hih.mp hqs_snd
          refine ⟨⟨fun hmem => ?_, hr_nd⟩, ?_⟩
          · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
            exact hq_nsnd (heq ▸ List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩)
          · rintro (heq | hmem)
            · exact hq_nsnd (heq ▸ List.mem_map.mpr ⟨q₀, hq0_in_qs, rfl⟩)
            · exact hq0_nr hmem
        · rintro ⟨⟨hq_nr, hr_nd⟩, hnot_or⟩
          have hq0_neq : q₀.2 ≠ q.2 := fun h => hnot_or (Or.inl h)
          have hq0_nr : q₀.2 ∉ (qs.filter (fun x => decide (x.1 ≠ q₀.1))).map Prod.snd :=
            fun h => hnot_or (Or.inr h)
          refine ⟨fun hmem => ?_, hih.mpr ⟨hr_nd, hq0_nr⟩⟩
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
          by_cases hxp : x.1 = q₀.1
          · have hxf : x ∈ qs.filter (fun y => decide (y.1 = q₀.1)) :=
              List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩
            rw [hfilt] at hxf
            obtain rfl := List.mem_singleton.mp hxf
            exact hq0_neq heq
          · exact hq_nr (heq ▸ List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩, rfl⟩)

private theorem nodup_fst_iff_with_unique {α β : Type} [DecidableEq α] :
    ∀ {req : List (α × β)} {q₀ : α × β},
      req.filter (fun q => decide (q.1 = q₀.1)) = [q₀] →
      ((req.map Prod.fst).Nodup ↔
        ((req.filter (fun q => decide (q.1 ≠ q₀.1))).map Prod.fst).Nodup)
  | [], q₀, hfilt => by cases hfilt
  | q :: qs, q₀, hfilt => by
      by_cases hqq : q.1 = q₀.1
      · simp only [List.filter_cons, decide_eq_true hqq, ↓reduceIte, List.cons.injEq] at hfilt
        obtain ⟨rfl, hqs_nil⟩ := hfilt
        have hrest_eq : (q :: qs).filter (fun x => decide (x.1 ≠ q.1)) = qs := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => ?_
          have hmem_f : x ∈ qs.filter (fun y => decide (y.1 = q.1)) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
          rw [hqs_nil] at hmem_f; cases hmem_f
        rw [hrest_eq, List.map_cons, List.nodup_cons]
        have hnot_in : q.1 ∉ qs.map Prod.fst := by
          rintro hmem
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
          have hxf : x ∈ qs.filter (fun y => decide (y.1 = q.1)) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
          rw [hqs_nil] at hxf; cases hxf
        exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨hnot_in, h2⟩⟩
      · simp only [List.filter_cons, decide_eq_false hqq, Bool.false_eq_true, ↓reduceIte] at hfilt
        have hih := nodup_fst_iff_with_unique hfilt
        simp only [List.filter_cons, decide_eq_true hqq, ↓reduceIte, List.map_cons, List.nodup_cons]
        constructor
        · rintro ⟨hq_nin, hqs_nd⟩
          refine ⟨fun hmem => ?_, hih.mp hqs_nd⟩
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
          exact hq_nin (heq ▸ List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩)
        · rintro ⟨hq_nr, hr_nd⟩
          refine ⟨fun hmem => ?_, hih.mpr hr_nd⟩
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
          by_cases hxp : x.1 = q₀.1
          · exact hqq (heq.symm.trans hxp)
          · exact hq_nr (heq ▸ List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩, rfl⟩)

private theorem length_filter_split {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        List.length_cons] <;> omega

private theorem ite_true_of {α : Type} {p : Prop} {inst : Decidable p} {a b : α} (hp : p) :
    @ite α p inst a b = a :=
  match inst with
  | isTrue _ => rfl
  | isFalse hnp => False.elim (hnp hp)

private theorem ite_false_of {α : Type} {p : Prop} {inst : Decidable p} {a b : α} (hnp : ¬p) :
    @ite α p inst a b = b :=
  match inst with
  | isTrue hp => False.elim (hnp hp)
  | isFalse _ => rfl

/-- **Exact Marginal Superset Counting over `allInjections P holes`:**
For duplicate-free `P`, `holes`, and `req` with `∀ q ∈ req, q.1 ∈ P`, the number of partial
injections `σ ∈ allInjections P holes` containing `req` equals
`fallingFact (holes.length - req.length) (P.length - req.length)` if `ValidMatchingIn holes req`
holds (and `0` otherwise). -/
theorem count_allInjections_superset {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : List α} {holes : List β} {req : List (α × β)}
    (hP : P.Nodup) (hH : holes.Nodup) (hR : req.Nodup)
    (hdom : ∀ q ∈ req, q.1 ∈ P) :
    natSum (allInjections P holes) (fun σ => if coversReq req σ then 1 else 0) =
      if ValidMatchingIn holes req then
        fallingFact (holes.length - req.length) (P.length - req.length)
      else 0 := by
  induction P generalizing holes req with
  | nil =>
      have hnil : req = [] := by
        cases req with
        | nil => rfl
        | cons q _ => exact False.elim (List.not_mem_nil (hdom q List.mem_cons_self))
      subst hnil
      have hvm : ValidMatchingIn holes ([] : List (α × β)) :=
        ⟨List.nodup_nil, List.nodup_nil, fun _ h => nomatch h⟩
      rw [ite_true_of hvm]
      simp only [allInjections, natSum_cons, natSum_nil, coversReq, List.all_nil, ↓reduceIte,
        List.length_nil, Nat.sub_zero, fallingFact_zero, Nat.add_zero]
  | cons p ps ih =>
      obtain ⟨hp_nps, hps_nd⟩ := List.nodup_cons.mp hP
      dsimp only [allInjections]
      rw [natSum_flatMap]
      let reqP := req.filter (fun q => decide (q.1 = p))
      let reqRest := req.filter (fun q => decide (q.1 ≠ p))
      have hlen_split : reqP.length + reqRest.length = req.length := by
        have h := length_filter_split req (fun q => decide (q.1 = p))
        have heq_f : req.filter (fun q => !decide (q.1 = p)) = reqRest := by
          refine List.filter_congr fun q _ => ?_
          by_cases hqp : q.1 = p <;>
            simp only [hqp, decide_true, decide_false, Bool.not_true, Bool.not_false,
              ne_eq, not_true_eq_false, not_false_eq_true]
        rwa [heq_f] at h
      have hdom_rest : ∀ q ∈ reqRest, q.1 ∈ ps := by
        intro q hq
        obtain ⟨hq_in, hq_ne⟩ := List.mem_filter.mp hq
        rcases List.mem_cons.mp (hdom q hq_in) with heq | hps_in
        · exact False.elim (of_decide_eq_true hq_ne heq)
        · exact hps_in
      rcases hreqP : reqP with _ | ⟨q₀, _ | ⟨q₁, restP⟩⟩
      · -- Case 1: `reqP = []` (pigeon `p` is unconstrained in `req`)
        have hno_p : ∀ q ∈ req, q.1 ≠ p := by
          intro q hq heq
          have hm : q ∈ reqP := List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
          rw [hreqP] at hm; cases hm
        have hdom_ps : ∀ q ∈ req, q.1 ∈ ps := by
          intro q hq
          rcases List.mem_cons.mp (hdom q hq) with heq | hps_in
          · exact False.elim (hno_p q hq heq)
          · exact hps_in
        have hcov_indep : ∀ (h : β) (σ : List (α × β)),
            σ ∈ allInjections ps (holes.filter (fun b => decide (b ≠ h))) →
            coversReq req ((p, h) :: σ) = coversReq req σ := by
          intro h σ _
          dsimp only [coversReq]
          have hcongr : ∀ q ∈ req, decide (q ∈ (p, h) :: σ) = decide (q ∈ σ) := by
            intro q hq
            have hne : q ≠ (p, h) := fun e => hno_p q hq (congrArg Prod.fst e)
            simp only [List.mem_cons, hne, false_or]
          cases h1 : req.all (fun q => decide (q ∈ (p, h) :: σ)) with
          | true =>
              exact (List.all_eq_true.mpr fun q hq =>
                (hcongr q hq) ▸ List.all_eq_true.mp h1 q hq).symm
          | false =>
              cases h2 : req.all (fun q => decide (q ∈ σ)) with
              | false => rfl
              | true =>
                  have h1' : req.all (fun q => decide (q ∈ (p, h) :: σ)) = true :=
                    List.all_eq_true.mpr fun q hq =>
                      (hcongr q hq).symm ▸ List.all_eq_true.mp h2 q hq
                  rw [h1] at h1'; cases h1'
        by_cases hvm : ValidMatchingIn holes req
        · obtain ⟨hfst_nd, hsnd_nd, hholes_in⟩ := hvm
          have hreq_le_ps : req.length ≤ ps.length := by
            have h1 := nodup_length_le_of_subset (req.map Prod.fst) ps hfst_nd
              (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hdom_ps q hq)
            rwa [List.length_map] at h1
          have hreq_le_holes : req.length ≤ holes.length := by
            have h1 := nodup_length_le_of_subset (req.map Prod.snd) holes hsnd_nd
              (fun y hy => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact hholes_in q hq)
            rwa [List.length_map] at h1
          let C := fallingFact (holes.length - 1 - req.length) (ps.length - req.length)
          have hterm : ∀ h ∈ holes,
              natSum ((allInjections ps (holes.filter (fun b => decide (b ≠ h)))).map
                (fun σ => (p, h) :: σ)) (fun σ => if coversReq req σ then 1 else 0) =
              if h ∈ req.map Prod.snd then 0 else C := by
            intro h hh
            rw [natSum_map]
            have hcg : natSum (allInjections ps (holes.filter (fun b => decide (b ≠ h))))
                (fun σ => if coversReq req ((p, h) :: σ) then 1 else 0) =
                natSum (allInjections ps (holes.filter (fun b => decide (b ≠ h))))
                (fun σ => if coversReq req σ then 1 else 0) :=
              natSum_congr fun σ hσ => by rw [hcov_indep h σ hσ]
            rw [hcg, ih hps_nd (hH.filter _) hR hdom_ps]
            have hflen := length_filter_ne_of_nodup hH hh
            by_cases h_in_snd : h ∈ req.map Prod.snd
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h_in_snd
              have hnvm : ¬ValidMatchingIn (holes.filter (fun b => decide (b ≠ q.2))) req := by
                rintro ⟨_, _, hall⟩
                exact of_decide_eq_true (List.mem_filter.mp (hall q hq)).2 rfl
              rw [ite_false_of hnvm]
              simp only [List.mem_map.mpr ⟨q, hq, rfl⟩, ↓reduceIte]
            · have hvm' : ValidMatchingIn (holes.filter (fun b => decide (b ≠ h))) req := by
                refine ⟨hfst_nd, hsnd_nd, fun q hq => List.mem_filter.mpr ⟨hholes_in q hq, ?_⟩⟩
                exact decide_eq_true fun heq => h_in_snd (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
              have hlen_eq : (holes.filter (fun b => decide (b ≠ h))).length - req.length =
                  holes.length - 1 - req.length := by omega
              rw [ite_true_of hvm']
              simp only [h_in_snd, ↓reduceIte, hlen_eq, C]
          rw [natSum_congr hterm,
            natSum_outside_nodup_subset_const hH hsnd_nd
              (fun y hy => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact hholes_in q hq) C,
            ite_true_of ⟨hfst_nd, hsnd_nd, hholes_in⟩]
          simp only [List.length_map, List.length_cons]
          have hps_sub : ps.length + 1 - req.length = (ps.length - req.length) + 1 := by omega
          rw [hps_sub]
          rcases Nat.eq_or_lt_of_le hreq_le_holes with heq_h | hlt_h
          · rw [heq_h, Nat.sub_self, Nat.zero_mul, fallingFact_zero_succ]
          · have hh_sub : holes.length - req.length = (holes.length - 1 - req.length) + 1 := by omega
            rw [hh_sub, fallingFact_succ_succ]
        · rw [ite_false_of hvm]
          refine natSum_zero_of_all fun h _ => ?_
          rw [natSum_map]
          have hcg : natSum (allInjections ps (holes.filter (fun b => decide (b ≠ h))))
              (fun σ => if coversReq req ((p, h) :: σ) then 1 else 0) =
              natSum (allInjections ps (holes.filter (fun b => decide (b ≠ h))))
              (fun σ => if coversReq req σ then 1 else 0) :=
            natSum_congr fun σ hσ => by rw [hcov_indep h σ hσ]
          rw [hcg, ih hps_nd (hH.filter _) hR hdom_ps]
          have hnvm : ¬ValidMatchingIn (holes.filter (fun b => decide (b ≠ h))) req := by
            rintro ⟨h1, h2, h3⟩
            exact hvm ⟨h1, h2, fun q hq => (List.mem_filter.mp (h3 q hq)).1⟩
          rw [ite_false_of hnvm]
      · -- Case 2: `reqP = [q₀]` (pigeon `p` is uniquely constrained to `q₀.2`)
        have hq0_mem_f : q₀ ∈ reqP := hreqP ▸ List.mem_singleton_self q₀
        obtain ⟨hq0_in, hq0_p_dec⟩ := List.mem_filter.mp hq0_mem_f
        have hq0_p : q₀.1 = p := of_decide_eq_true hq0_p_dec
        have hreqP_eq : req.filter (fun q => decide (q.1 = q₀.1)) = [q₀] := by
          rwa [hq0_p]
        have hreqRest_eq : req.filter (fun q => decide (q.1 ≠ q₀.1)) = reqRest := by
          dsimp only [reqRest]; rw [hq0_p]
        have hlen_rest : reqRest.length + 1 = req.length := by
          rw [hreqP, List.length_singleton] at hlen_split; omega
        by_cases hq0_hole : q₀.2 ∈ holes
        · have hother_zero : ∀ h ∈ holes, h ≠ q₀.2 →
              natSum ((allInjections ps (holes.filter (fun b => decide (b ≠ h)))).map
                (fun σ => (p, h) :: σ)) (fun σ => if coversReq req σ then 1 else 0) = 0 := by
            intro h _ hne
            rw [natSum_map]
            refine natSum_zero_of_all fun σ hσ => ?_
            have hfalse : coversReq req ((p, h) :: σ) = false := by
              cases hc : coversReq req ((p, h) :: σ) with
              | false => rfl
              | true =>
                  exfalso
                  have hq0_in_σ : q₀ ∈ (p, h) :: σ :=
                    of_decide_eq_true (List.all_eq_true.mp hc q₀ hq0_in)
                  rcases List.mem_cons.mp hq0_in_σ with heq | hmem_s
                  · exact hne (Prod.mk.inj heq).2.symm
                  · have hp_in_ps := hq0_p ▸ (mem_allInjections_dom hσ hmem_s).1
                    exact hp_nps hp_in_ps
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          rw [natSum_single_nodup hH hq0_hole hother_zero, natSum_map]
          have hcov_q0 : ∀ σ ∈ allInjections ps (holes.filter (fun b => decide (b ≠ q₀.2))),
              coversReq req ((p, q₀.2) :: σ) = coversReq reqRest σ := by
            intro σ hσ
            have hiff : (∀ q ∈ req, q ∈ (p, q₀.2) :: σ) ↔ (∀ q ∈ reqRest, q ∈ σ) := by
              constructor
              · intro hall q hq
                obtain ⟨hq_in, hq_ne⟩ := List.mem_filter.mp hq
                rcases List.mem_cons.mp (hall q hq_in) with heq | hs
                · exact False.elim (of_decide_eq_true hq_ne (congrArg Prod.fst heq))
                · exact hs
              · intro hall q hq
                by_cases hqp : q.1 = p
                · have hqf : q ∈ reqP := List.mem_filter.mpr ⟨hq, decide_eq_true hqp⟩
                  rw [hreqP] at hqf
                  obtain rfl := List.mem_singleton.mp hqf
                  have heq_pair : q = (p, q.2) := Prod.ext hqp rfl
                  rw [heq_pair]
                  exact List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (hall q (List.mem_filter.mpr ⟨hq, decide_eq_true hqp⟩))
            cases h1 : coversReq req ((p, q₀.2) :: σ) with
            | true =>
                have ha : ∀ q ∈ req, q ∈ (p, q₀.2) :: σ :=
                  fun q hq => of_decide_eq_true (List.all_eq_true.mp h1 q hq)
                exact (List.all_eq_true.mpr fun q hq => decide_eq_true (hiff.mp ha q hq)).symm
            | false =>
                cases h2 : coversReq reqRest σ with
                | false => rfl
                | true =>
                    have ha : ∀ q ∈ reqRest, q ∈ σ :=
                      fun q hq => of_decide_eq_true (List.all_eq_true.mp h2 q hq)
                    have h1' : coversReq req ((p, q₀.2) :: σ) = true :=
                      List.all_eq_true.mpr fun q hq => decide_eq_true (hiff.mpr ha q hq)
                    rw [h1] at h1'; cases h1'
          have hcg : natSum (allInjections ps (holes.filter (fun b => decide (b ≠ q₀.2))))
              (fun σ => if coversReq req ((p, q₀.2) :: σ) then 1 else 0) =
              natSum (allInjections ps (holes.filter (fun b => decide (b ≠ q₀.2))))
              (fun σ => if coversReq reqRest σ then 1 else 0) :=
            natSum_congr fun σ hσ => by rw [hcov_q0 σ hσ]
          rw [hcg, ih hps_nd (hH.filter _) (hR.filter _) hdom_rest]
          have hvm_iff : ValidMatchingIn (holes.filter (fun b => decide (b ≠ q₀.2))) reqRest ↔
              ValidMatchingIn holes req := by
            have hfst_iff := nodup_fst_iff_with_unique hreqP_eq
            have hsnd_iff := nodup_snd_iff_with_unique hR hreqP_eq
            rw [hreqRest_eq] at hfst_iff hsnd_iff
            constructor
            · rintro ⟨hr_fst, hr_snd, hr_in⟩
              have hq0_not_snd : q₀.2 ∉ reqRest.map Prod.snd := by
                rintro hmem
                obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
                exact of_decide_eq_true (List.mem_filter.mp (hr_in x hx)).2 heq
              refine ⟨hfst_iff.mpr hr_fst, hsnd_iff.mpr ⟨hr_snd, hq0_not_snd⟩, fun q hq => ?_⟩
              by_cases hqp : q.1 = p
              · have hqf : q ∈ reqP := List.mem_filter.mpr ⟨hq, decide_eq_true hqp⟩
                rw [hreqP] at hqf
                obtain rfl := List.mem_singleton.mp hqf
                exact hq0_hole
              · exact (List.mem_filter.mp (hr_in q (List.mem_filter.mpr ⟨hq, decide_eq_true hqp⟩))).1
            · rintro ⟨hf_nd, hs_nd, hall_in⟩
              obtain ⟨hr_snd, hq0_not_snd⟩ := hsnd_iff.mp hs_nd
              refine ⟨hfst_iff.mp hf_nd, hr_snd, fun q hq => ?_⟩
              have hq_in : q ∈ req := (List.mem_filter.mp hq).1
              refine List.mem_filter.mpr ⟨hall_in q hq_in, decide_eq_true fun heq => ?_⟩
              exact hq0_not_snd (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
          have hflen := length_filter_ne_of_nodup hH hq0_hole
          by_cases hvm : ValidMatchingIn holes req
          · have hvm' := hvm_iff.mpr hvm
            rw [ite_true_of hvm', ite_true_of hvm, List.length_cons]
            have heq1 : (holes.filter (fun b => decide (b ≠ q₀.2))).length - reqRest.length =
                holes.length - req.length := by omega
            have heq2 : ps.length - reqRest.length = ps.length + 1 - req.length := by omega
            rw [heq1, heq2]
          · have hnvm' : ¬ValidMatchingIn (holes.filter (fun b => decide (b ≠ q₀.2))) reqRest :=
              fun h' => hvm (hvm_iff.mp h')
            rw [ite_false_of hnvm', ite_false_of hvm]
        · have hnvm : ¬ValidMatchingIn holes req := fun ⟨_, _, hall⟩ => hq0_hole (hall q₀ hq0_in)
          rw [ite_false_of hnvm]
          refine natSum_zero_of_all fun h hh => ?_
          rw [natSum_map]
          refine natSum_zero_of_all fun σ hσ => ?_
          have hfalse : coversReq req ((p, h) :: σ) = false := by
            cases hc : coversReq req ((p, h) :: σ) with
            | false => rfl
            | true =>
                exfalso
                have hq0_in_σ : q₀ ∈ (p, h) :: σ :=
                  of_decide_eq_true (List.all_eq_true.mp hc q₀ hq0_in)
                rcases List.mem_cons.mp hq0_in_σ with heq | hmem_s
                · exact hq0_hole ((Prod.mk.inj heq).2 ▸ hh)
                · exact hp_nps (hq0_p ▸ (mem_allInjections_dom hσ hmem_s).1)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      · -- Case 3: `reqP = q₀ :: q₁ :: restP` (two distinct holes requested for pigeon `p`)
        have hnvm : ¬ValidMatchingIn holes req := by
          rintro ⟨hfst_nd, _, _⟩
          have hle1 := length_filter_fst_le_one_of_nodup hfst_nd p
          change reqP.length ≤ 1 at hle1
          rw [hreqP] at hle1
          simp only [List.length_cons] at hle1
          omega
        rw [ite_false_of hnvm]
        have hndP : reqP.Nodup := hR.filter _
        rw [hreqP] at hndP
        obtain ⟨hq0_nin, _⟩ := List.nodup_cons.mp hndP
        have hq0_q1_ne : q₀ ≠ q₁ := fun heq => hq0_nin (heq ▸ List.mem_cons_self)
        have hq0_f : q₀ ∈ reqP := hreqP ▸ List.mem_cons_self
        have hq1_f : q₁ ∈ reqP := hreqP ▸ List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨hq0_in, hq0_p⟩ := List.mem_filter.mp hq0_f
        obtain ⟨hq1_in, hq1_p⟩ := List.mem_filter.mp hq1_f
        have hp0 : q₀.1 = p := of_decide_eq_true hq0_p
        have hp1 : q₁.1 = p := of_decide_eq_true hq1_p
        refine natSum_zero_of_all fun h _ => ?_
        rw [natSum_map]
        refine natSum_zero_of_all fun σ hσ => ?_
        have hfalse : coversReq req ((p, h) :: σ) = false := by
          cases hc : coversReq req ((p, h) :: σ) with
          | false => rfl
          | true =>
              exfalso
              have hm0 : q₀ ∈ (p, h) :: σ := of_decide_eq_true (List.all_eq_true.mp hc q₀ hq0_in)
              have hm1 : q₁ ∈ (p, h) :: σ := of_decide_eq_true (List.all_eq_true.mp hc q₁ hq1_in)
              have heq0 : q₀ = (p, h) := by
                rcases List.mem_cons.mp hm0 with heq | hs
                · exact heq
                · exact False.elim (hp_nps (hp0 ▸ (mem_allInjections_dom hσ hs).1))
              have heq1 : q₁ = (p, h) := by
                rcases List.mem_cons.mp hm1 with heq | hs
                · exact heq
                · exact False.elim (hp_nps (hp1 ▸ (mem_allInjections_dom hσ hs).1))
              exact hq0_q1_ne (heq0.trans heq1.symm)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 2: Theorem 2 — Unconditional `Ω(n)` Sherali–Adams Degree & `LS` Rounds Bounds on `PHP_n` -/

/-- Convert a partial injection `σ : List (Fin (n + 1) × Fin n)` to a Boolean assignment on
`Fin ((n + 1) * n)`. -/
def injAssign (n : Nat) (σ : List (Fin (n + 1) × Fin n)) : Assignment ((n + 1) * n) :=
  fun v => decide (decodePhpVar n v ∈ σ)

/-- Decode the variable list of a monomial `m : Monomial ((n + 1) * n)` into `(pigeon, hole)` pairs. -/
def monoPairs (n : Nat) (m : Monomial ((n + 1) * n)) : List (Fin (n + 1) × Fin n) :=
  m.vars.map (decodePhpVar n)

/-- Boolean test checking whether monomial `m` forms a partial matching (distinct pigeons and
distinct holes). -/
def isMatchingMono (n : Nat) (m : Monomial ((n + 1) * n)) : Bool :=
  let pairs := monoPairs n m
  decide ((pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup)

/-- Symmetric partial-injection moment functional `phpMonoMoment n` on `Monomial ((n + 1) * n)`:
assigns `1 / fallingFact n m.deg` (`= (n - k)! / n!`) to partial matchings of size `k` and `0`
whenever two variables share a pigeon or share a hole. -/
def phpMonoMoment (n : Nat) (m : Monomial ((n + 1) * n)) : ℚ :=
  if isMatchingMono n m then (1 : ℚ) / (fallingFact n m.deg : ℚ) else 0

private theorem monoPairs_nodup (n : Nat) (m : Monomial ((n + 1) * n)) :
    (monoPairs n m).Nodup :=
  (nodup_of_isMonoSorted m.sorted).map fun _ _ h => decodePhpVar_inj h

private theorem eval_injAssign_eq_coversReq (n : Nat) (m : Monomial ((n + 1) * n))
    (σ : List (Fin (n + 1) × Fin n)) :
    m.eval (injAssign n σ) = coversReq (monoPairs n m) σ := by
  dsimp only [Monomial.eval, coversReq, monoPairs, injAssign]
  induction m.vars with
  | nil => rfl
  | cons v vs ih => simp only [List.all_cons, List.map_cons, ih]

private theorem isMatchingMono_iff_validMatchingIn (n : Nat) (m : Monomial ((n + 1) * n)) :
    isMatchingMono n m = true ↔ ValidMatchingIn (List.finRange n) (monoPairs n m) := by
  dsimp only [isMatchingMono, ValidMatchingIn]
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun q _ => List.mem_finRange q.2⟩,
    fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- Pigeon-block-consistent family of uniform partial-injection local distributions on `phpCNF n`
for `n ≥ 1`, partitioning the `(n + 1) * n` variables into `n + 1` pigeon blocks via
`v ↦ (decodePhpVar n v).1`. -/
def phpBlockLocalDist (n : Nat) (hn : 1 ≤ n) :
    BlockConsistentLocalDist (fun v => (decodePhpVar n v).1) n (phpCNF n) where
  mono := phpMonoMoment n
  support P := (allInjections P (List.finRange n)).map (injAssign n)
  weight P _ := (1 : ℚ) / (fallingFact n P.length : ℚ)
  weight_nonneg P _ _ _ _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  weight_sum_one P _ hlen := by
    rw [ratSum_map, ratSum_const, allInjections_length P (List.nodup_finRange n),
      List.length_finRange]
    have hpos : 0 < fallingFact n P.length := fallingFact_pos hlen
    have hne : (fallingFact n P.length : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    exact mul_one_div_cancel hne
  marginal_consistent P m hnd hlen hdom := by
    rw [ratSum_map]
    have hcg : ratSum (allInjections P (List.finRange n))
        (fun σ => if m.eval (injAssign n σ) then (1 : ℚ) / (fallingFact n P.length : ℚ) else 0) =
        ratSum (allInjections P (List.finRange n))
        (fun σ => if coversReq (monoPairs n m) σ then (1 : ℚ) / (fallingFact n P.length : ℚ) else 0) :=
      ratSum_congr fun σ _ => by rw [eval_injAssign_eq_coversReq]
    rw [hcg, ratSum_ite_const]
    have hdom' : ∀ q ∈ monoPairs n m, q.1 ∈ P := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      exact hdom v hv
    rw [count_allInjections_superset hnd (List.nodup_finRange n) (monoPairs_nodup n m) hdom',
      List.length_finRange]
    have hlen_pairs : (monoPairs n m).length = m.deg := List.length_map _
    rw [hlen_pairs]
    dsimp only [phpMonoMoment]
    by_cases hm : isMatchingMono n m = true
    · have hvm := (isMatchingMono_iff_validMatchingIn n m).mp hm
      rw [hm, ite_true_of hvm]
      simp only [↓reduceIte]
      have hdeg_le_P : m.deg ≤ P.length := by
        have h1 := nodup_length_le_of_subset ((monoPairs n m).map Prod.fst) P hvm.1
          (fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hdom' q hq)
        simp only [List.length_map, monoPairs] at h1
        exact h1
      have hsplit : P.length = m.deg + (P.length - m.deg) := by omega
      have hff : fallingFact n P.length =
          fallingFact n m.deg * fallingFact (n - m.deg) (P.length - m.deg) := by
        conv_lhs => rw [hsplit]
        exact fallingFact_split n m.deg (P.length - m.deg)
      have hpos1 : (fallingFact n m.deg : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (fallingFact_pos (Nat.le_trans hdeg_le_P hlen))
      have hpos2 : (fallingFact (n - m.deg) (P.length - m.deg) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (fallingFact_pos (by omega))
      rw [hff, Nat.cast_mul]
      field_simp [hpos1, hpos2]
    · have hfalse : isMatchingMono n m = false := Bool.eq_false_iff.mpr hm
      have hnvm : ¬ValidMatchingIn (List.finRange n) (monoPairs n m) :=
        fun h => hm ((isMatchingMono_iff_validMatchingIn n m).mpr h)
      rw [hfalse, ite_false_of hnvm]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul]
  clause_satisfied P c _ _ hc hblocks a ha _ := by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
    simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq] at hc
    rcases hc with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨_, hlt⟩, j, _, rfl⟩
    · let j₀ : Fin n := ⟨0, hn⟩
      have hl₀ : (⟨phpVar n i j₀, true⟩ : Lit ((n + 1) * n)) ∈ phpTotalityClause n i :=
        List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩
      have hi_in_P : i ∈ P := by
        have hb := hblocks _ hl₀
        simpa only [decodePhpVar_phpVar] using hb
      obtain ⟨j, hj, hmem_σ⟩ := mem_allInjections_tot hσ i hi_in_P
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨phpVar n i j, true⟩,
        List.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
      dsimp only [Lit.eval, injAssign]
      rw [decodePhpVar_phpVar, decide_eq_true hmem_σ]
      rfl
    · have hne : i₁ ≠ i₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      by_cases h1 : (i₁, j) ∈ σ
      · have h2 : (i₂, j) ∉ σ := fun h2_in => hne (mem_allInjections_col_inj hσ h1 h2_in)
        refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨phpVar n i₂ j, false⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, injAssign]
        rw [decodePhpVar_phpVar, decide_eq_false h2]
        rfl
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨phpVar n i₁ j, false⟩,
          List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, injAssign]
        rw [decodePhpVar_phpVar, decide_eq_false h1]
        rfl

/-- **Exact Symmetric Partial-Injection Sherali–Adams Pseudo-Expectation on `phpCNF n`
(`phpPseudoExpectation`):**
For every `n ≥ 1` and every degree `d ≤ n - 1`, `phpCNF n` admits an explicit degree-`d`
`SAPseudoExpectation` over `ℚ` given by `phpMonoMoment n`. -/
def phpPseudoExpectation {n d : Nat} (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    SAPseudoExpectation d (phpCNF n) :=
  blockLocalDist_gives_sa_pseudoExpectation (phpBlockLocalDist n hn) (by omega) fun c hc J hdeg => by
    let blockOf := fun v : Fin ((n + 1) * n) => (decodePhpVar n v).1
    simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq] at hc
    rcases hc with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨_, _⟩, j, _, rfl⟩
    · have hne_nil : phpTotalityClause n i ≠ [] := by
        have hlen : (phpTotalityClause n i).length = n := by
          simp only [phpTotalityClause, List.length_map, List.length_finRange]
        intro hnil
        rw [hnil, List.length_nil] at hlen
        omega
      have hax1 : clauseAxDeg (phpTotalityClause n i) = 1 := by
        dsimp only [clauseAxDeg]
        cases hc_eq : phpTotalityClause n i with
        | nil => exact False.elim (hne_nil hc_eq)
        | cons _ _ => rfl
      rw [hax1] at hdeg
      have hsub : ∀ p ∈ dedupLits ((J.lits ++ phpTotalityClause n i).map (fun l => blockOf l.var)),
          p ∈ (dedupLits J.lits).map (fun l => blockOf l.var) ++ [i] := by
        intro p hp
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hp)
        rcases List.mem_append.mp hl with hJ | htot
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hJ, rfl⟩)
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htot
          refine List.mem_append_right _ ?_
          dsimp only [blockOf]
          rw [decodePhpVar_phpVar]
          exact List.mem_singleton_self i
      have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
      simp only [List.length_append, List.length_map, List.length_singleton] at hle
      dsimp only [blockOf] at hle
      dsimp only [JuntaTerm.deg] at hdeg
      omega
    · have hax1 : clauseAxDeg (phpInjectivityClause n i₁ i₂ j) = 1 := rfl
      rw [hax1] at hdeg
      have hsub : ∀ p ∈ dedupLits ((J.lits ++ phpInjectivityClause n i₁ i₂ j).map (fun l => blockOf l.var)),
          p ∈ (dedupLits J.lits).map (fun l => blockOf l.var) ++ [i₁, i₂] := by
        intro p hp
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hp)
        rcases List.mem_append.mp hl with hJ | hinj
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hJ, rfl⟩)
        · rcases List.mem_cons.mp hinj with rfl | hinj2
          · refine List.mem_append_right _ ?_
            dsimp only [blockOf]; rw [decodePhpVar_phpVar]; exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hinj2
            refine List.mem_append_right _ ?_
            dsimp only [blockOf]; rw [decodePhpVar_phpVar]
            exact List.mem_cons_of_mem _ List.mem_cons_self
      have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hle
      dsimp only [blockOf] at hle
      dsimp only [JuntaTerm.deg] at hdeg
      omega

/-- **Theorem 2A — Dantchev–Martin–Rhodes (2009) Unconditional Linear `Ω(n)` Sherali–Adams Degree
Lower Bound on `PHP_n` (`php_sherali_adams_degree_lower_bound`):**
Every Sherali–Adams refutation `π : SAProof (phpCNF n)` requires `SA`-degree at least `n`
(`n ≤ π.degree`, unconditionally for every `n : Nat`). -/
theorem php_sherali_adams_degree_lower_bound (n : Nat) (π : SAProof (phpCNF n)) :
    n ≤ π.degree := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
      by_contra hlt
      have hle : π.degree ≤ m := by omega
      exact sa_pseudoExpectation_blocks_sa_refutation
        (phpPseudoExpectation (Nat.succ_pos m) (Nat.le_refl m)) π hle

/-- **Theorem 2B — Unconditional Linear `Ω(n)` Lovász–Schrijver Rounds Lower Bound on `PHP_n`
(`php_lovasz_schrijver_rounds_lower_bound`):**
Every dynamic Lovász–Schrijver refutation `π : LSProof (phpCNF n)` requires at least `n - 1`
lift-and-project rounds (`n - 1 ≤ π.rounds`, and `n ≤ π.rounds + 1` for every `n : Nat`). -/
theorem php_lovasz_schrijver_rounds_lower_bound (n : Nat) (π : LSProof (phpCNF n)) :
    n - 1 ≤ π.rounds ∧ n ≤ π.rounds + 1 := by
  have hsa := (ls_embeds_in_sa π).1
  have hlb := php_sherali_adams_degree_lower_bound n (lsToSA π)
  omega

/-! ### Constructive Degree-`n` Sherali–Adams Upper Bound on `PHP_n` (Exact Tightness `deg = n`) -/

private theorem intSum_ite_eq_nodup {α : Type} [DecidableEq α] (target : α) (f : α → Int) :
    ∀ {xs : List α}, xs.Nodup → target ∈ xs →
      intSum xs (fun x => if x = target then f x else 0) = f target
  | [], _, h_in => nomatch h_in
  | x :: rest, hxs, h_in => by
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hxs
      rw [intSum_cons]
      rcases List.mem_cons.mp h_in with rfl | hmem_r
      · have hz : intSum rest (fun w => if w = target then f w else 0) = 0 := by
          have h0 : intSum rest (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
          refine (intSum_congr fun w hw => ?_).trans h0
          have hne : w ≠ target := fun e => hx_nin (e ▸ hw)
          simp only [hne, ↓reduceIte]
        simp only [↓reduceIte, hz, Int.add_zero]
      · have hne : x ≠ target := fun e => hx_nin (e ▸ hmem_r)
        simp only [hne, ↓reduceIte, Int.zero_add, intSum_ite_eq_nodup target f hrest_nd hmem_r]

private theorem litPoly_false_equiv {N : Nat} (v : Fin N) :
    (litPoly ⟨v, false⟩).Equiv ((MLPoly.one N).add (MLPoly.var v).neg) := by
  intro m
  rw [MLPoly.coeff_add, MLPoly.coeff_one, MLPoly.coeff_neg]
  dsimp only [litPoly, MLPoly.var, MLPoly.coeff]
  simp only [Bool.false_eq_true, ↓reduceIte, intSum_cons, intSum_nil, Int.add_zero]
  split_ifs <;> omega

private def holePrefixSum (n : Nat) (j : Fin n) (m : Nat) : MLPoly ((n + 1) * n) :=
  ((List.finRange (n + 1)).filter (fun i => decide (i.val ≤ m))).foldr
    (fun i acc => (MLPoly.var (phpVar n i j)).add acc)
    (MLPoly.zero ((n + 1) * n))

private def holePrefixPoly (n : Nat) (j : Fin n) (m : Nat) : MLPoly ((n + 1) * n) :=
  (MLPoly.one ((n + 1) * n)).add (holePrefixSum n j m).neg

private theorem holePrefixSum_coeff {n : Nat} (j : Fin n) (m : Nat) (mon : Monomial ((n + 1) * n)) :
    (holePrefixSum n j m).coeff mon =
      intSum (List.finRange (n + 1)) (fun i =>
        if i.val ≤ m then (MLPoly.var (phpVar n i j)).coeff mon else 0) := by
  dsimp only [holePrefixSum]
  generalize List.finRange (n + 1) = is
  induction is with
  | nil => rw [List.filter_nil, List.foldr_nil, MLPoly.coeff_zero, intSum_nil]
  | cons i rest ih =>
      rw [List.filter_cons, intSum_cons]
      by_cases hi : i.val ≤ m
      · simp only [hi, decide_true, ↓reduceIte, List.foldr_cons, MLPoly.coeff_add, ih]
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, ih, Int.zero_add]

private theorem holePrefixSum_succ_equiv {n : Nat} (j : Fin n) {k : Nat} (hk : k + 1 < n + 1) :
    (holePrefixSum n j (k + 1)).Equiv
      ((holePrefixSum n j k).add (MLPoly.var (phpVar n ⟨k + 1, hk⟩ j))) := by
  intro mon
  rw [holePrefixSum_coeff, MLPoly.coeff_add, holePrefixSum_coeff]
  let iNew : Fin (n + 1) := ⟨k + 1, hk⟩
  have hmem : iNew ∈ List.finRange (n + 1) := List.mem_finRange iNew
  have hnd : (List.finRange (n + 1)).Nodup := List.nodup_finRange (n + 1)
  have hsplit : intSum (List.finRange (n + 1)) (fun i =>
        if i.val ≤ k + 1 then (MLPoly.var (phpVar n i j)).coeff mon else 0) =
      intSum (List.finRange (n + 1)) (fun i =>
        if i.val ≤ k then (MLPoly.var (phpVar n i j)).coeff mon else 0) +
      intSum (List.finRange (n + 1)) (fun i =>
        if i = iNew then (MLPoly.var (phpVar n i j)).coeff mon else 0) := by
    rw [← intSum_add]
    refine intSum_congr fun i _ => ?_
    by_cases hle : i.val ≤ k
    · have hle1 : i.val ≤ k + 1 := Nat.le_succ_of_le hle
      have hne : i ≠ iNew := fun e => by have := congrArg Fin.val e; dsimp only [iNew] at this; omega
      simp only [hle, hle1, hne, ↓reduceIte, Int.add_zero]
    · by_cases heq : i = iNew
      · subst heq
        have hle1 : iNew.val ≤ k + 1 := Nat.le_refl _
        simp only [hle, hle1, ↓reduceIte, Int.zero_add]
      · have hne_val : i.val ≠ k + 1 := fun e => heq (Fin.ext e)
        have hnot1 : ¬(i.val ≤ k + 1) := by omega
        simp only [hle, hnot1, heq, ↓reduceIte, Int.add_zero]
  rw [hsplit]
  congr 1
  exact intSum_ite_eq_nodup iNew (fun i => (MLPoly.var (phpVar n i j)).coeff mon) hnd hmem

private theorem clausePoly_phpInjectivity_equiv {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    (clausePoly (phpInjectivityClause n i₁ i₂ j)).Equiv
      ((MLPoly.one ((n + 1) * n)).add
        (((MLPoly.var (phpVar n i₁ j)).add (MLPoly.var (phpVar n i₂ j))).neg)) := by
  intro m
  dsimp only [phpInjectivityClause, clausePoly]
  rw [MLPoly.compress_equiv]
  dsimp only [List.foldr_cons, List.foldr_nil]
  rw [MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_zero,
    MLPoly.coeff_const, litPoly_false_equiv (phpVar n i₁ j) m,
    litPoly_false_equiv (phpVar n i₂ j) m]
  simp only [MLPoly.coeff_add, MLPoly.coeff_neg, MLPoly.coeff_one]
  split_ifs <;> omega

private theorem posVar_mul_phpInjectivity_equiv {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    ((MLPoly.var (phpVar n i₁ j)).mul (clausePoly (phpInjectivityClause n i₁ i₂ j))).Equiv
      (((MLPoly.var (phpVar n i₁ j)).mul (MLPoly.var (phpVar n i₂ j))).neg) := by
  let x₁ := MLPoly.var (phpVar n i₁ j)
  let x₂ := MLPoly.var (phpVar n i₂ j)
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl x₁)
    (clausePoly_phpInjectivity_equiv i₁ i₂ j)).trans ?_
  refine (MLPoly.mul_add_equiv x₁ _ _).trans ?_
  have h1 : (x₁.mul (MLPoly.one _)).Equiv x₁ := MLPoly.mul_one_equiv x₁
  have hself : (x₁.mul x₁).Equiv x₁ := litPoly_mul_self_equiv ⟨phpVar n i₁ j, true⟩
  have h2 : (x₁.mul (x₁.add x₂).neg).Equiv ((x₁.add (x₁.mul x₂)).neg) := by
    have hm : (x₁.mul (x₁.add x₂)).Equiv (x₁.add (x₁.mul x₂)) :=
      (MLPoly.mul_add_equiv x₁ x₁ x₂).trans (MLPoly.equiv_add hself (MLPoly.Equiv.refl _))
    intro m
    dsimp only [MLPoly.neg]
    rw [MLPoly.coeff_scale]
    have hsc := (MLPoly.scale_mul_equiv (-1) (x₁.add x₂) x₁).symm m
    have hcomm1 := MLPoly.mul_comm_equiv x₁ ((x₁.add x₂).scale (-1)) m
    have hcomm2 := MLPoly.mul_comm_equiv (x₁.add x₂) x₁ m
    rw [MLPoly.coeff_scale] at hsc
    have hm_m := hm m
    linarith
  refine (MLPoly.equiv_add h1 h2).trans ?_
  intro m
  dsimp only [x₁, x₂]
  simp only [MLPoly.coeff_add, MLPoly.coeff_neg]
  omega

private def buildHoleAtMostOneSA (n : Nat) (j : Fin n) :
    ∀ (m : Nat), 1 ≤ m → m ≤ n → List (SAAxiomTerm ((n + 1) * n))
  | 0, hm, _ => False.elim (Nat.not_succ_le_zero 0 hm)
  | 1, _, hmn =>
      [⟨1, JuntaTerm.one _, phpInjectivityClause n ⟨0, by omega⟩ ⟨1, by omega⟩ j⟩]
  | k + 2, _, hmn =>
      let prev := buildHoleAtMostOneSA n j (k + 1) (Nat.succ_pos k) (by omega)
      let litNeg : Lit ((n + 1) * n) := ⟨phpVar n ⟨k + 2, by omega⟩ j, false⟩
      let lifted := prev.map (fun t => { t with junta := (JuntaTerm.ofLit litNeg).mul t.junta })
      let pairs := ((List.finRange (n + 1)).filter (fun i => decide (i.val ≤ k + 1))).map fun i =>
        ⟨1, JuntaTerm.ofLit ⟨phpVar n i j, true⟩,
          phpInjectivityClause n i ⟨k + 2, by omega⟩ j⟩
      lifted ++ pairs

private theorem saCombPoly_axOnly_append {N : Nat} (xs ys : List (SAAxiomTerm N)) :
    (saCombPoly (xs ++ ys) []).Equiv ((saCombPoly xs []).add (saCombPoly ys [])) := by
  intro m
  dsimp only [saCombPoly]
  simp only [List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero]
  induction xs with
  | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
  | cons t rest ih =>
      simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih, Int.add_assoc]

private theorem buildHoleAtMostOneSA_spec (n : Nat) (j : Fin n) :
    ∀ (m : Nat) (hm1 : 1 ≤ m) (hmn : m ≤ n),
      let ts := buildHoleAtMostOneSA n j m hm1 hmn
      (∀ t ∈ ts, t.clause ∈ phpCNF n ∧ t.junta.deg + clauseAxDeg t.clause ≤ m) ∧
      (saCombPoly ts []).Equiv (holePrefixPoly n j m)
  | 0, hm1, _ => False.elim (Nat.not_succ_le_zero 0 hm1)
  | 1, hm1, hmn => by
      dsimp only [buildHoleAtMostOneSA]
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp ht
        refine ⟨phpInjectivityClause_mem_phpCNF (by decide : (0 : Nat) < 1) j, ?_⟩
        dsimp only [JuntaTerm.deg_one, clauseAxDeg, phpInjectivityClause, List.isEmpty]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.le_refl]
      · intro mon
        dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil, holePrefixPoly]
        rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_add, MLPoly.coeff_zero,
          Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul, JuntaTerm.toMLPoly_one,
          MLPoly.one_mul_equiv _ mon, clausePoly_phpInjectivity_equiv _ _ _ mon,
          MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_neg, MLPoly.coeff_neg,
          MLPoly.coeff_add, holePrefixSum_coeff]
        let i0 : Fin (n + 1) := ⟨0, by omega⟩
        let i1 : Fin (n + 1) := ⟨1, by omega⟩
        have h01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp only [i0, i1] at this; omega
        have h10 : i1 ≠ i0 := fun e => h01 e.symm
        have hsplit01 : intSum (List.finRange (n + 1)) (fun i =>
              if i.val ≤ 1 then (MLPoly.var (phpVar n i j)).coeff mon else 0) =
            intSum (List.finRange (n + 1)) (fun i =>
              if i = i0 then (MLPoly.var (phpVar n i j)).coeff mon else 0) +
            intSum (List.finRange (n + 1)) (fun i =>
              if i = i1 then (MLPoly.var (phpVar n i j)).coeff mon else 0) := by
          rw [← intSum_add]
          refine intSum_congr fun i _ => ?_
          rcases hval : i.val with _ | _ | k
          · have heq0 : i = i0 := Fin.ext hval
            subst heq0
            simp only [h01, ↓reduceIte, Int.add_zero]
            exact ite_true_of (by omega)
          · have heq1 : i = i1 := Fin.ext hval
            subst heq1
            simp only [h10, ↓reduceIte, Int.zero_add]
            exact ite_true_of (by omega)
          · have hne0 : i ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp only [i0] at this; omega
            have hne1 : i ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp only [i1] at this; omega
            simp only [hne0, hne1, ↓reduceIte, Int.add_zero]
            exact ite_false_of (by omega)
        rw [hsplit01,
          intSum_ite_eq_nodup i0 _ (List.nodup_finRange _) (List.mem_finRange i0),
          intSum_ite_eq_nodup i1 _ (List.nodup_finRange _) (List.mem_finRange i1)]
  | k + 2, hm1, hmn => by
      obtain ⟨hprev_val, hprev_eq⟩ := buildHoleAtMostOneSA_spec n j (k + 1) (Nat.succ_pos k) (by omega)
      dsimp only [buildHoleAtMostOneSA]
      let prev := buildHoleAtMostOneSA n j (k + 1) (Nat.succ_pos k) (by omega)
      let iNew : Fin (n + 1) := ⟨k + 2, by omega⟩
      let vNew := phpVar n iNew j
      let litNeg : Lit ((n + 1) * n) := ⟨vNew, false⟩
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with hlift | hpair
        · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hlift
          obtain ⟨hc₀, hd₀⟩ := hprev_val t₀ ht₀
          refine ⟨hc₀, ?_⟩
          dsimp only
          have hdm := JuntaTerm.deg_mul_le (JuntaTerm.ofLit litNeg) t₀.junta
          rw [JuntaTerm.deg_ofLit] at hdm
          dsimp only [litNeg, vNew, iNew] at hdm
          omega
        · obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hpair
          have hi_le : i.val ≤ k + 1 := of_decide_eq_true (List.mem_filter.mp hi_mem).2
          have hi_lt : i.val < iNew.val := by dsimp only [iNew]; omega
          refine ⟨phpInjectivityClause_mem_phpCNF hi_lt j, ?_⟩
          dsimp only [clauseAxDeg, phpInjectivityClause, List.isEmpty]
          rw [JuntaTerm.deg_ofLit]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      · refine (saCombPoly_axOnly_append _ _).trans ?_
        have hlift_eq :
            (saCombPoly (prev.map fun t => { t with junta := (JuntaTerm.ofLit litNeg).mul t.junta }) []).Equiv
            ((litPoly litNeg).mul (holePrefixPoly n j (k + 1))) := by
          have hmul_prev :
              (saCombPoly (prev.map fun t => { t with junta := (JuntaTerm.ofLit litNeg).mul t.junta }) []).Equiv
              ((litPoly litNeg).mul (saCombPoly prev [])) := by
            dsimp only [saCombPoly, List.foldr_nil]
            have hz1 : ∀ (p : MLPoly ((n + 1) * n)), (p.add (MLPoly.zero _)).Equiv p :=
              fun p m => by rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero]
            refine (hz1 _).trans ?_
            refine (?_ : ((prev.map fun t => { t with junta := (JuntaTerm.ofLit litNeg).mul t.junta }).foldr
                (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
                (MLPoly.zero _)).Equiv
                ((litPoly litNeg).mul (prev.foldr
                  (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
                  (MLPoly.zero _)))).trans
              (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (hz1 _).symm)
            induction prev with
            | nil =>
                intro m
                have hm0 : ((litPoly litNeg).mul (MLPoly.zero _)).terms = [] := by
                  dsimp only [MLPoly.mul, MLPoly.zero]
                  induction (litPoly litNeg).terms with
                  | nil => rfl
                  | cons _ _ ihr => exact ihr
                rw [List.map_nil, List.foldr_nil]
                change (MLPoly.zero _).coeff m = ((litPoly litNeg).mul (MLPoly.zero _)).coeff m
                dsimp only [MLPoly.coeff]
                rw [hm0]
                rfl
            | cons t ts ih =>
                dsimp only [List.map_cons, List.foldr_cons]
                refine (MLPoly.equiv_add ?_ ih).trans (MLPoly.mul_add_equiv (litPoly litNeg) _ _).symm
                have hj : (((JuntaTerm.ofLit litNeg).mul t.junta).toMLPoly.mul (clausePoly t.clause)).Equiv
                    ((litPoly litNeg).mul (t.junta.toMLPoly.mul (clausePoly t.clause))) := by
                  refine (MLPoly.equiv_mul
                    ((JuntaTerm.toMLPoly_mul_equiv _ _).trans
                      (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv litNeg) (MLPoly.Equiv.refl _)))
                    (MLPoly.Equiv.refl _)).trans ?_
                  exact MLPoly.mul_assoc_equiv (litPoly litNeg) t.junta.toMLPoly (clausePoly t.clause)
                refine (MLPoly.equiv_scale t.coeff hj).trans ?_
                refine (MLPoly.equiv_scale t.coeff (MLPoly.mul_comm_equiv (litPoly litNeg) _)).trans ?_
                exact (MLPoly.scale_mul_equiv t.coeff _ (litPoly litNeg)).symm.trans
                  (MLPoly.mul_comm_equiv _ (litPoly litNeg))
          exact hmul_prev.trans (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hprev_eq)
        let S_prev := holePrefixSum n j (k + 1)
        have hpairs_eq : (saCombPoly (((List.finRange (n + 1)).filter (fun i => decide (i.val ≤ k + 1))).map fun i =>
            ⟨1, JuntaTerm.ofLit ⟨phpVar n i j, true⟩,
              phpInjectivityClause n i iNew j⟩) []).Equiv
            ((S_prev.mul (MLPoly.var vNew)).neg) := by
          dsimp only [S_prev, holePrefixSum]
          generalize ((List.finRange (n + 1)).filter (fun i => decide (i.val ≤ k + 1))) = is
          induction is with
          | nil =>
              intro m
              rw [List.map_nil, List.foldr_nil]
              dsimp only [saCombPoly, List.foldr_nil]
              rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_neg]
              dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
              simp only [List.flatMap_nil, intSum_nil, Int.neg_zero]
          | cons i rest ihr =>
              have hcons_map : (i :: rest).map (fun x => (⟨1, JuntaTerm.ofLit ⟨phpVar n x j, true⟩,
                  phpInjectivityClause n x iNew j⟩ : SAAxiomTerm ((n + 1) * n))) =
                  [⟨1, JuntaTerm.ofLit ⟨phpVar n i j, true⟩, phpInjectivityClause n i iNew j⟩] ++
                  rest.map (fun x => ⟨1, JuntaTerm.ofLit ⟨phpVar n x j, true⟩, phpInjectivityClause n x iNew j⟩) := rfl
              rw [hcons_map]
              refine (saCombPoly_axOnly_append _ _).trans ?_
              have h1 :
                  (saCombPoly [⟨1, JuntaTerm.ofLit ⟨phpVar n i j, true⟩, phpInjectivityClause n i iNew j⟩] []).Equiv
                  (((MLPoly.var (phpVar n i j)).mul (MLPoly.var vNew)).neg) := by
                have hp : (((JuntaTerm.ofLit ⟨phpVar n i j, true⟩).toMLPoly.mul
                    (clausePoly (phpInjectivityClause n i iNew j)))).Equiv
                    (((MLPoly.var (phpVar n i j)).mul (MLPoly.var vNew)).neg) :=
                  (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv _) (MLPoly.Equiv.refl _)).trans
                    (posVar_mul_phpInjectivity_equiv i iNew j)
                intro m
                dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil]
                rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_add,
                  MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul]
                exact hp m
              have hmul_sum : (((MLPoly.var (phpVar n i j)).add
                  (rest.foldr (fun x acc => (MLPoly.var (phpVar n x j)).add acc) (MLPoly.zero _))).mul
                  (MLPoly.var vNew)).Equiv
                  (((MLPoly.var (phpVar n i j)).mul (MLPoly.var vNew)).add
                    ((rest.foldr (fun x acc => (MLPoly.var (phpVar n x j)).add acc) (MLPoly.zero _)).mul
                      (MLPoly.var vNew))) := by
                refine (MLPoly.mul_comm_equiv _ _).trans ?_
                refine (MLPoly.mul_add_equiv _ _ _).trans ?_
                exact MLPoly.equiv_add (MLPoly.mul_comm_equiv _ _) (MLPoly.mul_comm_equiv _ _)
              refine (MLPoly.equiv_add h1 ihr).trans ?_
              intro m
              have hms_m := hmul_sum m
              simp only [List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_neg] at hms_m ⊢
              linarith
        refine (MLPoly.equiv_add hlift_eq hpairs_eq).trans ?_
        have hexpand : ((litPoly litNeg).mul (holePrefixPoly n j (k + 1))).Equiv
            ((holePrefixPoly n j (k + 1)).add (((holePrefixPoly n j (k + 1)).mul (MLPoly.var vNew)).neg)) := by
          refine (MLPoly.equiv_mul (litPoly_false_equiv vNew) (MLPoly.Equiv.refl _)).trans ?_
          refine (MLPoly.mul_comm_equiv _ _).trans ?_
          refine (MLPoly.mul_add_equiv (holePrefixPoly n j (k + 1)) (MLPoly.one _) (MLPoly.var vNew).neg).trans ?_
          refine MLPoly.equiv_add (MLPoly.mul_one_equiv _) ?_
          intro m
          have hsc := (MLPoly.scale_mul_equiv (-1) (MLPoly.var vNew) (holePrefixPoly n j (k + 1))).symm m
          have hc1 := MLPoly.mul_comm_equiv (holePrefixPoly n j (k + 1)) ((MLPoly.var vNew).scale (-1)) m
          have hc2 := MLPoly.mul_comm_equiv (MLPoly.var vNew) (holePrefixPoly n j (k + 1)) m
          dsimp only [MLPoly.neg] at *
          rw [MLPoly.coeff_scale] at hsc ⊢
          linarith
        have hmul_hp : ((holePrefixPoly n j (k + 1)).mul (MLPoly.var vNew)).Equiv
            ((MLPoly.var vNew).add ((S_prev.mul (MLPoly.var vNew)).neg)) := by
          dsimp only [holePrefixPoly]
          refine (MLPoly.mul_comm_equiv _ _).trans ?_
          refine (MLPoly.mul_add_equiv (MLPoly.var vNew) (MLPoly.one _) S_prev.neg).trans ?_
          have h1 := (MLPoly.mul_comm_equiv (MLPoly.var vNew) (MLPoly.one _)).trans (MLPoly.one_mul_equiv _)
          have h2 : ((MLPoly.var vNew).mul S_prev.neg).Equiv ((S_prev.mul (MLPoly.var vNew)).neg) := by
            intro m
            have hsc := (MLPoly.scale_mul_equiv (-1) S_prev (MLPoly.var vNew)).symm m
            have hc1 := MLPoly.mul_comm_equiv (MLPoly.var vNew) (S_prev.scale (-1)) m
            dsimp only [MLPoly.neg] at *
            rw [MLPoly.coeff_scale] at hsc ⊢
            linarith
          exact MLPoly.equiv_add h1 h2
        have hS_step : (holePrefixSum n j (k + 2)).Equiv (S_prev.add (MLPoly.var vNew)) :=
          holePrefixSum_succ_equiv j (by omega)
        intro m
        have hex_m := hexpand m
        have hmhp_m := hmul_hp m
        have hSs_m := hS_step m
        simp only [MLPoly.coeff_add, MLPoly.coeff_neg] at hex_m hmhp_m hSs_m ⊢
        rw [hmhp_m] at hex_m
        dsimp only [holePrefixPoly, S_prev] at hex_m ⊢
        simp only [MLPoly.coeff_add, MLPoly.coeff_neg] at hex_m ⊢
        rw [hSs_m]
        linarith

/-- **Matching Constructive Degree-`n` Sherali–Adams Refutation of `PHP_n`
(`php_sherali_adams_exact_degree`, `[propext, Quot.sound]`):**
Every `phpCNF n` admits an explicit integer-coefficient (`denom = 1`) Sherali–Adams refutation
of `SA`-degree **exactly `n`**, proving that the Dantchev–Martin–Rhodes lower bound `n ≤ π.degree`
is tight for every `n : Nat`. -/
theorem php_sherali_adams_exact_degree (n : Nat) :
    (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
    ∃ π : SAProof (phpCNF n), π.degree = n ∧ π.denom = 1 := by
  refine ⟨php_sherali_adams_degree_lower_bound n, ?_⟩
  cases n with
  | zero =>
      let π₀ : SAProof (phpCNF 0) :=
        { denom := 1
          denom_pos := Nat.zero_lt_one
          axiomTerms := [⟨1, JuntaTerm.one 0, []⟩]
          juntaTerms := []
          clauses_valid := by
            have hmem : ([] : Clause 0) ∈ phpCNF 0 := phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
            simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hmem]
          refutes := by
            refine (MLPoly.equivBool_eq_true_iff _ _).mpr fun m => ?_
            dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil, clausePoly]
            rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_add,
              MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul,
              JuntaTerm.toMLPoly_one, MLPoly.one_mul_equiv _ m, MLPoly.compress_equiv]
            simp only [List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, Int.zero_add] }
      have hdeg0 : π₀.degree ≤ 0 := by
        dsimp only [SAProof.degree, π₀]
        rw [saCombDegree_le_iff]
        exact ⟨fun t ht => by obtain rfl := List.mem_singleton.mp ht; rfl,
          fun _ hh => nomatch hh⟩
      exact ⟨π₀, Nat.eq_zero_of_le_zero hdeg0, rfl⟩
  | succ n' =>
      let N := (n' + 1 + 1) * (n' + 1)
      let holeTerms := (List.finRange (n' + 1)).flatMap fun j =>
        buildHoleAtMostOneSA (n' + 1) j (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)
      let totTerms : List (SAAxiomTerm N) := (List.finRange (n' + 2)).map fun i =>
        ⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) i⟩
      have hvalid : (holeTerms ++ totTerms).all (fun t => decide (t.clause ∈ phpCNF (n' + 1))) = true := by
        refine List.all_eq_true.mpr fun t ht => decide_eq_true ?_
        rcases List.mem_append.mp ht with hh | htot
        · obtain ⟨j, _, hj_mem⟩ := List.mem_flatMap.mp hh
          exact ((buildHoleAtMostOneSA_spec (n' + 1) j (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)).1 t hj_mem).1
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          exact phpTotalityClause_mem_phpCNF (n' + 1) i
      have hrefutes : (saCombPoly (holeTerms ++ totTerms) []).Equiv (MLPoly.const N (-1)) := by
        intro m
        rw [saCombPoly_axOnly_append holeTerms totTerms m, MLPoly.coeff_add, MLPoly.coeff_const]
        have hhole_coeff : (saCombPoly holeTerms []).coeff m =
            (if Monomial.one N = m then ((n' + 1 : Nat) : Int) else 0) -
            intSum (List.finRange (n' + 1)) (fun j =>
              intSum (List.finRange (n' + 2)) (fun i =>
                (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) := by
          dsimp only [holeTerms]
          suffices hgen : ∀ (js : List (Fin (n' + 1))),
              (saCombPoly (js.flatMap fun j =>
                buildHoleAtMostOneSA (n' + 1) j (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)) []).coeff m =
              intSum js (fun _ => if Monomial.one N = m then (1 : Int) else 0) -
              intSum js (fun j =>
                intSum (List.finRange (n' + 2)) (fun i =>
                  (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) by
            rw [hgen (List.finRange (n' + 1)), intSum_const, List.length_finRange]
            split_ifs <;> simp only [Int.mul_one, Int.mul_zero]
          intro js
          induction js with
          | nil =>
              rw [List.flatMap_nil]
              dsimp only [saCombPoly, List.foldr_nil]
              rw [MLPoly.coeff_add, MLPoly.coeff_zero, intSum_nil, intSum_nil]
              rfl
          | cons j jrest ih =>
              rw [List.flatMap_cons, saCombPoly_axOnly_append _ _ m, MLPoly.coeff_add, ih,
                intSum_cons, intSum_cons]
              have hsp := (buildHoleAtMostOneSA_spec (n' + 1) j (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)).2 m
              rw [hsp]
              dsimp only [holePrefixPoly]
              rw [MLPoly.coeff_add, MLPoly.coeff_one, MLPoly.coeff_neg, holePrefixSum_coeff]
              have hall_le : intSum (List.finRange (n' + 2)) (fun i =>
                    if i.val ≤ n' + 1 then (MLPoly.var (phpVar (n' + 1) i j)).coeff m else 0) =
                  intSum (List.finRange (n' + 2)) (fun i =>
                    (MLPoly.var (phpVar (n' + 1) i j)).coeff m) :=
                intSum_congr fun i _ => by
                  have hle : i.val ≤ n' + 1 := Nat.lt_succ_iff.mp i.isLt
                  simp only [hle, ↓reduceIte]
              rw [hall_le]
              dsimp only [N]
              split_ifs <;> omega
        have htot_coeff : (saCombPoly totTerms []).coeff m =
            intSum (List.finRange (n' + 2)) (fun i =>
              intSum (List.finRange (n' + 1)) (fun j =>
                (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) -
            (if Monomial.one N = m then ((n' + 2 : Nat) : Int) else 0) := by
          dsimp only [totTerms]
          suffices hgen : ∀ (is : List (Fin (n' + 2))),
              (saCombPoly (is.map fun i => ⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) i⟩) []).coeff m =
              intSum is (fun i =>
                intSum (List.finRange (n' + 1)) (fun j =>
                  (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) -
              intSum is (fun _ => if Monomial.one N = m then (1 : Int) else 0) by
            rw [hgen (List.finRange (n' + 2)), intSum_const, List.length_finRange]
            split_ifs <;> simp only [Int.mul_one, Int.mul_zero]
          intro is
          induction is with
          | nil =>
              rw [List.map_nil]
              dsimp only [saCombPoly, List.foldr_nil]
              rw [MLPoly.coeff_add, MLPoly.coeff_zero, intSum_nil, intSum_nil]
              rfl
          | cons i irest ih =>
              have hcons :
                  (i :: irest).map (fun x => (⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) x⟩ : SAAxiomTerm N)) =
                  [⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) i⟩] ++
                  irest.map (fun x => ⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) x⟩) := rfl
              rw [hcons, saCombPoly_axOnly_append _ _ m, MLPoly.coeff_add, ih, intSum_cons, intSum_cons]
              have hsingle : (saCombPoly [⟨1, JuntaTerm.one N, phpTotalityClause (n' + 1) i⟩] []).coeff m =
                  intSum (List.finRange (n' + 1)) (fun j => (MLPoly.var (phpVar (n' + 1) i j)).coeff m) -
                  (if Monomial.one N = m then 1 else 0) := by
                dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil, clausePoly, phpTotalityClause]
                rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_add,
                  MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul,
                  JuntaTerm.toMLPoly_one, MLPoly.one_mul_equiv _ m, MLPoly.compress_equiv,
                  MLPoly.coeff_add, MLPoly.coeff_const]
                have hfold_j : ∀ (js : List (Fin (n' + 1))),
                    ((js.map (fun j => (⟨phpVar (n' + 1) i j, true⟩ : Lit N))).foldr
                      (fun l acc => (litPoly l).add acc) (MLPoly.zero N)).coeff m =
                    intSum js (fun j => (MLPoly.var (phpVar (n' + 1) i j)).coeff m) := by
                  intro js
                  induction js with
                  | nil => rw [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, intSum_nil]
                  | cons j js' ihj =>
                      rw [List.map_cons, List.foldr_cons, MLPoly.coeff_add, intSum_cons, ihj]
                      rfl
                rw [hfold_j]
                dsimp only [N]
                split_ifs <;> omega
              rw [hsingle]
              omega
        have hdouble : intSum (List.finRange (n' + 1)) (fun j =>
              intSum (List.finRange (n' + 2)) (fun i =>
                (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) =
            intSum (List.finRange (n' + 2)) (fun i =>
              intSum (List.finRange (n' + 1)) (fun j =>
                (MLPoly.var (phpVar (n' + 1) i j)).coeff m)) :=
          intSum_comm _ _ _
        rw [hhole_coeff, htot_coeff, hdouble]
        split_ifs <;> omega
      let π : SAProof (phpCNF (n' + 1)) :=
        { denom := 1
          denom_pos := Nat.zero_lt_one
          axiomTerms := holeTerms ++ totTerms
          juntaTerms := []
          clauses_valid := hvalid
          refutes := (MLPoly.equivBool_eq_true_iff _ _).mpr hrefutes }
      have hdeg_le : π.degree ≤ n' + 1 := by
        dsimp only [SAProof.degree, π]
        rw [saCombDegree_le_iff]
        refine ⟨fun t ht => ?_, fun _ hh => nomatch hh⟩
        rcases List.mem_append.mp ht with hh | htot
        · obtain ⟨j, _, hj_mem⟩ := List.mem_flatMap.mp hh
          exact ((buildHoleAtMostOneSA_spec (n' + 1) j (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)).1 t hj_mem).2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          dsimp only
          rw [JuntaTerm.deg_one]
          have hax : clauseAxDeg (phpTotalityClause (n' + 1) i) ≤ 1 := by
            dsimp only [clauseAxDeg]; split_ifs <;> omega
          omega
      have hdeg_ge := php_sherali_adams_degree_lower_bound (n' + 1) π
      exact ⟨π, Nat.le_antisymm hdeg_le hdeg_ge, rfl⟩

/-! ## Section 3: Tree-Like Sherali–Adams (`TreeSAProof`) & `2 ^ (n - 1)` Exponential Lower Bound on `PHP_n` -/

/-- Conical degree-`1` LP infeasibility certificate data at a leaf of a tree-like
Sherali–Adams / LP branch-and-bound refutation (`TreeSATree N`). -/
structure LPLeafData (N : Nat) where
  denom : Nat
  clauseTerms : List (Nat × Clause N)
  boxTerms : List (Nat × Lit N)
  fixTerms : List (Nat × Lit N)
  deriving DecidableEq, Repr

/-- Multilinear polynomial formed by a conical leaf combination `cert : LPLeafData N`. -/
def LPLeafData.poly {N : Nat} (cert : LPLeafData N) : MLPoly N :=
  ((cert.clauseTerms.foldr
      (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)).add
    (cert.boxTerms.foldr
      (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N))).add
    (cert.fixTerms.foldr
      (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N))

/-- Computable Boolean validity check that `cert` refutes `cnf` under partial assignment `ρ`
by deriving `-cert.denom < 0`. -/
def LPLeafData.isValid {N : Nat} (cnf : CNF N) (ρ : PartialAssign N) (cert : LPLeafData N) : Bool :=
  decide (0 < cert.denom) &&
  cert.clauseTerms.all (fun kc => decide (kc.2 ∈ cnf)) &&
  cert.fixTerms.all (fun fl => fl.2.falsifiedBy ρ) &&
  cert.poly.equivBool (MLPoly.const N (-(cert.denom : Int)))

/-- Tree-like Sherali–Adams (`SA^*` / LP branch-and-bound) decision tree over `N` variables:
internal nodes branch on `x_v = 0` vs `x_v = 1`, and leaves carry degree-`1` conical LP
infeasibility certificates `LPLeafData N`. -/
inductive TreeSATree (N : Nat) where
  | leaf (cert : LPLeafData N)
  | branch (v : Fin N) (onFalse onTrue : TreeSATree N)
  deriving DecidableEq, Repr

/-- Number of LP-refuted leaves in `t : TreeSATree N`. -/
def TreeSATree.leaves {N : Nat} : TreeSATree N → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- Total number of nodes (leaves and decision branches) in `t : TreeSATree N`. -/
def TreeSATree.size {N : Nat} : TreeSATree N → Nat
  | .leaf _ => 1
  | .branch _ l r => 1 + l.size + r.size

/-- Branching depth of `t : TreeSATree N`. -/
def TreeSATree.depth {N : Nat} : TreeSATree N → Nat
  | .leaf _ => 0
  | .branch _ l r => max l.depth r.depth + 1

/-- Every `TreeSATree` has at least `1` leaf. -/
theorem TreeSATree.one_le_leaves {N : Nat} (t : TreeSATree N) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ _ _ ihL _ => simp only [TreeSATree.leaves]; omega

/-- Leaf count of `TreeSATree` never exceeds total node `size`. -/
theorem TreeSATree.leaves_le_size {N : Nat} (t : TreeSATree N) : t.leaves ≤ t.size := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ _ _ ihL ihR => simp only [TreeSATree.leaves, TreeSATree.size]; omega

/-- Validity checker for `t : TreeSATree N` refuting `cnf` under partial assignment `ρ`. -/
def TreeSATree.isValid {N : Nat} (cnf : CNF N) (ρ : PartialAssign N) : TreeSATree N → Bool
  | .leaf cert => cert.isValid cnf ρ
  | .branch v l r =>
      (ρ v).isNone && l.isValid cnf (assignSet ρ v false) && r.isValid cnf (assignSet ρ v true)

/-- Bundled valid Tree-Like Sherali–Adams (`SA^*` / LP branch-and-bound) refutation of `cnf`. -/
structure TreeSAProof {N : Nat} (cnf : CNF N) where
  tree : TreeSATree N
  valid : tree.isValid cnf (emptyAssign N) = true

/-- Number of leaves in `T : TreeSAProof cnf`. -/
def TreeSAProof.leaves {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) : Nat := T.tree.leaves

/-- Total node size of `T : TreeSAProof cnf`. -/
def TreeSAProof.size {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) : Nat := T.tree.size

/-- Branching depth of `T : TreeSAProof cnf`. -/
def TreeSAProof.depth {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) : Nat := T.tree.depth

private theorem treeSA_sound_partial {N : Nat} {cnf : CNF N} {ρ : PartialAssign N} {t : TreeSATree N}
    (hv : t.isValid cnf ρ = true) (a : Assignment N)
    (hagree : ∀ v b, ρ v = some b → a v = b) : CNF.eval cnf a = false := by
  induction t generalizing ρ with
  | leaf cert =>
      cases hcnf : CNF.eval cnf a with
      | false => rfl
      | true =>
          exfalso
          dsimp only [TreeSATree.isValid, LPLeafData.isValid] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨hd_pos, hcl_all⟩, hfix_all⟩, heqb⟩ := hv
          have href := (MLPoly.equivBool_eq_true_iff _ _).mp heqb
          have heval := MLPoly.eval_eq_of_equiv href a
          dsimp only [LPLeafData.poly] at heval
          rw [MLPoly.eval_add, MLPoly.eval_add, MLPoly.eval_const] at heval
          have h1 : 0 ≤ (cert.clauseTerms.foldr
              (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)).eval a := by
            suffices hg : ∀ (ts : List (Nat × Clause N)),
                (∀ kc ∈ ts, decide (kc.2 ∈ cnf) = true) →
                0 ≤ (ts.foldr (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc)
                  (MLPoly.zero N)).eval a from
              hg cert.clauseTerms (List.all_eq_true.mp hcl_all)
            intro ts hvc
            induction ts with
            | nil => exact Int.le_refl 0
            | cons kc rest ih =>
                rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale]
                have hc : kc.2 ∈ cnf := of_decide_eq_true (hvc kc List.mem_cons_self)
                have hsat := (CNF.eval_eq_true_iff cnf a).mp hcnf kc.2 hc
                exact Int.add_nonneg
                  (Int.mul_nonneg (Int.natCast_nonneg _) (clausePoly_eval_nonneg kc.2 a hsat))
                  (ih fun x hx => hvc x (List.mem_cons_of_mem _ hx))
          have h2 : 0 ≤ (cert.boxTerms.foldr
              (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N)).eval a := by
            induction cert.boxTerms with
            | nil => exact Int.le_refl 0
            | cons kl rest ih =>
                rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, litPoly_eval]
                have hlit : (0 : Int) ≤ if kl.2.eval a then 1 else 0 := by
                  cases kl.2.eval a <;> omega
                exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hlit) ih
          have h3 : 0 ≤ (cert.fixTerms.foldr
              (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N)).eval a := by
            suffices hg : ∀ (fs : List (Nat × Lit N)),
                (∀ fl ∈ fs, fl.2.falsifiedBy ρ = true) →
                0 ≤ (fs.foldr (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc)
                  (MLPoly.zero N)).eval a from
              hg cert.fixTerms (List.all_eq_true.mp hfix_all)
            intro fs hvf
            induction fs with
            | nil => exact Int.le_refl 0
            | cons fl rest ih =>
                rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale]
                dsimp only [MLPoly.neg]
                rw [MLPoly.eval_scale, litPoly_eval]
                have hfal : ρ fl.2.var = some (!fl.2.sign) :=
                  beq_iff_eq.mp (hvf fl List.mem_cons_self)
                have ha_v : a fl.2.var = !fl.2.sign := hagree fl.2.var (!fl.2.sign) hfal
                have hev_f : fl.2.eval a = false := by
                  dsimp only [Lit.eval]; rw [ha_v]
                  cases fl.2.sign <;> rfl
                rw [hev_f]
                simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
                exact ih fun x hx => hvf x (List.mem_cons_of_mem _ hx)
          omega
  | branch v l r ihL ihR =>
      simp only [TreeSATree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
      have hset : ∀ {b : Bool}, a v = b → ∀ u b', assignSet ρ v b u = some b' → a u = b' := by
        intro b hvb u b' hub
        by_cases hu : u = v
        · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; rw [hvb, hub]
        · rw [assignSet_ne ρ hu] at hub; exact hagree u b' hub
      cases hav : a v
      · exact ihL hlv (hset hav)
      · exact ihR hrv (hset hav)

/-- **Unconditional Soundness of Tree-Like Sherali–Adams (`treeSA_sound`, `[propext, Quot.sound]`):**
Every `TreeSAProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem treeSA_sound {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) : CNF.Unsatisfiable cnf :=
  fun a => treeSA_sound_partial T.valid a (fun _ _ h => nomatch h)

/-- Word-level `unSatWord` soundness of `TreeSAProof` (`[propext, Quot.sound]`). -/
theorem treeSA_sound_unSatWord {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) :
    unSatWord (encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (treeSA_sound T)

/-! ### Leaf-Preserving Embedding of `DPLLRefutation` & `TreeResProof` into `TreeSAProof` -/

/-- Canonical degree-`1` LP leaf certificate refuting a clause `c` falsified by `ρ`. -/
def clauseLeafCert {N : Nat} (c : Clause N) : LPLeafData N where
  denom := 1
  clauseTerms := [(1, c)]
  boxTerms := []
  fixTerms := c.map (fun l => (1, l))

private theorem clauseLeafCert_valid {N : Nat} {cnf : CNF N} {ρ : PartialAssign N} {c : Clause N}
    (hc : c ∈ cnf) (hf : c.falsifiedBy ρ = true) :
    (clauseLeafCert c).isValid cnf ρ = true := by
  have hfix : (c.map (fun l => ((1 : Nat), l))).all (fun fl => fl.2.falsifiedBy ρ) = true := by
    refine List.all_eq_true.mpr fun fl hfl => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hfl
    exact List.all_eq_true.mp hf l hl
  have href : (clauseLeafCert c).poly.Equiv (MLPoly.const N (-((clauseLeafCert c).denom : Int))) := by
    intro m
    dsimp only [clauseLeafCert, LPLeafData.poly, List.foldr_cons, List.foldr_nil, clausePoly]
    rw [MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero,
      Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul,
      MLPoly.compress_equiv, MLPoly.coeff_add]
    have hcancel : ∀ (ls : Clause N),
        (ls.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero N)).coeff m +
        ((ls.map (fun l => ((1 : Nat), l))).foldr
          (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N)).coeff m = 0 := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l rest ih =>
          rw [List.map_cons, List.foldr_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_add,
            MLPoly.coeff_scale, MLPoly.coeff_neg, Int.ofNat_one, Int.one_mul]
          dsimp only
          have := ih
          omega
    have hc_m := hcancel c
    omega
  dsimp only [LPLeafData.isValid]
  rw [(MLPoly.equivBool_eq_true_iff _ _).mpr href]
  dsimp only [clauseLeafCert]
  simp only [Nat.zero_lt_one, decide_true, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true hc, hfix]

/-- Translate any `DPLLTree N` node-for-node into a `TreeSATree N`. -/
def dpllToTreeSA {N : Nat} : DPLLTree N → TreeSATree N
  | .falsified c => .leaf (clauseLeafCert c)
  | .branch v l r => .branch v (dpllToTreeSA l) (dpllToTreeSA r)

private theorem dpllToTreeSA_leaves {N : Nat} (d : DPLLTree N) :
    (dpllToTreeSA d).leaves = d.leaves := by
  induction d with
  | falsified _ => rfl
  | branch _ _ _ ihL ihR => simp only [dpllToTreeSA, TreeSATree.leaves, DPLLTree.leaves, ihL, ihR]

private theorem dpllToTreeSA_size {N : Nat} (d : DPLLTree N) :
    (dpllToTreeSA d).size = d.size := by
  induction d with
  | falsified _ => rfl
  | branch _ _ _ ihL ihR => simp only [dpllToTreeSA, TreeSATree.size, DPLLTree.size, ihL, ihR]

private theorem dpllToTreeSA_valid {N : Nat} {cnf : CNF N} (d : DPLLTree N) (ρ : PartialAssign N)
    (hv : d.isValid cnf ρ = true) : (dpllToTreeSA d).isValid cnf ρ = true := by
  induction d generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact clauseLeafCert_valid hv.1 hv.2
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, TreeSATree.isValid, dpllToTreeSA, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨hv.1.1, ihL _ hv.1.2⟩, ihR _ hv.2⟩

/-- Embed any `DPLLRefutation cnf` leaf-for-leaf into `TreeSAProof cnf`. -/
def dpll_to_treeSA {N : Nat} {cnf : CNF N} (d : DPLLRefutation cnf) : TreeSAProof cnf where
  tree := dpllToTreeSA d.tree
  valid := dpllToTreeSA_valid d.tree (emptyAssign N) d.valid

/-- `dpll_to_treeSA` preserves leaf count and node size identically. -/
theorem dpll_to_treeSA_leaves_and_size {N : Nat} {cnf : CNF N} (d : DPLLRefutation cnf) :
    (dpll_to_treeSA d).leaves = d.tree.leaves ∧ (dpll_to_treeSA d).size = d.tree.size :=
  ⟨dpllToTreeSA_leaves d.tree, dpllToTreeSA_size d.tree⟩

/-- Embed any `TreeResProof cnf` into `TreeSAProof cnf` with at most `p.tree.leaves` leaves. -/
def treeRes_to_treeSA {N : Nat} {cnf : CNF N} (p : TreeResProof cnf) : TreeSAProof cnf :=
  dpll_to_treeSA p.toDPLL

/-- `treeRes_to_treeSA p` has at most `p.tree.leaves` (and `≤ p.tree.size`) leaves. -/
theorem treeRes_to_treeSA_leaves_le {N : Nat} {cnf : CNF N} (p : TreeResProof cnf) :
    (treeRes_to_treeSA p).leaves ≤ p.tree.leaves ∧ (treeRes_to_treeSA p).leaves ≤ p.tree.size := by
  have h1 : (treeRes_to_treeSA p).leaves = p.toDPLL.tree.leaves :=
    (dpll_to_treeSA_leaves_and_size p.toDPLL).1
  have h2 := treeResToDPLL_leaves_le p.tree (emptyAssign N)
  rw [h1]
  exact ⟨h2, Nat.le_trans h2 p.tree.leaves_le_size⟩

/-! ### Explicit Compilation of `TreeSAProof` into Static `SAProof` (`treeSA_to_sa`) -/

private def compileTreeSAAux {N : Nat} :
    TreeSATree N → List (Lit N) → Nat × List (SAAxiomTerm N) × List (SAJuntaTerm N)
  | .leaf cert, pathLits =>
      let J : JuntaTerm N := ⟨pathLits⟩
      (cert.denom,
       cert.clauseTerms.map (fun kc => ⟨kc.1, J, kc.2⟩),
       cert.boxTerms.map (fun kl => ⟨kl.1, (JuntaTerm.ofLit kl.2).mul J⟩))
  | .branch v l r, pathLits =>
      let (DL, axL, juL) := compileTreeSAAux l (⟨v, false⟩ :: pathLits)
      let (DR, axR, juR) := compileTreeSAAux r (⟨v, true⟩ :: pathLits)
      (DL * DR,
       axL.map (fun t => { t with coeff := DR * t.coeff }) ++
         axR.map (fun t => { t with coeff := DL * t.coeff }),
       juL.map (fun h => { h with coeff := DR * h.coeff }) ++
         juR.map (fun h => { h with coeff := DL * h.coeff }))

private theorem saCombPoly_append_both {N : Nat}
    (ax₁ ax₂ : List (SAAxiomTerm N)) (ju₁ ju₂ : List (SAJuntaTerm N)) :
    (saCombPoly (ax₁ ++ ax₂) (ju₁ ++ ju₂)).Equiv
      ((saCombPoly ax₁ ju₁).add (saCombPoly ax₂ ju₂)) := by
  intro m
  dsimp only [saCombPoly]
  rw [MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add]
  have hax : ((ax₁ ++ ax₂).foldr
      (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
      (MLPoly.zero N)).coeff m =
      (ax₁.foldr (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
        (MLPoly.zero N)).coeff m +
      (ax₂.foldr (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
        (MLPoly.zero N)).coeff m := by
    induction ax₁ with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons t rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih, Int.add_assoc]
  have hju : ((ju₁ ++ ju₂).foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero N)).coeff m =
      (ju₁.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero N)).coeff m +
      (ju₂.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero N)).coeff m := by
    induction ju₁ with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons h rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih, Int.add_assoc]
  rw [hax, hju]
  omega

private theorem saCombPoly_scale_both {N : Nat} (k : Nat)
    (ax : List (SAAxiomTerm N)) (ju : List (SAJuntaTerm N)) :
    (saCombPoly (ax.map fun t => { t with coeff := k * t.coeff })
      (ju.map fun h => { h with coeff := k * h.coeff })).Equiv
      ((saCombPoly ax ju).scale k) := by
  intro m
  dsimp only [saCombPoly]
  rw [MLPoly.coeff_add, MLPoly.coeff_scale, MLPoly.coeff_add, Int.mul_add]
  congr 1
  · induction ax with
    | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.mul_zero]
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
          ih, Int.mul_add, Nat.cast_mul, Int.mul_assoc]
  · induction ju with
    | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.mul_zero]
    | cons h rest ih =>
        simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
          ih, Int.mul_add, Nat.cast_mul, Int.mul_assoc]

private theorem compileTreeSAAux_spec {N : Nat} {cnf : CNF N} (t : TreeSATree N)
    (ρ : PartialAssign N) (pathLits : List (Lit N))
    (hpath : ∀ v b, ρ v = some b → (⟨v, b⟩ : Lit N) ∈ pathLits)
    (hv : t.isValid cnf ρ = true) :
    let out := compileTreeSAAux t pathLits
    0 < out.1 ∧
    (∀ x ∈ out.2.1, x.clause ∈ cnf ∧ x.junta.deg + clauseAxDeg x.clause ≤ pathLits.length + t.depth + 1) ∧
    (∀ y ∈ out.2.2, y.junta.deg ≤ pathLits.length + t.depth + 1) ∧
    (saCombPoly out.2.1 out.2.2).Equiv
      ((JuntaTerm.mk pathLits).toMLPoly.scale (-(out.1 : Int))) := by
  induction t generalizing ρ pathLits with
  | leaf cert =>
      dsimp only [TreeSATree.isValid, LPLeafData.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨hd_pos, hcl_all⟩, hfix_all⟩, heqb⟩ := hv
      have href := (MLPoly.equivBool_eq_true_iff _ _).mp heqb
      dsimp only [compileTreeSAAux, TreeSATree.depth]
      let J : JuntaTerm N := ⟨pathLits⟩
      have hJdeg : (⟨pathLits⟩ : JuntaTerm N).deg ≤ pathLits.length := length_dedupLits_le pathLits
      refine ⟨hd_pos, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨kc, hkc, rfl⟩ := List.mem_map.mp hx
        have hc_in : kc.2 ∈ cnf := of_decide_eq_true (List.all_eq_true.mp hcl_all kc hkc)
        have hax_le : clauseAxDeg kc.2 ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
        dsimp only
        exact ⟨hc_in, by omega⟩
      · intro y hy
        obtain ⟨kl, _, rfl⟩ := List.mem_map.mp hy
        dsimp only
        have hdm := JuntaTerm.deg_mul_le (JuntaTerm.ofLit kl.2) ⟨pathLits⟩
        rw [JuntaTerm.deg_ofLit] at hdm
        omega
      · have hax_eq : ((cert.clauseTerms.map fun kc => (⟨kc.1, J, kc.2⟩ : SAAxiomTerm N)).foldr
            (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
            (MLPoly.zero N)).Equiv
            (J.toMLPoly.mul (cert.clauseTerms.foldr
              (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N))) := by
          induction cert.clauseTerms with
          | nil =>
              intro m
              rw [List.map_nil, List.foldr_nil, List.foldr_nil]
              dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
              have hm0 : (List.flatMap (fun mc₁ =>
                  List.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)) ([] : List (Monomial N × Int)))
                  J.toMLPoly.terms) = [] := by
                induction J.toMLPoly.terms with
                | nil => rfl
                | cons _ _ ihr => exact ihr
              rw [hm0]
          | cons kc rest ih =>
              rw [List.map_cons, List.foldr_cons, List.foldr_cons]
              refine (MLPoly.equiv_add ?_ ih).trans (MLPoly.mul_add_equiv J.toMLPoly _ _).symm
              intro m
              have h1 := MLPoly.scale_mul_equiv kc.1 (clausePoly kc.2) J.toMLPoly m
              have h2 := MLPoly.mul_comm_equiv J.toMLPoly ((clausePoly kc.2).scale kc.1) m
              have h3 := MLPoly.mul_comm_equiv (clausePoly kc.2) J.toMLPoly m
              dsimp only
              rw [MLPoly.coeff_scale, h2, h1, MLPoly.coeff_scale, h3]
        have hju_eq : ((cert.boxTerms.map fun kl => (⟨kl.1, (JuntaTerm.ofLit kl.2).mul J⟩ : SAJuntaTerm N)).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero N)).Equiv
            (J.toMLPoly.mul (cert.boxTerms.foldr
              (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N))) := by
          induction cert.boxTerms with
          | nil =>
              intro m
              rw [List.map_nil, List.foldr_nil, List.foldr_nil]
              dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
              have hm0 : (List.flatMap (fun mc₁ =>
                  List.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)) ([] : List (Monomial N × Int)))
                  J.toMLPoly.terms) = [] := by
                induction J.toMLPoly.terms with
                | nil => rfl
                | cons _ _ ihr => exact ihr
              rw [hm0]
          | cons kl rest ih =>
              rw [List.map_cons, List.foldr_cons, List.foldr_cons]
              refine (MLPoly.equiv_add ?_ ih).trans (MLPoly.mul_add_equiv J.toMLPoly _ _).symm
              have hj : (((JuntaTerm.ofLit kl.2).mul J).toMLPoly).Equiv (J.toMLPoly.mul (litPoly kl.2)) :=
                (JuntaTerm.toMLPoly_mul_equiv _ _).trans
                  ((MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv kl.2) (MLPoly.Equiv.refl _)).trans
                    (MLPoly.mul_comm_equiv _ _))
              refine (MLPoly.equiv_scale kl.1 hj).trans ?_
              intro m
              have h1 := MLPoly.scale_mul_equiv kl.1 (litPoly kl.2) J.toMLPoly m
              have h2 := MLPoly.mul_comm_equiv J.toMLPoly ((litPoly kl.2).scale kl.1) m
              have h3 := MLPoly.mul_comm_equiv (litPoly kl.2) J.toMLPoly m
              rw [MLPoly.coeff_scale, h2, h1, MLPoly.coeff_scale, h3]
        have hfix_zero : (J.toMLPoly.mul (cert.fixTerms.foldr
            (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N))).Equiv
            (MLPoly.zero N) := by
          suffices hg : ∀ (fs : List (Nat × Lit N)),
              (∀ fl ∈ fs, fl.2.falsifiedBy ρ = true) →
              (J.toMLPoly.mul (fs.foldr
                (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N))).Equiv
              (MLPoly.zero N) from
            hg cert.fixTerms (List.all_eq_true.mp hfix_all)
          intro fs hvf
          induction fs with
          | nil =>
              intro m
              rw [List.foldr_nil]
              dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
              have hm0 : (List.flatMap (fun mc₁ =>
                  List.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)) ([] : List (Monomial N × Int)))
                  J.toMLPoly.terms) = [] := by
                induction J.toMLPoly.terms with
                | nil => rfl
                | cons _ _ ihr => exact ihr
              rw [hm0]
          | cons fl rest ih =>
              rw [List.foldr_cons]
              refine (MLPoly.mul_add_equiv J.toMLPoly _ _).trans ?_
              have hfal : ρ fl.2.var = some (!fl.2.sign) := beq_iff_eq.mp (hvf fl List.mem_cons_self)
              have hneg_in : negLit fl.2 ∈ J.lits := hpath fl.2.var (!fl.2.sign) hfal
              have hkill0 := JuntaTerm.mul_litPoly_eq_zero_of_negLit_mem hneg_in
              have hkill_term : (J.toMLPoly.mul (((litPoly fl.2).neg).scale fl.1)).Equiv (MLPoly.zero N) := by
                intro m
                have hc1 := MLPoly.mul_comm_equiv J.toMLPoly (((litPoly fl.2).neg).scale fl.1) m
                have hsc1 := MLPoly.scale_mul_equiv fl.1 (litPoly fl.2).neg J.toMLPoly m
                have hsc2 := MLPoly.scale_mul_equiv (-1) (litPoly fl.2) J.toMLPoly m
                dsimp only [MLPoly.neg] at hc1 hsc1 ⊢
                rw [hc1, hsc1, MLPoly.coeff_scale, hsc2, MLPoly.coeff_scale, hkill0 m,
                  MLPoly.coeff_zero, Int.mul_zero, Int.mul_zero]
              refine (MLPoly.equiv_add hkill_term (ih fun x hx => hvf x (List.mem_cons_of_mem _ hx))).trans ?_
              intro m; rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero]
        have hpoly_mul : (saCombPoly
            (cert.clauseTerms.map fun kc => ⟨kc.1, J, kc.2⟩)
            (cert.boxTerms.map fun kl => ⟨kl.1, (JuntaTerm.ofLit kl.2).mul J⟩)).Equiv
            (J.toMLPoly.mul cert.poly) := by
          dsimp only [saCombPoly, LPLeafData.poly]
          refine (MLPoly.equiv_add hax_eq hju_eq).trans ?_
          refine (MLPoly.mul_add_equiv J.toMLPoly _ _).symm.trans ?_
          have hadd0 : ((J.toMLPoly.mul
              ((cert.clauseTerms.foldr (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)).add
               (cert.boxTerms.foldr (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N))))).Equiv
              ((J.toMLPoly.mul
                ((cert.clauseTerms.foldr (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)).add
                 (cert.boxTerms.foldr (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N)))).add
               (J.toMLPoly.mul
                (cert.fixTerms.foldr (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N)))) := by
            intro m
            rw [MLPoly.coeff_add, hfix_zero m, MLPoly.coeff_zero, Int.add_zero]
          exact hadd0.trans (MLPoly.mul_add_equiv J.toMLPoly _ _).symm
        refine hpoly_mul.trans ((MLPoly.equiv_mul (MLPoly.Equiv.refl _) href).trans ?_)
        intro m
        have hc1 := MLPoly.mul_comm_equiv J.toMLPoly (MLPoly.const N (-(cert.denom : Int))) m
        have hconst : (MLPoly.const N (-(cert.denom : Int))).Equiv ((MLPoly.one N).scale (-(cert.denom : Int))) := by
          intro mon; rw [MLPoly.coeff_const, MLPoly.coeff_scale, MLPoly.coeff_one]; split_ifs <;> omega
        have hc2 := (MLPoly.equiv_mul hconst (MLPoly.Equiv.refl J.toMLPoly)) m
        have hsc := MLPoly.scale_mul_equiv (-(cert.denom : Int)) (MLPoly.one N) J.toMLPoly m
        have h1m := MLPoly.one_mul_equiv J.toMLPoly m
        dsimp only [J] at hc1 hc2 hsc h1m
        rw [hc1, hc2, hsc, MLPoly.coeff_scale, MLPoly.coeff_scale, h1m]
  | branch v l r ihL ihR =>
      simp only [TreeSATree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
      have hpF : ∀ u b, assignSet ρ v false u = some b → (⟨u, b⟩ : Lit N) ∈ (⟨v, false⟩ : Lit N) :: pathLits := by
        intro u b hub
        by_cases hu : u = v
        · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; subst hub; exact List.mem_cons_self
        · rw [assignSet_ne ρ hu] at hub; exact List.mem_cons_of_mem _ (hpath u b hub)
      have hpT : ∀ u b, assignSet ρ v true u = some b → (⟨u, b⟩ : Lit N) ∈ (⟨v, true⟩ : Lit N) :: pathLits := by
        intro u b hub
        by_cases hu : u = v
        · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; subst hub; exact List.mem_cons_self
        · rw [assignSet_ne ρ hu] at hub; exact List.mem_cons_of_mem _ (hpath u b hub)
      obtain ⟨hDL, haxL, hjuL, heqL⟩ := ihL _ _ hpF hlv
      obtain ⟨hDR, haxR, hjuR, heqR⟩ := ihR _ _ hpT hrv
      dsimp only [compileTreeSAAux, TreeSATree.depth]
      let resL := compileTreeSAAux l (⟨v, false⟩ :: pathLits)
      let resR := compileTreeSAAux r (⟨v, true⟩ :: pathLits)
      change 0 < resL.1 at hDL
      change 0 < resR.1 at hDR
      refine ⟨Nat.mul_pos hDL hDR, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hL | hR
        · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hL
          obtain ⟨hc₀, hd₀⟩ := haxL t₀ ht₀
          simp only [List.length_cons] at hd₀
          exact ⟨hc₀, by dsimp only; omega⟩
        · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hR
          obtain ⟨hc₀, hd₀⟩ := haxR t₀ ht₀
          simp only [List.length_cons] at hd₀
          exact ⟨hc₀, by dsimp only; omega⟩
      · intro y hy
        rcases List.mem_append.mp hy with hL | hR
        · obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hL
          have hd₀ := hjuL h₀ hh₀
          simp only [List.length_cons] at hd₀
          dsimp only; omega
        · obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hR
          have hd₀ := hjuR h₀ hh₀
          simp only [List.length_cons] at hd₀
          dsimp only; omega
      · refine (saCombPoly_append_both _ _ _ _).trans ?_
        have hsL := (saCombPoly_scale_both resR.1 resL.2.1 resL.2.2).trans
          (MLPoly.equiv_scale resR.1 heqL)
        have hsR := (saCombPoly_scale_both resL.1 resR.2.1 resR.2.2).trans
          (MLPoly.equiv_scale resL.1 heqR)
        refine (MLPoly.equiv_add hsL hsR).trans ?_
        have hpart : (((JuntaTerm.mk (⟨v, false⟩ :: pathLits)).toMLPoly).add
            ((JuntaTerm.mk (⟨v, true⟩ :: pathLits)).toMLPoly)).Equiv
            (JuntaTerm.mk pathLits).toMLPoly := by
          have hF : (JuntaTerm.mk (⟨v, false⟩ :: pathLits)).toMLPoly.Equiv
              ((litPoly ⟨v, false⟩).mul (JuntaTerm.mk pathLits).toMLPoly) :=
            (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit ⟨v, false⟩) ⟨pathLits⟩).trans
              (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv _) (MLPoly.Equiv.refl _))
          have hT : (JuntaTerm.mk (⟨v, true⟩ :: pathLits)).toMLPoly.Equiv
              ((litPoly ⟨v, true⟩).mul (JuntaTerm.mk pathLits).toMLPoly) :=
            (JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit ⟨v, true⟩) ⟨pathLits⟩).trans
              (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv _) (MLPoly.Equiv.refl _))
          refine (MLPoly.equiv_add hF hT).trans ?_
          have hsum_lit : ((litPoly ⟨v, false⟩).add (litPoly ⟨v, true⟩)).Equiv (MLPoly.one N) :=
            litPoly_add_negLit_equiv ⟨v, false⟩
          have hdist : (((litPoly ⟨v, false⟩).mul (JuntaTerm.mk pathLits).toMLPoly).add
              ((litPoly ⟨v, true⟩).mul (JuntaTerm.mk pathLits).toMLPoly)).Equiv
              (((litPoly ⟨v, false⟩).add (litPoly ⟨v, true⟩)).mul (JuntaTerm.mk pathLits).toMLPoly) := by
            refine (MLPoly.equiv_add (MLPoly.mul_comm_equiv _ _) (MLPoly.mul_comm_equiv _ _)).trans ?_
            exact (MLPoly.mul_add_equiv _ _ _).symm.trans (MLPoly.mul_comm_equiv _ _)
          exact hdist.trans ((MLPoly.equiv_mul hsum_lit (MLPoly.Equiv.refl _)).trans
            (MLPoly.one_mul_equiv _))
        intro m
        have hp_m := hpart m
        rw [MLPoly.coeff_add, MLPoly.coeff_scale, MLPoly.coeff_scale, MLPoly.coeff_scale,
          MLPoly.coeff_scale, MLPoly.coeff_scale, ← hp_m, MLPoly.coeff_add, Nat.cast_mul]
        ring

/-- **Compile Any `TreeSAProof cnf` into an Explicit Static `SAProof cnf` (`treeSAToSA`):**
Every depth-`d` tree-like Sherali–Adams refutation `T : TreeSAProof cnf` compiles into an
explicit static `SAProof cnf` of `SA`-degree `≤ T.depth + 1`. -/
def treeSAToSA {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) : SAProof cnf :=
  let out := compileTreeSAAux T.tree []
  have hspec := compileTreeSAAux_spec T.tree (emptyAssign N) []
    (fun _ _ h => nomatch h) T.valid
  { denom := out.1
    denom_pos := hspec.1
    axiomTerms := out.2.1
    juntaTerms := out.2.2
    clauses_valid := List.all_eq_true.mpr fun x hx => decide_eq_true (hspec.2.1 x hx).1
    refutes := (MLPoly.equivBool_eq_true_iff _ _).mpr <|
      hspec.2.2.2.trans fun m => by
        change ((JuntaTerm.one N).toMLPoly.scale (-(out.1 : Int))).coeff m = _
        rw [JuntaTerm.toMLPoly_one, MLPoly.coeff_scale, MLPoly.coeff_one, MLPoly.coeff_const]
        split_ifs <;> omega }

/-- **Static `SA` Degree Bound of Compiled `TreeSAProof` (`treeSA_to_sa`):**
`(treeSAToSA T).degree ≤ T.depth + 1`. -/
theorem treeSA_to_sa {N : Nat} {cnf : CNF N} (T : TreeSAProof cnf) :
    (treeSAToSA T).degree ≤ T.depth + 1 ∧ ∃ π : SAProof cnf, π.degree ≤ T.depth + 1 := by
  have hspec := compileTreeSAAux_spec T.tree (emptyAssign N) []
    (fun _ _ h => nomatch h) T.valid
  have hdeg : (treeSAToSA T).degree ≤ T.depth + 1 := by
    dsimp only [SAProof.degree, treeSAToSA, TreeSAProof.depth]
    rw [saCombDegree_le_iff]
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have := (hspec.2.1 x hx).2; simp only [List.length_nil, Nat.zero_add] at this; exact this
    · have := hspec.2.2.1 y hy; simp only [List.length_nil, Nat.zero_add] at this; exact this
  exact ⟨hdeg, treeSAToSA T, hdeg⟩

/-! ### Fractional LP Feasibility Obstruction & `2 ^ (n - 1)` Lower Bound for `TreeSAProof` on `PHP_n` -/

/-- Rational evaluation of literal `l` on a fractional point `x : Fin N → ℚ`. -/
def evalLitRat {N : Nat} (x : Fin N → ℚ) (l : Lit N) : ℚ :=
  if l.sign then x l.var else 1 - x l.var

private def linMoment {N : Nat} (x : Fin N → ℚ) (m : Monomial N) : ℚ :=
  match m.vars with
  | [] => 1
  | [v] => x v
  | _ => 0

private theorem evalLinear_linMoment_litPoly {N : Nat} (x : Fin N → ℚ) (l : Lit N) :
    evalLinear (linMoment x) (litPoly l) = evalLitRat x l := by
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [litPoly, evalLinear, evalLitRat]
    simp only [Bool.false_eq_true, ↓reduceIte, ratSum_cons, ratSum_nil, add_zero]
    change (1 : ℚ) * 1 + (-1 : ℚ) * x v = 1 - x v
    ring
  · dsimp only [litPoly, MLPoly.var, evalLinear, evalLitRat]
    simp only [↓reduceIte, ratSum_cons, ratSum_nil, add_zero]
    change (1 : ℚ) * x v = x v
    ring

private theorem evalLinear_linMoment_clausePoly {N : Nat} (x : Fin N → ℚ) (c : Clause N) :
    evalLinear (linMoment x) (clausePoly c) = ratSum c (evalLitRat x) - 1 := by
  dsimp only [clausePoly]
  rw [evalLinear_eq_of_equiv (linMoment x) (MLPoly.compress_equiv _), evalLinear_add,
    evalLinear_const]
  have hone : linMoment x (Monomial.one N) = 1 := rfl
  rw [hone, mul_one]
  have hfold : ∀ (ls : Clause N),
      evalLinear (linMoment x) (ls.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero N)) =
      ratSum ls (evalLitRat x) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_linMoment_litPoly, ratSum_cons, ih]
  rw [hfold]
  ring

/-- **Fractional LP Feasibility Obstruction (`lpLeaf_blocked_by_fractional_point`):**
If a rational vector `x : Fin N → ℚ` lies in `[0, 1]^N`, agrees with partial assignment `ρ`,
and satisfies `1 ≤ ∑_{l ∈ c} evalLitRat x l` on every clause `c ∈ cnf`, then NO valid
`LPLeafData` certificate can exist at `ρ`. -/
theorem lpLeaf_blocked_by_fractional_point {N : Nat} {cnf : CNF N} {ρ : PartialAssign N}
    (x : Fin N → ℚ)
    (hbox : ∀ v : Fin N, 0 ≤ x v ∧ x v ≤ 1)
    (hagree : ∀ v : Fin N, (ρ v = some false → x v = 0) ∧ (ρ v = some true → x v = 1))
    (hsat : ∀ c ∈ cnf, 1 ≤ ratSum c (evalLitRat x))
    (cert : LPLeafData N) (hv : cert.isValid cnf ρ = true) : False := by
  dsimp only [LPLeafData.isValid] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hd_pos, hcl_all⟩, hfix_all⟩, heqb⟩ := hv
  have href := (MLPoly.equivBool_eq_true_iff _ _).mp heqb
  have heval := evalLinear_eq_of_equiv (linMoment x) href
  dsimp only [LPLeafData.poly] at heval
  rw [evalLinear_add, evalLinear_add, evalLinear_const] at heval
  have hone : linMoment x (Monomial.one N) = 1 := rfl
  rw [hone, mul_one, Int.cast_neg, Int.cast_natCast] at heval
  have hlit_nn : ∀ l : Lit N, 0 ≤ evalLitRat x l := by
    intro l
    rcases l with ⟨v, (_ | _)⟩ <;> dsimp only [evalLitRat] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have := (hbox v).2; linarith
    · exact (hbox v).1
  have h1 : 0 ≤ evalLinear (linMoment x)
      (cert.clauseTerms.foldr (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)) := by
    suffices hg : ∀ (ts : List (Nat × Clause N)),
        (∀ kc ∈ ts, decide (kc.2 ∈ cnf) = true) →
        0 ≤ evalLinear (linMoment x)
          (ts.foldr (fun kc acc => ((clausePoly kc.2).scale kc.1).add acc) (MLPoly.zero N)) from
      hg cert.clauseTerms (List.all_eq_true.mp hcl_all)
    intro ts hvc
    induction ts with
    | nil => exact le_refl 0
    | cons kc rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale, evalLinear_linMoment_clausePoly]
        have hc_in : kc.2 ∈ cnf := of_decide_eq_true (hvc kc List.mem_cons_self)
        have hc_ge := hsat kc.2 hc_in
        have hterm : 0 ≤ ratSum kc.2 (evalLitRat x) - 1 := by linarith
        have hcoeff : (0 : ℚ) ≤ ((kc.1 : Int) : ℚ) := by exact_mod_cast Int.natCast_nonneg kc.1
        exact add_nonneg (mul_nonneg hcoeff hterm)
          (ih fun y hy => hvc y (List.mem_cons_of_mem _ hy))
  have h2 : 0 ≤ evalLinear (linMoment x)
      (cert.boxTerms.foldr (fun kl acc => ((litPoly kl.2).scale kl.1).add acc) (MLPoly.zero N)) := by
    induction cert.boxTerms with
    | nil => exact le_refl 0
    | cons kl rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale, evalLinear_linMoment_litPoly]
        have hcoeff : (0 : ℚ) ≤ ((kl.1 : Int) : ℚ) := by exact_mod_cast Int.natCast_nonneg kl.1
        exact add_nonneg (mul_nonneg hcoeff (hlit_nn kl.2)) ih
  have h3 : 0 ≤ evalLinear (linMoment x)
      (cert.fixTerms.foldr (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N)) := by
    suffices hg : ∀ (fs : List (Nat × Lit N)),
        (∀ fl ∈ fs, fl.2.falsifiedBy ρ = true) →
        0 ≤ evalLinear (linMoment x)
          (fs.foldr (fun fl acc => (((litPoly fl.2).neg).scale fl.1).add acc) (MLPoly.zero N)) from
      hg cert.fixTerms (List.all_eq_true.mp hfix_all)
    intro fs hvf
    induction fs with
    | nil => exact le_refl 0
    | cons fl rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        dsimp only [MLPoly.neg]
        rw [evalLinear_scale, evalLinear_linMoment_litPoly]
        have hfal : ρ fl.2.var = some (!fl.2.sign) := beq_iff_eq.mp (hvf fl List.mem_cons_self)
        have hzero : evalLitRat x fl.2 = 0 := by
          rcases fl with ⟨_, ⟨v, (_ | _)⟩⟩
          · dsimp only [evalLitRat]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hx1 := (hagree v).2 hfal; linarith
          · dsimp only [evalLitRat]; simp only [↓reduceIte]
            exact (hagree v).1 hfal
        rw [hzero, mul_zero, mul_zero, zero_add]
        exact ih fun y hy => hvf y (List.mem_cons_of_mem _ hy)
  have hden_pos : (0 : ℚ) < (cert.denom : ℚ) := by exact_mod_cast hd_pos
  linarith

private def availHoles {n : Nat} (s : PHPState n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j ∉ s.splits.map Prod.snd))

private def matchedHole? {n : Nat} (s : PHPState n) (i : Fin (n + 1)) : Option (Fin n) :=
  (List.finRange n).find? (fun j => s.assign (phpVar n i j) == some true)

private theorem availHoles_length_ge_two {n : Nat} (s : PHPState n)
    (hlen : s.splits.length + 2 ≤ n) : 2 ≤ (availHoles s).length := by
  have hsub : ∀ j ∈ List.finRange n, j ∈ availHoles s ++ s.splits.map Prod.snd := by
    intro j hj
    by_cases hmem : j ∈ s.splits.map Prod.snd
    · exact List.mem_append_right _ hmem
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hj, decide_eq_true hmem⟩)
  have hle := nodup_length_le_of_subset (List.finRange n) _ (List.nodup_finRange n) hsub
  simp only [List.length_finRange, List.length_append, List.length_map] at hle
  omega

/-- Fractional LP witness `phpFracPoint s : Fin ((n + 1) * n) → ℚ` for a Pudlák–Impagliazzo
`PHPState n` with `s.splits.length + 2 ≤ n`: sends matched pigeons to their assigned hole with
weight `1` and distributes every unmatched pigeon uniformly across `availHoles s` (`≥ 2` holes,
weight `≤ 1/2` per hole). -/
def phpFracPoint {n : Nat} (s : PHPState n) (v : Fin ((n + 1) * n)) : ℚ :=
  let ij := decodePhpVar n v
  match matchedHole? s ij.1 with
  | some j₀ => if ij.2 = j₀ then 1 else 0
  | none =>
      if ij.2 ∈ availHoles s then (1 : ℚ) / ((availHoles s).length : ℚ) else 0

private theorem ratSum_ite_filter {α : Type} (xs : List α) (p : α → Bool) (w : ℚ) :
    ratSum xs (fun x => if p x then w else 0) = ((xs.filter p).length : ℚ) * w := by
  induction xs with
  | nil => simp only [ratSum_nil, List.filter_nil, List.length_nil, Nat.cast_zero, zero_mul]
  | cons x rest ih =>
      rw [ratSum_cons, List.filter_cons, ih]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

private theorem phpState_no_lpLeaf {n : Nat} (s : PHPState n) (hs : phpInv s)
    (hlen : s.splits.length + 2 ≤ n) (cert : LPLeafData ((n + 1) * n)) :
    cert.isValid (phpCNF n) s.assign = false := by
  cases hval : cert.isValid (phpCNF n) s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨hrow, hcol, htrue_in, hfalse_cov⟩ := hs
      have hL2 : 2 ≤ (availHoles s).length := availHoles_length_ge_two s hlen
      have hL_pos : (0 : ℚ) < ((availHoles s).length : ℚ) := by exact_mod_cast (by omega : 0 < (availHoles s).length)
      have hL_ge2 : (2 : ℚ) ≤ ((availHoles s).length : ℚ) := by exact_mod_cast hL2
      have hinv_le_half : (1 : ℚ) / ((availHoles s).length : ℚ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hL_ge2
      have hm_some : ∀ (i : Fin (n + 1)) (j₀ : Fin n),
          matchedHole? s i = some j₀ → s.assign (phpVar n i j₀) = some true := fun i j₀ hm =>
        beq_iff_eq.mp (List.find?_some (p := fun j => s.assign (phpVar n i j) == some true) hm)
      have hm_none : ∀ (i : Fin (n + 1)),
          matchedHole? s i = none → ¬pigeonMatched s.assign i := by
        intro i hm ⟨j₀, hj₀⟩
        have hf := List.find?_eq_none.mp hm j₀ (List.mem_finRange j₀)
        exact absurd (beq_iff_eq.mpr hj₀) hf
      refine lpLeaf_blocked_by_fractional_point (phpFracPoint s) ?_ ?_ ?_ cert hval
      · -- 1. Box bounds `0 ≤ x* v ≤ 1`
        intro v
        dsimp only [phpFracPoint]
        rcases matchedHole? s (decodePhpVar n v).1 with _ | j₀
        · split_ifs
          · exact ⟨le_of_lt (div_pos one_pos hL_pos), by linarith⟩
          · exact ⟨le_refl 0, zero_le_one⟩
        · dsimp only
          split_ifs
          · exact ⟨zero_le_one, le_refl 1⟩
          · exact ⟨le_refl 0, zero_le_one⟩
      · -- 2. Agreement with `s.assign`
        intro v
        let i := (decodePhpVar n v).1
        let j := (decodePhpVar n v).2
        have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
        constructor
        · intro hfalse
          rw [← hv_eq] at hfalse
          dsimp only [phpFracPoint]
          change (match matchedHole? s i with
            | some j₀ => if j = j₀ then (1 : ℚ) else 0
            | none => if j ∈ availHoles s then (1 : ℚ) / ((availHoles s).length : ℚ) else 0) = 0
          rcases hm : matchedHole? s i with _ | j₀
          · have hnpm := hm_none i hm
            have hj_in_sp : j ∈ s.splits.map Prod.snd := by
              rcases hfalse_cov i j hfalse with hsp | hpm | ⟨i', hi'⟩
              · exact List.mem_map.mpr ⟨(i, j), hsp, rfl⟩
              · exact False.elim (hnpm hpm)
              · exact List.mem_map.mpr ⟨(i', j), htrue_in i' j hi', rfl⟩
            have hj_not_av : j ∉ availHoles s := fun hav =>
              of_decide_eq_true (List.mem_filter.mp hav).2 hj_in_sp
            simp only [hj_not_av, ↓reduceIte]
          · dsimp only
            have hj0_true := hm_some i j₀ hm
            have hne : j ≠ j₀ := fun heq => by rw [heq, hj0_true] at hfalse; cases hfalse
            simp only [hne, ↓reduceIte]
        · intro htrue
          rw [← hv_eq] at htrue
          dsimp only [phpFracPoint]
          change (match matchedHole? s i with
            | some j₀ => if j = j₀ then (1 : ℚ) else 0
            | none => if j ∈ availHoles s then (1 : ℚ) / ((availHoles s).length : ℚ) else 0) = 1
          rcases hm : matchedHole? s i with _ | j₀
          · exact False.elim (hm_none i hm ⟨j, htrue⟩)
          · dsimp only
            have hj0_true := hm_some i j₀ hm
            have heq : j = j₀ := hrow i j j₀ htrue hj0_true
            simp only [heq, ↓reduceIte]
      · -- 3. Fractional satisfaction of all clauses in `phpCNF n`
        intro c hc
        simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
          decide_eq_true_eq] at hc
        rcases hc with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨_, hlt⟩, j, _, rfl⟩
        · -- Totality clause `phpTotalityClause n i`
          dsimp only [phpTotalityClause]
          rw [ratSum_map]
          have hlit_eq : ∀ j : Fin n,
              evalLitRat (phpFracPoint s) ⟨phpVar n i j, true⟩ = phpFracPoint s (phpVar n i j) :=
            fun _ => rfl
          have hcg : ratSum (List.finRange n) (fun j => evalLitRat (phpFracPoint s) ⟨phpVar n i j, true⟩) =
              ratSum (List.finRange n) (fun j => phpFracPoint s (phpVar n i j)) :=
            ratSum_congr fun j _ => hlit_eq j
          rw [hcg]
          rcases hm : matchedHole? s i with _ | j₀
          · have hcg2 : ratSum (List.finRange n) (fun j => phpFracPoint s (phpVar n i j)) =
                ratSum (List.finRange n) (fun j =>
                  if decide (j ∉ s.splits.map Prod.snd) then
                    (1 : ℚ) / ((availHoles s).length : ℚ)
                  else 0) := by
              refine ratSum_congr fun j hj => ?_
              dsimp only [phpFracPoint]
              rw [decodePhpVar_phpVar, hm]
              have hav_iff : j ∈ availHoles s ↔ decide (j ∉ s.splits.map Prod.snd) = true :=
                ⟨fun h => (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨hj, h⟩⟩
              by_cases hdec : decide (j ∉ s.splits.map Prod.snd) = true
              · simp only [hdec, hav_iff.mpr hdec, ↓reduceIte]
              · have hnot : j ∉ availHoles s := fun h => hdec (hav_iff.mp h)
                simp only [hdec, hnot, Bool.false_eq_true, ↓reduceIte]
            rw [hcg2, ratSum_ite_filter]
            change ((availHoles s).length : ℚ) * ((1 : ℚ) / ((availHoles s).length : ℚ)) ≥ 1
            rw [mul_one_div_cancel (ne_of_gt hL_pos)]
          · have hcg2 : ratSum (List.finRange n) (fun j => phpFracPoint s (phpVar n i j)) =
                ratSum (List.finRange n) (fun j => if j = j₀ then (1 : ℚ) else 0) := by
              refine ratSum_congr fun j _ => ?_
              dsimp only [phpFracPoint]
              rw [decodePhpVar_phpVar, hm]
            rw [hcg2, ratSum_single_nodup (List.nodup_finRange n) (List.mem_finRange j₀)
              (fun w _ hne => by simp only [hne, ↓reduceIte])]
            simp only [↓reduceIte, le_refl]
        · -- Hole injectivity clause `phpInjectivityClause n i₁ i₂ j` (`i₁ < i₂`)
          dsimp only [phpInjectivityClause]
          simp only [ratSum_cons, ratSum_nil, evalLitRat, Bool.false_eq_true, ↓reduceIte, add_zero]
          suffices hsum_le : phpFracPoint s (phpVar n i₁ j) + phpFracPoint s (phpVar n i₂ j) ≤ 1 by
            linarith
          by_cases hav : j ∈ availHoles s
          · have hhalf : ∀ i : Fin (n + 1), phpFracPoint s (phpVar n i j) ≤ 1 / 2 := by
              intro i
              dsimp only [phpFracPoint]
              rw [decodePhpVar_phpVar]
              rcases hm : matchedHole? s i with _ | j₀
              · simp only [hav, ↓reduceIte]; exact hinv_le_half
              · dsimp only
                have hj0_sp : j₀ ∈ s.splits.map Prod.snd :=
                  List.mem_map.mpr ⟨(i, j₀), htrue_in i j₀ (hm_some i j₀ hm), rfl⟩
                have hj_nsp : j ∉ s.splits.map Prod.snd :=
                  of_decide_eq_true (List.mem_filter.mp hav).2
                have hne : j ≠ j₀ := fun e => hj_nsp (e ▸ hj0_sp)
                simp only [hne, ↓reduceIte]; norm_num
            have h1 := hhalf i₁
            have h2 := hhalf i₂
            linarith
          · dsimp only [phpFracPoint]
            rw [decodePhpVar_phpVar, decodePhpVar_phpVar]
            rcases hm1 : matchedHole? s i₁ with _ | b₁
            · simp only [hav, ↓reduceIte, zero_add]
              rcases matchedHole? s i₂ with _ | b₂
              · simp only [hav, ↓reduceIte, zero_le_one]
              · dsimp only
                split_ifs <;> norm_num
            · dsimp only
              rcases hm2 : matchedHole? s i₂ with _ | b₂
              · simp only [hav, ↓reduceIte, add_zero]
                split_ifs <;> norm_num
              · dsimp only
                by_cases hb1 : j = b₁
                · subst hb1
                  have hne_b2 : j ≠ b₂ := by
                    intro hb2
                    subst hb2
                    have heq_i := hcol i₁ i₂ j (hm_some i₁ j hm1) (hm_some i₂ j hm2)
                    subst heq_i
                    exact Nat.lt_irrefl _ hlt
                  simp only [hne_b2, ↓reduceIte, add_zero, le_refl]
                · simp only [hb1, ↓reduceIte, zero_add]
                  split_ifs <;> norm_num

private theorem treeSA_phpDelayer_lower_bound {n : Nat} (t : TreeSATree ((n + 1) * n))
    (s : PHPState n) (hs : phpInv s) (ht : t.isValid (phpCNF n) s.assign = true) :
    2 ^ ((n - 1) - s.splits.length) ≤ t.leaves := by
  induction t generalizing s with
  | leaf cert =>
      cases hpot : (n - 1) - s.splits.length with
      | zero => exact TreeSATree.one_le_leaves (.leaf cert)
      | succ k =>
          exfalso
          have hlen : s.splits.length + 2 ≤ n := by omega
          have hfalse := phpState_no_lpLeaf s hs hlen cert
          dsimp only [TreeSATree.isValid] at ht
          rw [ht] at hfalse; cases hfalse
  | branch v l r ihL ihR =>
      cases hpot : (n - 1) - s.splits.length with
      | zero => exact TreeSATree.one_le_leaves (.branch v l r)
      | succ k =>
          simp only [TreeSATree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
          obtain ⟨⟨hnone, hlv⟩, hrv⟩ := ht
          have hdel_pos : 0 < (phpDelayer n).pot s := by
            dsimp only [phpDelayer]; omega
          rcases (phpDelayer n).move s hs hdel_pos v hnone with
            ⟨s₀, hs₀, ha₀, hp₀⟩ | ⟨s₁, hs₁, ha₁, hp₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hp₀, hp₁⟩
          · dsimp only [phpDelayer] at hs₀ ha₀ hp₀
            have ih := ihL s₀ hs₀ (ha₀ ▸ hlv)
            have hle_pot : k + 1 ≤ (n - 1) - s₀.splits.length := by omega
            have hp := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hle_pot) ih
            simp only [TreeSATree.leaves]; omega
          · dsimp only [phpDelayer] at hs₁ ha₁ hp₁
            have ih := ihR s₁ hs₁ (ha₁ ▸ hrv)
            have hle_pot : k + 1 ≤ (n - 1) - s₁.splits.length := by omega
            have hp := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hle_pot) ih
            simp only [TreeSATree.leaves]; omega
          · dsimp only [phpDelayer] at hs₀ hs₁ ha₀ ha₁ hp₀ hp₁
            have ih₀ := ihL s₀ hs₀ (ha₀ ▸ hlv)
            have ih₁ := ihR s₁ hs₁ (ha₁ ▸ hrv)
            have hk₀ : k ≤ (n - 1) - s₀.splits.length := by omega
            have hk₁ : k ≤ (n - 1) - s₁.splits.length := by omega
            have hp0 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hk₀) ih₀
            have hp1 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hk₁) ih₁
            have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
            simp only [TreeSATree.leaves]; omega

/-- **Exponential `2 ^ (n - 1)` Lower Bound for Tree-Like Sherali–Adams (`TreeSAProof`) on `PHP_n`
(`php_tree_sa_exp_lower_bound`):**
Every tree-like Sherali–Adams / LP branch-and-bound refutation `T : TreeSAProof (phpCNF n)`
requires at least `2 ^ (n - 1)` leaves and total node size `≥ 2 ^ (n - 1)` unconditionally
for every `n : Nat`. -/
theorem php_tree_sa_exp_lower_bound (n : Nat) (T : TreeSAProof (phpCNF n)) :
    2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size := by
  let s₀ : PHPState n := ⟨emptyAssign ((n + 1) * n), []⟩
  have hs₀ : phpInv s₀ :=
    ⟨(fun _ _ _ h => nomatch h),
     (fun _ _ _ h => nomatch h),
     (fun _ _ h => nomatch h),
     (fun _ _ h => nomatch h)⟩
  have hleaves := treeSA_phpDelayer_lower_bound T.tree s₀ hs₀ T.valid
  simp only [s₀, List.length_nil, Nat.sub_zero] at hleaves
  exact ⟨hleaves, Nat.le_trans hleaves T.tree.leaves_le_size⟩

/-! ## Section 4: Theorem 3 — Cutting Planes Beats Sherali–Adams on `PHP_n` & Polyhedral Synthesis -/

/-- **Theorem 3 — Cutting Planes (`CP`) Strictly Beats Bounded-Degree Sherali–Adams (`SA`),
Bounded-Round Lovász–Schrijver (`LS`), & Tree-Like `SA^*` on `PHP_n`
(`cp_strictly_beats_bounded_degree_sa_on_php`):**
For every degree bound `d : Nat` and every `n ≥ d + 1`:
1. **Degree-`1` Cutting Planes (`CP`)** refutes `phpCNF n` in **`≤ 3 * (n + 1) ^ 3` lines**;
2. **Degree-`≤ d` Static Sherali–Adams (`SA`)** admits **NO refutation of ANY size**
   (`∀ π : SAProof (phpCNF n), ¬(π.degree ≤ d)`), and **Lovász–Schrijver (`LS`)** requires
   at least `d` (`≥ n - 1`) lift-and-project rounds;
3. **Tree-Like Sherali–Adams (`TreeSAProof`, LP branch-and-bound)** requires **`≥ 2 ^ (n - 1)`**
   leaves and total size even with unbounded depth and arbitrary rational LP leaf certificates. -/
theorem cp_strictly_beats_bounded_degree_sa_on_php (d n : Nat) (hdn : d + 1 ≤ n) :
    (∃ π_cp : CPProof (phpCNF n), π_cp.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ π_sa : SAProof (phpCNF n), ¬(π_sa.degree ≤ d)) ∧
    (∀ π_ls : LSProof (phpCNF n), d ≤ π_ls.rounds ∧ n - 1 ≤ π_ls.rounds) ∧
    (∀ T_sa : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T_sa.leaves ∧ 2 ^ (n - 1) ≤ T_sa.size) ∧
    unSatWord (encodeFormula (phpFormula n)) = true := by
  refine ⟨php_cuttingPlanes_poly_refutation n, ?_, ?_, php_tree_sa_exp_lower_bound n, phpFormula_unsat n⟩
  · intro π_sa hle
    have hge := php_sherali_adams_degree_lower_bound n π_sa
    omega
  · intro π_ls
    have hls := php_lovasz_schrijver_rounds_lower_bound n π_ls
    omega

/-- **Master Polyhedral & Lift-and-Project Proof Complexity Synthesis
(`polyhedral_proof_complexity_synthesis`):**
Unites the core soundness, LP-duality, simulation, and unconditional lower-bound theorems for
Sherali–Adams (`SA`), Lovász–Schrijver (`LS`), Tree-Like `SA^*`, DAG Resolution (`DAGRes`), and
Cutting Planes (`CP`):
1. **Unconditional `Classical.choice`-Free Soundness:** `SAProof`, `LSProof`, and `TreeSAProof`
   all certify `unSatWord (encodeFormula (CNF.toFormula cnf)) = true`;
2. **Weak LP Duality & Local Distributions:** `SAPseudoExpectation d cnf` blocks all degree-`≤ d`
   `SAProof`s (`sa_pseudoExpectation_blocks_sa_refutation`), constructed canonically from
   Atserias–Dalmau (`localDist_gives_sa_pseudoExpectation`) and block-consistent local
   distributions (`blockLocalDist_gives_sa_pseudoExpectation`);
3. **Width- & Size-Preserving Simulations:** `r`-round `LSProof` embeds into degree-`(r + 1)`
   `SAProof` (`ls_embeds_in_sa`), depth-`d` `TreeSAProof` embeds into degree-`(d + 1)` `SAProof`
   (`treeSA_to_sa`), and width-`w`, size-`S` `DAGResProof` compiles into an explicit `SAProof`
   with `denom = 1`, `degree ≤ w + 1`, and `≤ (4 * n + 3) * S` terms (`sa_simulates_dagRes_size_and_width`);
4. **Exact `PHP_n` Sherali–Adams Degree `n` & `LS` Rounds `n - 1`:** Every `SAProof (phpCNF n)`
   has `degree ≥ n` with an explicit constructive witness achieving `degree = n` and `denom = 1`
   (`php_sherali_adams_exact_degree`), while every `LSProof (phpCNF n)` has `rounds ≥ n - 1`;
5. **`CP` vs. `SA` / `SA^*` Separation & Unconditional `CP` Exponential Lower Bound:**
   Cutting Planes refutes `phpCNF n` in `≤ 3 * (n + 1) ^ 3` steps while bounded-degree `SA` fails
   and `TreeSAProof` requires `≥ 2 ^ (n - 1)` size (`cp_strictly_beats_bounded_degree_sa_on_php`),
   whereas Cutting Planes itself requires `≥ 2 ^ t - 1` (`2 ^ Ω(n^{1/8})`) steps on
   `cliqueColoringSplitCNF` (`cutting_planes_clique_coloring_exp_lower_bound`). -/
theorem polyhedral_proof_complexity_synthesis :
    (∀ {n : Nat} {cnf : CNF n},
      (SAProof cnf → unSatWord (encodeFormula (CNF.toFormula cnf)) = true) ∧
      (LSProof cnf → unSatWord (encodeFormula (CNF.toFormula cnf)) = true) ∧
      (TreeSAProof cnf → unSatWord (encodeFormula (CNF.toFormula cnf)) = true)) ∧
    (∀ {n d : Nat} {cnf : CNF n},
      SAPseudoExpectation d cnf → ∀ π : SAProof cnf, ¬(π.degree ≤ d)) ∧
    (∀ {n : Nat} {cnf : CNF n},
      (∀ π : LSProof cnf, (lsToSA π).degree ≤ π.rounds + 1) ∧
      (∀ T : TreeSAProof cnf, (treeSAToSA T).degree ≤ T.depth + 1) ∧
      (∀ π : DAGResProof cnf,
        (dagResToSA π).denom = 1 ∧
        (dagResToSA π).degree ≤ π.width + 1 ∧
        (dagResToSA π).termCount ≤ (4 * n + 3) * π.size)) ∧
    (∀ n : Nat,
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : SAProof (phpCNF n), π.degree = n ∧ π.denom = 1) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∃ π_cp : CPProof (phpCNF n), π_cp.size ≤ 3 * (n + 1) ^ 3)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size) :=
  ⟨⟨fun π => sa_sound_unSatWord π,
    fun π => ls_sound_unSatWord π,
    fun T => treeSA_sound_unSatWord T⟩,
   fun E π hdeg => sa_pseudoExpectation_blocks_sa_refutation E π hdeg,
   ⟨fun π => (ls_embeds_in_sa π).1,
    fun T => (treeSA_to_sa T).1,
    fun π =>
      let ⟨h1, h2, h3, _⟩ := sa_simulates_dagRes_size_and_width π
      ⟨h1, h2, h3⟩⟩,
   fun n =>
     let ⟨hlb, hub⟩ := php_sherali_adams_exact_degree n
     ⟨hlb, hub, fun π => (php_lovasz_schrijver_rounds_lower_bound n π).1,
      php_tree_sa_exp_lower_bound n, php_cuttingPlanes_poly_refutation n⟩,
   fun ht hn π => cutting_planes_clique_coloring_exp_lower_bound ht hn π⟩

end PNP.SheraliAdamsPHPLowerBound
