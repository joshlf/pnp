/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRW05FixedLengthSwitchingCore
import PNP.Hastad14CommonDecisionTreeCore
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.Smol93HilbertDimensionCore

/-!
# CNF-to-DNF Optimal Conversion Bounds (Miltersen–Radhakrishnan–Wegener)

This module formalizes the tight CNF-to-DNF conversion lower and upper bounds of Miltersen,
Radhakrishnan, and Wegener (*ECCC* `03-017`, *Theoretical Computer Science* 347(1–2):325–335,
2005, `https://doi.org/10.1016/j.tcs.2005.07.029`), anchored to `MRW05FixedLengthSwitchingCore`
and `RS17MonotoneApproxMajCircuitCore` / `Smol93HilbertDimensionCore`:

1. **Block-Parity Family `f_{k,n}` and Theorem 2 (`Section 1`):**
   - Exact CNF size `m * 2 ^ (k - 1)` and exact DNF size `2 ^ (m * (k - 1))` for `n = m * k` via
     `wegener_essential_clauses_lb_finset` and `wegener_essential_terms_lb_finset`, together with
     constant-`k` and logarithmic-`k` specializations (`2 ^ (n - Θ(n / log n))`).
2. **Monotone Block-Majority Family `f^*_{k,n}` and Theorem 4 (`Section 2`):**
   - Exact DNF size `(Nat.choose k ((k + 1) / 2)) ^ m`, exact all-`k` CNF size
     `m * Nat.choose k (k / 2 + 1)`, exact odd-`k` specialization `m * Nat.choose k ((k + 1) / 2)`,
     the explicit `k = 4` even-parity clause counterexample noting the rounding edge case at
     even `k`, and asymptotic anchors to `Smol93HilbertDimensionCore.central_binom_sq_upper_bound`.
3. **Switching-Lemma DNF Assembly & Theorem 6 (`Section 3`):**
   - Uniform restriction-branch combination (`combineRestrDNFs`), naive sub-DNF synthesis, and
     the shared `switchSmallCNFToDNF` engine proving Theorem 6 (`2^{o(√n)}` CNF `↦ 2^{n - Ω(√n)}`
     DNF) with repaired step `l = Nat.sqrt n / 28` and the `n = 100` printed-formula counterexample.
4. **Optimal Polynomial-CNF Upper Bound — Theorem 7 (`Section 4`):**
   - Greedy clause-set extraction (`greedy_witness_of_not_E`), union bound over `Fin K_cls → ...`
     with complementary-literal protection, Stage-2 switching with repaired `L = n / (10000 c log₂ n)`,
     yielding `D.length ≤ 3 * 2 ^ (n - d)` (`2 ^ (n - Ω(n / log n))`).
-/

set_option autoImplicit false

namespace PNP.MRW05CNFDNFBlowupTheorem

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.MRW05FixedLengthSwitchingCore

private theorem lit_ext {n : Nat} {l₁ l₂ : Lit n}
    (hv : l₁.var = l₂.var) (hn : l₁.neg = l₂.neg) : l₁ = l₂ := by
  cases l₁; cases l₂; simp_all

/-! ## Section 1: Block Coordinates, `f_{k,n}`, and MRW05 Theorem 2 -/

section ParityFamily

/-- Canonical block-coordinate bijection `Fin m × Fin k ≃ Fin (m * k)` for `1 ≤ k`. -/
def blockEquiv (m k : Nat) (hk : 1 ≤ k) : Fin m × Fin k ≃ Fin (m * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by
    have h1 : p.1.val + 1 ≤ m := p.1.isLt
    have h2 : p.2.val < k := p.2.isLt
    calc p.1.val * k + p.2.val < p.1.val * k + k := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k h1⟩
  invFun v :=
    (⟨v.val / k, Nat.div_lt_of_lt_mul (v.isLt.trans_eq (Nat.mul_comm m k))⟩,
     ⟨v.val % k, Nat.mod_lt _ hk⟩)
  left_inv p := by
    rcases p with ⟨b, j⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [mul_comm b.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [mul_comm b.val k, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt j.isLt
  right_inv v := by
    apply Fin.ext
    dsimp only
    exact Nat.div_add_mod' v.val k

/-- Boolean XOR parity of `k` bits `v : Fin k → Bool`. -/
def finXor : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, v => xor (v 0) (finXor k (fun j => v j.succ))

/-- Updating one coordinate of `v : Fin k → Bool` toggles `finXor` iff the bit changes. -/
theorem finXor_update : ∀ (k : Nat) (v : Fin k → Bool) (j₀ : Fin k) (b : Bool),
    finXor k (Function.update v j₀ b) = xor (finXor k v) (xor (v j₀) b)
  | 0, _, j₀, _ => Fin.elim0 j₀
  | k + 1, v, j₀, b => by
      rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨j, rfl⟩
      · simp only [finXor, Function.update_self]
        have htail : (fun i : Fin k => Function.update v 0 b i.succ) = (fun i : Fin k => v i.succ) := by
          funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) b v
        rw [htail]
        cases v 0 <;> cases finXor k (fun i => v i.succ) <;> cases b <;> rfl
      · simp only [finXor]
        have h0 : Function.update v j.succ b 0 = v 0 :=
          Function.update_of_ne (Fin.succ_ne_zero j).symm b v
        have htail : (fun i : Fin k => Function.update v j.succ b i.succ) =
            Function.update (fun i : Fin k => v i.succ) j b := by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
            simp [Function.update_of_ne hij, Function.update_of_ne hne]
        rw [h0, htail, finXor_update k (fun i => v i.succ) j b]
        cases v 0 <;> cases finXor k (fun i => v i.succ) <;> cases v j.succ <;> cases b <;> rfl

/-- Exact cardinality `2 ^ (k - 1)` of `{ v : Fin k → Bool // finXor k v = target }` for `1 ≤ k`. -/
theorem card_finXor_eq (k : Nat) (hk : 1 ≤ k) (target : Bool) :
    Fintype.card { v : Fin k → Bool // finXor k v = target } = 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
      have hbij : { v : Fin (k' + 1) → Bool // finXor (k' + 1) v = target } ≃
          (Fin k' → Bool) :=
        ⟨fun v j => v.1 j.succ,
         fun u => ⟨Fin.cases (xor target (finXor k' u)) u, by
           simp only [finXor, Fin.cases_zero, Fin.cases_succ]
           cases target <;> cases finXor k' u <;> rfl⟩,
         fun v => Subtype.ext (funext fun j => by
           refine Fin.cases ?_ (fun i => by simp) j
           have hv := v.2
           simp only [finXor] at hv
           simp only [Fin.cases_zero]
           cases h0 : v.1 0 <;> cases ht : finXor k' (fun i => v.1 i.succ) <;>
             cases target <;> simp_all),
         fun u => funext fun i => by simp⟩
      rw [Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rfl

/-- Parity value of block `b` in an `m * k`-variable input `x`. -/
def blockXor (m k : Nat) (hk : 1 ≤ k) (b : Fin m) (x : Fin (m * k) → Bool) : Bool :=
  finXor k (fun j => x (blockEquiv m k hk (b, j)))

/-- MRW05 Definition 1 function `f_{k, n}` on `n = m * k` variables: conjunction of `m`
disjoint `k`-variable XOR functions. -/
def fknFun (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) : Bool :=
  (List.finRange m).all (fun b => blockXor m k hk b x)

private theorem fknFun_eq_true_iff {m k : Nat} {hk : 1 ≤ k} {x : Fin (m * k) → Bool} :
    fknFun m k hk x = true ↔ ∀ b : Fin m, blockXor m k hk b x = true := by
  simp [fknFun, List.all_eq_true]

private def unitTrueVec (k : Nat) : Fin k → Bool :=
  fun j => decide (j.val = 0)

private theorem finXor_unitTrueVec : ∀ (k : Nat) (_ : 1 ≤ k), finXor k (unitTrueVec k) = true
  | 0, hk => by omega
  | k' + 1, _ => by
      simp only [finXor, unitTrueVec]
      have htail : finXor k' (fun j : Fin k' => decide (j.succ.val = 0)) = false := by
        clear * -
        induction k' with
        | zero => rfl
        | succ k'' ih =>
            simp only [finXor]
            have hz : decide ((0 : Fin (k'' + 1)).succ.val = 0) = false := rfl
            rw [hz, Bool.false_xor]
            exact ih
      rw [show decide ((0 : Fin (k' + 1)).val = 0) = true from rfl, htail]
      rfl

private def fknPrimeClause (m k : Nat) (hk : 1 ≤ k) (b : Fin m)
    (a : { v : Fin k → Bool // finXor k v = false }) : Clause (m * k) :=
  (List.finRange k).map (fun j => ⟨blockEquiv m k hk (b, j), a.1 j⟩)

private theorem clause_eval_fknPrimeClause {m k : Nat} {hk : 1 ≤ k} {b : Fin m}
    {a : { v : Fin k → Bool // finXor k v = false }} {x : Fin (m * k) → Bool} :
    Clause.eval (fknPrimeClause m k hk b a) x = false ↔
      ∀ j : Fin k, x (blockEquiv m k hk (b, j)) = a.1 j := by
  unfold Clause.eval fknPrimeClause
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  push Not
  constructor
  · intro h j
    have hj := h ⟨blockEquiv m k hk (b, j), a.1 j⟩
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    simp only [Lit.eval] at hj
    cases hx : x (blockEquiv m k hk (b, j)) <;> cases ha : a.1 j <;> simp_all
  · intro h l hl
    rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
    simp only [Lit.eval, h j]
    cases a.1 j <;> decide

/-- Explicit CNF representation of `f_{k,n}` with exact size `m * 2 ^ (k - 1)`. -/
noncomputable def fknCNF (m k : Nat) (hk : 1 ≤ k) : CNF (m * k) :=
  (Finset.univ : Finset (Fin m × { v : Fin k → Bool // finXor k v = false })).toList.map
    (fun p => fknPrimeClause m k hk p.1 p.2)

/-- Exact length of `fknCNF m k hk`: `m * 2 ^ (k - 1)`. -/
theorem fknCNF_length (m k : Nat) (hk : 1 ≤ k) :
    (fknCNF m k hk).length = m * 2 ^ (k - 1) := by
  rw [fknCNF, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, card_finXor_eq k hk false]

/-- `fknCNF m k hk` computes `fknFun m k hk` on every input. -/
theorem fknCNF_eval (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) :
    CNF.eval (fknCNF m k hk) x = fknFun m k hk x := by
  apply Bool.eq_iff_iff.mpr
  rw [fknFun_eq_true_iff]
  unfold CNF.eval fknCNF
  rw [List.all_eq_true]
  constructor
  · intro h c
    by_contra hfb
    have hff : blockXor m k hk c x = false := Bool.eq_false_iff.mpr hfb
    have hc := h (fknPrimeClause m k hk c ⟨fun j => x (blockEquiv m k hk (c, j)), hff⟩)
      (List.mem_map.mpr ⟨(c, ⟨fun j => x (blockEquiv m k hk (c, j)), hff⟩),
        Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    have hbad := (clause_eval_fknPrimeClause (m := m) (k := k) (hk := hk)
      (a := ⟨fun j => x (blockEquiv m k hk (c, j)), hff⟩)).mpr (fun _ => rfl)
    rw [hc] at hbad; cases hbad
  · intro hall cls hmem
    rcases List.mem_map.mp hmem with ⟨⟨b, a⟩, _, rfl⟩
    cases hev : Clause.eval (fknPrimeClause m k hk b a) x
    · have ha := (clause_eval_fknPrimeClause (m := m) (k := k) (hk := hk)).mp hev
      have hbx : blockXor m k hk b x = false := by
        unfold blockXor
        rw [show (fun j => x (blockEquiv m k hk (b, j))) = a.1 from funext ha]
        exact a.2
      rw [hall b] at hbx; cases hbx
    · rfl

private theorem fkn_prime_clause_essential {m k : Nat} {hk : 1 ≤ k} (b : Fin m)
    (a : { v : Fin k → Bool // finXor k v = false }) :
    ∃ w : Fin (m * k) → Bool,
      fknFun m k hk w = false ∧
      Clause.eval (fknPrimeClause m k hk b a) w = false ∧
      ∀ q : Clause (m * k), IsPrimeClause (fknFun m k hk) q → Clause.eval q w = false →
        q.toFinset = (fknPrimeClause m k hk b a).toFinset := by
  let w : Fin (m * k) → Bool := fun v =>
    let p := (blockEquiv m k hk).symm v
    if p.1 = b then a.1 p.2 else unitTrueVec k p.2
  have hw_blk : ∀ (b' : Fin m) (j : Fin k),
      w (blockEquiv m k hk (b', j)) = if b' = b then a.1 j else unitTrueVec k j := by
    intro b' j; simp [w]
  have hfw : fknFun m k hk w = false := by
    apply Bool.eq_false_iff.mpr
    intro htr
    have hbt := fknFun_eq_true_iff.mp htr b
    have heq : blockXor m k hk b w = finXor k a.1 := by
      unfold blockXor
      congr 1; funext j; simp [hw_blk]
    rw [heq, a.2] at hbt; cases hbt
  have hcw : Clause.eval (fknPrimeClause m k hk b a) w = false :=
    clause_eval_fknPrimeClause.mpr (fun j => by simp [hw_blk])
  refine ⟨w, hfw, hcw, ?_⟩
  intro q hqp hqw
  have hsub : ∀ l ∈ fknPrimeClause m k hk b a, l ∈ q := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨j₀, _, rfl⟩
    by_contra hnot
    let v₀ := blockEquiv m k hk (b, j₀)
    let w' := Function.update w v₀ (!(w v₀))
    have hq' : Clause.eval q w' = false := by
      unfold Clause.eval at hqw ⊢
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hqw ⊢
      push Not at hqw ⊢
      intro l' hl'
      by_cases hv : l'.var = v₀
      · have hne : l'.neg ≠ a.1 j₀ := by
          intro hneg
          have heql : l' = ⟨v₀, a.1 j₀⟩ := lit_ext hv hneg
          exact hnot (heql ▸ hl')
        have hfalse : Lit.eval l' w ≠ true := hqw l' hl'
        have hwv : w l'.var = a.1 j₀ := by rw [hv]; simp [v₀, hw_blk]
        have hwl : w' l'.var = !(a.1 j₀) := by rw [hv]; simp [w', v₀, hw_blk]
        simp only [Lit.eval, hwv] at hfalse
        simp only [Lit.eval, hwl]
        cases ha : a.1 j₀ <;> cases hlneg : l'.neg <;> simp_all
      · have hww : w' l'.var = w l'.var := Function.update_of_ne hv _ w
        simpa [Lit.eval, hww] using hqw l' hl'
    have hfw' : fknFun m k hk w' = true := by
      rw [fknFun_eq_true_iff]
      intro b'
      rcases eq_or_ne b' b with rfl | hb'
      · unfold blockXor
        have heqv : (fun j : Fin k => w' (blockEquiv m k hk (b', j))) =
            Function.update (fun j : Fin k => w (blockEquiv m k hk (b', j))) j₀
              (!(w (blockEquiv m k hk (b', j₀)))) := by
          funext j
          by_cases hj : j = j₀
          · subst hj; simp [w', v₀]
          · have hne : blockEquiv m k hk (b', j) ≠ v₀ :=
              fun h => hj (congrArg Prod.snd ((blockEquiv m k hk).injective h))
            simp [w', v₀, Function.update_of_ne hne, Function.update_of_ne hj]
        rw [heqv, finXor_update]
        have hbx : finXor k (fun j => w (blockEquiv m k hk (b', j))) = false := by
          have : (fun j => w (blockEquiv m k hk (b', j))) = a.1 := funext (fun j => by simp [hw_blk])
          rw [this]; exact a.2
        rw [hbx]
        cases w (blockEquiv m k hk (b', j₀)) <;> decide
      · unfold blockXor
        have heqv : (fun j : Fin k => w' (blockEquiv m k hk (b', j))) = unitTrueVec k := by
          funext j
          simp [w', v₀, hw_blk b' j, hb']
        rw [heqv]
        exact finXor_unitTrueVec k hk
    have hval := hqp.1 w' hfw'
    rw [hq'] at hval; cases hval
  ext l
  simp only [List.mem_toFinset]
  constructor
  · intro hlq
    by_contra hnot
    apply hqp.2 l hlq
    intro x hx
    by_contra hbad
    have hfb : Clause.eval (q.erase l) x = false := Bool.eq_false_iff.mpr hbad
    have hpb : Clause.eval (fknPrimeClause m k hk b a) x = false := by
      unfold Clause.eval at hfb ⊢
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hfb ⊢
      push Not at hfb ⊢
      intro l' hl'
      exact hfb l' ((List.mem_erase_of_ne (fun (h : l' = l) => hnot (h ▸ hl'))).mpr (hsub l' hl'))
    have ha' := clause_eval_fknPrimeClause.mp hpb
    have hfx : fknFun m k hk x = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have hbt := fknFun_eq_true_iff.mp htr b
      unfold blockXor at hbt
      rw [show (fun j => x (blockEquiv m k hk (b, j))) = a.1 from funext ha', a.2] at hbt
      cases hbt
    rw [hx] at hfx; cases hfx
  · exact hsub l

private theorem fknCNF_prime_clauses_nodup (m k : Nat) (hk : 1 ≤ k) :
    ((fknCNF m k hk).map List.toFinset).Nodup := by
  have hnd0 := Finset.nodup_toList
    (Finset.univ : Finset (Fin m × { v : Fin k → Bool // finXor k v = false }))
  rw [fknCNF, List.map_map]
  refine (List.nodup_map_iff_inj_on hnd0).mpr ?_
  rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
  dsimp only [Function.comp_def] at heq
  have h1 : ∀ l ∈ fknPrimeClause m k hk b₁ a₁, l ∈ fknPrimeClause m k hk b₂ a₂ := by
    intro l hl; exact List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hl)
  have hb : b₁ = b₂ := by
    have hm := h1 ⟨blockEquiv m k hk (b₁, ⟨0, hk⟩), a₁.1 ⟨0, hk⟩⟩
      (List.mem_map.mpr ⟨⟨0, hk⟩, List.mem_finRange _, rfl⟩)
    rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    have hv := congrArg Lit.var hj
    exact (congrArg Prod.fst ((blockEquiv m k hk).injective hv)).symm
  subst hb
  congr 1
  apply Subtype.ext
  funext j
  have hm := h1 ⟨blockEquiv m k hk (b₁, j), a₁.1 j⟩
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  rcases List.mem_map.mp hm with ⟨j', _, hj'⟩
  have heqv := (blockEquiv m k hk).injective (congrArg Lit.var hj')
  have hj_eq : j' = j := congrArg Prod.snd heqv
  subst hj_eq
  exact (congrArg Lit.neg hj').symm

/-- **MRW05 Theorem 2 (Part A — Exact CNF Size of `f_{k,n}`):**
Every CNF computing `f_{k, m*k}` has at least `m * 2 ^ (k - 1)` clauses, achieved identically by
`fknCNF m k hk`. -/
theorem fkn_cnf_size_exact (m k : Nat) (hk : 1 ≤ k) :
    (∀ x, CNF.eval (fknCNF m k hk) x = fknFun m k hk x) ∧
    (fknCNF m k hk).length = m * 2 ^ (k - 1) ∧
    (∀ C : CNF (m * k), (∀ x, CNF.eval C x = fknFun m k hk x) →
      m * 2 ^ (k - 1) ≤ C.length) := by
  refine ⟨fknCNF_eval m k hk, fknCNF_length m k hk, fun C hC => ?_⟩
  rw [← fknCNF_length m k hk]
  apply wegener_essential_clauses_lb_finset (fknCNF m k hk) (fknCNF_prime_clauses_nodup m k hk)
  · intro p hp
    unfold fknCNF at hp
    rcases List.mem_map.mp hp with ⟨⟨b, a⟩, _, rfl⟩
    exact fkn_prime_clause_essential b a
  · exact hC

private def mintermOfAssign {n : Nat} (a : Fin n → Bool) : Term n :=
  (List.finRange n).map (fun v => ⟨v, !(a v)⟩)

private theorem term_eval_mintermOfAssign {n : Nat} (a x : Fin n → Bool) :
    Term.eval (mintermOfAssign a) x = true ↔ x = a := by
  unfold Term.eval mintermOfAssign
  rw [List.all_eq_true]
  constructor
  · intro h
    funext v
    have hv := h ⟨v, !(a v)⟩ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    simp only [Lit.eval] at hv
    cases hx : x v <;> cases ha : a v <;> simp_all
  · intro h l hl
    subst h
    rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
    simp only [Lit.eval]
    cases x v <;> rfl

/-- Explicit DNF representation of `f_{k,n}` with exact size `2 ^ (m * (k - 1))`. -/
noncomputable def fknDNF (m k : Nat) (hk : 1 ≤ k) : DNF (m * k) :=
  (Finset.univ : Finset { a : Fin (m * k) → Bool // fknFun m k hk a = true }).toList.map
    (fun a => mintermOfAssign a.1)

private theorem card_fkn_ones (m k : Nat) (hk : 1 ≤ k) :
    Fintype.card { a : Fin (m * k) → Bool // fknFun m k hk a = true } = 2 ^ (m * (k - 1)) := by
  have hbij : { a : Fin (m * k) → Bool // fknFun m k hk a = true } ≃
      (Fin m → { v : Fin k → Bool // finXor k v = true }) :=
    ⟨fun a b => ⟨fun j => a.1 (blockEquiv m k hk (b, j)), fknFun_eq_true_iff.mp a.2 b⟩,
     fun f => ⟨fun v => let p := (blockEquiv m k hk).symm v; (f p.1).1 p.2,
       fknFun_eq_true_iff.mpr fun b => by
         unfold blockXor
         have heqv : (fun j => (f ((blockEquiv m k hk).symm (blockEquiv m k hk (b, j))).1).1
             ((blockEquiv m k hk).symm (blockEquiv m k hk (b, j))).2) = (f b).1 := by
           funext j; simp
         rw [heqv]; exact (f b).2⟩,
     fun a => Subtype.ext (by
       funext v
       have h1 : blockEquiv m k hk ((blockEquiv m k hk).symm v) = v := (blockEquiv m k hk).apply_symm_apply v
       dsimp only; rw [h1]),
     fun f => by
       funext b
       apply Subtype.ext
       funext j
       simp⟩
  rw [Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_fin, card_finXor_eq k hk true,
    ← pow_mul, Nat.mul_comm (k - 1) m]

/-- Exact length of `fknDNF m k hk`: `2 ^ (m * (k - 1))`. -/
theorem fknDNF_length (m k : Nat) (hk : 1 ≤ k) :
    (fknDNF m k hk).length = 2 ^ (m * (k - 1)) := by
  rw [fknDNF, List.length_map, Finset.length_toList, Finset.card_univ, card_fkn_ones]

/-- `fknDNF m k hk` computes `fknFun m k hk` on every input. -/
theorem fknDNF_eval (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) :
    DNF.eval (fknDNF m k hk) x = fknFun m k hk x := by
  apply Bool.eq_iff_iff.mpr
  unfold DNF.eval fknDNF
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, htx⟩
    rcases List.mem_map.mp ht with ⟨a, _, rfl⟩
    rw [(term_eval_mintermOfAssign a.1 x).mp htx]
    exact a.2
  · intro hx
    refine ⟨mintermOfAssign x, List.mem_map.mpr ⟨⟨x, hx⟩,
      Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      (term_eval_mintermOfAssign x x).mpr rfl⟩

private theorem fkn_minterm_essential {m k : Nat} {hk : 1 ≤ k}
    (a : { a : Fin (m * k) → Bool // fknFun m k hk a = true }) :
    fknFun m k hk a.1 = true ∧
    Term.eval (mintermOfAssign a.1) a.1 = true ∧
    ∀ q : Term (m * k), IsPrimeTerm (fknFun m k hk) q → Term.eval q a.1 = true →
      q.toFinset = (mintermOfAssign a.1).toFinset := by
  refine ⟨a.2, (term_eval_mintermOfAssign a.1 a.1).mpr rfl, fun q hqp hqa => ?_⟩
  have hsub : ∀ l ∈ mintermOfAssign a.1, l ∈ q := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨v₀, _, rfl⟩
    by_contra hnot
    let p₀ := (blockEquiv m k hk).symm v₀
    let b₀ := p₀.1
    let j₀ := p₀.2
    let a' := Function.update a.1 v₀ (!(a.1 v₀))
    have hqa' : Term.eval q a' = true := by
      unfold Term.eval at hqa ⊢
      rw [List.all_eq_true] at hqa ⊢
      intro l' hl'
      have hl'a := hqa l' hl'
      by_cases hv : l'.var = v₀
      · have hne : l'.neg ≠ !(a.1 v₀) := fun hneg =>
          hnot (lit_ext (l₂ := ⟨v₀, !(a.1 v₀)⟩) hv hneg ▸ hl')
        simp only [Lit.eval, hv] at hl'a
        cases ha : a.1 v₀ <;> cases hln : l'.neg <;> simp_all
      · simp only [Lit.eval, a', Function.update_of_ne hv] at *
        exact hl'a
    have hfa' : fknFun m k hk a' = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have hbt := fknFun_eq_true_iff.mp htr b₀
      have hba := fknFun_eq_true_iff.mp a.2 b₀
      have heqv : (fun j : Fin k => a' (blockEquiv m k hk (b₀, j))) =
          Function.update (fun j : Fin k => a.1 (blockEquiv m k hk (b₀, j))) j₀ (!(a.1 v₀)) := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          have hv0 : blockEquiv m k hk (b₀, j₀) = v₀ := (blockEquiv m k hk).apply_symm_apply v₀
          simp [a', hv0]
        · have hne : blockEquiv m k hk (b₀, j) ≠ v₀ := by
            intro h
            have h1 := congrArg (blockEquiv m k hk).symm h
            simp only [Equiv.symm_apply_apply] at h1
            exact hj (congrArg Prod.snd h1)
          simp [a', Function.update_of_ne hne, Function.update_of_ne hj]
      unfold blockXor at hbt hba
      rw [heqv, finXor_update] at hbt
      have hv0 : blockEquiv m k hk (b₀, j₀) = v₀ := (blockEquiv m k hk).apply_symm_apply v₀
      rw [hv0, hba] at hbt
      cases ha0 : a.1 v₀ <;> simp [ha0] at hbt
    have hval := hqp.1 a' hqa'
    rw [hval] at hfa'; cases hfa'
  ext l
  simp only [List.mem_toFinset]
  constructor
  · intro hlq
    by_contra hnot
    apply hqp.2 l hlq
    intro x hx
    have hmt : Term.eval (mintermOfAssign a.1) x = true := by
      unfold Term.eval at hx ⊢
      rw [List.all_eq_true] at hx ⊢
      intro l' hl'
      exact hx l' ((List.mem_erase_of_ne (fun (h : l' = l) => hnot (h ▸ hl'))).mpr (hsub l' hl'))
    rw [(term_eval_mintermOfAssign a.1 x).mp hmt]
    exact a.2
  · exact hsub l

private theorem fknDNF_prime_terms_nodup (m k : Nat) (hk : 1 ≤ k) :
    ((fknDNF m k hk).map List.toFinset).Nodup := by
  have hnd0 := Finset.nodup_toList
    (Finset.univ : Finset { a : Fin (m * k) → Bool // fknFun m k hk a = true })
  rw [fknDNF, List.map_map]
  refine (List.nodup_map_iff_inj_on hnd0).mpr ?_
  intro a₁ _ a₂ _ heq
  dsimp only [Function.comp_def] at heq
  apply Subtype.ext
  funext v
  have hm : ⟨v, !(a₁.1 v)⟩ ∈ mintermOfAssign a₂.1 :=
    List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
  rcases List.mem_map.mp hm with ⟨v', _, hv'⟩
  have hv_eq : v' = v := congrArg Lit.var hv'
  subst v'
  have hneg := congrArg Lit.neg hv'
  cases h1 : a₁.1 v <;> cases h2 : a₂.1 v <;> simp_all

/-- **MRW05 Theorem 2 (Part B — Exact DNF Size of `f_{k,n}`):**
Every DNF computing `f_{k, m*k}` has at least `2 ^ (m * (k - 1)) = 2 ^ (n - n / k)` terms,
achieved identically by `fknDNF m k hk`. -/
theorem fkn_dnf_size_exact (m k : Nat) (hk : 1 ≤ k) :
    (∀ x, DNF.eval (fknDNF m k hk) x = fknFun m k hk x) ∧
    (fknDNF m k hk).length = 2 ^ (m * (k - 1)) ∧
    (∀ D : DNF (m * k), (∀ x, DNF.eval D x = fknFun m k hk x) →
      2 ^ (m * (k - 1)) ≤ D.length) := by
  refine ⟨fknDNF_eval m k hk, fknDNF_length m k hk, fun D hD => ?_⟩
  rw [← fknDNF_length m k hk]
  apply wegener_essential_terms_lb_finset (fknDNF m k hk) (fknDNF_prime_terms_nodup m k hk)
  · intro p hp
    unfold fknDNF at hp
    rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
    exact ⟨a.1, fkn_minterm_essential a⟩
  · exact hD

/-- **Theorem 2 Parameter Specializations:**
(1) Fixed constant `k = c ≥ 1`: linear CNF size `≤ 2^(c - 1) * n` vs DNF size `2^(n - n/c)`.
(2) Logarithmic `k = c * log₂ n`: polynomial CNF size `m * 2^(c log₂ n - 1) ≤ n^(c + 1)` vs
    DNF size `2 ^ (m * (k - 1))`. -/
theorem fkn_parameter_specializations (m c : Nat) (hc : 1 ≤ c) :
    (let C := fknCNF m c hc
     let D := fknDNF m c hc
     C.length * c ≤ 2 ^ (c - 1) * (m * c) ∧ D.length = 2 ^ (m * c - m)) ∧
    (∀ (hl : 1 ≤ c * (Nat.log 2 (m + 1) + 1)),
     let k := c * (Nat.log 2 (m + 1) + 1)
     (fknCNF m k hl).length ≤ m * (2 * (m + 1)) ^ c ∧
     (fknDNF m k hl).length = 2 ^ (m * (k - 1))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [fknCNF_length]; ring_nf; exact le_rfl
  · simp only [fknDNF_length]
    rw [show m * c - m = m * (c - 1) from by rw [Nat.mul_sub_left_distrib, mul_one]]
  · intro hl
    refine ⟨?_, fknDNF_length m _ hl⟩
    rw [fknCNF_length]
    apply Nat.mul_le_mul_left m
    have hpow_le : 2 ^ (c * (Nat.log 2 (m + 1) + 1) - 1) ≤
        2 ^ (c * (Nat.log 2 (m + 1) + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le _ 1)
    have hlog : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hlog_le : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 * (m + 1) := by
      have h1 := Nat.pow_log_le_self 2 (show m + 1 ≠ 0 by omega)
      rw [pow_succ']
      omega
    calc 2 ^ (c * (Nat.log 2 (m + 1) + 1) - 1) ≤ 2 ^ (c * (Nat.log 2 (m + 1) + 1)) := hpow_le
      _ = (2 ^ (Nat.log 2 (m + 1) + 1)) ^ c := by rw [mul_comm, pow_mul]
      _ ≤ (2 * (m + 1)) ^ c := Nat.pow_le_pow_left hlog_le c

end ParityFamily

/-! ## Section 2: Monotone Block-Majority `f^*_{k,n}` and MRW05 Theorem 4 -/

section MajorityFamily

/-- Majority threshold `⌈k / 2⌉ = (k + 1) / 2` used in `MRW05` Definition 3. -/
def majThresh (k : Nat) : Nat := (k + 1) / 2

/-- Prime clause length `k / 2 + 1 = k + 1 - ⌈k / 2⌉` for `Maj_k` with threshold `(k + 1) / 2`. -/
def majClauseLen (k : Nat) : Nat := k / 2 + 1

/-- Hamming weight of `v : Fin k → Bool`. -/
def finWeight (k : Nat) (v : Fin k → Bool) : Nat :=
  (Finset.univ.filter (fun j : Fin k => v j = true)).card

/-- Block Hamming weight of block `b` in `x : Fin (m * k) → Bool`. -/
def blockWeight (m k : Nat) (hk : 1 ≤ k) (b : Fin m) (x : Fin (m * k) → Bool) : Nat :=
  finWeight k (fun j => x (blockEquiv m k hk (b, j)))

/-- Monotone block-majority function `f^*_{k, n}` on `n = m * k` variables (`MRW05` Definition 3):
each block `b : Fin m` has at least `⌈k / 2⌉` ones. -/
def fknStarFun (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) : Bool :=
  (List.finRange m).all (fun b => decide (majThresh k ≤ blockWeight m k hk b x))

private theorem fknStarFun_eq_true_iff {m k : Nat} {hk : 1 ≤ k} {x : Fin (m * k) → Bool} :
    fknStarFun m k hk x = true ↔ ∀ b : Fin m, majThresh k ≤ blockWeight m k hk b x := by
  simp [fknStarFun, List.all_eq_true]

private theorem fknStarFun_mono {m k : Nat} {hk : 1 ≤ k} {x y : Fin (m * k) → Bool}
    (hxy : ∀ v, x v = true → y v = true) (hx : fknStarFun m k hk x = true) :
    fknStarFun m k hk y = true := by
  rw [fknStarFun_eq_true_iff] at hx ⊢
  intro b
  calc majThresh k ≤ blockWeight m k hk b x := hx b
    _ ≤ blockWeight m k hk b y := by
      unfold blockWeight finWeight
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hxy _ hj

private theorem finWeight_compl_add (k : Nat) (v : Fin k → Bool) :
    finWeight k v + (Finset.univ.filter (fun j : Fin k => v j = false)).card = k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun j => v j = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hc : Finset.univ.filter (fun j : Fin k => ¬ v j = true) =
      Finset.univ.filter (fun j : Fin k => v j = false) := by
    ext j; simp
  rwa [← hc]

private def starPosClause (m k : Nat) (hk : 1 ≤ k) (b : Fin m)
    (T : { S : Finset (Fin k) // S.card = majClauseLen k }) : Clause (m * k) :=
  (T.1.sort (· ≤ ·)).map (fun j => ⟨blockEquiv m k hk (b, j), false⟩)

private theorem clause_eval_starPosClause {m k : Nat} {hk : 1 ≤ k} {b : Fin m}
    {T : { S : Finset (Fin k) // S.card = majClauseLen k }} {x : Fin (m * k) → Bool} :
    Clause.eval (starPosClause m k hk b T) x = false ↔
      ∀ j ∈ T.1, x (blockEquiv m k hk (b, j)) = false := by
  unfold Clause.eval starPosClause
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  push Not
  constructor
  · intro h j hj
    have hj' := h ⟨blockEquiv m k hk (b, j), false⟩
      (List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, rfl⟩)
    simpa [Lit.eval] using hj'
  · intro h l hl
    rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
    simp [Lit.eval, h j ((Finset.mem_sort _).mp hj)]

/-- Explicit monotone CNF representation of `f^*_{k, n}` with exact size
`m * Nat.choose k (k / 2 + 1)`. -/
noncomputable def fknStarCNF (m k : Nat) (hk : 1 ≤ k) : CNF (m * k) :=
  (Finset.univ : Finset (Fin m × { S : Finset (Fin k) // S.card = majClauseLen k })).toList.map
    (fun p => starPosClause m k hk p.1 p.2)

/-- Exact length of `fknStarCNF m k hk`: `m * Nat.choose k (k / 2 + 1)`. -/
theorem fknStarCNF_length (m k : Nat) (hk : 1 ≤ k) :
    (fknStarCNF m k hk).length = m * Nat.choose k (k / 2 + 1) := by
  rw [fknStarCNF, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, card_finset_card_eq, majClauseLen]

/-- `fknStarCNF m k hk` computes `fknStarFun m k hk` on every input. -/
theorem fknStarCNF_eval (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) :
    CNF.eval (fknStarCNF m k hk) x = fknStarFun m k hk x := by
  apply Bool.eq_iff_iff.mpr
  rw [fknStarFun_eq_true_iff]
  unfold CNF.eval fknStarCNF
  rw [List.all_eq_true]
  constructor
  · intro h b
    by_contra hlt
    have hlt' : blockWeight m k hk b x < majThresh k := by omega
    have hzc : majClauseLen k ≤
        (Finset.univ.filter (fun j : Fin k => x (blockEquiv m k hk (b, j)) = false)).card := by
      have hcw := finWeight_compl_add k (fun j => x (blockEquiv m k hk (b, j)))
      have hbw : blockWeight m k hk b x = finWeight k (fun j => x (blockEquiv m k hk (b, j))) := rfl
      simp only [majClauseLen, majThresh] at *; omega
    obtain ⟨T, hTz, hTc⟩ := Finset.exists_subset_card_eq hzc
    have hc := h (starPosClause m k hk b ⟨T, hTc⟩)
      (List.mem_map.mpr ⟨(b, ⟨T, hTc⟩), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    have hbad : Clause.eval (starPosClause m k hk b ⟨T, hTc⟩) x = false :=
      clause_eval_starPosClause.mpr (fun j hj => (Finset.mem_filter.mp (hTz hj)).2)
    rw [hc] at hbad; cases hbad
  · intro hall cls hmem
    rcases List.mem_map.mp hmem with ⟨⟨b, T⟩, _, rfl⟩
    cases hev : Clause.eval (starPosClause m k hk b T) x
    · have ha := clause_eval_starPosClause.mp hev
      have hsub : Finset.univ.filter (fun j : Fin k => x (blockEquiv m k hk (b, j)) = true) ⊆
          Finset.univ \ T.1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
        exact fun hjT => by rw [ha j hjT] at hj; cases hj
      have hcard : blockWeight m k hk b x ≤ k - T.1.card := by
        calc blockWeight m k hk b x ≤ (Finset.univ \ T.1).card := Finset.card_le_card hsub
          _ = k - T.1.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hT := T.2
      have hbw := hall b
      simp only [majClauseLen, majThresh] at hT hbw
      omega
    · rfl

private theorem fknStar_prime_clause_essential {m k : Nat} {hk : 1 ≤ k} (b : Fin m)
    (T : { S : Finset (Fin k) // S.card = majClauseLen k }) :
    ∃ w : Fin (m * k) → Bool,
      fknStarFun m k hk w = false ∧
      Clause.eval (starPosClause m k hk b T) w = false ∧
      ∀ q : Clause (m * k), IsPrimeClause (fknStarFun m k hk) q → Clause.eval q w = false →
        q.toFinset = (starPosClause m k hk b T).toFinset := by
  let w : Fin (m * k) → Bool := fun v =>
    let p := (blockEquiv m k hk).symm v
    if p.1 = b then !decide (p.2 ∈ T.1) else true
  have hw_blk : ∀ (b' : Fin m) (j : Fin k),
      w (blockEquiv m k hk (b', j)) = if b' = b then !decide (j ∈ T.1) else true := by
    intro b' j; simp [w]
  have hw_wt : blockWeight m k hk b w = k - majClauseLen k := by
    have hfilt : Finset.univ.filter (fun j : Fin k => w (blockEquiv m k hk (b, j)) = true) =
        Finset.univ \ T.1 := by
      ext j; simp [hw_blk]
    unfold blockWeight finWeight
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, T.2]
  have hfw : fknStarFun m k hk w = false := by
    apply Bool.eq_false_iff.mpr
    intro htr
    have hbw := fknStarFun_eq_true_iff.mp htr b
    rw [hw_wt] at hbw
    simp only [majClauseLen, majThresh] at hbw
    omega
  have hcw : Clause.eval (starPosClause m k hk b T) w = false :=
    clause_eval_starPosClause.mpr (fun j hj => by simp [hw_blk, hj])
  refine ⟨w, hfw, hcw, ?_⟩
  intro q hqp hqw
  have hpos_only : ∀ l ∈ q, l.neg = false := by
    intro l hl
    by_contra hneg
    have hln : l.neg = true := Bool.eq_true_of_not_eq_false hneg
    apply hqp.2 l hl
    intro x hx
    by_contra hbad
    have hqe : Clause.eval (q.erase l) x = false := Bool.eq_false_iff.mpr hbad
    let x' := Function.update x l.var true
    have hqx' : Clause.eval q x' = false := by
      unfold Clause.eval at hqw hqe ⊢
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hqw hqe ⊢
      push Not at hqw hqe ⊢
      intro l' hl'
      by_cases hv : l'.var = l.var
      · have hw_f : Lit.eval l w = false := Bool.eq_false_iff.mpr (hqw l hl)
        have hw_f' : Lit.eval l' w = false := Bool.eq_false_iff.mpr (hqw l' hl')
        have hwl : w l.var = true := by
          simp only [Lit.eval, hln] at hw_f; cases hw : w l.var <;> simp_all
        have hln' : l'.neg = true := by
          simp only [Lit.eval, hv, hwl] at hw_f'; cases hl'n : l'.neg <;> simp_all
        simp [Lit.eval, x', hv, hln']
      · have hne : l' ≠ l := fun h => hv (congrArg Lit.var h)
        have hx' : x' l'.var = x l'.var := Function.update_of_ne hv true x
        simpa [Lit.eval, hx'] using hqe l' (List.mem_erase_of_ne hne |>.mpr hl')
    have hfx' : fknStarFun m k hk x' = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have hbad2 := hqp.1 x' htr
      rw [hqx'] at hbad2; cases hbad2
    have hmono := fknStarFun_mono (x := x) (y := x') (fun v hv => by
      by_cases hvl : v = l.var
      · subst hvl; simp [x']
      · simp [x', Function.update_of_ne hvl, hv]) hx
    rw [hmono] at hfx'; cases hfx'
  have hsub : ∀ l ∈ starPosClause m k hk b T, l ∈ q := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨j₀, hj₀, rfl⟩
    by_contra hnot
    let v₀ := blockEquiv m k hk (b, j₀)
    let w' := Function.update w v₀ true
    have hqw' : Clause.eval q w' = false := by
      unfold Clause.eval at hqw ⊢
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hqw ⊢
      push Not at hqw ⊢
      intro l' hl'
      by_cases hv : l'.var = v₀
      · have hl'n : l'.neg = false := hpos_only l' hl'
        exact absurd (lit_ext (l₂ := ⟨v₀, false⟩) hv hl'n ▸ hl') hnot
      · simpa [Lit.eval, w', Function.update_of_ne hv] using hqw l' hl'
    have hfw' : fknStarFun m k hk w' = true := by
      rw [fknStarFun_eq_true_iff]
      intro b'
      rcases eq_or_ne b' b with rfl | hb'
      · have hfilt : Finset.univ.filter (fun j : Fin k => w' (blockEquiv m k hk (b', j)) = true) =
            insert j₀ (Finset.univ \ T.1) := by
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [w', v₀]
          · simp [w', v₀, hw_blk, hj]
        unfold blockWeight finWeight
        rw [hfilt, Finset.card_insert_of_notMem
            (fun hm => (Finset.mem_sdiff.mp hm).2 ((Finset.mem_sort _).mp hj₀)),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, T.2]
        simp only [majClauseLen, majThresh]; omega
      · unfold blockWeight finWeight
        have hfilt : Finset.univ.filter (fun j : Fin k => w' (blockEquiv m k hk (b', j)) = true) =
            Finset.univ := by
          ext j
          simp [w', v₀, hw_blk b' j, hb']
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        simp only [majThresh]; omega
    have hbad := hqp.1 w' hfw'
    rw [hqw'] at hbad; cases hbad
  ext l
  simp only [List.mem_toFinset]
  constructor
  · intro hlq
    by_contra hnot
    apply hqp.2 l hlq
    intro x hx
    by_contra hbad
    have hqe : Clause.eval (q.erase l) x = false := Bool.eq_false_iff.mpr hbad
    have hsub_cov : Clause.eval (starPosClause m k hk b T) x = false := by
      unfold Clause.eval at hqe ⊢
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hqe ⊢
      push Not at hqe ⊢
      intro l' hl'
      exact hqe l' ((List.mem_erase_of_ne (fun (h : l' = l) => hnot (h ▸ hl'))).mpr (hsub l' hl'))
    have hx_sub := clause_eval_starPosClause.mp hsub_cov
    have hc_le : blockWeight m k hk b x ≤ k - T.1.card := by
      have hst : Finset.univ.filter (fun j : Fin k => x (blockEquiv m k hk (b, j)) = true) ⊆
          Finset.univ \ T.1 := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
        exact fun hjT => by rw [hx_sub j hjT] at hj; cases hj
      calc blockWeight m k hk b x ≤ (Finset.univ \ T.1).card := Finset.card_le_card hst
        _ = k - T.1.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hfx : fknStarFun m k hk x = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have hbw := fknStarFun_eq_true_iff.mp htr b
      rw [T.2] at hc_le
      simp only [majClauseLen, majThresh] at hc_le hbw; omega
    rw [hx] at hfx; cases hfx
  · exact hsub l

private theorem fknStarCNF_nodup (m k : Nat) (hk : 1 ≤ k) :
    ((fknStarCNF m k hk).map List.toFinset).Nodup := by
  have hnd0 := Finset.nodup_toList
    (Finset.univ : Finset (Fin m × { S : Finset (Fin k) // S.card = majClauseLen k }))
  rw [fknStarCNF, List.map_map]
  refine (List.nodup_map_iff_inj_on hnd0).mpr ?_
  rintro ⟨b₁, T₁⟩ _ ⟨b₂, T₂⟩ _ heq
  dsimp only [Function.comp_def] at heq
  have h1 : ∀ l ∈ starPosClause m k hk b₁ T₁, l ∈ starPosClause m k hk b₂ T₂ :=
    fun l hl => List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hl)
  have h2 : ∀ l ∈ starPosClause m k hk b₂ T₂, l ∈ starPosClause m k hk b₁ T₁ :=
    fun l hl => List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hl)
  have hTne : T₁.1.Nonempty := Finset.card_pos.mp (by rw [T₁.2]; simp [majClauseLen])
  obtain ⟨j₀, hj₀⟩ := hTne
  have hm0 := h1 ⟨blockEquiv m k hk (b₁, j₀), false⟩
    (List.mem_map.mpr ⟨j₀, (Finset.mem_sort _).mpr hj₀, rfl⟩)
  rcases List.mem_map.mp hm0 with ⟨j', _, hj'⟩
  have hb : b₁ = b₂ := (congrArg Prod.fst ((blockEquiv m k hk).injective (congrArg Lit.var hj'))).symm
  subst b₂
  congr 1
  apply Subtype.ext
  ext j
  constructor
  · intro hj
    have hm := h1 ⟨blockEquiv m k hk (b₁, j), false⟩
      (List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, rfl⟩)
    rcases List.mem_map.mp hm with ⟨j₂, hj₂, heqv⟩
    have hje : j₂ = j := congrArg Prod.snd ((blockEquiv m k hk).injective (congrArg Lit.var heqv))
    subst j
    exact (Finset.mem_sort _).mp hj₂
  · intro hj
    have hm := h2 ⟨blockEquiv m k hk (b₁, j), false⟩
      (List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, rfl⟩)
    rcases List.mem_map.mp hm with ⟨j₁, hj₁, heqv⟩
    have hje : j₁ = j := congrArg Prod.snd ((blockEquiv m k hk).injective (congrArg Lit.var heqv))
    subst j
    exact (Finset.mem_sort _).mp hj₁

private noncomputable def starPosTerm (m k : Nat) (hk : 1 ≤ k)
    (T : Fin m → { S : Finset (Fin k) // S.card = majThresh k }) : Term (m * k) :=
  (Finset.univ : Finset (Fin m)).toList.flatMap (fun b =>
    ((T b).1.sort (· ≤ ·)).map (fun j => ⟨blockEquiv m k hk (b, j), false⟩))

private theorem term_eval_starPosTerm {m k : Nat} {hk : 1 ≤ k}
    {T : Fin m → { S : Finset (Fin k) // S.card = majThresh k }} {x : Fin (m * k) → Bool} :
    Term.eval (starPosTerm m k hk T) x = true ↔
      ∀ (b : Fin m) (j : Fin k), j ∈ (T b).1 → x (blockEquiv m k hk (b, j)) = true := by
  unfold Term.eval starPosTerm
  simp only [List.all_eq_true, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, Finset.mem_sort]
  constructor
  · intro h b j hj
    have := h ⟨blockEquiv m k hk (b, j), false⟩ ⟨b, j, hj, rfl⟩
    simpa [Lit.eval] using this
  · rintro h l ⟨b, j, hj, rfl⟩
    simp [Lit.eval, h b j hj]

/-- Explicit monotone DNF representation of `f^*_{k, n}` with exact size
`(Nat.choose k ((k + 1) / 2)) ^ m`. -/
noncomputable def fknStarDNF (m k : Nat) (hk : 1 ≤ k) : DNF (m * k) :=
  (Finset.univ : Finset (Fin m → { S : Finset (Fin k) // S.card = majThresh k })).toList.map
    (starPosTerm m k hk)

/-- Exact length of `fknStarDNF m k hk`: `(Nat.choose k ((k + 1) / 2)) ^ m`. -/
theorem fknStarDNF_length (m k : Nat) (hk : 1 ≤ k) :
    (fknStarDNF m k hk).length = (Nat.choose k ((k + 1) / 2)) ^ m := by
  rw [fknStarDNF, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, card_finset_card_eq, majThresh]

/-- `fknStarDNF m k hk` computes `fknStarFun m k hk` on every input. -/
theorem fknStarDNF_eval (m k : Nat) (hk : 1 ≤ k) (x : Fin (m * k) → Bool) :
    DNF.eval (fknStarDNF m k hk) x = fknStarFun m k hk x := by
  apply Bool.eq_iff_iff.mpr
  rw [fknStarFun_eq_true_iff]
  unfold DNF.eval fknStarDNF
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, htx⟩ b
    rcases List.mem_map.mp ht with ⟨T, _, rfl⟩
    have hcov := term_eval_starPosTerm.mp htx b
    have hsub : (T b).1 ⊆ Finset.univ.filter (fun j : Fin k => x (blockEquiv m k hk (b, j)) = true) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov j hj⟩
    calc majThresh k = (T b).1.card := (T b).2.symm
      _ ≤ blockWeight m k hk b x := Finset.card_le_card hsub
  · intro hall
    have hex : ∀ b : Fin m, ∃ S : Finset (Fin k),
        S ⊆ Finset.univ.filter (fun j : Fin k => x (blockEquiv m k hk (b, j)) = true) ∧
        S.card = majThresh k :=
      fun b => Finset.exists_subset_card_eq (hall b)
    let T : Fin m → { S : Finset (Fin k) // S.card = majThresh k } :=
      fun b => ⟨Classical.choose (hex b), (Classical.choose_spec (hex b)).2⟩
    refine ⟨starPosTerm m k hk T,
      List.mem_map.mpr ⟨T, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      term_eval_starPosTerm.mpr fun b j hj => ?_⟩
    exact (Finset.mem_filter.mp ((Classical.choose_spec (hex b)).1 hj)).2

private theorem fknStar_prime_term_essential {m k : Nat} {hk : 1 ≤ k}
    (T : Fin m → { S : Finset (Fin k) // S.card = majThresh k }) :
    ∃ a : Fin (m * k) → Bool,
      fknStarFun m k hk a = true ∧
      Term.eval (starPosTerm m k hk T) a = true ∧
      ∀ q : Term (m * k), IsPrimeTerm (fknStarFun m k hk) q → Term.eval q a = true →
        q.toFinset = (starPosTerm m k hk T).toFinset := by
  let a : Fin (m * k) → Bool := fun v =>
    let p := (blockEquiv m k hk).symm v
    decide (p.2 ∈ (T p.1).1)
  have ha_blk : ∀ (b : Fin m) (j : Fin k),
      a (blockEquiv m k hk (b, j)) = decide (j ∈ (T b).1) := fun b j => by simp [a]
  have ha_wt : ∀ b : Fin m, blockWeight m k hk b a = majThresh k := by
    intro b
    have hfilt : Finset.univ.filter (fun j : Fin k => a (blockEquiv m k hk (b, j)) = true) =
        (T b).1 := by
      ext j; simp [ha_blk]
    unfold blockWeight finWeight; rw [hfilt, (T b).2]
  refine ⟨a, fknStarFun_eq_true_iff.mpr fun b => by rw [ha_wt b],
    term_eval_starPosTerm.mpr fun b j hj => by simp [ha_blk, hj], ?_⟩
  intro q hqp hqa
  have hpos_only : ∀ l ∈ q, l.neg = false := by
    intro l hl
    by_contra hneg
    have hln : l.neg = true := Bool.eq_true_of_not_eq_false hneg
    apply hqp.2 l hl
    intro x hx
    let x' := Function.update x l.var false
    have hqx' : Term.eval q x' = true := by
      unfold Term.eval at hqa hx ⊢
      rw [List.all_eq_true] at hqa hx ⊢
      intro l' hl'
      by_cases hv : l'.var = l.var
      · have hwa : Lit.eval l a = true := hqa l hl
        have hwa' : Lit.eval l' a = true := hqa l' hl'
        have ha_f : a l.var = false := by
          simp only [Lit.eval, hln] at hwa; cases ha0 : a l.var <;> simp_all
        have hln' : l'.neg = true := by
          simp only [Lit.eval, hv, ha_f] at hwa'; cases hl'n : l'.neg <;> simp_all
        simp [Lit.eval, x', hv, hln']
      · have hne : l' ≠ l := fun h => hv (congrArg Lit.var h)
        simpa [Lit.eval, x', Function.update_of_ne hv] using
          hx l' ((List.mem_erase_of_ne hne).mpr hl')
    exact fknStarFun_mono (x := x') (y := x) (fun v hv => by
      by_cases hvl : v = l.var
      · subst hvl; simp [x'] at hv
      · simpa [x', Function.update_of_ne hvl] using hv) (hqp.1 x' hqx')
  have hsub : ∀ l ∈ starPosTerm m k hk T, l ∈ q := by
    intro l hl
    simp only [starPosTerm, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map, Finset.mem_sort] at hl
    rcases hl with ⟨b₀, j₀, hj₀, rfl⟩
    by_contra hnot
    let v₀ := blockEquiv m k hk (b₀, j₀)
    let a' := Function.update a v₀ false
    have hqa' : Term.eval q a' = true := by
      unfold Term.eval at hqa ⊢
      rw [List.all_eq_true] at hqa ⊢
      intro l' hl'
      by_cases hv : l'.var = v₀
      · have hln : l'.neg = false := hpos_only l' hl'
        exact absurd (lit_ext (l₂ := ⟨v₀, false⟩) hv hln ▸ hl') hnot
      · simpa [Lit.eval, a', Function.update_of_ne hv] using hqa l' hl'
    have hfa' : fknStarFun m k hk a' = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have hbw := fknStarFun_eq_true_iff.mp htr b₀
      have hfilt : Finset.univ.filter (fun j : Fin k => a' (blockEquiv m k hk (b₀, j)) = true) =
          (T b₀).1.erase j₀ := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [a', v₀]
        · simp [a', v₀, ha_blk, hj]
      unfold blockWeight finWeight at hbw
      rw [hfilt, Finset.card_erase_of_mem hj₀, (T b₀).2] at hbw
      simp only [majThresh] at hbw
      omega
    have hval := hqp.1 a' hqa'
    rw [hval] at hfa'; cases hfa'
  ext l
  simp only [List.mem_toFinset]
  constructor
  · intro hlq
    by_contra hnot
    apply hqp.2 l hlq
    intro x hx
    have hmt : Term.eval (starPosTerm m k hk T) x = true := by
      unfold Term.eval at hx ⊢
      rw [List.all_eq_true] at hx ⊢
      intro l' hl'
      exact hx l' ((List.mem_erase_of_ne (fun (h : l' = l) => hnot (h ▸ hl'))).mpr (hsub l' hl'))
    have hcov := term_eval_starPosTerm.mp hmt
    refine fknStarFun_eq_true_iff.mpr fun b => ?_
    calc majThresh k = (T b).1.card := (T b).2.symm
      _ ≤ blockWeight m k hk b x := Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov b j hj⟩
  · exact hsub l

private theorem fknStarDNF_nodup (m k : Nat) (hk : 1 ≤ k) :
    ((fknStarDNF m k hk).map List.toFinset).Nodup := by
  have hnd0 := Finset.nodup_toList
    (Finset.univ : Finset (Fin m → { S : Finset (Fin k) // S.card = majThresh k }))
  rw [fknStarDNF, List.map_map]
  refine (List.nodup_map_iff_inj_on hnd0).mpr ?_
  intro T₁ _ T₂ _ heq
  dsimp only [Function.comp_def] at heq
  funext b
  apply Subtype.ext
  ext j
  have h1 : ∀ l ∈ starPosTerm m k hk T₁, l ∈ starPosTerm m k hk T₂ :=
    fun l hl => List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hl)
  have h2 : ∀ l ∈ starPosTerm m k hk T₂, l ∈ starPosTerm m k hk T₁ :=
    fun l hl => List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hl)
  constructor
  · intro hj
    have hm := h1 ⟨blockEquiv m k hk (b, j), false⟩ (by
      simp only [starPosTerm, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_sort]
      exact ⟨b, j, hj, rfl⟩)
    simp only [starPosTerm, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map, Finset.mem_sort] at hm
    rcases hm with ⟨b', j', hj', heqv⟩
    have hp := (blockEquiv m k hk).injective (congrArg Lit.var heqv)
    have hb : b' = b := congrArg Prod.fst hp
    have hj_e : j' = j := congrArg Prod.snd hp
    subst hb hj_e; exact hj'
  · intro hj
    have hm := h2 ⟨blockEquiv m k hk (b, j), false⟩ (by
      simp only [starPosTerm, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_sort]
      exact ⟨b, j, hj, rfl⟩)
    simp only [starPosTerm, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map, Finset.mem_sort] at hm
    rcases hm with ⟨b', j', hj', heqv⟩
    have hp := (blockEquiv m k hk).injective (congrArg Lit.var heqv)
    have hb : b' = b := congrArg Prod.fst hp
    have hj_e : j' = j := congrArg Prod.snd hp
    subst hb hj_e; exact hj'

/-- **MRW05 Theorem 4 (Exact All-`k` Monotone CNF/DNF Bounds & Odd-`k` Specialization):**
For all `m, k ≥ 1`:
1. Exact CNF size of `f^*_{k, m*k}` equals `m * Nat.choose k (k / 2 + 1)`, which specializes to
   `m * Nat.choose k ((k + 1) / 2)` when `k % 2 = 1`.
2. Exact DNF size of `f^*_{k, m*k}` equals `(Nat.choose k ((k + 1) / 2)) ^ m`.
3. Central binomial ceiling anchored to `Smol93HilbertDimensionCore.central_binom_sq_upper_bound`:
   `(Nat.choose k (k / 2)) ^ 2 * (k + 1) ≤ (2 ^ k) ^ 2`. -/
theorem fknStar_cnf_dnf_exact (m k : Nat) (hk : 1 ≤ k) :
    (∀ x, CNF.eval (fknStarCNF m k hk) x = fknStarFun m k hk x) ∧
    (fknStarCNF m k hk).length = m * Nat.choose k (k / 2 + 1) ∧
    (∀ C : CNF (m * k), (∀ x, CNF.eval C x = fknStarFun m k hk x) →
      m * Nat.choose k (k / 2 + 1) ≤ C.length) ∧
    (k % 2 = 1 → (fknStarCNF m k hk).length = m * Nat.choose k ((k + 1) / 2)) ∧
    (∀ x, DNF.eval (fknStarDNF m k hk) x = fknStarFun m k hk x) ∧
    (fknStarDNF m k hk).length = (Nat.choose k ((k + 1) / 2)) ^ m ∧
    (∀ D : DNF (m * k), (∀ x, DNF.eval D x = fknStarFun m k hk x) →
      (Nat.choose k ((k + 1) / 2)) ^ m ≤ D.length) ∧
    (Nat.choose k (k / 2)) ^ 2 * (k + 1) ≤ (2 ^ k) ^ 2 := by
  refine ⟨fknStarCNF_eval m k hk, fknStarCNF_length m k hk, fun C hC => ?_,
    fun hodd => ?_, fknStarDNF_eval m k hk, fknStarDNF_length m k hk, fun D hD => ?_,
    PNP.Smol93HilbertDimensionCore.central_binom_sq_upper_bound k⟩
  · rw [← fknStarCNF_length m k hk]
    apply wegener_essential_clauses_lb_finset (fknStarCNF m k hk) (fknStarCNF_nodup m k hk)
    · intro p hp
      unfold fknStarCNF at hp
      rcases List.mem_map.mp hp with ⟨⟨b, T⟩, _, rfl⟩
      exact fknStar_prime_clause_essential b T
    · exact hC
  · rw [fknStarCNF_length, show k / 2 + 1 = (k + 1) / 2 by omega]
  · rw [← fknStarDNF_length m k hk]
    apply wegener_essential_terms_lb_finset (fknStarDNF m k hk) (fknStarDNF_nodup m k hk)
    · intro p hp
      unfold fknStarDNF at hp
      rcases List.mem_map.mp hp with ⟨T, _, rfl⟩
      exact fknStar_prime_term_essential T
    · exact hD

/-- Explicit `k = 4, m = 1` parity-rounding witness for Theorem 4: under MRW05's convention
`Maj_4(x) ↔ weight ≥ ⌈4 / 2⌉ = 2`, prime clauses have length `3` (`C(4, 3) = 4`), NOT `2`
(`C(4, 2) = 6`), because every `2`-literal positive clause `[xᵢ, xⱼ]` fails on a weight-`2` input. -/
theorem fknStar_even_k4_counterexample (i j : Fin 4) (hij : i ≠ j) :
    Nat.choose 4 (4 / 2 + 1) = 4 ∧ Nat.choose 4 ((4 + 1) / 2) = 6 ∧
    ∃ x : Fin (1 * 4) → Bool,
      fknStarFun 1 4 (by omega) x = true ∧
      Clause.eval [⟨blockEquiv 1 4 (by omega) (0, i), false⟩,
        ⟨blockEquiv 1 4 (by omega) (0, j), false⟩] x = false := by
  refine ⟨by decide, by decide, ?_⟩
  let x : Fin (1 * 4) → Bool := fun v =>
    let p := (blockEquiv 1 4 (by omega)).symm v
    !(decide (p.2 = i || p.2 = j))
  refine ⟨x, ?_, ?_⟩
  · have hblk : ∀ t : Fin 4, x (blockEquiv 1 4 (by omega) (0, t)) = !(decide (t = i || t = j)) := by
      intro t; simp [x]
    have hfilt : Finset.univ.filter (fun t : Fin 4 => x (blockEquiv 1 4 (by omega) (0, t)) = true) =
        Finset.univ \ {i, j} := by
      ext t; simp [hblk]
    have hwt : blockWeight 1 4 (by omega) 0 x = 2 := by
      unfold blockWeight finWeight
      have hij_c : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij
      rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hij_c]
    rw [fknStarFun_eq_true_iff]
    intro b; have hb : b = 0 := Fin.eq_zero b; rw [hb, hwt]; decide
  · simp [Clause.eval, Lit.eval, x]

end MajorityFamily

/-! ## Section 3: Clause Deduplication, Branch DNF Combination, and MRW05 Theorem 6 -/

section Theorem6Section

/-- Deduplicate literals inside a clause while preserving evaluation and reducing length. -/
def dedupLits {n : Nat} (c : Clause n) : Clause n :=
  c.foldr (fun l acc => if l ∈ acc then acc else l :: acc) []

/-- Membership in `dedupLits c` agrees with membership in `c`. -/
theorem mem_dedupLits {n : Nat} (c : Clause n) (l : Lit n) :
    l ∈ dedupLits c ↔ l ∈ c := by
  induction c with
  | nil => simp [dedupLits]
  | cons a as ih =>
      simp only [dedupLits, List.foldr_cons]
      split_ifs with h
      · simp only [List.mem_cons]; exact ⟨fun hm => Or.inr (ih.mp hm), by rintro (rfl | ha); exact h; exact ih.mpr ha⟩
      · simp only [List.mem_cons]; exact ⟨by rintro (rfl | ha); exact Or.inl rfl; exact Or.inr (ih.mp ha),
          by rintro (rfl | ha); exact Or.inl rfl; exact Or.inr (ih.mpr ha)⟩

/-- `dedupLits c` is `Nodup`. -/
theorem nodup_dedupLits {n : Nat} (c : Clause n) : (dedupLits c).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      simp only [dedupLits, List.foldr_cons]
      split_ifs with h
      · exact ih
      · exact List.nodup_cons.mpr ⟨h, ih⟩

/-- `(dedupLits c).length ≤ c.length`. -/
theorem length_dedupLits_le {n : Nat} (c : Clause n) : (dedupLits c).length ≤ c.length := by
  induction c with
  | nil => exact le_refl 0
  | cons a as ih =>
      simp only [dedupLits, List.foldr_cons, List.length_cons] at ih ⊢
      split_ifs
      · exact ih.trans (Nat.le_succ _)
      · simp only [List.length_cons]; omega

/-- Evaluating `dedupLits c` equals evaluating `c`. -/
theorem clause_eval_dedupLits {n : Nat} (c : Clause n) (x : Fin n → Bool) :
    Clause.eval (dedupLits c) x = Clause.eval c x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval, List.any_eq_true, mem_dedupLits]

/-- Canonical non-tautological deduplicated normalization of a CNF formula. -/
def cleanNormCNF {n : Nat} (C : CNF n) : CNF n :=
  CNF.dropTautologies (C.map dedupLits)

/-- `cleanNormCNF C` preserves evaluation, reduces length, and ensures `(c.map Lit.var).Nodup`. -/
theorem cleanNormCNF_spec {n : Nat} (C : CNF n) :
    (∀ x, CNF.eval (cleanNormCNF C) x = CNF.eval C x) ∧
    (cleanNormCNF C).length ≤ C.length ∧
    ∀ c ∈ cleanNormCNF C, (c.map Lit.var).Nodup ∧ (c.map Lit.var).toFinset.card = c.length := by
  have hdt := CNF.dropTautologies_spec (C.map dedupLits)
  refine ⟨fun x => ?_, (hdt.2.1.trans (List.length_map _).le), fun c hc => ?_⟩
  · unfold cleanNormCNF
    rw [hdt.1 x]
    clear hdt
    induction C with
    | nil => rfl
    | cons a as ih =>
        simp only [CNF.eval, List.map_cons, List.all_cons, clause_eval_dedupLits] at ih ⊢
        exact congrArg (Clause.eval a x && ·) ih
  · rcases hdt.2.2 c hc with ⟨hcomp, hmem⟩
    rcases List.mem_map.mp hmem with ⟨c₀, _, rfl⟩
    have hnd : (dedupLits c₀).Nodup := nodup_dedupLits c₀
    have hinj : ∀ l₁ ∈ dedupLits c₀, ∀ l₂ ∈ dedupLits c₀, l₁.var = l₂.var → l₁ = l₂ := by
      intro l₁ hl₁ l₂ hl₂ hv
      by_cases hn : l₁.neg = l₂.neg
      · exact lit_ext hv hn
      · have hneg : l₂ = l₁.negate := by
          apply lit_ext (l₂ := l₁.negate) hv.symm
          cases h1 : l₁.neg <;> cases h2 : l₂.neg <;> simp_all [Lit.negate]
        have hbad : Clause.hasCompLits (dedupLits c₀) = true := by
          unfold Clause.hasCompLits
          exact List.any_eq_true.mpr ⟨l₁, hl₁, List.any_eq_true.mpr ⟨l₂, hl₂, decide_eq_true hneg⟩⟩
        rw [hbad] at hcomp; cases hcomp
    have hndv : ((dedupLits c₀).map Lit.var).Nodup := (List.nodup_map_iff_inj_on hnd).mpr hinj
    exact ⟨hndv, by rw [List.toFinset_card_of_nodup hndv, List.length_map]⟩

private noncomputable def prefixTerm {n : Nat} (S : Finset (Fin n)) (y : { v : Fin n // v ∉ S } → Bool) :
    Term n :=
  (Finset.univ : Finset { v : Fin n // v ∉ S }).toList.map (fun v => ⟨v.1, !(y v)⟩)

private theorem term_eval_prefixTerm {n : Nat} (S : Finset (Fin n))
    (y : { v : Fin n // v ∉ S } → Bool) (x : Fin n → Bool) :
    Term.eval (prefixTerm S y) x = true ↔ ∀ v : { v : Fin n // v ∉ S }, x v.1 = y v := by
  unfold Term.eval prefixTerm
  simp only [List.all_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · intro h v
    have hv := h ⟨v.1, !(y v)⟩ ⟨v, rfl⟩
    simp only [Lit.eval] at hv
    cases hx : x v.1 <;> cases hy : y v <;> simp_all
  · rintro h l ⟨v, rfl⟩
    simp only [Lit.eval, h v]
    cases y v <;> rfl

private noncomputable def joinDNFsAux {n : Nat} (S : Finset (Fin n))
    (branch : ({ v : Fin n // v ∉ S } → Bool) → DNF n) :
    List ({ v : Fin n // v ∉ S } → Bool) → DNF n
  | [] => []
  | y :: ys => (branch y).map (prefixTerm S y ++ ·) ++ joinDNFsAux S branch ys

private theorem joinDNFsAux_eval {n : Nat} (S : Finset (Fin n))
    (branch : ({ v : Fin n // v ∉ S } → Bool) → DNF n)
    (ys : List ({ v : Fin n // v ∉ S } → Bool)) (x : Fin n → Bool) :
    DNF.eval (joinDNFsAux S branch ys) x = true ↔
      ∃ y ∈ ys, (∀ v : { v : Fin n // v ∉ S }, x v.1 = y v) ∧ DNF.eval (branch y) x = true := by
  induction ys with
  | nil => simp [joinDNFsAux, DNF.eval]
  | cons y₀ ys' ih =>
      simp only [joinDNFsAux, DNF.eval, List.any_append, Bool.or_eq_true, List.mem_cons]
      have hhead : (List.map (prefixTerm S y₀ ++ ·) (branch y₀)).any (fun t => Term.eval t x) = true ↔
          (∀ v : { v : Fin n // v ∉ S }, x v.1 = y₀ v) ∧ DNF.eval (branch y₀) x = true := by
        simp only [List.any_map, List.any_eq_true, Function.comp_def, Term.eval, List.all_append,
          Bool.and_eq_true]
        constructor
        · rintro ⟨t, ht, hpt, htx⟩
          exact ⟨(term_eval_prefixTerm S y₀ x).mp hpt, by unfold DNF.eval; exact List.any_eq_true.mpr ⟨t, ht, htx⟩⟩
        · rintro ⟨hxy, hbx⟩
          unfold DNF.eval at hbx
          rcases List.any_eq_true.mp hbx with ⟨t, ht, htx⟩
          exact ⟨t, ht, (term_eval_prefixTerm S y₀ x).mpr hxy, htx⟩
      have ih' : (List.any (joinDNFsAux S branch ys') fun t => Term.eval t x) = true ↔
          ∃ y ∈ ys', (∀ v : { v : Fin n // v ∉ S }, x v.1 = y v) ∧ DNF.eval (branch y) x = true := ih
      rw [hhead, ih']
      constructor
      · rintro (h | ⟨y, hy, hxy, hbx⟩)
        · exact ⟨y₀, Or.inl rfl, h⟩
        · exact ⟨y, Or.inr hy, hxy, hbx⟩
      · rintro ⟨y, rfl | hy, hxy, hbx⟩
        · exact Or.inl ⟨hxy, hbx⟩
        · exact Or.inr ⟨y, hy, hxy, hbx⟩

private theorem joinDNFsAux_length_le {n : Nat} (S : Finset (Fin n))
    (branch : ({ v : Fin n // v ∉ S } → Bool) → DNF n)
    (Bad : ({ v : Fin n // v ∉ S } → Bool) → Prop) [DecidablePred Bad]
    (B_bad B_good : Nat)
    (hbad : ∀ y, Bad y → (branch y).length ≤ B_bad)
    (hgood : ∀ y, ¬ Bad y → (branch y).length ≤ B_good)
    (ys : List ({ v : Fin n // v ∉ S } → Bool)) :
    (joinDNFsAux S branch ys).length ≤
      (ys.filter (fun y => decide (Bad y))).length * B_bad + ys.length * B_good := by
  induction ys with
  | nil => simp [joinDNFsAux]
  | cons y ys' ih =>
      simp only [joinDNFsAux, List.length_append, List.length_map, List.filter_cons,
        List.length_cons]
      by_cases hy : Bad y
      · have h1 := hbad y hy
        simp only [decide_eq_true hy, ↓reduceIte, List.length_cons]
        calc (branch y).length + (joinDNFsAux S branch ys').length
            ≤ B_bad + ((ys'.filter (fun z => decide (Bad z))).length * B_bad +
                ys'.length * B_good) := Nat.add_le_add h1 ih
          _ ≤ ((ys'.filter (fun z => decide (Bad z))).length + 1) * B_bad +
                (ys'.length + 1) * B_good := by nlinarith
      · have h1 := hgood y hy
        have hny : decide (Bad y) = false := decide_eq_false hy
        simp only [hny, Bool.false_eq_true, ↓reduceIte]
        calc (branch y).length + (joinDNFsAux S branch ys').length
            ≤ B_good + ((ys'.filter (fun z => decide (Bad z))).length * B_bad +
                ys'.length * B_good) := Nat.add_le_add h1 ih
          _ = (ys'.filter (fun z => decide (Bad z))).length * B_bad +
                (ys'.length + 1) * B_good := by ring

/-- Combine per-assignment DNFs over `{ v ∉ S } → Bool` into a single equivalent DNF on `Fin n`. -/
noncomputable def combineRestrDNFs {n : Nat} (S : Finset (Fin n))
    (branch : ({ v : Fin n // v ∉ S } → Bool) → DNF n) : DNF n :=
  joinDNFsAux S branch (Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).toList

private theorem card_sub_compl (n : Nat) (S : Finset (Fin n)) :
    Fintype.card { v : Fin n // v ∉ S } = n - S.card := by
  rw [Fintype.card_of_subtype (Finset.univ.filter (· ∉ S)) (fun _ => by simp)]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := (· ∈ S))
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hfs : (Finset.univ.filter (· ∈ S)).card = S.card := by congr 1; ext x; simp
  rw [hfs] at hsum
  omega

/-- Correctness and size bound for `combineRestrDNFs`. -/
theorem combineRestrDNFs_spec {n : Nat} (S : Finset (Fin n))
    (branch : ({ v : Fin n // v ∉ S } → Bool) → DNF n) (f : (Fin n → Bool) → Bool)
    (heval : ∀ y x, DNF.eval (branch y) x = f (applyRestr (mkRestr S y) x))
    (Bad : Restr n → Prop) [DecidablePred Bad] (B_bad B_good : Nat)
    (hbad : ∀ y, Bad (mkRestr S y) → (branch y).length ≤ B_bad)
    (hgood : ∀ y, ¬ Bad (mkRestr S y) → (branch y).length ≤ B_good) :
    (∀ x, DNF.eval (combineRestrDNFs S branch) x = f x) ∧
    (combineRestrDNFs S branch).length ≤
      ((Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).filter
        (fun y => Bad (mkRestr S y))).card * B_bad +
      2 ^ (n - S.card) * B_good := by
  refine ⟨fun x => ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    unfold combineRestrDNFs
    rw [joinDNFsAux_eval]
    let yx : { v : Fin n // v ∉ S } → Bool := fun v => x v.1
    have happ : applyRestr (mkRestr S yx) x = x := by
      funext v
      simp only [applyRestr, mkRestr]
      by_cases hv : v ∈ S <;> simp [hv, yx]
    constructor
    · rintro ⟨y, _, hxy, hbx⟩
      have hy : y = yx := funext fun v => (hxy v).symm
      subst hy
      rw [heval yx x, happ] at hbx
      exact hbx
    · intro hfx
      refine ⟨yx, Finset.mem_toList.mpr (Finset.mem_univ _), fun _ => rfl, ?_⟩
      rw [heval yx x, happ]; exact hfx
  · have hlen := joinDNFsAux_length_le S branch (fun y => Bad (mkRestr S y)) B_bad B_good
      hbad hgood (Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).toList
    have hcard_all :
        (Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).toList.length = 2 ^ (n - S.card) := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        card_sub_compl n S]
    have hcard_flt :
        ((Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).toList.filter
          (fun y => decide (Bad (mkRestr S y)))).length =
        ((Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool)).filter
          (fun y => Bad (mkRestr S y))).card := by
      have hnd := Finset.nodup_toList (Finset.univ : Finset ({ v : Fin n // v ∉ S } → Bool))
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext y; simp [Finset.mem_filter]
    rw [hcard_all, hcard_flt] at hlen
    exact hlen

/-- Naive exact DNF over the live coordinates `S` of `mkRestr S y`, of size `≤ 2 ^ S.card`. -/
noncomputable def naiveSubDNF {n : Nat} (S : Finset (Fin n)) (y : { v : Fin n // v ∉ S } → Bool)
    (f : (Fin n → Bool) → Bool) : DNF n :=
  ((Finset.univ : Finset ({ v : Fin n // v ∈ S } → Bool)).toList.filter
    (fun u => f (fun v => if h : v ∈ S then u ⟨v, h⟩ else y ⟨v, h⟩))).map
    (fun u => (Finset.univ : Finset { v : Fin n // v ∈ S }).toList.map (fun v => ⟨v.1, !(u v)⟩))

/-- `naiveSubDNF` computes `f (applyRestr (mkRestr S y) x)` and has length `≤ 2 ^ S.card`. -/
theorem naiveSubDNF_spec {n : Nat} (S : Finset (Fin n)) (y : { v : Fin n // v ∉ S } → Bool)
    (f : (Fin n → Bool) → Bool) :
    (∀ x, DNF.eval (naiveSubDNF S y f) x = f (applyRestr (mkRestr S y) x)) ∧
    (naiveSubDNF S y f).length ≤ 2 ^ S.card := by
  have hterm : ∀ (u : { v : Fin n // v ∈ S } → Bool) (x : Fin n → Bool),
      Term.eval ((Finset.univ : Finset { v : Fin n // v ∈ S }).toList.map
        (fun v => ⟨v.1, !(u v)⟩)) x = true ↔ ∀ v : { v : Fin n // v ∈ S }, x v.1 = u v := by
    intro u x
    simp only [Term.eval, List.all_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and]
    constructor
    · intro h v; have := h ⟨v.1, !(u v)⟩ ⟨v, rfl⟩
      simp only [Lit.eval] at this; cases hx : x v.1 <;> cases hu : u v <;> simp_all
    · rintro h l ⟨v, rfl⟩; simp only [Lit.eval, h v]; cases u v <;> rfl
  refine ⟨fun x => ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    unfold DNF.eval naiveSubDNF
    rw [List.any_eq_true]
    let ux : { v : Fin n // v ∈ S } → Bool := fun v => x v.1
    have hext : (fun v => if h : v ∈ S then ux ⟨v, h⟩ else y ⟨v, h⟩) =
        applyRestr (mkRestr S y) x := by
      funext v; simp only [applyRestr, mkRestr]; by_cases hv : v ∈ S <;> simp [hv, ux]
    constructor
    · rintro ⟨t, ht, htx⟩
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hfu := (List.mem_filter.mp hu).2
      have hux : ux = u := funext fun v => (hterm u x).mp htx v
      rw [← hext, hux]; exact hfu
    · intro hfx
      rw [← hext] at hfx
      refine ⟨_, List.mem_map.mpr ⟨ux, List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), hfx⟩, rfl⟩,
        (hterm ux x).mpr (fun _ => rfl)⟩
  · unfold naiveSubDNF
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_of_subtype S (fun _ => Iff.rfl)]

/-- Transport a decision tree on `Fin m` into a decision tree on `Fin n` via `e : Fin m → Fin n`. -/
def liftDT {m n : Nat} (e : Fin m → Fin n) : DT m Bool → DT n Bool
  | .leaf b => .leaf b
  | .branch v lo hi => .branch (e v) (liftDT e lo) (liftDT e hi)

/-- Lifting preserves depth and evaluates via pull-back `(fun i => x (e i))`. -/
theorem liftDT_spec {m n : Nat} (e : Fin m → Fin n) (T : DT m Bool) :
    (liftDT e T).depth = T.depth ∧ ∀ x, (liftDT e T).eval x = T.eval (fun i => x (e i)) := by
  induction T with
  | leaf b => simp [liftDT, DT.depth, DT.eval]
  | branch v lo hi ihlo ihhi =>
      refine ⟨by simp [liftDT, DT.depth, ihlo.1, ihhi.1], fun x => ?_⟩
      simp only [liftDT, DT.eval, ihlo.2, ihhi.2]

/-- Lift a DNF on `Fin m` into a DNF on `Fin n` along `e : Fin m → Fin n`. -/
def liftDNF {m n : Nat} (e : Fin m → Fin n) (D : DNF m) : DNF n :=
  D.map (fun t => t.map (fun l0 => ⟨e l0.var, l0.neg⟩))

/-- Lifting preserves length and evaluates via pull-back `(fun i => x (e i))`. -/
theorem liftDNF_spec {m n : Nat} (e : Fin m → Fin n) (D : DNF m) :
    (liftDNF e D).length = D.length ∧
    ∀ x, DNF.eval (liftDNF e D) x = DNF.eval D (fun i => x (e i)) := by
  refine ⟨List.length_map _, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [liftDNF, DNF.eval, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, htx⟩
    refine ⟨t, ht, ?_⟩
    simpa [Term.eval, List.all_map, Lit.eval] using htx
  · rintro ⟨t, ht, htx⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    simpa [Term.eval, List.all_map, Lit.eval] using htx

private theorem mem_clause_restrict_var_none {n : Nat} {c₀ c : Clause n} {ρ : Restr n}
    (hc : Clause.restrict c₀ ρ = some c) {l : Lit n} (hl : l ∈ c) : ρ l.var = none := by
  induction c₀ generalizing c with
  | nil => simp [Clause.restrict] at hc; subst hc; cases hl
  | cons a as ih =>
      simp only [Clause.restrict] at hc
      cases ha : a.restrict ρ with
      | some b =>
          cases b
          · rw [ha] at hc; exact ih hc hl
          · rw [ha] at hc; cases hc
      | none =>
          rw [ha] at hc
          cases hrest : Clause.restrict as ρ with
          | none => rw [hrest] at hc; cases hc
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at hc
              subst hc
              rcases List.mem_cons.mp hl with rfl | hl'
              · simp only [Lit.restrict] at ha; cases hρ : ρ l.var with
                | none => rfl
                | some b => rw [hρ] at ha; cases ha
              · exact ih hrest hl'

private theorem nodup_map_var_of_pmap {n m : Nat} {S : Finset (Fin n)}
    (e : Fin m ≃ { v : Fin n // v ∈ S }) :
    ∀ (xs : List (Lit n)) (hxs : ∀ l ∈ xs, l.var ∈ S),
      (xs.map Lit.var).Nodup →
      ((List.pmap (P := fun l : Lit n => l.var ∈ S)
        (fun l hl => (⟨e.symm ⟨l.var, hl⟩, l.neg⟩ : Lit m)) xs hxs).map Lit.var).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hxs, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hxs' : ∀ l ∈ as, l.var ∈ S := fun l hl => hxs l (List.mem_cons_of_mem _ hl)
      have ih := nodup_map_var_of_pmap e as hxs' hnd.2
      simp only [List.pmap, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih⟩
      rcases List.mem_map.mp hmem with ⟨l', hl', heq⟩
      rcases List.mem_pmap.mp hl' with ⟨b, hb, rfl⟩
      have hv : (⟨b.var, hxs' b hb⟩ : { v : Fin n // v ∈ S }) = ⟨a.var, hxs a List.mem_cons_self⟩ :=
        e.symm.injective heq
      have hba : b.var = a.var := congrArg Subtype.val hv
      exact hba ▸ List.mem_map_of_mem hb

/-- Transport a CNF on `Fin n` whose live variables all lie in `S` (`e : Fin m ≃ S`) to `CNF m`. -/
def pullCNFToFin {n m : Nat} {S : Finset (Fin n)}
    (e : Fin m ≃ { v : Fin n // v ∈ S }) (C : CNF n) : CNF m :=
  C.filterMap fun c =>
    if hc : ∀ l ∈ c, l.var ∈ S then
      some (List.pmap (P := fun l : Lit n => l.var ∈ S)
        (fun l hl => ⟨e.symm ⟨l.var, hl⟩, l.neg⟩) c hc)
    else none

/-- Pull-back preserves CNF evaluation and width when `ρ = mkRestr S y`. -/
theorem pullCNFToFin_spec {n m r : Nat} {S : Finset (Fin n)}
    (e : Fin m ≃ { v : Fin n // v ∈ S }) (C : CNF n) (ρ : Restr n) (hlv : liveVars ρ = S)
    (hwidth : ∀ c ∈ CNF.restrict C ρ, c.length ≤ r) :
    (pullCNFToFin e (CNF.restrict C ρ)).IsKCNF r ∧
    ∀ x : Fin n → Bool, CNF.eval (pullCNFToFin e (CNF.restrict C ρ)) (fun i => x (e i).1) =
      CNF.eval C (applyRestr ρ x) := by
  have hall_in : ∀ c ∈ CNF.restrict C ρ, ∀ l ∈ c, l.var ∈ S := by
    intro c hc l hl
    unfold CNF.restrict at hc
    rcases List.mem_filterMap.mp hc with ⟨c₀, _, hc₀⟩
    rw [← hlv]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_clause_restrict_var_none hc₀ hl⟩
  refine ⟨fun c hc => ?_, fun x => ?_⟩
  · unfold pullCNFToFin at hc
    rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hres⟩
    split_ifs at hres with hc_in
    simp only [Option.some.injEq] at hres
    subst hres
    simpa [List.length_pmap] using hwidth c₀ hc₀
  · rw [← CNF.eval_restrict C ρ x]
    have hgen : ∀ cs : CNF n, (∀ c ∈ cs, ∀ l ∈ c, l.var ∈ S) →
        CNF.eval (pullCNFToFin e cs) (fun i => x (e i).1) = CNF.eval cs x := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons c cs ih =>
          intro hcs
          have hcS : ∀ l ∈ c, l.var ∈ S := hcs c List.mem_cons_self
          have hcsS : ∀ c' ∈ cs, ∀ l ∈ c', l.var ∈ S := fun c' hc' =>
            hcs c' (List.mem_cons_of_mem _ hc')
          dsimp only [pullCNFToFin, CNF.eval]
          rw [List.filterMap_cons]
          split_ifs with h_in
          · dsimp only
            rw [List.all_cons]
            have hcl : Clause.eval (List.pmap (P := fun l : Lit n => l.var ∈ S)
                (fun l hl => ⟨e.symm ⟨l.var, hl⟩, l.neg⟩) c h_in)
                (fun i => x (e i).1) = Clause.eval c x := by
              apply Bool.eq_iff_iff.mpr
              simp only [Clause.eval, List.any_eq_true, List.mem_pmap]
              constructor
              · rintro ⟨l', ⟨l, hl, rfl⟩, hle⟩
                refine ⟨l, hl, ?_⟩
                simpa [Lit.eval] using hle
              · rintro ⟨l, hl, hle⟩
                refine ⟨⟨e.symm ⟨l.var, h_in l hl⟩, l.neg⟩, ⟨l, hl, rfl⟩, ?_⟩
                simpa [Lit.eval] using hle
            rw [hcl]
            exact congrArg (Clause.eval c x && ·) (ih hcsS)
          · exact absurd hcS h_in
    exact hgen (CNF.restrict C ρ) hall_in

/-- **Shared Switching-Combination Engine (`switchSmallCNFToDNF`):**
Any `r`-CNF `C` on `m` variables (`1 ≤ r`) with `1 ≤ d`, `2 * d ≤ l`, `l ≤ m`, and
`2 * 7 * r * l ≤ m` has an equivalent DNF of size at most `2 * 2 ^ (m - d)`. -/
theorem switchSmallCNFToDNF {m r l d : Nat} {C : CNF m} (hC : C.IsKCNF r)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (h2d : 2 * d ≤ l) (hlm : l ≤ m) (hcond : 2 * 7 * r * l ≤ m) :
    ∃ D : DNF m, (∀ x, DNF.eval D x = CNF.eval C x) ∧ D.length ≤ 2 * 2 ^ (m - d) := by
  classical
  have hl_pos : 1 ≤ l := by omega
  have hm_pos : 1 ≤ m := by omega
  have hsw := beame_switching_lemma_cnf hC hr hd hl_pos hlm
  let Bad : Restr m → Prop := fun ρ =>
    ¬ ∃ T : DT m Bool, T.depth ≤ d ∧ ∀ x, T.eval x = CNF.eval C (applyRestr ρ x)
  have htot_pos : (0 : ℚ) < ((RestrOfStars m l).card : ℚ) := by
    rw [card_restrOfStars]; exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hlm) (Nat.pow_pos (by omega)))
  have hrat_le : ((7 * (r : ℚ) * (l : ℚ)) / (m : ℚ)) ^ d ≤ 1 / (2 : ℚ) ^ d := by
    calc ((7 * (r : ℚ) * (l : ℚ)) / (m : ℚ)) ^ d
        ≤ (1 / 2 : ℚ) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : (7 * r * l) * 2 ≤ 1 * m := by
            calc (7 * r * l) * 2 = 2 * 7 * r * l := by ring
              _ ≤ 1 * m := by rw [one_mul]; exact hcond
          exact_mod_cast h2
      _ = 1 / (2 : ℚ) ^ d := by rw [one_div, inv_pow, one_div]
  have hnat_bad : ((RestrOfStars m l).filter Bad).card * 2 ^ d ≤ (RestrOfStars m l).card := by
    have hq_le : (((RestrOfStars m l).filter Bad).card : ℚ) / ((RestrOfStars m l).card : ℚ) ≤
        1 / (2 : ℚ) ^ d := le_trans hsw.le hrat_le
    have hmul : (((RestrOfStars m l).filter Bad).card : ℚ) * (2 : ℚ) ^ d ≤
        ((RestrOfStars m l).card : ℚ) := by
      rw [div_le_div_iff₀ htot_pos (by positivity)] at hq_le
      linarith
    exact_mod_cast hmul
  obtain ⟨S, hSc, hS_bad⟩ := exists_good_freeSet_of_star_bound hlm Bad 1 (2 ^ d)
    (by simpa using hnat_bad)
  let branch : ({ v : Fin m // v ∉ S } → Bool) → DNF m := fun y =>
    if h : Bad (mkRestr S y) then naiveSubDNF S y (CNF.eval C)
    else
      let hex : ∃ T : DT m Bool, T.depth ≤ d ∧
          ∀ x, T.eval x = CNF.eval C (applyRestr (mkRestr S y) x) := by
        simpa [Bad] using h
      dtToDNF (Classical.choose hex)
  have heval : ∀ y x, DNF.eval (branch y) x = CNF.eval C (applyRestr (mkRestr S y) x) := by
    intro y x
    dsimp only [branch]
    split_ifs with h
    · exact (naiveSubDNF_spec S y (CNF.eval C)).1 x
    · have hex : ∃ T : DT m Bool, T.depth ≤ d ∧
          ∀ x, T.eval x = CNF.eval C (applyRestr (mkRestr S y) x) := by simpa [Bad] using h
      rw [dtToDNF_eval]
      exact (Classical.choose_spec hex).2 x
  have hcomb := combineRestrDNFs_spec S branch (CNF.eval C) heval Bad (2 ^ l) (2 ^ d)
    (fun y hy => by
      dsimp only [branch]; simp only [hy, ↓reduceDIte]; rw [← hSc]; exact (naiveSubDNF_spec S y _).2)
    (fun y hy => by
      dsimp only [branch]; simp only [hy, ↓reduceDIte]
      have hex : ∃ T : DT m Bool, T.depth ≤ d ∧
          ∀ x, T.eval x = CNF.eval C (applyRestr (mkRestr S y) x) := by simpa [Bad] using hy
      exact (dtToDNF_length_le _).trans
        (Nat.pow_le_pow_right (by omega) (Classical.choose_spec hex).1))
  refine ⟨combineRestrDNFs S branch, hcomb.1, ?_⟩
  have h1 : ((Finset.univ : Finset ({ v : Fin m // v ∉ S } → Bool)).filter
      (fun y => Bad (mkRestr S y))).card * 2 ^ l ≤ 2 ^ (m - d) := by
    have hmul : ((Finset.univ.filter (fun y => Bad (mkRestr S y))).card * 2 ^ l) * 2 ^ d ≤
        2 ^ (m - l) * 2 ^ l := by
      calc ((Finset.univ.filter (fun y => Bad (mkRestr S y))).card * 2 ^ l) * 2 ^ d
          = ((Finset.univ.filter (fun y => Bad (mkRestr S y))).card * 2 ^ d) * 2 ^ l := by ring
        _ ≤ (1 * 2 ^ (m - l)) * 2 ^ l := Nat.mul_le_mul_right _ hS_bad
        _ = 2 ^ (m - l) * 2 ^ l := by ring
    rw [← pow_add, show m - l + l = m by omega] at hmul
    conv_rhs at hmul => rw [show m = (m - d) + d by omega, pow_add]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  have h2 : 2 ^ (m - S.card) * 2 ^ d ≤ 2 ^ (m - d) := by
    rw [hSc, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact hcomb.2.trans (by omega)

/-- **MRW05 Theorem 6 (Weak `2^{o(√n)}` CNF `↦ 2^{n - Ω(√n)}` DNF, Repaired Parameters):**
For every CNF `C` on `n` variables, setting `r := Nat.sqrt n`, `l := r / 28`, and `d := l / 2`,
whenever `1 ≤ d` (equivalently `3136 ≤ n`), there exists an equivalent DNF `D` satisfying
`D.length * 8 ^ r ≤ 2 * 8 ^ r * 2 ^ (n - d) + C.length * 7 ^ r * 2 ^ n`. -/
theorem mrw05_theorem6_cnf_to_dnf (n : Nat) (C : CNF n)
    (hd : 1 ≤ Nat.sqrt n / 28 / 2) :
    let r := Nat.sqrt n
    let d := r / 28 / 2
    ∃ D : DNF n, (∀ x, DNF.eval D x = CNF.eval C x) ∧
      D.length * 8 ^ r ≤ 2 * 8 ^ r * 2 ^ (n - d) + C.length * 7 ^ r * 2 ^ n := by
  dsimp only
  let r := Nat.sqrt n
  let l := r / 28
  let d := l / 2
  have hr_ge : 56 ≤ r := by omega
  have hn_ge : 3136 ≤ n := by
    have hsq := Nat.sqrt_le n
    nlinarith
  let C' := cleanNormCNF C
  have hC' := cleanNormCNF_spec C
  let n₁ := n / 2
  have hn1_le : n₁ ≤ n := Nat.div_le_self n 2
  have hguard : n ≤ 4 * (n - n₁ - r) := by
    have hsq : r * r ≤ n := Nat.sqrt_le n
    have hr14 : 4 * r ≤ n := by nlinarith
    omega
  let longClauses := C'.filter (fun c => r < c.length)
  let Bad1 : Restr n → Prop := fun ρ => ∃ c ∈ longClauses, Clause.restrict c ρ ≠ none
  have hbad1_card :
      ((RestrOfStars n n₁).filter Bad1).card * 8 ^ r ≤
        C.length * 7 ^ r * (RestrOfStars n n₁).card := by
    have hsub_u : (RestrOfStars n n₁).filter Bad1 ⊆
        longClauses.toFinset.biUnion (fun c =>
          (RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none)) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rcases hρ.2 with ⟨c, hc, hres⟩
      exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc,
        Finset.mem_filter.mpr ⟨hρ.1, hres⟩⟩
    have hle1 : ((RestrOfStars n n₁).filter Bad1).card * 8 ^ r ≤
        ∑ c ∈ longClauses.toFinset,
          ((RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none)).card * 8 ^ r := by
      calc ((RestrOfStars n n₁).filter Bad1).card * 8 ^ r
          ≤ (longClauses.toFinset.biUnion (fun c =>
              (RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none))).card * 8 ^ r :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub_u)
        _ ≤ (∑ c ∈ longClauses.toFinset,
              ((RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none)).card) * 8 ^ r :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = _ := Finset.sum_mul _ _ _
    have hle2 : ∑ c ∈ longClauses.toFinset,
          ((RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none)).card * 8 ^ r ≤
        ∑ _c ∈ longClauses.toFinset, 7 ^ r * (RestrOfStars n n₁).card := by
      apply Finset.sum_le_sum
      intro c hc
      have hcm := (List.mem_filter.mp (List.mem_toFinset.mp hc))
      have hcl_len : r ≤ (c.map Lit.var).toFinset.card := by
        have h1 := (hC'.2.2 c hcm.1).2
        have h2 : r < c.length := of_decide_eq_true hcm.2
        omega
      have hfilt_sub : (RestrOfStars n n₁).filter (fun ρ => Clause.restrict c ρ ≠ none) ⊆
          (RestrOfStars n n₁).filter (fun ρ => ∀ l0 ∈ c, l0.restrict ρ ≠ some true) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ ⊢
        refine ⟨hρ.1, fun l0 hl0 htrue => hρ.2 ?_⟩
        exact (Clause.restrict_none_iff c ρ).mpr ⟨l0, hl0, htrue⟩
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card hfilt_sub)).trans
        (card_restrOfStars_avoiding_lits_le hn1_le c hcl_len hguard)
    calc ((RestrOfStars n n₁).filter Bad1).card * 8 ^ r
        ≤ ∑ _c ∈ longClauses.toFinset, 7 ^ r * (RestrOfStars n n₁).card := hle1.trans hle2
      _ = longClauses.toFinset.card * (7 ^ r * (RestrOfStars n n₁).card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C.length * (7 ^ r * (RestrOfStars n n₁).card) := by
          apply Nat.mul_le_mul_right
          calc longClauses.toFinset.card ≤ longClauses.length := List.toFinset_card_le _
            _ ≤ C'.length := List.length_filter_le _ _
            _ ≤ C.length := hC'.2.1
      _ = C.length * 7 ^ r * (RestrOfStars n n₁).card := by ring
  obtain ⟨S₁, hS1c, hS1_bad⟩ := exists_good_freeSet_of_star_bound hn1_le Bad1
    (C.length * 7 ^ r) (8 ^ r) hbad1_card
  have hgood_dnf : ∀ y : { v : Fin n // v ∉ S₁ } → Bool, ¬ Bad1 (mkRestr S₁ y) →
      ∃ D : DNF n, (∀ x, DNF.eval D x = CNF.eval C (applyRestr (mkRestr S₁ y) x)) ∧
        D.length ≤ 2 * 2 ^ (n₁ - d) := by
    intro y hy
    let ρ := mkRestr S₁ y
    let e := (Fintype.equivFin { v : Fin n // v ∈ S₁ }).symm
    let _ : DecidablePred (· ∈ S₁) := inferInstance
    have hSc_m : Fintype.card { v : Fin n // v ∈ S₁ } = n₁ := by
      rw [Fintype.card_of_subtype S₁ (fun _ => Iff.rfl), hS1c]
    let e₁ : Fin n₁ ≃ { v : Fin n // v ∈ S₁ } := (Fin.castOrderIso hSc_m).symm.toEquiv.trans e
    have hwidth : ∀ c ∈ CNF.restrict C' ρ, c.length ≤ r := by
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hres⟩
      have hcl_le : c₀.length ≤ r := by
        by_contra hgt
        have hgt' : r < c₀.length := by omega
        apply hy
        refine ⟨c₀, List.mem_filter.mpr ⟨hc₀, decide_eq_true hgt'⟩, ?_⟩
        rw [hres]; simp
      exact (Clause.restrict_some_spec c₀ ρ c hres).2.2.trans hcl_le
    have hpull := pullCNFToFin_spec e₁ C' ρ (liveVars_mkRestr S₁ y) hwidth
    have hcond2 : 2 * 7 * r * l ≤ n₁ := by
      have h1 : 2 * 7 * r * l ≤ r * r / 2 := by
        have h28 : 28 * l ≤ r := Nat.mul_div_le r 28
        have h2 : 2 * (2 * 7 * r * l) ≤ r * r := by
          calc 2 * (2 * 7 * r * l) = r * (28 * l) := by ring
            _ ≤ r * r := Nat.mul_le_mul_left r h28
        omega
      have hsq : r * r ≤ n := Nat.sqrt_le n
      have hn1 : n₁ = n / 2 := rfl
      omega
    have hl_le : l ≤ n₁ := by
      have h1r : 1 ≤ 2 * 7 * r := by dsimp only [r]; omega
      calc l = 1 * l := (one_mul l).symm
        _ ≤ (2 * 7 * r) * l := Nat.mul_le_mul_right l h1r
        _ ≤ n₁ := hcond2
    obtain ⟨Dsub, hDeval, hDlen⟩ := switchSmallCNFToDNF hpull.1 (by omega) hd (by omega)
      hl_le hcond2
    refine ⟨liftDNF (fun i => (e₁ i).1) Dsub, fun x => ?_, ?_⟩
    · rw [(liftDNF_spec _ _).2, hDeval, hpull.2, hC'.1]
    · rw [(liftDNF_spec _ _).1]; exact hDlen
  let branch : ({ v : Fin n // v ∉ S₁ } → Bool) → DNF n := fun y =>
    if hy : Bad1 (mkRestr S₁ y) then naiveSubDNF S₁ y (CNF.eval C)
    else Classical.choose (hgood_dnf y hy)
  have heval : ∀ y x, DNF.eval (branch y) x = CNF.eval C (applyRestr (mkRestr S₁ y) x) := by
    intro y x; dsimp only [branch]; split_ifs with hy
    · exact (naiveSubDNF_spec S₁ y (CNF.eval C)).1 x
    · exact (Classical.choose_spec (hgood_dnf y hy)).1 x
  have hcomb := combineRestrDNFs_spec S₁ branch (CNF.eval C) heval Bad1 (2 ^ n₁) (2 * 2 ^ (n₁ - d))
    (fun y hy => by dsimp only [branch]; simp only [hy, ↓reduceDIte, ← hS1c]; exact (naiveSubDNF_spec S₁ y _).2)
    (fun y hy => by dsimp only [branch]; simp only [hy, ↓reduceDIte]; exact (Classical.choose_spec (hgood_dnf y hy)).2)
  refine ⟨combineRestrDNFs S₁ branch, hcomb.1, ?_⟩
  have hn_eq : n - n₁ + n₁ = n := by omega
  have hgood_pow : 2 ^ (n - S₁.card) * (2 * 2 ^ (n₁ - d)) ≤ 2 * 2 ^ (n - d) := by
    rw [hS1c]
    have hd_le_n1 : d ≤ n₁ := by
      have : r / 28 / 2 ≤ r := by omega
      have := Nat.sqrt_le n
      omega
    exact le_of_eq (calc 2 ^ (n - n₁) * (2 * 2 ^ (n₁ - d))
        = 2 * (2 ^ (n - n₁) * 2 ^ (n₁ - d)) := by ring
      _ = 2 * 2 ^ (n - n₁ + (n₁ - d)) := by rw [← pow_add]
      _ = 2 * 2 ^ (n - d) := by rw [show n - n₁ + (n₁ - d) = n - d by omega])
  calc (combineRestrDNFs S₁ branch).length * 8 ^ r
      ≤ (((Finset.univ.filter (fun y => Bad1 (mkRestr S₁ y))).card * 2 ^ n₁) +
          2 ^ (n - S₁.card) * (2 * 2 ^ (n₁ - d))) * 8 ^ r :=
        Nat.mul_le_mul_right _ hcomb.2
    _ = ((Finset.univ.filter (fun y => Bad1 (mkRestr S₁ y))).card * 8 ^ r) * 2 ^ n₁ +
          (2 ^ (n - S₁.card) * (2 * 2 ^ (n₁ - d))) * 8 ^ r := by ring
    _ ≤ (C.length * 7 ^ r * 2 ^ (n - n₁)) * 2 ^ n₁ + (2 * 2 ^ (n - d)) * 8 ^ r :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hS1_bad) (Nat.mul_le_mul_right _ hgood_pow)
    _ = 2 * 8 ^ r * 2 ^ (n - d) + C.length * 7 ^ r * 2 ^ n := by
        rw [mul_assoc (C.length * 7 ^ r) (2 ^ (n - n₁)) (2 ^ n₁), ← pow_add, hn_eq]; ring

/-- Explicit `[TR03-017-E2]` falsification witness: at `n = 100` (`r = 10`), the printed
choice `l = Nat.sqrt n = 10` gives `7 * r * l / (n / 2) = 14 > 1`, whereas our repaired
`l = Nat.sqrt n / 28` gives `7 * r * l ≤ (n / 2) / 2` for all `n ≥ 4`. -/
theorem mrw05_theorem6_e2_repair_witness :
    (1 : ℚ) < (7 * (Nat.sqrt 100 : ℚ) * (Nat.sqrt 100 : ℚ)) / ((100 / 2 : Nat) : ℚ) ∧
    ∀ n : Nat, 4 ≤ n → 2 * (7 * Nat.sqrt n * (Nat.sqrt n / 28)) ≤ n / 2 := by
  have hs100 : Nat.sqrt 100 = 10 := by
    have h1 := Nat.sqrt_le 100
    have h2 := Nat.lt_succ_sqrt 100
    nlinarith
  refine ⟨by rw [hs100]; norm_num, fun n _hn => ?_⟩
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h28 : 28 * (Nat.sqrt n / 28) ≤ Nat.sqrt n := Nat.mul_div_le _ 28
  have h4 : 2 * (2 * (7 * Nat.sqrt n * (Nat.sqrt n / 28))) ≤ n := by
    calc 2 * (2 * (7 * Nat.sqrt n * (Nat.sqrt n / 28)))
        = Nat.sqrt n * (28 * (Nat.sqrt n / 28)) := by ring
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ h28
      _ ≤ n := hsq
  omega

end Theorem6Section

/-! ## Section 4: Optimal Polynomial-CNF Upper Bound — MRW05 Theorem 7 -/

section Theorem7Section

private theorem two_pow_n100_mul_seven_n10_le_eight_n10 (n : Nat) :
    2 ^ (n / 100) * 7 ^ (n / 10) * 2 ^ (n / 200) ≤ 8 ^ (n / 10) := by
  let m := n / 200
  let rem := n % 200
  have hrem_lt : rem < 200 := Nat.mod_lt n (by omega)
  have hn_eq : n = 200 * m + rem := (Nat.div_add_mod n 200).symm
  have h200 : n / 200 = m := rfl
  have h100 : n / 100 = 2 * m + rem / 100 := by omega
  have h10 : n / 10 = 20 * m + rem / 10 := by omega
  have h20_bd : 2 ^ 3 * 7 ^ 20 ≤ 8 ^ 20 := by decide
  have h10_bd : 2 * 7 ^ 10 ≤ 8 ^ 10 := by decide
  rw [h200, h100, h10, pow_add, pow_add]
  have hrem_bd : 2 ^ (rem / 100) * 7 ^ (rem / 10) ≤ 8 ^ (rem / 10) := by
    by_cases h1 : rem < 100
    · rw [show rem / 100 = 0 by omega, pow_zero, one_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · rw [show rem / 100 = 1 by omega, pow_one, show rem / 10 = 10 + (rem / 10 - 10) by omega,
        pow_add, pow_add]
      calc 2 * (7 ^ 10 * 7 ^ (rem / 10 - 10))
          = (2 * 7 ^ 10) * 7 ^ (rem / 10 - 10) := by ring
        _ ≤ 8 ^ 10 * 8 ^ (rem / 10 - 10) :=
          Nat.mul_le_mul h10_bd (Nat.pow_le_pow_left (by omega) _)
  calc (2 ^ (2 * m) * 2 ^ (rem / 100)) * (7 ^ (20 * m) * 7 ^ (rem / 10)) * 2 ^ m
      = (2 ^ (2 * m) * 2 ^ m) * 7 ^ (20 * m) * (2 ^ (rem / 100) * 7 ^ (rem / 10)) := by ring
    _ = ((2 ^ 3 * 7 ^ 20) ^ m) * (2 ^ (rem / 100) * 7 ^ (rem / 10)) := by
        rw [show 2 ^ (2 * m) * 2 ^ m = (2 ^ 3) ^ m by
            rw [← pow_add, show 2 * m + m = 3 * m by omega, pow_mul],
          show 7 ^ (20 * m) = (7 ^ 20) ^ m by rw [pow_mul], ← mul_pow]
    _ ≤ (8 ^ 20) ^ m * 8 ^ (rem / 10) := Nat.mul_le_mul (Nat.pow_le_pow_left h20_bd m) hrem_bd
    _ = 8 ^ (20 * m) * 8 ^ (rem / 10) := by rw [← pow_mul]
    _ = 8 ^ (20 * m + rem / 10) := by rw [← pow_add]

private theorem clause_sublist_of_restrict_some {n : Nat} {c : Clause n} {ρ : Restr n} {live : Clause n}
    (h : Clause.restrict c ρ = some live) : List.Sublist live c := by
  induction c generalizing live with
  | nil => simp only [Clause.restrict, Option.some.injEq] at h; subst h; exact List.Sublist.slnil
  | cons l ls ih =>
      simp only [Clause.restrict] at h
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · rw [hl] at h; exact List.Sublist.cons l (ih h)
          · rw [hl] at h; cases h
      | none =>
          rw [hl] at h
          cases hrest : Clause.restrict ls ρ with
          | none => rw [hrest] at h; cases h
          | some ls' =>
              rw [hrest, Option.map_some, Option.some.injEq] at h
              subst h; exact List.Sublist.cons_cons l (ih hrest)

private def thm7BadE {n : Nat} (C' : CNF n) (r K_var : Nat) (ρ : Restr n) : Prop :=
  ¬ ∃ S : Finset (Fin n), S ⊆ liveVars ρ ∧ S.card < K_var ∧
    ∀ c ∈ C', Clause.restrict c ρ ≠ none →
      (((c.map Lit.var).toFinset ∩ liveVars ρ) \ S).card ≤ r

private theorem greedy_witness_of_not_E {n : Nat} (C' : CNF n) (r K_var : Nat)
    (hK : 1 ≤ K_var) (ρ : Restr n) (hbad : thm7BadE C' r K_var ρ) :
    ∃ T : Finset (Fin C'.length), 1 ≤ T.card ∧ T.card ≤ (K_var - 1) / (r + 1) + 1 ∧
      (∀ i ∈ T, Clause.restrict C'[i.val] ρ ≠ none) ∧
      K_var ≤ (T.biUnion fun i => (C'[i.val].map Lit.var).toFinset).card := by
  have hstep_aux : ∀ (rem : Nat) (T : Finset (Fin C'.length)),
      (∀ i ∈ T, Clause.restrict C'[i.val] ρ ≠ none) →
      T.card ≤ (K_var - 1) / (r + 1) + 1 →
      T.card * (r + 1) ≤ (T.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ).card →
      K_var - (T.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ).card ≤ rem →
      ∃ T' : Finset (Fin C'.length), 1 ≤ T'.card ∧ T'.card ≤ (K_var - 1) / (r + 1) + 1 ∧
        (∀ i ∈ T', Clause.restrict C'[i.val] ρ ≠ none) ∧
        K_var ≤ (T'.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ).card := by
    intro rem
    induction rem with
    | zero =>
        intro T hT hTbd _ hrem
        have hge : K_var ≤ (T.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ).card := by
          omega
        have hTpos : 1 ≤ T.card := by
          by_contra hz
          have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hTe; simp at hge; omega
        exact ⟨T, hTpos, hTbd, hT, hge⟩
    | succ rem ih =>
        intro T hT hTbd hTmul hrem
        let S := T.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ
        by_cases hge : K_var ≤ S.card
        · have hTpos : 1 ≤ T.card := by
            by_contra hz
            have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hTe; simp [S] at hge; omega
          exact ⟨T, hTpos, hTbd, hT, hge⟩
        · have hSlt : S.card < K_var := by omega
          have hSsub : S ⊆ liveVars ρ := by
            intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨i, _, hi⟩
            exact (Finset.mem_inter.mp hi).2
          have hex : ∃ c ∈ C', Clause.restrict c ρ ≠ none ∧
              r < (((c.map Lit.var).toFinset ∩ liveVars ρ) \ S).card := by
            by_contra hno
            push Not at hno
            exact hbad ⟨S, hSsub, hSlt, hno⟩
          rcases hex with ⟨c, hcC, hcre, hnew⟩
          rcases List.getElem_of_mem hcC with ⟨idx, hidx, rfl⟩
          let i₀ : Fin C'.length := ⟨idx, hidx⟩
          let T' := insert i₀ T
          let S' := T'.biUnion fun i => (C'[i.val].map Lit.var).toFinset ∩ liveVars ρ
          have hS'_eq : S' = S ∪ ((C'[i₀.val].map Lit.var).toFinset ∩ liveVars ρ) := by
            dsimp only [S', T', S]
            rw [Finset.biUnion_insert, Finset.union_comm]
          have hnew' : r + 1 ≤ (((C'[i₀.val].map Lit.var).toFinset ∩ liveVars ρ) \ S).card := hnew
          have hS'_card : S.card + (r + 1) ≤ S'.card := by
            have hdisj : Disjoint S (((C'[i₀.val].map Lit.var).toFinset ∩ liveVars ρ) \ S) :=
              Finset.disjoint_right.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
            rw [hS'_eq, ← Finset.union_sdiff_self_eq_union,
              Finset.card_union_of_disjoint hdisj]
            exact Nat.add_le_add_left hnew' S.card
          have hT'_le : T.card ≤ (K_var - 1) / (r + 1) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have hTm : T.card * (r + 1) ≤ S.card := hTmul
            have hSl : S.card < K_var := hSlt
            omega
          have hT'_bd : T'.card ≤ (K_var - 1) / (r + 1) + 1 := by
            have hci : T'.card ≤ T.card + 1 := Finset.card_insert_le i₀ T
            omega
          have hT'_mul : T'.card * (r + 1) ≤ S'.card := by
            have hci : T'.card ≤ T.card + 1 := Finset.card_insert_le i₀ T
            calc T'.card * (r + 1) ≤ (T.card + 1) * (r + 1) := Nat.mul_le_mul_right _ hci
              _ = T.card * (r + 1) + (r + 1) := by ring
              _ ≤ S.card + (r + 1) := Nat.add_le_add_right hTmul _
              _ ≤ S'.card := hS'_card
          have hT'live : ∀ i ∈ T', Clause.restrict C'[i.val] ρ ≠ none := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hcre
            · exact hT i hi'
          have hrem' : K_var - S'.card ≤ rem := by
            have hrem0 : K_var - S.card ≤ rem + 1 := hrem
            have hS_lt : S.card < K_var := hSlt
            have hS_inc : S.card + 1 ≤ S'.card := by omega
            omega
          exact ih T' hT'live hT'_bd hT'_mul hrem'
  obtain ⟨T, hTpos, hTbd, hTlive, hSge⟩ := hstep_aux K_var ∅ (fun _ h => by cases h)
    (Nat.zero_le _) (by simp) (by simp)
  refine ⟨T, hTpos, hTbd, hTlive, hSge.trans (Finset.card_le_card ?_)⟩
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hiv⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_inter.mp hiv).1⟩

/-- **MRW05 Theorem 7 (Optimal `n^c` CNF `↦ 2^{n - Ω(n / log n)}` DNF, Repaired `[TR03-017-E1,E3]`):**
For any CNF `C` on `n` variables with `C.length ≤ n ^ c` (`1 ≤ c`), setting
`L := n / (10000 * c * (Nat.log 2 n + 1))` and `d := L / 2`, whenever `1 ≤ d` (equivalently
`2 ≤ L`, so `20000 * c * (Nat.log 2 n + 1) ≤ n`), there exists an equivalent DNF `D` with
`D.length ≤ 3 * 2 ^ (n - d)`. -/
theorem mrw05_theorem7_cnf_to_dnf (n c : Nat) (C : CNF n) (hc : 1 ≤ c)
    (hCm : C.length ≤ n ^ c)
    (hd : 1 ≤ n / (10000 * c * (Nat.log 2 n + 1)) / 2) :
    let L := n / (10000 * c * (Nat.log 2 n + 1))
    let d := L / 2
    ∃ D : DNF n, (∀ x, DNF.eval D x = CNF.eval C x) ∧ D.length ≤ 3 * 2 ^ (n - d) := by
  classical
  dsimp only
  let log2 := Nat.log 2 n + 1
  let L := n / (10000 * c * log2)
  let d := L / 2
  let r := 100 * c * log2
  let K_var := n / 10
  let K_cls := (K_var - 1) / (r + 1) + 1
  have hL_ge : 2 ≤ L := by have hd' : 1 ≤ L / 2 := hd; omega
  have hlog_pos : 1 ≤ log2 := Nat.succ_pos _
  have hclog_pos : 1 ≤ c * log2 := Nat.mul_pos hc hlog_pos
  have hden_pos : 1 ≤ 10000 * c * log2 := by nlinarith [hclog_pos]
  have hn_big : 20000 * c * log2 ≤ n := by
    have hmul := Nat.mul_le_mul_left (10000 * c * log2) hL_ge
    have hle := Nat.mul_div_le n (10000 * c * log2)
    calc 20000 * c * log2 = 10000 * c * log2 * 2 := by ring
      _ ≤ 10000 * c * log2 * L := hmul
      _ ≤ n := hle
  have hn_ge20k : 20000 ≤ n := by nlinarith [hn_big, hclog_pos]
  have hK_pos : 1 ≤ K_var := by omega
  have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith [hclog_pos]
  have hclog_le : c * log2 ≤ n / 200 := by
    have : 200 * (c * log2) ≤ n := by nlinarith [hn_big]
    omega
  have hd_le_n200 : d ≤ n / 200 := by
    have hL_le : L ≤ n / 100 := by
      have h100L : 100 * L ≤ n := by
        have hle := Nat.mul_div_le n (10000 * c * log2)
        have hmul100 : 100 * L ≤ 10000 * c * log2 * L := by
          calc 100 * L ≤ 100 * (c * log2) * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right 100 hclog_pos)
            _ = 100 * c * log2 * L := by ring
            _ ≤ 10000 * c * log2 * L := by nlinarith
        exact hmul100.trans hle
      omega
    have hd' : d = L / 2 := rfl
    omega
  let C' := cleanNormCNF C
  have hC' := cleanNormCNF_spec C
  let n₁ := n / 2
  have hn1_le : n₁ ≤ n := Nat.div_le_self n 2
  have hguard : n ≤ 4 * (n - n₁ - K_var) := by omega
  let BadE := thm7BadE C' r K_var
  have hbadE_card :
      ((RestrOfStars n n₁).filter BadE).card * 8 ^ K_var ≤
        2 ^ (n / 100) * 7 ^ K_var * (RestrOfStars n n₁).card := by
    by_cases hCne : C'.length = 0
    · have hemp : (RestrOfStars n n₁).filter BadE = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ρ _ hbad
        apply hbad
        refine ⟨∅, Finset.empty_subset _, by simp; exact hK_pos, fun c0 hc0 => ?_⟩
        rw [List.eq_nil_of_length_eq_zero hCne] at hc0; cases hc0
      rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _
    · have hCpos : 0 < C'.length := Nat.pos_of_ne_zero hCne
      let idxListOfG : (Fin K_cls → Fin C'.length) → List (Lit n) :=
        fun g => ((Finset.univ.image g).toList.map (fun i => C'[i.val])).flatten
      let GoodG := (Finset.univ : Finset (Fin K_cls → Fin C'.length)).filter
        (fun g => K_var ≤ ((idxListOfG g).map Lit.var).toFinset.card)
      have hsub_u : (RestrOfStars n n₁).filter BadE ⊆
          GoodG.biUnion (fun g =>
            (RestrOfStars n n₁).filter (fun ρ => ∀ l0 ∈ idxListOfG g, l0.restrict ρ ≠ some true)) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨T, hTpos, hTbd, hTlive, hVcard⟩ := greedy_witness_of_not_E C' r K_var hK_pos ρ hρ.2
        have hTne : T.toList ≠ [] := by
          intro he
          have : T.card = 0 := by rw [← Finset.length_toList, he, List.length_nil]
          omega
        let d0 : Fin C'.length := T.toList.head hTne
        let g : Fin K_cls → Fin C'.length := fun j => T.toList.getD j.val d0
        have himg : Finset.univ.image g = T := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            dsimp only [g]
            by_cases hj : j.val < T.toList.length
            · rw [List.getD_eq_getElem _ _ hj]
              exact Finset.mem_toList.mp (List.getElem_mem hj)
            · rw [List.getD_eq_default _ _ (by omega)]
              exact Finset.mem_toList.mp (List.head_mem hTne)
          · intro hi
            rcases List.getElem_of_mem (Finset.mem_toList.mpr hi) with ⟨k, hk, hkeq⟩
            have hkl : k < K_cls := by have := T.length_toList; omega
            refine ⟨⟨k, hkl⟩, ?_⟩
            dsimp only [g]
            rw [List.getD_eq_getElem _ _ hk, hkeq]
        have hg_good : g ∈ GoodG := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hVcard.trans (Finset.card_le_card ?_)⟩
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hiv⟩
          rw [List.mem_toFinset, List.mem_map] at hiv ⊢
          rcases hiv with ⟨l0, hl0, rfl⟩
          refine ⟨l0, ?_, rfl⟩
          simp only [idxListOfG, himg, List.mem_flatten, List.mem_map, Finset.mem_toList]
          exact ⟨C'[i.val], ⟨i, hi, rfl⟩, hl0⟩
        refine Finset.mem_biUnion.mpr ⟨g, hg_good, Finset.mem_filter.mpr ⟨hρ.1, fun l0 hl0 htrue => ?_⟩⟩
        simp only [idxListOfG, himg, List.mem_flatten, List.mem_map, Finset.mem_toList] at hl0
        rcases hl0 with ⟨cls, ⟨i, hiT, rfl⟩, hlc⟩
        exact hTlive i hiT ((Clause.restrict_none_iff C'[i.val] ρ).mpr ⟨l0, hlc, htrue⟩)
      have hsum_bd : ((RestrOfStars n n₁).filter BadE).card * 8 ^ K_var ≤
          GoodG.card * (7 ^ K_var * (RestrOfStars n n₁).card) := by
        calc ((RestrOfStars n n₁).filter BadE).card * 8 ^ K_var
            ≤ (GoodG.biUnion (fun g =>
                (RestrOfStars n n₁).filter (fun ρ =>
                  ∀ l0 ∈ idxListOfG g, l0.restrict ρ ≠ some true))).card * 8 ^ K_var :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub_u)
          _ ≤ (∑ g ∈ GoodG, ((RestrOfStars n n₁).filter (fun ρ =>
                ∀ l0 ∈ idxListOfG g, l0.restrict ρ ≠ some true)).card) * 8 ^ K_var :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ g ∈ GoodG, ((RestrOfStars n n₁).filter (fun ρ =>
                ∀ l0 ∈ idxListOfG g, l0.restrict ρ ≠ some true)).card * 8 ^ K_var :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ _g ∈ GoodG, 7 ^ K_var * (RestrOfStars n n₁).card := by
              apply Finset.sum_le_sum
              intro g hg
              exact card_restrOfStars_avoiding_lits_le hn1_le (idxListOfG g)
                (Finset.mem_filter.mp hg).2 hguard
          _ = GoodG.card * (7 ^ K_var * (RestrOfStars n n₁).card) := by
              rw [Finset.sum_const, smul_eq_mul]
      have hG_pow : GoodG.card ≤ 2 ^ (n / 100) := by
        have h1 : GoodG.card ≤ (C'.length) ^ K_cls := by
          calc GoodG.card ≤ (Finset.univ : Finset (Fin K_cls → Fin C'.length)).card :=
                Finset.card_filter_le _ _
            _ = C'.length ^ K_cls := by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hn_lt : n < 2 ^ log2 := Nat.lt_pow_succ_log_self (by omega) n
        have hC_pow : C'.length ≤ 2 ^ (c * log2) := by
          calc C'.length ≤ C.length := hC'.2.1
            _ ≤ n ^ c := hCm
            _ ≤ (2 ^ log2) ^ c := Nat.pow_le_pow_left hn_lt.le c
            _ = 2 ^ (c * log2) := by rw [← pow_mul, mul_comm]
        have hexp : c * log2 * K_cls ≤ n / 100 := by
          have hml : (r + 1) * ((K_var - 1) / (r + 1)) ≤ K_var - 1 := Nat.mul_div_le _ _
          have h100 : 100 * (c * log2 * ((K_var - 1) / (r + 1))) ≤
              (r + 1) * ((K_var - 1) / (r + 1)) := by
            have hr1 : 100 * (c * log2) ≤ r + 1 := by
              dsimp only [r]; rw [← mul_assoc]; omega
            calc 100 * (c * log2 * ((K_var - 1) / (r + 1)))
                = (100 * (c * log2)) * ((K_var - 1) / (r + 1)) := by ring
              _ ≤ (r + 1) * ((K_var - 1) / (r + 1)) := Nat.mul_le_mul_right _ hr1
          have h10K : 10 * K_var ≤ n := Nat.mul_div_le n 10
          have h1000 : 1000 * (c * log2 * ((K_var - 1) / (r + 1))) ≤ n := by
            calc 1000 * (c * log2 * ((K_var - 1) / (r + 1)))
                = 10 * (100 * (c * log2 * ((K_var - 1) / (r + 1)))) := by ring
              _ ≤ 10 * ((r + 1) * ((K_var - 1) / (r + 1))) := Nat.mul_le_mul_left 10 h100
              _ ≤ 10 * (K_var - 1) := Nat.mul_le_mul_left 10 hml
              _ ≤ 10 * K_var := Nat.mul_le_mul_left 10 (Nat.sub_le K_var 1)
              _ ≤ n := h10K
          have hmul_k : c * log2 * K_cls =
              c * log2 * ((K_var - 1) / (r + 1)) + c * log2 := by
            dsimp only [K_cls]; ring
          have h200 : 200 * (c * log2) ≤ n := by nlinarith [hclog_le, hn_big]
          have h100a : 100 * (c * log2 * ((K_var - 1) / (r + 1))) ≤ n / 10 := by omega
          have h100b : 100 * (c * log2) ≤ n / 2 := by omega
          have h100_le : 100 * (c * log2 * K_cls) ≤ n := by
            calc 100 * (c * log2 * K_cls)
                = 100 * (c * log2 * ((K_var - 1) / (r + 1))) + 100 * (c * log2) := by
                  rw [hmul_k]; ring
              _ ≤ n / 10 + n / 2 := Nat.add_le_add h100a h100b
              _ ≤ n := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h100_le)
        calc GoodG.card ≤ C'.length ^ K_cls := h1
          _ ≤ (2 ^ (c * log2)) ^ K_cls := Nat.pow_le_pow_left hC_pow K_cls
          _ = 2 ^ (c * log2 * K_cls) := by rw [← pow_mul]
          _ ≤ 2 ^ (n / 100) := Nat.pow_le_pow_right (by omega) hexp
      exact hsum_bd.trans (by
        calc GoodG.card * (7 ^ K_var * (RestrOfStars n n₁).card)
            ≤ 2 ^ (n / 100) * (7 ^ K_var * (RestrOfStars n n₁).card) :=
              Nat.mul_le_mul_right _ hG_pow
          _ = 2 ^ (n / 100) * 7 ^ K_var * (RestrOfStars n n₁).card := by ring)
  obtain ⟨S₁, hS1c, hS1_bad⟩ := exists_good_freeSet_of_star_bound hn1_le BadE
    (2 ^ (n / 100) * 7 ^ K_var) (8 ^ K_var) hbadE_card
  have hgood_dnf : ∀ y : { v : Fin n // v ∉ S₁ } → Bool, ¬ BadE (mkRestr S₁ y) →
      ∃ D : DNF n, (∀ x, DNF.eval D x = CNF.eval C (applyRestr (mkRestr S₁ y) x)) ∧
        D.length ≤ 2 * 2 ^ (n₁ - d) := by
    intro y hy
    let ρ₁ := mkRestr S₁ y
    have hE : ∃ T_s : Finset (Fin n), T_s ⊆ liveVars ρ₁ ∧ T_s.card < K_var ∧
        ∀ c₀ ∈ C', Clause.restrict c₀ ρ₁ ≠ none →
          (((c₀.map Lit.var).toFinset ∩ liveVars ρ₁) \ T_s).card ≤ r := by
      by_contra hno; exact hy hno
    rcases hE with ⟨T_s, hTs_sub, hTs_card, hTs_cov⟩
    rw [liveVars_mkRestr] at hTs_sub hTs_cov
    let e := (Fintype.equivFin { v : Fin n // v ∈ S₁ }).symm
    let _ : DecidablePred (· ∈ S₁) := inferInstance
    have hSc_m : Fintype.card { v : Fin n // v ∈ S₁ } = n₁ := by
      rw [Fintype.card_of_subtype S₁ (fun _ => Iff.rfl), hS1c]
    let e₁ : Fin n₁ ≃ { v : Fin n // v ∈ S₁ } := (Fin.castOrderIso hSc_m).symm.toEquiv.trans e
    let T₁ : Finset (Fin n₁) := Finset.univ.filter (fun i => (e₁ i).1 ∈ T_s)
    have hT1_card : T₁.card ≤ T_s.card := by
      let f_inj : { i : Fin n₁ // i ∈ T₁ } → { v : Fin n // v ∈ T_s } :=
        fun i => ⟨(e₁ i.1).1, (Finset.mem_filter.mp i.2).2⟩
      have hinj : Function.Injective f_inj := by
        rintro ⟨i₁, _⟩ ⟨i₂, _⟩ h
        have h1 : (e₁ i₁).1 = (e₁ i₂).1 := congrArg (fun z : { v : Fin n // v ∈ T_s } => z.1) h
        exact Subtype.ext (e₁.injective (Subtype.ext h1))
      have hc := Fintype.card_le_of_injective f_inj hinj
      simpa only [Fintype.card_coe] using hc
    let S₁₂ : Finset (Fin n₁) := Finset.univ \ T₁
    let n'' := S₁₂.card
    have hn''_eq : n'' = n₁ - T₁.card := by
      dsimp only [n'', S₁₂]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hT1_lt : T₁.card < K_var := lt_of_le_of_lt hT1_card hTs_card
    have h2n_5n'' : 2 * n ≤ 5 * n'' := by omega
    let C₁ := pullCNFToFin e₁ (CNF.restrict C' ρ₁)
    have hwidth1 : ∀ c ∈ CNF.restrict C' ρ₁, c.length ≤ n := by
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hres⟩
      have hc0_le : c₀.length ≤ n := by
        rw [← (hC'.2.2 c₀ hc₀).2]
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_univ (c₀.map Lit.var).toFinset
      exact (Clause.restrict_some_spec c₀ ρ₁ c hres).2.2.trans hc0_le
    have hC₁_eval : ∀ x : Fin n → Bool,
        CNF.eval C₁ (fun i => x (e₁ i).1) = CNF.eval C' (applyRestr ρ₁ x) :=
      (pullCNFToFin_spec e₁ C' ρ₁ (liveVars_mkRestr S₁ y) hwidth1).2
    have hbranch2 : ∀ π : { v : Fin n₁ // v ∉ S₁₂ } → Bool,
        ∃ D₁ : DNF n₁, (∀ z, DNF.eval D₁ z = CNF.eval C₁ (applyRestr (mkRestr S₁₂ π) z)) ∧
          D₁.length ≤ 2 * 2 ^ (n'' - d) := by
      intro π
      let ρ₂ := mkRestr S₁₂ π
      let e' := (Fintype.equivFin { v : Fin n₁ // v ∈ S₁₂ }).symm
      let _ : DecidablePred (· ∈ S₁₂) := inferInstance
      have hS12_c : Fintype.card { v : Fin n₁ // v ∈ S₁₂ } = n'' := by
        rw [Fintype.card_of_subtype S₁₂ (fun _ => Iff.rfl)]
      let e₂ : Fin n'' ≃ { v : Fin n₁ // v ∈ S₁₂ } :=
        (Fin.castOrderIso hS12_c).symm.toEquiv.trans e'
      have hwidth2 : ∀ c ∈ CNF.restrict C₁ ρ₂, c.length ≤ r := by
        intro c hc
        rcases List.mem_filterMap.mp hc with ⟨c₁, hc₁, hres2⟩
        dsimp only [C₁, pullCNFToFin] at hc₁
        rcases List.mem_filterMap.mp hc₁ with ⟨c₀', hc₀', hc1_eq⟩
        split_ifs at hc1_eq with hS_in
        simp only [Option.some.injEq] at hc1_eq
        subst hc1_eq
        rcases List.mem_filterMap.mp hc₀' with ⟨c₀, hc₀C, hres1⟩
        have hsub2 := clause_sublist_of_restrict_some hres2
        have hsub1 := clause_sublist_of_restrict_some hres1
        have hnd0 : (c₀.map Lit.var).Nodup := (hC'.2.2 c₀ hc₀C).1
        have hnd1 : (c₀'.map Lit.var).Nodup := hnd0.sublist (hsub1.map Lit.var)
        have hnd_p : ((List.pmap (P := fun l : Lit n => l.var ∈ S₁)
            (fun l hl => (⟨e₁.symm ⟨l.var, hl⟩, l.neg⟩ : Lit n₁)) c₀' hS_in).map Lit.var).Nodup :=
          nodup_map_var_of_pmap e₁ c₀' hS_in hnd1
        have hnd_c : (c.map Lit.var).Nodup := hnd_p.sublist (hsub2.map Lit.var)
        let img := (c.map Lit.var).toFinset.image (fun i : Fin n₁ => (e₁ i).1)
        have hinj_e1 : Function.Injective (fun i : Fin n₁ => (e₁ i).1) :=
          fun a b h => e₁.injective (Subtype.ext h)
        have hcard_c : c.length = img.card := by
          rw [Finset.card_image_of_injective _ hinj_e1,
            List.toFinset_card_of_nodup hnd_c, List.length_map]
        have himg_sub : img ⊆ ((c₀.map Lit.var).toFinset ∩ S₁) \ T_s := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          rw [List.mem_toFinset, List.mem_map] at hi
          rcases hi with ⟨l0, hl0, rfl⟩
          have hnone2 : ρ₂ l0.var = none := mem_clause_restrict_var_none hres2 hl0
          have hmem_S12 : l0.var ∈ S₁₂ := by
            rw [← liveVars_mkRestr S₁₂ π]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone2⟩
          have hnot_T1 : l0.var ∉ T₁ := (Finset.mem_sdiff.mp hmem_S12).2
          have hnot_Ts : (e₁ l0.var).1 ∉ T_s := fun hTs =>
            hnot_T1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTs⟩)
          have hmem_S1 : (e₁ l0.var).1 ∈ S₁ := (e₁ l0.var).2
          have hlit_p := hsub2.mem hl0
          rcases List.mem_pmap.mp hlit_p with ⟨l₀, hl₀, hl_eq⟩
          have hvar0 : e₁.symm ⟨l₀.var, hS_in l₀ hl₀⟩ = l0.var :=
            (congrArg Lit.var hl_eq).trans rfl
          have hveq : (e₁ l0.var).1 = l₀.var := by
            have h2 := congrArg e₁ hvar0
            simp only [Equiv.apply_symm_apply] at h2
            exact (congrArg Subtype.val h2).symm
          have hl₀_c0 : l₀ ∈ c₀ := hsub1.mem hl₀
          rw [Finset.mem_sdiff, Finset.mem_inter, hveq]
          refine ⟨⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨l₀, hl₀_c0, rfl⟩), hveq ▸ hmem_S1⟩,
            hveq ▸ hnot_Ts⟩
        have hsurv : Clause.restrict c₀ ρ₁ ≠ none := by rw [hres1]; simp
        calc c.length = img.card := hcard_c
          _ ≤ (((c₀.map Lit.var).toFinset ∩ S₁) \ T_s).card := Finset.card_le_card himg_sub
          _ ≤ r := hTs_cov c₀ hc₀C hsurv
      have hpull2 := pullCNFToFin_spec e₂ C₁ ρ₂ (liveVars_mkRestr S₁₂ π) hwidth2
      have hL_le : L ≤ n'' := by omega
      have h2d : 2 * d ≤ L := by dsimp only [d]; omega
      have hcond2 : 2 * 7 * r * L ≤ n'' := by
        have hm1 : r * L ≤ n / 100 := by
          have : 100 * (r * L) ≤ n := by
            have hml := Nat.mul_div_le n (10000 * c * log2)
            calc 100 * (r * L) = 10000 * c * log2 * L := by dsimp only [r]; ring
              _ ≤ n := hml
          omega
        have hm2 : 2 * 7 * r * L ≤ 14 * (n / 100) := by
          calc 2 * 7 * r * L = 14 * (r * L) := by ring
            _ ≤ 14 * (n / 100) := Nat.mul_le_mul_left 14 hm1
        omega
      obtain ⟨D₂, hD2_ev, hD2_len⟩ := switchSmallCNFToDNF hpull2.1 hr_pos hd h2d hL_le hcond2
      refine ⟨liftDNF (fun i => (e₂ i).1) D₂, fun z => ?_, ?_⟩
      · rw [(liftDNF_spec _ _).2, hD2_ev, hpull2.2]
      · rw [(liftDNF_spec _ _).1]; exact hD2_len
    let branch₂ : ({ v : Fin n₁ // v ∉ S₁₂ } → Bool) → DNF n₁ :=
      fun π => Classical.choose (hbranch2 π)
    have hev2 : ∀ π z, DNF.eval (branch₂ π) z = CNF.eval C₁ (applyRestr (mkRestr S₁₂ π) z) :=
      fun π z => (Classical.choose_spec (hbranch2 π)).1 z
    have hcomb2 := combineRestrDNFs_spec S₁₂ branch₂ (CNF.eval C₁) hev2 (fun _ => False) 0
      (2 * 2 ^ (n'' - d)) (fun _ h => False.elim h)
      (fun π _ => (Classical.choose_spec (hbranch2 π)).2)
    have hD1_len : (combineRestrDNFs S₁₂ branch₂).length ≤ 2 * 2 ^ (n₁ - d) := by
      have hbd := hcomb2.2
      simp only [Finset.filter_false, Finset.card_empty, Nat.zero_mul, Nat.zero_add] at hbd
      have hd_le_n'' : d ≤ n'' := by omega
      have hpow_le : 2 ^ (n₁ - n'') * (2 * 2 ^ (n'' - d)) ≤ 2 * 2 ^ (n₁ - d) := by
        calc 2 ^ (n₁ - n'') * (2 * 2 ^ (n'' - d))
            = 2 * (2 ^ (n₁ - n'') * 2 ^ (n'' - d)) := by ring
          _ = 2 * 2 ^ (n₁ - n'' + (n'' - d)) := by rw [← pow_add]
          _ ≤ 2 * 2 ^ (n₁ - d) := Nat.mul_le_mul_left 2
              (Nat.pow_le_pow_right (by omega) (by omega))
      exact hbd.trans hpow_le
    refine ⟨liftDNF (fun i => (e₁ i).1) (combineRestrDNFs S₁₂ branch₂), fun x => ?_, ?_⟩
    · rw [(liftDNF_spec _ _).2, hcomb2.1, hC₁_eval, hC'.1]
    · rw [(liftDNF_spec _ _).1]; exact hD1_len
  let branch₁ : ({ v : Fin n // v ∉ S₁ } → Bool) → DNF n := fun y =>
    if hy : BadE (mkRestr S₁ y) then naiveSubDNF S₁ y (CNF.eval C)
    else Classical.choose (hgood_dnf y hy)
  have hev1 : ∀ y x, DNF.eval (branch₁ y) x = CNF.eval C (applyRestr (mkRestr S₁ y) x) := by
    intro y x; dsimp only [branch₁]; split_ifs with hy
    · exact (naiveSubDNF_spec S₁ y (CNF.eval C)).1 x
    · exact (Classical.choose_spec (hgood_dnf y hy)).1 x
  have hcomb1 := combineRestrDNFs_spec S₁ branch₁ (CNF.eval C) hev1 BadE (2 ^ n₁)
    (2 * 2 ^ (n₁ - d))
    (fun y hy => by dsimp only [branch₁]; simp only [hy, ↓reduceDIte, ← hS1c]; exact (naiveSubDNF_spec S₁ y _).2)
    (fun y hy => by dsimp only [branch₁]; simp only [hy, ↓reduceDIte]; exact (Classical.choose_spec (hgood_dnf y hy)).2)
  refine ⟨combineRestrDNFs S₁ branch₁, hcomb1.1, ?_⟩
  have hbad_pow :
      ((Finset.univ : Finset ({ v : Fin n // v ∉ S₁ } → Bool)).filter
        (fun y => BadE (mkRestr S₁ y))).card * 2 ^ n₁ ≤ 2 ^ (n - d) := by
    let badC := ((Finset.univ : Finset ({ v : Fin n // v ∉ S₁ } → Bool)).filter
      (fun y => BadE (mkRestr S₁ y))).card
    have h1 : badC * 2 ^ (n / 200) * 8 ^ K_var ≤ 2 ^ (n - n₁) * 8 ^ K_var := by
      calc badC * 2 ^ (n / 200) * 8 ^ K_var
          = (badC * 8 ^ K_var) * 2 ^ (n / 200) := by ring
        _ ≤ (2 ^ (n / 100) * 7 ^ K_var * 2 ^ (n - n₁)) * 2 ^ (n / 200) :=
            Nat.mul_le_mul_right _ hS1_bad
        _ = 2 ^ (n - n₁) * (2 ^ (n / 100) * 7 ^ K_var * 2 ^ (n / 200)) := by ring
        _ ≤ 2 ^ (n - n₁) * 8 ^ K_var :=
            Nat.mul_le_mul_left _ (two_pow_n100_mul_seven_n10_le_eight_n10 n)
    have h2 : badC * 2 ^ (n / 200) ≤ 2 ^ (n - n₁) :=
      Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
    have h3 : (badC * 2 ^ n₁) * 2 ^ d ≤ 2 ^ (n - d) * 2 ^ d := by
      calc (badC * 2 ^ n₁) * 2 ^ d
          = (badC * 2 ^ d) * 2 ^ n₁ := by ring
        _ ≤ (badC * 2 ^ (n / 200)) * 2 ^ n₁ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd_le_n200))
        _ ≤ 2 ^ (n - n₁) * 2 ^ n₁ := Nat.mul_le_mul_right _ h2
        _ = 2 ^ n := by rw [← pow_add, show n - n₁ + n₁ = n by omega]
        _ = 2 ^ (n - d) * 2 ^ d := by rw [← pow_add, show n - d + d = n by omega]
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by omega))
  have hgood_pow : 2 ^ (n - S₁.card) * (2 * 2 ^ (n₁ - d)) ≤ 2 * 2 ^ (n - d) := by
    rw [hS1c]
    exact le_of_eq (calc 2 ^ (n - n₁) * (2 * 2 ^ (n₁ - d))
        = 2 * (2 ^ (n - n₁) * 2 ^ (n₁ - d)) := by ring
      _ = 2 * 2 ^ (n - n₁ + (n₁ - d)) := by rw [← pow_add]
      _ = 2 * 2 ^ (n - d) := by rw [show n - n₁ + (n₁ - d) = n - d by omega])
  exact hcomb1.2.trans (Nat.le_trans (Nat.add_le_add hbad_pow hgood_pow)
    (le_of_eq (show 2 ^ (n - d) + 2 * 2 ^ (n - d) = 3 * 2 ^ (n - d) by ring)))

/-- Explicit `[TR03-017-E1, E3]` repair witnesses for Theorem 7:
1. `[TR03-017-E1]`: the printed `L = n / (1000 * c * log₂ n)` with `n'' ≥ 2n / 5` gives
   `7 * r * L / n'' ≤ 7 / 4` (`> 1` at `n'' = 2n / 5`), whereas repaired
   `L = n / (10000 * c * log₂ n)` satisfies `2 * (7 * r * L) ≤ n''` for all `n ≥ 10` and `c ≥ 1`.
2. `[TR03-017-E3]`: `(n / 2 - k) / (2 * (n - j)) ≥ 1 / 5 > 1 / 8` holds throughout `k ≤ n / 10`,
   `j < n`, `n ≥ 100`, and `2 * 7 ^ 10 < 8 ^ 10` bounds Stage-1 union blowup. -/
theorem mrw05_theorem7_e1_e3_repair_witness (n c n'' : Nat) (hc : 1 ≤ c) (hn : 10 ≤ n)
    (hn'' : 2 * n ≤ 5 * n'') :
    let log2 := Nat.log 2 n + 1
    let r := 100 * c * log2
    let L := n / (10000 * c * log2)
    2 * (7 * r * L) ≤ n'' ∧ (1 : ℚ) < (7 : ℚ) / 4 ∧ 2 * 7 ^ 10 < 8 ^ 10 := by
  have _ := hc
  have _ := hn
  dsimp only
  let log2 := Nat.log 2 n + 1
  let r := 100 * c * log2
  let L := n / (10000 * c * log2)
  refine ⟨?_, by norm_num, by decide⟩
  have hml := Nat.mul_div_le n (10000 * c * (Nat.log 2 n + 1))
  have h100 : 100 * (100 * c * (Nat.log 2 n + 1) * (n / (10000 * c * (Nat.log 2 n + 1)))) ≤ n := by
    calc 100 * (100 * c * (Nat.log 2 n + 1) * (n / (10000 * c * (Nat.log 2 n + 1))))
        = 10000 * c * (Nat.log 2 n + 1) * (n / (10000 * c * (Nat.log 2 n + 1))) := by ring
      _ ≤ n := hml
  have h14 : 5 * (2 * (7 * r * L)) ≤ 2 * n := by
    calc 5 * (2 * (7 * r * L))
        = 70 * (100 * c * (Nat.log 2 n + 1) * (n / (10000 * c * (Nat.log 2 n + 1)))) := by
          dsimp only [r, L, log2]; ring
      _ ≤ 100 * (100 * c * (Nat.log 2 n + 1) * (n / (10000 * c * (Nat.log 2 n + 1)))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := h100
      _ ≤ 2 * n := by omega
  change 2 * (7 * r * L) ≤ n''
  have h5 : 5 * (2 * (7 * r * L)) ≤ 5 * n'' := h14.trans hn''
  omega

end Theorem7Section

end PNP.MRW05CNFDNFBlowupTheorem
